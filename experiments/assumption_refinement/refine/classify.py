"""Stage F: one of the seven provenance classes for every discovered restriction, and the list of semantic witnesses.

Proposals of the blinded pass take their class from the whole-project re-check when there was one, otherwise from
their documentation status by a fixed rule. The rows of the static detectors are classified by the review of
one model call per batch. All classes here are model-judged; `findings.py` holds the agent-reviewed ones."""
import csv
import json

from .common import RESULTS, config, read_json, write_csv
from .llm import ask_many, json_block
from .recheck import CLASSES
from .stage_b import source

SYSTEM = "You audit a Lean 4 formalization of a TLS 1.3 client against RFC 9846. You are precise and skeptical."
PROMPT = """Generic detectors listed the Lean constraints below. Classify each with respect to RFC 9846 (TLS 1.3).
Classes: {classes}
Use "Explicit RFC requirement" or "RFC-derived constraint" when the RFC itself fixes it, "Documented deviation" only when a comment says that OpenSSL deviates,
"Implementation-specific choice" for optional or open matters, "Environmental assumption" for facts about certificates, time, credentials, or the application,
"Unsupported assumption" when nothing in the RFC, the comments, or the client profile supports it, and "Unresolved interpretation" when the RFC is unclear.

CONSTRAINTS (with the commented source around each):
{items}

Answer with one ```json block: [{{"row": 0, "class": "...", "reason": "at most 15 words"}}]
"""


def rule(p):
    if "recheck" in p:
        r = p["recheck"]
        return (r["class"] if r["valid"] is not False else "rejected: not a restriction"), "whole-project re-check"
    if p.get("valid") is False:
        return "rejected: not a restriction", "documentation pass"
    if p.get("status") == "annotated":
        return ("Documented deviation" if "deviates" in p.get("evidence", "") else "Implementation-specific choice"), "rule on the annotation"
    if p.get("valid") == "unclear":
        return "Unresolved interpretation", "documentation pass"
    return "Implementation-specific choice", "rule on the documenting comment or scope"


def run():
    data = read_json(RESULTS / "discovery.json")
    rows = []
    for p in data["proposals"]:
        cls, basis = rule(p)
        status = p.get("recheck", {}).get("status", p.get("status"))
        rows.append([p["id"], p["module"], p["line"], p["declaration"], p["section"], p["kind"], p["constraint"], p["witness"],
                     status, cls, basis, p["source"]])
    write_csv(RESULTS / "assumptions.csv", ["proposal_id", "module", "line", "declaration", "rfc_section", "kind", "constraint", "witness",
                                            "documentation_status", "classification", "classification_basis", "lean_source"], rows)
    with (RESULTS / "static_constraints.csv").open(encoding="utf8") as fp:
        static = list(csv.DictReader(fp))
    jobs = []
    for start in range(0, len(static), 34):
        items = []
        for i, r in enumerate(static[start:start + 34], start):
            text, line = source(r["module"]), int(r["line"])
            items.append(json.dumps({"row": i, **{k: v for k, v in r.items() if k in ("detector", "declaration", "constraint", "detail")}},
                                    ensure_ascii=False) + "\n" + "\n".join(text[max(0, line - 6):line + 12]))
        jobs.append(dict(prompt=PROMPT.format(classes=json.dumps(CLASSES), items="\n---\n".join(items)), system=SYSTEM,
                         model=config()["llm"]["discovery_model"], purpose="classify_static"))
    got = {}
    for reply in ask_many(jobs):
        for a in (json_block(reply["text"]) or []) if reply else []:
            if isinstance(a, dict) and a.get("class") in CLASSES and isinstance(a.get("row"), int):
                got[a["row"]] = a
    write_csv(RESULTS / "static_classification.csv", ["detector", "declaration", "module", "line", "classification", "reason", "basis"],
              [[r["detector"], r["declaration"], r["module"], r["line"], got.get(i, {}).get("class", "unclassified"),
                got.get(i, {}).get("reason", ""), "model-judged"] for i, r in enumerate(static)])
    tables, witnesses = read_json(RESULTS / "semantic_tables.json"), []
    for name, t in tables.items():
        for i, point in enumerate(t["points"]):
            if t["reference"][i] != t["model"][i]:
                direction = "R and not L" if t["reference"][i] == "1" else "L and not R"
                witnesses.append([name, i, point, direction, "unresolved" if t["unresolved"][i] == "1" else "settled", t["grade"]])
    write_csv(RESULTS / "witnesses.csv", ["domain", "point_id", "witness", "direction", "reference_status", "model_evidence"], witnesses)
    for label, column in (("blinded proposals", [r[9] for r in rows]), ("static", [g["class"] for g in got.values()]),
                          ("witnesses", [f"{w[3]} ({w[4]})" for w in witnesses])):
        print(label, len(column), {c: column.count(c) for c in sorted(set(column))})


if __name__ == "__main__":
    run()
