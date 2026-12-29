"""Requirement coverage: which extracted requirements a checked domain can decide, and recall on the earlier cases A-I.

The mapping is model-judged. A requirement counts as covered only when a domain expresses both its situation and its
behavior, so that a violation of the requirement is a point of the domain."""
import json
import re
from pathlib import Path

from .candidates import domain_text
from .common import RESULTS, config, read_json, write_json
from .discover import MATCH, SYSTEM as AUDIT, brief
from .domains import DOMAINS
from .llm import ask_many, json_block

SYSTEM = "You map protocol requirements to finite behavioral models. You are strict."
PROMPT = """A finite domain describes client situations and behaviors:
```lean
{domain}
```

REQUIREMENTS from the RFC sections behind this domain:
{items}

List the ids of the requirements that this domain can decide: the domain's fields express the requirement's situation and the
required or prohibited behavior, so some point of the domain violates the requirement. Leave out requirements that are only related.
Answer with one ```json block: {{"covered": ["id", ...]}}
"""


def run():
    model = config()["llm"]["extraction_model"]
    reqs = read_json(RESULTS / "requirements.json")
    client = [r for r in reqs if r["scope"] == "client"] if "scope" in reqs[0] else [r for r in reqs if r["actor"] == "client"]
    jobs, shown = [], []
    for name, d in DOMAINS.items():
        rows = [r for r in client if r["section"] in d["sections"] + d["context"]]
        shown.append({r["id"] for r in rows})
        items = "\n".join(json.dumps({"id": r["id"], "section": r["section"], "modality": r["modality"],
                                      "trigger": r.get("trigger", ""), "behavior": r["behavior"]}, ensure_ascii=False) for r in rows)
        jobs.append(dict(prompt=PROMPT.format(domain=domain_text(name), items=items), system=SYSTEM, model=model,
                         purpose="coverage:" + name))
    covered = {}
    for name, ids, reply in zip(DOMAINS, shown, ask_many(jobs)):
        got = (json_block(reply["text"]) or {}).get("covered", []) if reply else []
        covered[name] = sorted(set(got) & ids)
    every = {i for ids in covered.values() for i in ids}
    must = [r for r in client if re.match(r"(MUST|SHALL|REQUIRED)", r["modality"])]
    # recall on the repository's earlier cases, matched against all blinded proposals
    root = Path(__file__).resolve().parents[3]
    text = "\n".join((root / f).read_text(encoding="utf8") for f in ("REVIEW.md", "FOLLOWUP.md"))
    cases = re.findall(r"^## ([A-I])\. (.*?)\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    data = read_json(RESULTS / "discovery.json")
    notes = "\n".join(f"{i}: {t}. {' '.join(b.split())}" for i, (_, t, b) in enumerate(cases))
    reply = ask_many([dict(prompt=MATCH.format(notes=notes, items=brief(data["proposals"])), system=AUDIT, model=model,
                           purpose="match:cases")])[0]
    hits = {cases[a["note"]][0]: a["proposal"] for a in json_block(reply["text"]) or []
            if isinstance(a.get("note"), int) and a["note"] < len(cases) and a.get("proposal") is not None}
    out = {"client_requirements": len(client), "client_requirements_covered": len(every & {r["id"] for r in client}),
           "client_must_level": len(must), "client_must_level_covered": len(every & {r["id"] for r in must}),
           "by_domain": covered, "earlier_cases": [c[0] for c in cases], "earlier_cases_rediscovered_blind": hits,
           "evidence": "model-judged mapping; coverage says a checked domain exists, not that the model is faithful on it"}
    write_json(RESULTS / "requirement_coverage.json", out)
    print({k: v for k, v in out.items() if k != "by_domain"})


if __name__ == "__main__":
    run()
