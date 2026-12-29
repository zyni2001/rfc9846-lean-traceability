"""Whole-project re-check of proposals that the per-module documentation pass left undocumented.

The per-module pass cannot see a comment in an unrelated module or a caller that discharges a concern. This pass gives the
review model the complete commented source, the technical report, and the repository's earlier cases A-I, and asks for the
documentation status, the validity, and one of the seven provenance classes. Quotations are checked mechanically."""
import json
import re
from pathlib import Path

from . import rfc
from .common import RESULTS, config, read_json, write_json
from .discover import modules, report_text
from .llm import ask_many, json_block
from .stage_b import source

CLASSES = ["Explicit RFC requirement", "RFC-derived constraint", "Implementation-specific choice", "Environmental assumption",
           "Unsupported assumption", "Documented deviation", "Unresolved interpretation"]
SYSTEM = "You audit a Lean 4 formalization of a TLS 1.3 client against RFC 9846. You are skeptical, precise, and cite exact text."
PROMPT = """An automated audit proposed the restrictions listed at the end. A first pass, which saw only part of the project, found no documentation for them.
You have the complete commented source, the authors' technical report, and an earlier manual review. Decide each proposal afresh.

SOURCE (module, line number, text):
{code}

TECHNICAL REPORT:
{report}

EARLIER MANUAL REVIEW:
{earlier}

CITED RFC SECTIONS:
{text}

PROPOSALS:
{items}

For each proposal answer:
- "valid": true if the described restriction or departure can really occur in the model as a whole, considering every caller and earlier check; false if it is discharged elsewhere, unreachable, or misread; "unclear" otherwise
- "status": "annotated", "comment", "report-scope", "earlier-review", or "undocumented"; a comment counts only if it states this restriction
- "evidence": exact quotation of the documenting text or, for an invalid proposal, of the code that discharges it; empty if undocumented
- "class": one of {classes}
- "direction": "excludes permitted behavior", "admits prohibited behavior", or "neither"
- "confidence": "high", "medium", or "low"
- "duplicate_of": id of another listed proposal that states the same restriction, or null
- "reason": at most two sentences, naming the decisive code
Answer in one ```json block: [{{"id": 0, "valid": true, "status": "...", "evidence": "...", "class": "...", "direction": "...", "confidence": "...", "duplicate_of": null, "reason": "..."}}]
"""


def run(batch=18):
    data = read_json(RESULTS / "discovery.json")
    todo = [r for r in data["proposals"] if r.get("status") == "undocumented" and r.get("valid") is not False]
    plain = [m for m in modules() if not m.endswith("Theorems")]
    code = "\n".join(f"== {m}\n" + "\n".join(f"{n} {l}" for n, l in enumerate(source(m), 1) if l.strip()) for m in plain)
    root = Path(__file__).resolve().parents[3]
    earlier = "\n\n".join((root / f).read_text(encoding="utf8") for f in ("REVIEW.md", "FOLLOWUP.md"))
    jobs = []
    for i in range(0, len(todo), batch):
        rows = todo[i:i + batch]
        text = "\n\n".join(rfc.text(k) for k in sorted({r["section"] for r in rows} & set(rfc.sections())))
        items = "\n".join(json.dumps({k: r[k] for k in ("id", "module", "line", "declaration", "code", "constraint", "section",
                                                        "quote", "witness")}, ensure_ascii=False) for r in rows)
        jobs.append(dict(prompt=PROMPT.format(code=code, report=report_text(), earlier=earlier, text=text, items=items,
                                              classes=json.dumps(CLASSES)),
                         system=SYSTEM, model=config()["llm"]["review_model"], purpose="recheck"))
    haystack = re.sub(r"\W+", "", code + report_text() + earlier).lower()
    by_id = {r["id"]: r for r in todo}
    for reply in ask_many(jobs):
        for a in (json_block(reply["text"]) or []) if reply else []:
            if isinstance(a, dict) and a.get("id") in by_id and a.get("class") in CLASSES:
                a["evidence_verified"] = bool(a.get("evidence")) and re.sub(r"\W+", "", a["evidence"]).lower() in haystack
                by_id[a["id"]]["recheck"] = {k: a.get(k) for k in ("valid", "status", "evidence", "evidence_verified", "class",
                                                                  "direction", "confidence", "duplicate_of", "reason")}
    write_json(RESULTS / "discovery.json", data)
    left = [r for r in todo if r.get("recheck", {}).get("valid") is True and r["recheck"]["status"] == "undocumented"]
    print("rechecked", sum("recheck" in r for r in todo), "of", len(todo), "still undocumented and valid", len(left))
    for r in todo:
        c = r.get("recheck")
        if c:
            print(f"[{r['id']}] {r['module']}:{r['line']} §{r['section']} valid={c['valid']} {c['status']} | {c['class']} | "
                  f"{c['direction']} | {c['confidence']} dup={c['duplicate_of']} | {c['reason']} | E: {c['evidence'][:120]}")


if __name__ == "__main__":
    run()
