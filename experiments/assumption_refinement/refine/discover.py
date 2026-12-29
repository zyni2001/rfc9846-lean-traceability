"""Assumption discovery over the pinned Lean modules.

Pass 1 (blinded): the model reads code with every comment blanked and the RFC sections linked to the module, and
proposes restrictions. It never sees Axiom's annotations or the earlier cases A-I.
Pass 2 (documentation check): each proposal is compared with all comments of the module, of the modules it mentions, and
with the technical report. This pass alone decides the documentation status.
Pass 3 (scoring): the 67 hidden annotations are matched against the proposals to measure recall.
Citations are checked mechanically: the RFC quotation must occur in the section, the code excerpt at the cited lines."""
import csv
import json
import os
import re
import sys
from pathlib import Path

from . import rfc
from .common import RESULTS, config, read_json, write_json
from .llm import ask_many, json_block
from .stage_b import permalink, source

SYSTEM = "You audit a Lean 4 formalization of a TLS 1.3 client against RFC 9846. You are precise and cite exact text."
KINDS = ["excludes-permitted-behavior", "admits-prohibited-behavior", "fixes-open-choice", "missing-capability"]
FIND = """The Lean 4 module `{module}` below is part of an executable specification of a TLS 1.3 client. Its comments were removed.
Find the places where the code makes an assumption, restriction, or choice that RFC 9846 does not itself require, or where it accepts or does something that the RFC prohibits.
Look at structure invariants, hypotheses, input domains, constants, fixed branches, missing alternatives, missing state, choice of alert, order of checks, and optional features that are never used.
Do not report code that simply implements a requirement. Do not report style.

RFC TEXT:
{text}

LEAN MODULE (line numbers on the left):
{code}

Return at most 12 findings, strongest first, in one ```json block:
[{{"line": 0, "end_line": 0, "declaration": "...", "code": "short exact excerpt from line `line`", "constraint": "what the code fixes, one sentence",
"kind": one of {kinds}, "section": "RFC section number", "quote": "shortest exact RFC quotation that leaves this open or prohibits it",
"witness": "one concrete situation and behavior on which RFC and code differ", "why": "one sentence"}}]
"""
DOCUMENT = """An audit proposed the restrictions below for the Lean module `{module}`. Decide for each whether the authors already document it.

COMMENTS of the module and of related modules (path:line: text):
{comments}

THE AUTHORS' TECHNICAL REPORT:
{report}

PROPOSALS:
{items}

Statuses:
- "annotated": a comment that begins "Unspecified in RFC 9846" or "OpenSSL deviates from RFC 9846" states this restriction
- "comment": another comment states the restriction itself, not merely the general topic
- "report-scope": the technical report's declared scope covers it
- "undocumented": none of these states it
Also judge "valid": is the proposal a real restriction or departure with respect to its RFC quotation? Answer true, false, or "unclear".
Give an exact quotation of the documenting text (empty if undocumented).
Answer in one ```json block: [{{"id": 0, "status": "...", "evidence": "...", "valid": true, "reason": "one sentence"}}]
"""
MATCH = """Below are notes that authors wrote in a Lean module, and restrictions that an independent audit proposed for the same module.
For each note, give the id of a proposal that describes the same restriction or choice (same behavior, not merely the same function), or null.

NOTES:
{notes}

PROPOSALS:
{items}

Answer in one ```json block: [{{"note": 0, "proposal": null, "reason": "a few words"}}]
"""
MARK = re.compile(r"--\s*(Unspecified in|OpenSSL deviates from) RFC 9846\b")


def modules():
    blobs = json.loads((Path(__file__).resolve().parents[3] / "blobs.json").read_text())
    return [p[5:-5].replace("/", ".") for p in blobs]


def split_comments(lines):
    """(code with comments blanked, {line: comment text}); handles nested block comments."""
    code, comments, depth = [], {}, 0
    for n, line in enumerate(lines, 1):
        out, note, i = "", "", 0
        while i < len(line):
            two = line[i:i + 2]
            if two == "/-":
                depth, i = depth + 1, i + 2
            elif two == "-/" and depth:
                depth, i = depth - 1, i + 2
            elif depth:
                note, i = note + line[i], i + 1
            elif two == "--":
                note, i = note + line[i:], len(line)
            else:
                out, i = out + line[i], i + 1
        code.append(out.rstrip())
        if note.strip():
            comments[n] = note.strip()
    return code, comments


def linked_sections(limit=60000):
    """RFC sections linked to each module in Stage B, largest support first, within a size limit."""
    count = {}
    with (RESULTS / "traceability.csv").open(encoding="utf8") as fp:
        for r in csv.DictReader(fp):
            count.setdefault(r["module"], {}).setdefault(r["section"], 0)
            count[r["module"]][r["section"]] += 1
    known, out = rfc.sections(), {}
    for module, c in count.items():
        size, keep = 0, []
        for k in sorted(c, key=lambda k: -c[k]):
            if k in known and size + len(rfc.text(k)) <= limit:
                keep.append(k)
                size += len(rfc.text(k))
        out[module] = keep
    return out


def notes_of(module):
    """Axiom's annotations, each with its continuation lines."""
    _, comments = split_comments(source(module))
    out = []
    for n in sorted(comments):
        if MARK.search(comments[n]):
            text, m = [comments[n]], n + 1
            while m in comments and not MARK.search(comments[m]):
                text.append(comments[m])
                m += 1
            out.append({"module": module, "line": n, "text": " ".join(text)})
    return out


def blinded(model):
    links, jobs, names = linked_sections(), [], []
    for module in modules():
        code, _ = split_comments(source(module))
        body = "\n".join(f"{n:4} {l}" for n, l in enumerate(code, 1) if l.strip())
        if len(body) < 400 or not links.get(module):
            continue
        names.append(module)
        jobs.append(dict(prompt=FIND.format(module=module, code=body, kinds=json.dumps(KINDS),
                                            text="\n\n".join(rfc.text(k) for k in links[module])),
                         system=SYSTEM, model=model, purpose="discover:" + module))
    out, rejected = [], 0
    squeeze = lambda s: re.sub(r"\s+", "", s)
    for module, reply in zip(names, ask_many(jobs)):
        code, _ = split_comments(source(module))
        for r in (json_block(reply["text"]) or []) if reply else []:
            try:
                line, end = int(r["line"]), int(r.get("end_line") or r["line"])
                near = squeeze("".join(code[max(0, line - 4):end + 3]))
                ok = squeeze(r["code"]) in near and rfc.quote_in(r["quote"], links[module]) and r["kind"] in KINDS
            except (KeyError, TypeError, ValueError):
                ok = False
            if not ok:
                rejected += 1
                continue
            out.append({"id": len(out), "module": module, "line": line, "end_line": end,
                        "source": permalink(module, line), "rfc": rfc.url(str(r["section"])),
                        **{k: r.get(k, "") for k in ("declaration", "code", "constraint", "kind", "section", "quote",
                                                     "witness", "why")}})
    return names, out, rejected


def report_text():
    """Optional local copy of the technical report; it is not redistributed."""
    path = os.environ.get("AXIOM_REPORT") or config().get("report_path")
    return Path(path).read_text(encoding="utf8")[:40000] if path and Path(path).exists() else "(not available)"


def brief(rows):
    return "\n".join(json.dumps({k: r[k] for k in ("id", "line", "declaration", "code", "constraint", "witness", "quote")},
                                ensure_ascii=False) for r in rows)


def run():
    cfg = config()["llm"]
    names, found, rejected = blinded(cfg["discovery_model"])
    print("modules", len(names), "proposals", len(found), "rejected citations", rejected, flush=True)
    every = {m: split_comments(source(m))[1] for m in modules()}
    report, jobs, owners = report_text(), [], []
    for module in names:
        rows = [r for r in found if r["module"] == module]
        if not rows:
            continue
        related = [module] + [m for m in ("tls.Config", "tls.Client", "tls.Connection", "tls.Messages") if m != module]
        comments = "\n".join(f"{m}:{n}: {t}" for m in related for n, t in every[m].items())
        owners.append(module)
        jobs.append(dict(prompt=DOCUMENT.format(module=module, comments=comments, report=report, items=brief(rows)),
                         system=SYSTEM, model=cfg["discovery_model"], purpose="document:" + module))
    by_id = {r["id"]: r for r in found}
    haystack = re.sub(r"\W+", "", report + "".join(t for c in every.values() for t in c.values())).lower()
    for reply in ask_many(jobs):
        for a in (json_block(reply["text"]) or []) if reply else []:
            if isinstance(a, dict) and a.get("id") in by_id:
                evidence = str(a.get("evidence") or "")
                by_id[a["id"]].update(status=a.get("status"), evidence=evidence, valid=a.get("valid"),
                                      reason=a.get("reason", ""),
                                      evidence_verified=bool(evidence) and
                                      re.sub(r"\W+", "", evidence).lower() in haystack)
    notes, jobs, owners = [n for m in modules() for n in notes_of(m)], [], []
    for module in names:
        mine = [(i, n) for i, n in enumerate(notes) if n["module"] == module]
        rows = [r for r in found if r["module"] == module]
        if mine and rows:
            jobs.append(dict(prompt=MATCH.format(notes="\n".join(f"{i}: (line {n['line']}) {n['text']}" for i, n in mine),
                                                 items=brief(rows)),
                             system=SYSTEM, model=cfg["discovery_model"], purpose="match:" + module))
    for reply in ask_many(jobs):
        for a in (json_block(reply["text"]) or []) if reply else []:
            if isinstance(a, dict) and isinstance(a.get("note"), int) and a["note"] < len(notes) and a.get("proposal") in by_id:
                notes[a["note"]]["proposal"] = a["proposal"]
    write_json(RESULTS / "discovery.json", {"modules": names, "rejected_citations": rejected, "proposals": found,
                                            "annotations": notes})
    hit = sum("proposal" in n for n in notes)
    print("annotations", len(notes), "matched", hit)
    count = {}
    for r in found:
        k = (r.get("status"), str(r.get("valid")))
        count[k] = count.get(k, 0) + 1
    print(count)


if __name__ == "__main__":
    run()
