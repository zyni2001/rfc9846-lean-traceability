"""Stage A: structured requirement extraction over the entire RFC."""
from collections import Counter, defaultdict

from . import rfc
from .common import RESULTS, config, write_csv, write_json
from .llm import ask_many, json_block

SYSTEM = ("You are a standards analyst who extracts protocol requirements precisely. "
          "Answer in English with exactly one JSON code block.")

PROMPT = """Extract every requirement, permission, prohibition, and behavioral constraint from the RFC 9846 (TLS 1.3) text below.

Do not rely on uppercase keywords only. Also extract constraints and permissions stated in ordinary prose, in presentation-language grammar (vector bounds, fixed values, enum restrictions), and in state-machine descriptions. Skip pure background, history, rationale, and bibliography.

Return a JSON array. Each element has exactly these fields:
- "section": section id as printed, for example "4.3.8"
- "quote": a verbatim contiguous excerpt of 5 to 30 words from the text that carries the requirement
- "actor": one of "client", "server", "both", "application", "environment", "specification"
- "trigger": condition under which it applies, or "always"
- "modality": one of "MUST", "MUST NOT", "SHOULD", "SHOULD NOT", "MAY", "GRAMMAR", "PROSE"
- "effect": one of "required", "prohibited", "permitted"
- "behavior": one short sentence in your own words
- "exceptions": stated exceptions, or ""
- "cross_refs": array of referenced RFC 9846 section ids
- "source_kind": one of "keyword", "prose", "grammar", "state-machine"
Use "both" when either endpoint is bound. Use "specification" for duties of future documents, registries, or designers. Return [] when there is nothing to extract.

TEXT:
{text}
"""
ACTORS = {"client", "server", "both", "application", "environment", "specification"}
MODALITIES = {"MUST", "MUST NOT", "SHOULD", "SHOULD NOT", "MAY", "GRAMMAR", "PROSE"}
BIBLIOGRAPHY = ("12",)


def chunks(limit=9000):
    group, size = [], 0
    for key in rfc.sections():
        if key.split(".")[0] in BIBLIOGRAPHY:
            continue
        length = len(rfc.text(key))
        if group and size + length > limit:
            yield group
            group, size = [], 0
        group.append(key)
        size += length
    if group:
        yield group


def scope(row):
    """Applicability to a client-side formalization, from the actor alone."""
    return {"client": "client", "both": "client", "server": "server-only",
            "application": "application", "environment": "environment"}.get(row["actor"], "out-of-scope")


def run():
    groups = list(chunks())
    jobs = [dict(prompt=PROMPT.format(text="\n\n".join(rfc.text(k) for k in g)), system=SYSTEM,
                 model=config()["llm"]["extraction_model"], purpose="stage_a:" + ",".join(g))
            for g in groups]
    kept, rejected, failed = [], [], []
    for group, reply in zip(groups, ask_many(jobs)):
        items = json_block(reply["text"]) if reply else None
        if not isinstance(items, list):
            failed.append(group)
            continue
        for item in items:
            try:
                row = {k: item[k] for k in ("section", "quote", "actor", "trigger", "modality", "effect",
                                            "behavior", "exceptions", "cross_refs", "source_kind")}
            except (KeyError, TypeError):
                rejected.append({"reason": "schema", "item": item})
                continue
            row["section"] = str(row["section"]).replace("Appendix ", "")
            if row["actor"] not in ACTORS or row["modality"] not in MODALITIES:
                rejected.append({"reason": "vocabulary", "item": item})
            elif rfc.quote_in(row["quote"], [row["section"]] if row["section"] in rfc.sections() else []):
                kept.append(row)
            else:
                home = [k for k in group if rfc.quote_in(row["quote"], [k])]
                if home:
                    row["section"] = home[0]
                    kept.append(row)
                else:
                    rejected.append({"reason": "quotation not found", "item": item})
    order = list(rfc.sections())
    kept.sort(key=lambda r: order.index(r["section"]))
    counter = Counter()
    for row in kept:
        counter[row["section"]] += 1
        row["id"] = f"R-{row['section']}-{counter[row['section']]}"
        row["scope"] = scope(row)
        row["url"] = rfc.url(row["section"])
    write_json(RESULTS / "requirements.json", kept)
    write_json(RESULTS / "requirements_rejected.json", rejected)

    # Coverage ledger: every section, and every keyword-bearing segment of the original index.
    by_section = defaultdict(list)
    for row in kept:
        by_section[row["section"]].append(row)
    ledger, missed = [], []
    failed_sections = {k for g in failed for k in g}
    for key in order:
        segments = rfc.sentences(key)
        bearing = [(i, s) for i, s in enumerate(segments, 1) if rfc.KEYWORD.search(s)]
        body = [rfc.loose(r["quote"]) for r in by_section[key]]
        hit = 0
        for index, sentence in bearing:
            plain = rfc.loose(sentence)
            if any(q[:40] in plain or plain[:40] in q for q in body):
                hit += 1
            else:
                missed.append([key, index, " ".join(rfc.KEYWORD.findall(sentence)), rfc.url(key)])
        status = ("extraction failed" if key in failed_sections else
                  "bibliography, not extracted" if key.split(".")[0] in BIBLIOGRAPHY else "processed")
        actors = Counter(r["scope"] for r in by_section[key])
        ledger.append([key, rfc.sections()[key][0], status, len(segments), len(bearing), hit,
                       len(by_section[key]), actors["client"], actors["server-only"],
                       sum(v for k, v in actors.items() if k not in ("client", "server-only")),
                       sum(r["source_kind"] != "keyword" for r in by_section[key]), rfc.url(key)])
    write_csv(RESULTS / "coverage_ledger.csv",
              ["section", "title", "status", "segments", "keyword_segments", "keyword_segments_covered",
               "requirements", "client_requirements", "server_only", "other_scope", "non_keyword_sources",
               "url"], ledger)
    write_csv(RESULTS / "coverage_missed_segments.csv", ["section", "segment", "keywords", "url"], missed)
    summary = {
        "sections": len(order), "sections_processed": sum(r[2] == "processed" for r in ledger),
        "requirements": len(kept), "rejected": Counter(r["reason"] for r in rejected),
        "scope": Counter(r["scope"] for r in kept), "source_kind": Counter(r["source_kind"] for r in kept),
        "modality": Counter(r["modality"] for r in kept),
        "keyword_segments": sum(r[4] for r in ledger), "keyword_segments_covered": sum(r[5] for r in ledger),
        "failed_groups": failed,
    }
    write_json(RESULTS / "stage_a_summary.json", summary)
    print(summary)


if __name__ == "__main__":
    run()
