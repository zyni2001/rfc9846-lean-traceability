"""Second-judge review of the reference relations by a stronger model.

The judge sees the RFC text and the domain, never the reference label or the Axiom result.
The sample is a fixed function of the seed and the frozen tables. This evidence is model-judged, not human-reviewed:
`data/human_review.csv` holds the same points with empty columns for a human reviewer."""
import csv
import random

from . import candidates, rfc
from .common import DATA, RESULTS, config, read_json, write_json
from .llm import ask_many, json_block

SYSTEM = "You are a careful reader of protocol standards. You judge behaviors only against the quoted RFC text."
LABELS = {"required", "permitted", "prohibited", "unresolved"}
JUDGE = """Judge client behaviors against RFC 9846 (TLS 1.3).

DOMAIN (each point is a situation together with the client's behavior in it):
```lean
{domain}
```

RFC TEXT:
{text}

POINTS:
{points}

For each point give one label:
- "required": in this situation the RFC mandates this behavior
- "permitted": the behavior violates no mandatory rule (departing from a SHOULD is still permitted)
- "prohibited": the behavior violates a mandatory rule (MUST, MUST NOT, SHALL, or an equivalent unconditional statement or syntax bound)
- "unresolved": the RFC is contradictory or silent in a way that leaves the matter open
Also give the shortest exact quotation from the RFC TEXT that decides the point, copied verbatim, and its section number.
Judge every point on its own. Think briefly, then answer with one ```json block:
[{{"id": 0, "label": "...", "section": "...", "quote": "...", "reason": "one sentence"}}]
"""


def judge_prompt(name, numbered, full=True):
    listed = "\n".join(f"{i}: {p}" for i, p in numbered)
    return JUDGE.format(domain=candidates.domain_text(name), text=candidates.context_text(name, full), points=listed)


def parse_judgments(name, reply, allowed):
    """Keep labels only for requested points; mark whether the quotation occurs in the supplied sections."""
    from .domains import DOMAINS
    d, out = DOMAINS[name], {}
    for row in json_block(reply["text"]) or [] if reply else []:
        if not isinstance(row, dict) or row.get("id") not in allowed or row.get("label") not in LABELS:
            continue
        quote = str(row.get("quote") or "")
        out[row["id"]] = {"label": row["label"], "section": str(row.get("section", "")), "quote": quote,
                          "reason": str(row.get("reason", "")),
                          "quote_verified": bool(quote) and bool(rfc.quote_in(quote, d["sections"] + d["context"]))}
    return out


def sample(table, name, seed):
    """Up to 24 points: conforming, violating, reference/Axiom disagreements, and unresolved."""
    rng = random.Random(f"{seed}:{name}")
    ref, model, unresolved = table["reference"], table["model"], table["unresolved"]
    ids = range(len(ref))
    settled = [i for i in ids if unresolved[i] == "0"]
    strata = [([i for i in settled if ref[i] != model[i]], 6), ([i for i in settled if ref[i] == "1"], 7),
              ([i for i in settled if ref[i] == "0"], 7), ([i for i in ids if unresolved[i] == "1"], 4)]
    chosen = []
    for pool, count in strata:
        pool = [i for i in pool if i not in chosen]
        chosen += rng.sample(pool, min(count, len(pool)))
    rng.shuffle(chosen)
    return chosen


def run():
    cfg, tables = config(), read_json(RESULTS / "semantic_tables.json")
    picks = {n: sample(t, n, cfg["seed"]) for n, t in tables.items()}
    replies = ask_many([dict(prompt=judge_prompt(n, [(i, tables[n]["points"][i]) for i in ids]), system=SYSTEM,
                             model=cfg["llm"]["review_model"], purpose=f"review:{n}") for n, ids in picks.items()])
    out, sheet = {}, []
    for (name, ids), reply in zip(picks.items(), replies):
        table, judged = tables[name], parse_judgments(name, reply, set(ids))
        rows = []
        for i in ids:
            j = judged.get(i)
            ref = "unresolved" if table["unresolved"][i] == "1" else \
                "conforming" if table["reference"][i] == "1" else "violating"
            verdict = None if not j else {"required": "conforming", "permitted": "conforming",
                                          "prohibited": "violating"}.get(j["label"], "unresolved")
            rows.append({"id": i, "point": table["points"][i], "reference": ref, "judge": verdict,
                         "agrees": verdict == ref, **(j or {})})
            sheet.append([name, i, table["points"][i], "", "", ""])
        out[name] = rows
    write_json(RESULTS / "reference_review.json", out)
    path = DATA / "human_review.csv"
    if not path.exists():  # never overwrite labels that a person has entered
        with path.open("w", newline="", encoding="utf8") as fp:
            writer = csv.writer(fp)
            writer.writerow(["domain", "point_id", "point", "human_label", "human_rfc_quote", "reviewer_note"])
            writer.writerows(sheet)
    settled = [r for rows in out.values() for r in rows if r["reference"] != "unresolved"]
    print("settled points", len(settled), "agree", sum(r["agrees"] for r in settled),
          "judge unresolved", sum(r["judge"] == "unresolved" for r in settled))
    for name, rows in out.items():
        print(name, sum(r["agrees"] for r in rows), "/", len(rows))


if __name__ == "__main__":
    run()
