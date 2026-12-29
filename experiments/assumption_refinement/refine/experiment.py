"""Run the compared methods and the ablations on frozen candidate pools (Stages C to E).

    python3 -m refine.experiment main         # generator model, all replicates
    python3 -m refine.experiment replication  # second generator model, one replicate"""
import json
import sys
from concurrent.futures import ThreadPoolExecutor

from . import aggregate, equivalence
from .common import LEAN, RESULTS, config, read_json, write_json
from .domains import DOMAINS
from .llm import CACHE


def usage(keys):
    rows = [json.loads((CACHE / f"{k}.json").read_text(encoding="utf8")) for k in dict.fromkeys(keys)]
    return {"calls": len(rows), "input_tokens": sum(r["input_tokens"] for r in rows),
            "output_tokens": sum(r["output_tokens"] for r in rows), "cost_usd": round(sum(r["cost_usd"] for r in rows), 5),
            "llm_seconds": round(sum(r["seconds"] for r in rows), 1)}


def one(job):
    name, r, table, full, narrow, model, ablate = job
    ensemble = config()["generation"]["ensemble"]
    spent = lambda pool: [k for c in pool for k in c["calls"]]
    good = lambda pool: [c for c in pool if c["ok"]]
    out, five, nine = {}, full[:ensemble], full
    size = len(table["reference"])

    def add(method, vector, keys, **extra):
        out[method] = {"vector": vector, **usage(keys), **extra}

    add("direct", full[0]["vector"] or "0" * size, spent(full[:1]), compiled=full[0]["ok"])
    keep = LEAN / "equivalence" / f"{name}.lean" if ablate and r == 0 else None
    for label, pool in ((ensemble, five), (len(nine), nine)):
        ok = good(pool)
        vectors, codes = [c["vector"] for c in ok], [c["code"] for c in ok]
        add(f"majority_{label}", aggregate.majority(vectors), spent(pool))
        groups, records, seconds = equivalence.clusters(name, codes, vectors, keep if label == len(nine) else None)
        status = {}
        for rec in records:
            status[rec["status"]] = status.get(rec["status"], 0) + 1
        add(f"cluster_{label}", vectors[groups[0][0]], spent(pool), clusters=[len(g) for g in groups],
            comparisons=status, lean_seconds=round(seconds, 2))
    def loop(label, pool, **options):
        result = aggregate.cegar(name, table, good(pool), r, model, label=label, **options)
        keys = spent(pool) + result.pop("calls")
        add(label, result.pop("vector"), keys, **result)
    loop("cegar", five)
    if ablate:
        loop("cegar_no_provenance", five, provenance=False)
        loop("cegar_random_witnesses", five, targeted=False)
        loop("cegar_single_candidate", five[:1] if five[0]["ok"] else good(five)[:1], targeted=False)
        if good(narrow):
            loop("cegar_narrow_context", narrow[:ensemble], full=False)
            add("majority_9_narrow_context", aggregate.majority([c["vector"] for c in good(narrow)]), spent(narrow))
    return name, r, out


def run(which):
    cfg = config()
    tables = read_json(RESULTS / "semantic_tables.json")
    pool = read_json(RESULTS / f"candidates_{which}.json")
    narrow = read_json(RESULTS / "candidates_narrow.json") if which == "main" else []
    model = cfg["llm"]["generator_model" if which == "main" else "replication_model"]
    pick = lambda rows, n, r: sorted((c for c in rows if c["domain"] == n and c["replicate"] == r), key=lambda c: c["index"])
    jobs = [(n, r, tables[n], pick(pool, n, r), pick(narrow, n, r), model, which == "main")
            for r in sorted({c["replicate"] for c in pool}) for n in DOMAINS]
    out = {}
    with ThreadPoolExecutor(32) as workers:
        for name, r, methods in workers.map(one, jobs):
            out.setdefault(name, {})[str(r)] = methods
    write_json(RESULTS / f"methods_{which}.json", out)
    print(which, "domains", len(out), "runs", len(jobs))


if __name__ == "__main__":
    for which in sys.argv[1:] or ("main", "replication"):
        run(which)
