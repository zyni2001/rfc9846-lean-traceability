"""Score every method against the frozen reference relation. Unresolved points are excluded.

Two point sets are reported: `frozen` (all settled points of the agent-written reference) and `two-judge` (the sampled points on
which the blind second judge independently agrees). Numbers are macro averages over domains, then over replicates."""
import json
import random
import statistics as st

from .common import DATA, RESULTS, config, read_json, write_csv, write_json

COMPARED = ["axiom", "direct", "majority_5", "majority_9", "cluster_5", "cluster_9", "cegar"]
ABLATIONS = ["cegar", "cluster_5", "cegar_no_provenance", "cegar_random_witnesses", "cegar_single_candidate",
             "cegar_narrow_context", "majority_9", "majority_9_narrow_context"]


def score(vector, reference, points):
    pos = [i for i in points if reference[i] == "1"]
    neg = [i for i in points if reference[i] == "0"]
    accept = sum(vector[i] == "1" for i in pos) / len(pos) if pos else None
    reject = sum(vector[i] == "0" for i in neg) / len(neg) if neg else None
    both = accept is not None and reject is not None
    return {"legal_acceptance": accept, "illegal_rejection": reject,
            "over_specification": None if accept is None else 1 - accept,
            "under_specification": None if reject is None else 1 - reject,
            "balanced_accuracy": (accept + reject) / 2 if both else None,
            "exact": float(all(vector[i] == reference[i] for i in points)), "positives": len(pos), "negatives": len(neg)}


def mean(values):
    values = [v for v in values if v is not None]
    return sum(values) / len(values) if values else None


def bootstrap(pairs, seed, rounds=10000):
    """95% interval of the mean paired difference, resampling domains."""
    rng = random.Random(seed)
    draws = sorted(mean(rng.choices(pairs, k=len(pairs))) for _ in range(rounds))
    return draws[int(0.025 * rounds)], draws[int(0.975 * rounds)]


def rows_for(which, tables, review):
    methods = read_json(RESULTS / f"methods_{which}.json")
    out = []
    for name, t in tables.items():
        settled = [i for i, u in enumerate(t["unresolved"]) if u == "0"]
        agreed = [r["id"] for r in review[name] if r["agrees"] and r["reference"] != "unresolved"]
        for r, got in methods[name].items():
            for method, m in {"axiom": {"vector": t["model"]}, **got}.items():
                for kind, points in (("frozen", settled), ("two-judge", agreed)):
                    out.append({"pool": which, "domain": name, "split": t["split"], "replicate": int(r), "method": method,
                                "points": kind, **score(m["vector"], t["reference"], points),
                                "calls": m.get("calls", 0), "input_tokens": m.get("input_tokens", 0),
                                "output_tokens": m.get("output_tokens", 0), "cost_usd": m.get("cost_usd", 0.0)})
    return out


def summarize(rows, methods, split, kind):
    out = []
    for method in methods:
        sel = [r for r in rows if r["method"] == method and r["points"] == kind and split in ("all", r["split"])]
        if not sel:
            continue
        reps = sorted({r["replicate"] for r in sel})
        per_rep = [mean([r["balanced_accuracy"] for r in sel if r["replicate"] == k]) for k in reps]
        line = {"split": split, "points": kind, "method": method, "domains": len({r["domain"] for r in sel}), "replicates": len(reps)}
        for key in ("legal_acceptance", "illegal_rejection", "over_specification", "under_specification", "balanced_accuracy", "exact"):
            line[key] = round(mean([r[key] for r in sel]), 4)
        line["balanced_accuracy_sd"] = round(st.stdev(per_rep), 4) if len(per_rep) > 1 else ""
        for key in ("calls", "input_tokens", "output_tokens", "cost_usd"):
            line[key + "_per_domain"] = round(mean([r[key] for r in sel]), 5)
        out.append(line)
    return out


def paired(rows, a, b, split, kind, seed):
    by = {}
    for r in rows:
        if r["points"] == kind and split in ("all", r["split"]) and r["method"] in (a, b) and r["balanced_accuracy"] is not None:
            by.setdefault(r["domain"], {}).setdefault(r["method"], []).append(r["balanced_accuracy"])
    diffs = [mean(v[a]) - mean(v[b]) for v in by.values() if a in v and b in v]
    if not diffs:
        return None
    low, high = bootstrap(diffs, seed)
    return {"split": split, "points": kind, "difference": f"{a} - {b}", "domains": len(diffs), "mean": round(mean(diffs), 4),
            "ci95_low": round(low, 4), "ci95_high": round(high, 4), "domains_better": sum(d > 1e-9 for d in diffs),
            "domains_worse": sum(d < -1e-9 for d in diffs)}


def adjudication(which, tables):
    """How often the loop's own judgments agree with the reference on settled points (diagnostic, not used by any method)."""
    methods, out = read_json(RESULTS / f"methods_{which}.json"), {}
    for name, reps in methods.items():
        t = tables[name]
        for got in reps.values():
            for method, m in got.items():
                for i, v in m.get("verdicts", {}).items():
                    i = int(i)
                    c = out.setdefault(method, {"judged": 0, "settled": 0, "correct": 0, "quote_verified": 0, "abstained": 0})
                    c["judged"] += 1
                    c["quote_verified"] += v["quote_verified"]
                    c["abstained"] += v["bit"] is None
                    if t["unresolved"][i] == "0" and v["bit"]:
                        c["settled"] += 1
                        c["correct"] += v["bit"] == t["reference"][i]
    return out


def clusters(which):
    methods = read_json(RESULTS / f"methods_{which}.json")
    status, sizes = {}, []
    for reps in methods.values():
        for got in reps.values():
            for k, v in got["cluster_9"]["comparisons"].items():
                status[k] = status.get(k, 0) + v
            sizes.append(len(got["cluster_9"]["clusters"]))
    return {"comparisons": status, "mean_clusters_of_9": round(mean(sizes), 2), "runs_with_one_cluster": sum(s == 1 for s in sizes),
            "runs": len(sizes)}


def contested(tables):
    """Settled points on which over 80% of all main-pool candidates contradict the reference: a shared reading that no
    comparison between candidates can expose. It is either a common translation error or a mistake in the reference."""
    pool, rows = read_json(RESULTS / "candidates_main.json"), []
    for name, t in tables.items():
        vectors = [c["vector"] for c in pool if c["domain"] == name and c["ok"]]
        for i, u in enumerate(t["unresolved"]):
            share = sum(v[i] != t["reference"][i] for v in vectors) / len(vectors)
            if u == "0" and share > 0.8:
                rows.append([name, i, t["points"][i], "conforming" if t["reference"][i] == "1" else "violating", round(share, 3)])
    write_csv(RESULTS / "contested_points.csv", ["domain", "point_id", "point", "reference", "share_of_candidates_against"], rows)
    return {n: sum(r[0] == n for r in rows) for n in sorted({r[0] for r in rows})}


def run():
    seed, tables = config()["seed"], read_json(RESULTS / "semantic_tables.json")
    review = read_json(RESULTS / "reference_review.json")
    everything, summary, tests, extra = [], [], [], {}
    for which in ("main", "replication"):
        if not (RESULTS / f"methods_{which}.json").exists():
            continue
        rows = rows_for(which, tables, review)
        everything += rows
        for kind in ("frozen", "two-judge"):
            for split in ("dev", "heldout", "all"):
                names = COMPARED + [m for m in ABLATIONS if m not in COMPARED]
                summary += [{"pool": which, **s} for s in summarize(rows, names, split, kind)]
            for a, b in [("cegar", "axiom"), ("cegar", "direct"), ("cegar", "majority_5"), ("cegar", "majority_9"),
                         ("cegar", "cluster_9"), ("cluster_9", "majority_9"), ("majority_9", "direct"), ("majority_9", "axiom"),
                         ("cegar", "cegar_no_provenance"), ("cegar", "cegar_random_witnesses"), ("cegar", "cegar_single_candidate"),
                         ("cegar", "cegar_narrow_context"), ("majority_9", "majority_9_narrow_context"), ("cegar", "cluster_5")]:
                t = paired(rows, a, b, "heldout", kind, seed)
                if t:
                    tests.append({"pool": which, **t})
        extra[which] = {"adjudication": adjudication(which, tables), "equivalence": clusters(which)}
    extra["contested_points"] = contested(tables)
    header = list(everything[0])
    write_csv(RESULTS / "scores.csv", header, [[r[h] for h in header] for r in everything])
    header = list(summary[0])
    write_csv(RESULTS / "comparison.csv", header, [[r[h] for h in header] for r in summary])
    header = list(tests[0])
    write_csv(RESULTS / "paired_differences.csv", header, [[r[h] for h in header] for r in tests])
    cost = {}
    for line in (DATA / "llm_ledger.jsonl").read_text().splitlines():
        r = json.loads(line)
        c = cost.setdefault((r["purpose"].split(":")[0], r["model"]), [0, 0, 0, 0.0, 0.0])
        for i, v in enumerate((1, r["input_tokens"], r["output_tokens"], r["cost_usd"], r["seconds"])):
            c[i] += v
    write_csv(RESULTS / "llm_cost.csv", ["stage", "model", "calls", "input_tokens", "output_tokens", "cost_usd", "llm_seconds"],
              [[*k, *v[:3], round(v[3], 4), round(v[4], 1)] for k, v in sorted(cost.items())])
    write_json(RESULTS / "evaluation_details.json", extra)
    for s in summary:
        if s["points"] == "frozen" and s["split"] != "all" or s["points"] == "two-judge" and s["split"] == "heldout":
            print(s["pool"], s["split"], s["points"], f"{s['method']:28}", s["legal_acceptance"], s["illegal_rejection"],
                  s["balanced_accuracy"], s["balanced_accuracy_sd"], "exact", s["exact"], "calls", s["calls_per_domain"], "$", s["cost_usd_per_domain"])
    for t in tests:
        print(t)
    print(json.dumps(extra))


if __name__ == "__main__":
    run()
