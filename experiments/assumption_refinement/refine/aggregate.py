"""Stages D and E: the compared aggregation methods and the counterexample-guided loop.

No method reads the reference relation, the second-judge labels, or the Axiom result."""
import random

from . import candidates
from .common import config
from .domains import DOMAINS
from .equivalence import clusters
from .llm import ask, lean_block
from .review import SYSTEM as JUDGE_SYSTEM, judge_prompt, parse_judgments

REFINE = """
Your previous definition was:
```lean
{code}
```

A separate reading of the RFC found these counterexamples to it:
{examples}

Check each one against the RFC TEXT. Correct the rule behind it, not the single point. Do not special-case points.
Return the complete revised code."""


def majority(vectors):
    return "".join("1" if 2 * sum(v[i] == "1" for v in vectors) > len(vectors) else "0" for i in range(len(vectors[0])))


def split_witnesses(vectors, groups, count, rng, exclude=()):
    """Greedy choice of points that separate the most still-unseparated cluster pairs."""
    reps = [vectors[g[0]] for g in groups]
    pairs = {(a, b) for a in range(len(reps)) for b in range(a)}
    points = [i for i in range(len(vectors[0])) if i not in exclude and len({r[i] for r in reps}) > 1]
    rng.shuffle(points)
    chosen, open_pairs = [], set(pairs)
    while points and len(chosen) < count:
        gain = lambda i: sum(reps[a][i] != reps[b][i] for a, b in open_pairs)
        best = max(points, key=gain)
        if gain(best) == 0:
            if open_pairs == pairs:
                break
            open_pairs = set(pairs)
            continue
        chosen.append(best)
        points.remove(best)
        open_pairs = {(a, b) for a, b in open_pairs if reps[a][best] == reps[b][best]} or set(pairs)
    return chosen


def adjudicate(name, table, ids, model, sample, full):
    reply = ask(judge_prompt(name, [(i, table["points"][i]) for i in ids], full), model=model, system=JUDGE_SYSTEM,
                sample=sample, purpose=f"stage_e_judge:{name}")
    judged = parse_judgments(name, reply, set(ids))
    side = {"required": "1", "permitted": "1", "prohibited": "0"}
    return reply["key"], {i: {**j, "bit": side.get(j["label"])} for i, j in judged.items()}


def refine_once(name, table, best, wrong, verdicts, strategy, model, sample, full):
    examples = "\n".join(
        f"- {table['points'][i]}\n  your S returns {'true' if best['vector'][i] == '1' else 'false'}; the reading is that this "
        f"behavior is {verdicts[i]['label']} (section {verdicts[i]['section']}: \"{verdicts[i]['quote']}\"). {verdicts[i]['reason']}"
        for i in wrong)
    reply = ask(candidates.prompt(name, strategy, full) + REFINE.format(code=best["code"], examples=examples),
                model=model, system=candidates.SYSTEM, sample=sample, purpose=f"stage_e_refine:{name}")
    code = lean_block(reply["text"])
    return reply["key"], {"code": code, **candidates.compile_one(name, code)}


def cegar(name, table, pool, replicate, model, *, full=True, provenance=True, targeted=True, label="cegar"):
    """Counterexample-guided selection and repair over an initial pool."""
    cfg = config()["refinement"]
    rng = random.Random(f"{config()['seed']}:{name}:{replicate}:cegar")  # one stream, so ablations see the same draws
    pool = [dict(c, origin="initial") for c in pool]
    verdicts, calls, trace, lean_seconds = {}, [], [], 0.0
    best = pool[0]
    for rnd in range(cfg["max_rounds"]):
        groups, _, seconds = clusters(name, [c["code"] for c in pool], [c["vector"] for c in pool])
        lean_seconds += seconds
        if targeted and len(pool) > 1:
            ids = split_witnesses([c["vector"] for c in pool], groups, cfg["witnesses_per_round"], rng, verdicts)
        else:  # ablation: points chosen without looking at the candidates
            rest = [i for i in range(len(table["points"])) if i not in verdicts]
            ids = rng.sample(rest, min(cfg["witnesses_per_round"], len(rest)))
        step = {"round": rnd + 1, "clusters": [len(g) for g in groups], "witnesses": len(ids)}
        if ids:
            key, new = adjudicate(name, table, ids, model, 1000 * replicate + rnd, full)
            calls.append(key)
            verdicts.update(new)
        usable = {i: v["bit"] for i, v in verdicts.items() if v["bit"] and (v["quote_verified"] or not provenance)}
        size = {i: len(g) for g in groups for i in g}
        score = lambda n: sum(pool[n]["vector"][i] == b for i, b in usable.items())
        top = max(range(len(pool)), key=lambda n: (score(n), size[n], -n))
        best = pool[top]
        wrong = [i for i, b in usable.items() if best["vector"][i] != b]
        step.update(usable=len(usable), best=top, best_score=score(top), counterexamples=len(wrong), refined=None)
        trace.append(step)
        if not ids:
            break
        if not wrong:
            continue
        key, new = refine_once(name, table, best, wrong, verdicts, best.get("strategy", "direct"), model,
                               1000 * replicate + rnd, full)
        calls.append(key)
        step["refined"] = "compiled" if new["ok"] else "failed to compile"
        if new["ok"]:
            new.update(origin=f"refined in round {rnd + 1}", strategy=best.get("strategy", "direct"))
            pool.append(new)
            step["refined_score"] = sum(new["vector"][i] == b for i, b in usable.items())
            if step["refined_score"] > score(top):
                best = new
    return {"vector": best["vector"], "code": best["code"], "origin": best["origin"], "calls": calls, "trace": trace,
            "lean_seconds": round(lean_seconds, 2), "pool_size": len(pool),
            "verdicts": {str(i): v for i, v in verdicts.items()}}
