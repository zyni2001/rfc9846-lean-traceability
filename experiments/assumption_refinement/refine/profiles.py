"""Stage F: factor each model as (reference relation restricted by a policy) plus deviations, checked by the Lean kernel.

Also checks that the policies are satisfiable, that the general relation is strictly larger, and that every
deviation really lies outside the reference relation."""
import re
from concurrent.futures import ThreadPoolExecutor

from . import lean
from .common import LEAN, RESULTS, read_json, write_json, write_log


def check(name, table):
    ok, p, d = (f"Reference.{name}.ok", f"Profile.{name}.policy", f"Profile.{name}.deviation")
    admitted = f"({ok} x || Reference.{name}.unresolved x)"
    goals = {
        "factorization": f'({name}.points.map fun x => ({admitted} && {p} x) || {d} x) = table',
        "policy_satisfiable": f"({name}.points.any fun x => {ok} x && {p} x) = true",
        "reference_not_vacuous": f"({name}.points.any fun x => !{ok} x) = true",
        "reference_is_larger": f"({name}.points.any fun x => {ok} x && !{p} x) = true",
        "deviations_violate_reference": f"({name}.points.all fun x => !{d} x || !{ok} x) = true",
    }
    lines = ["import Profiles", "set_option maxRecDepth 100000",
             f'def table : List Bool := [{", ".join("true" if b == "1" else "false" for b in table["model"])}]']
    where = {}
    for goal, text in goals.items():
        lines.append(f"theorem {goal} : {text} := by decide +kernel")
        where[len(lines)] = goal
    path = lean.BUILD / f"Profile_{name}.lean"
    path.write_text("\n".join(lines) + "\n")
    good, text, seconds = lean.run(path, timeout=300)
    failed = {int(n) for n in re.findall(r"\.lean:(\d+):\d+: error", text)}
    stray = not good and not failed & set(where)
    result = {g: "failed" if stray or n in failed else "kernel-checked" for n, g in where.items()}
    return name, {**result, "points": table["size"], "bounded_sample_of_unbounded_domain": table["unbounded"],
                  "model_evidence": table["grade"], "seconds": round(seconds, 2)}, text


def run():
    lean.build("Reference")
    lean.build("Profiles")
    tables = read_json(RESULTS / "semantic_tables.json")
    with ThreadPoolExecutor(8) as pool:
        rows = list(pool.map(lambda kv: check(*kv), tables.items()))
    write_json(RESULTS / "profiles.json", {n: r for n, r, _ in rows})
    write_log("profiles.log", "\n".join(f"{n}: {r}\n{t[:1500]}" for n, r, t in rows))
    for n, r, _ in rows:
        bad = [k for k, v in r.items() if v == "failed"]
        print(n, "ok" if not bad else "FAILED " + ", ".join(bad), r["seconds"])


if __name__ == "__main__":
    run()
