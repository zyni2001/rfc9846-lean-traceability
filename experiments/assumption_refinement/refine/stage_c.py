"""Stage C driver: the four candidate pools used by the comparison and the ablations."""
import sys
from . import candidates
from .common import RESULTS, config, read_json, write_json
from .domains import DOMAINS

POOLS = {  # name: (model key, full RFC context, replicates)
    "main": ("generator_model", True, None),
    "narrow": ("generator_model", False, None),
    "replication": ("replication_model", True, 1),
}


def run(pool):
    cfg = config()
    key, full, reps = POOLS[pool]
    out = []
    for r in range(reps or cfg["generation"]["replicates"]):
        out += candidates.generate(list(DOMAINS), cfg["llm"][key], r, cfg["generation"]["candidates"], full)
    write_json(RESULTS / f"candidates_{pool}.json", out)
    print(pool, len(out), "compiled", sum(c["ok"] for c in out), "repaired", sum(c["repaired"] for c in out))


if __name__ == "__main__":
    for name in sys.argv[1:] or POOLS:
        run(name)
