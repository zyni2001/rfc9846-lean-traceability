"""Build the audit folder that PROMPT.md describes. Usage: python3 prepare.py DESTINATION
Set the RFC, Axiom checkout, and optional report paths in ../assumption_refinement/config/ first.
The RFC, the Lean sources, and the technical report are copied locally and are not part of this repository."""
import csv
import json
import shutil
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "assumption_refinement"
sys.path.insert(0, str(BASE))
from refine import discover, rfc  # noqa: E402
from refine.common import config  # noqa: E402
from refine.stage_b import source  # noqa: E402

FIELDS = ["id", "priority", "section", "modality", "actor", "trigger", "behavior", "exceptions", "quote"]


def main(out):
    for d in ("blind/lean", "reference/lean_commented", "out"):
        (out / d).mkdir(parents=True, exist_ok=True)
    for module in discover.modules():
        name, lines = module.replace(".", "/") + ".lean", source(module)
        for base, text in (("blind/lean", discover.split_comments(lines)[0]), ("reference/lean_commented", lines)):
            path = out / base / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("\n".join(text) + "\n", encoding="utf8")
    paths = config()
    locate = lambda p: next((q for q in (Path(p), BASE / p, BASE / "config" / p) if q.is_file()), None)
    shutil.copy(locate(paths["rfc_path"]), out / "blind/rfc9846.txt")
    report = locate(paths.get("report_path") or "")
    if report:
        shutil.copy(report, out / "reference/axiom_report.txt")
    for f in (HERE.parents[1] / "REVIEW.md", HERE.parents[1] / "FOLLOWUP.md", BASE / "results/findings.csv"):
        shutil.copy(f, out / "reference")
    for f in ("PROMPT.md", "check.py", "run_lean.sh"):
        shutil.copy(HERE / f, out)
    rows = [r for r in json.loads((BASE / "results/requirements.json").read_text(encoding="utf8")) if r["scope"] == "client"]
    for r in rows:
        r["priority"] = 2 if r["modality"] in ("PROSE", "GRAMMAR") else 1
    with (out / "blind/requirements.csv").open("w", newline="", encoding="utf8") as fp:
        writer = csv.DictWriter(fp, FIELDS, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(sorted(rows, key=lambda r: r["priority"]))


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
