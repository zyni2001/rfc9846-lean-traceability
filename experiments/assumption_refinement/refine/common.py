"""Configuration, paths, and small I/O helpers."""
import csv
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
DATA = ROOT / "data"
LEAN = ROOT / "lean"
LOGS = ROOT / "logs"


def config():
    path = Path(os.environ.get("REFINE_CONFIG", ROOT / "config/default.json"))
    cfg = json.loads(path.read_text())
    cfg["rfc_path"] = os.environ.get("RFC_PATH", str((ROOT / cfg["rfc_path"]).resolve()))
    cfg["axiom_checkout"] = os.environ.get("AXIOM_CHECKOUT", cfg["axiom_checkout"])
    return cfg


def write_json(path, obj):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=1, ensure_ascii=False) + "\n", encoding="utf8")


def read_json(path):
    return json.loads(Path(path).read_text(encoding="utf8"))


def write_csv(path, header, rows):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf8", newline="") as fp:
        writer = csv.writer(fp, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def read_csv(path):
    with Path(path).open(encoding="utf8", newline="") as fp:
        return list(csv.DictReader(fp))


def write_log(name, text):
    """Write a Lean log without the local checkout path."""
    LOGS.mkdir(exist_ok=True)
    (LOGS / name).write_text(text.replace(str(ROOT) + "/", ""), encoding="utf8")
