"""Mechanical check of one auditor's output. Usage: python3 check.py out/NAME
It checks completeness, vocabulary, and that code excerpts and RFC quotations exist. It does not judge correctness."""
import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = Path(sys.argv[1])
squeeze = lambda s: re.sub(r"\s+", "", s)
letters = lambda s: re.sub(r"[\W_]+", "", s).lower()
# drop page furniture so that quotations across page breaks still match
RFC = letters("\n".join(l for l in (ROOT / "blind/rfc9846.txt").read_text(encoding="utf-8-sig").splitlines()
                        if not re.match(r"^(Rescorla\b.*\[Page|RFC 9846\s)", l)))
VERDICT_A = {"satisfied", "too_loose", "too_strict", "not_modelled", "not_applicable", "unclear"}
VERDICT_B = {"rfc_required", "rfc_derived", "too_strict", "too_loose", "open_choice", "environment", "unclear"}
problems = []


def load(name, need):
    path = OUT / name
    if not path.exists():
        problems.append(f"{name}: missing")
        return []
    rows = list(csv.DictReader(path.open(encoding="utf8", newline="")))
    lack = need - set(rows[0] if rows else [])
    if lack:
        problems.append(f"{name}: missing columns {sorted(lack)}")
        return []
    return rows


def code_ok(row, tag):
    path = ROOT / "blind/lean" / row["lean_file"]
    if not path.is_file() or not row["line"].isdigit():
        problems.append(f"{tag}: bad location {row['lean_file']}:{row['line']}")
        return
    lines, n = path.read_text(encoding="utf8").splitlines(), int(row["line"])
    if not row["code"].strip() or squeeze(row["code"]) not in squeeze("".join(lines[max(0, n - 3):n + 8])):
        problems.append(f"{tag}: code excerpt is not at {row['lean_file']}:{n}")


def quote_ok(text, tag):
    parts = [letters(p) for p in re.split(r"\.\.\.|\u2026", text) if letters(p)]
    if not parts or any(p not in RFC for p in parts):
        problems.append(f"{tag}: quotation not found in the RFC")


reqs = {r["id"]: r for r in csv.DictReader((ROOT / "blind/requirements.csv").open(encoding="utf8", newline=""))}
a = load("A.csv", {"req_id", "verdict", "lean_file", "line", "code", "explanation", "witness"})
seen = [r["req_id"] for r in a]
for p in "12":
    want = [i for i, r in reqs.items() if r["priority"] == p]
    print(f"A: priority {p}: {len(set(seen) & set(want))} of {len(want)} requirements answered")
problems += [f"A {i}: duplicate row" for i in sorted({i for i in seen if seen.count(i) > 1})]
for r in a:
    tag = "A " + r["req_id"]
    if r["req_id"] not in reqs:
        problems.append(tag + ": unknown requirement")
    if r["verdict"] not in VERDICT_A:
        problems.append(f"{tag}: verdict {r['verdict']}")
    if r["verdict"] in {"satisfied", "too_loose", "too_strict"}:
        code_ok(r, tag)
    if r["verdict"] in {"too_loose", "too_strict"} and not r["witness"].strip():
        problems.append(tag + ": no witness")
b = load("B.csv", {"id", "lean_file", "line", "code", "constraint", "verdict", "rfc_section", "rfc_quote", "explanation", "witness"})
for r in b:
    tag = "B " + r["id"]
    if r["verdict"] not in VERDICT_B:
        problems.append(f"{tag}: verdict {r['verdict']}")
    code_ok(r, tag)
    if r["rfc_quote"].strip():
        quote_ok(r["rfc_quote"], tag)
    elif r["verdict"] in {"rfc_required", "rfc_derived", "too_loose"}:
        problems.append(tag + ": this verdict needs a quotation")
    if r["verdict"] in {"too_loose", "too_strict"} and not r["witness"].strip():
        problems.append(tag + ": no witness")
files = sorted(str(p.relative_to(ROOT / "blind/lean")) for p in (ROOT / "blind/lean").rglob("*.lean"))
print("B:", len(b), "constraints; files without a row:", [f for f in files if f not in {r["lean_file"] for r in b}] or "none")
for name, rows in (("A", a), ("B", b)):
    print(name, {v: sum(r["verdict"] == v for r in rows) for v in sorted({r["verdict"] for r in rows})})
print(len(problems), "problems")
print("\n".join(problems[:60]))
sys.exit(bool(problems))
