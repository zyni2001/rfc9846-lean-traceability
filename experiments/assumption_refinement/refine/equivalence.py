"""Stage D: three-valued semantic comparison of candidates, decided by the Lean kernel.

equivalent    Lean accepted `forall x, S_i x = S_j x`.
inequivalent  Lean accepted `exists x, S_i x != S_j x` at a concrete enumerated point.
unknown       neither; includes timeouts and failed proof attempts, and never merges two candidates.
"""
import hashlib
import re

from . import lean
from .common import config
from .domains import DOMAINS, SAMPLES

LEMMA = """theorem exists_of_index {D : Type} (p : D → Bool) (l : List D) (k : Nat)
    (h : (l[k]?.map p) = some true) : ∃ x, p x = true := by
  cases e : l[k]? with
  | none => simp [e] at h
  | some a => exact ⟨a, by simpa [e] using h⟩
"""
_done = {}


def defs(code):
    return re.findall(r"^\s*(?:@\[.*?\]\s*)?(?:private\s+)?(?:abbrev|def)\s+([\w.«»']+)", code, re.M)


def statement(name, i, j, codes, vectors, unbounded):
    """(kind, one-line theorem, witness index)."""
    if vectors[i] != vectors[j]:
        k = next(n for n, (a, b) in enumerate(zip(vectors[i], vectors[j])) if a != b)
        return "inequivalent", (f"theorem n_{i}_{j} : ∃ x : {name}, (C{i}.S x != C{j}.S x) = true := "
                                f"exists_of_index _ {name}.points {k} (by decide +kernel)"), k
    if not unbounded:
        return "equivalent", (f"theorem e_{i}_{j} : ∀ x : {name}, (C{i}.S x == C{j}.S x) = true := "
                              f"forall_of_points {name}.points_complete _ (by decide +kernel)"), None
    names = ", ".join(f"C{n}.{d}" for n in (i, j) for d in defs(codes[n]))
    tactics = (f"first | rfl | (simp only [{names}]; done) | (simp only [{names}]; grind) | "
               f"(simp [{names}]; done) | (cases x; simp [{names}]; grind)")
    return "equivalent", f"theorem e_{i}_{j} : ∀ x : {name}, C{i}.S x = C{j}.S x := fun x => by {tactics}", None


def compare(name, codes, vectors, keep=None):
    """Compare every candidate with the first member of its vector class, and all class representatives pairwise."""
    unbounded = name in SAMPLES
    first = {}
    for i, v in enumerate(vectors):
        first.setdefault(v, i)
    reps = list(first.values())
    pairs = [(first[v], i) for i, v in enumerate(vectors) if first[v] != i]
    pairs += [(a, b) for x, a in enumerate(reps) for b in reps[x + 1:]]
    lines = ["import Domains", f"set_option maxHeartbeats {config()['lean']['proof_max_heartbeats']}"]
    lines += LEMMA.splitlines()
    for i, code in enumerate(codes):
        lines += [f"namespace C{i}", *code.splitlines(), f"end C{i}"]
    goals = {}
    for i, j in pairs:
        kind, text, k = statement(name, i, j, codes, vectors, unbounded)
        lines.append(text)
        goals[len(lines)] = (i, j, kind, k)
    source = "\n".join(lines) + "\n"
    tag = hashlib.sha256(source.encode()).hexdigest()[:16]
    if tag not in _done:
        path = lean.BUILD / "equiv" / f"E{tag}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        ok, text, seconds = lean.run(path, timeout=config()["lean"]["proof_timeout_s"])
        failed = {int(n) for n in re.findall(r"\.lean:(\d+):\d+: error", text)}
        _done[tag] = (ok, failed, seconds, text)
    ok, failed, seconds, text = _done[tag]
    stray = not ok and (not failed or failed - set(goals))  # timeout or an error outside the goals
    if keep:
        keep.parent.mkdir(parents=True, exist_ok=True)
        keep.write_text(source)
    out = [{"i": i, "j": j, "witness": k, "status": "unknown" if stray or line in failed else kind}
           for line, (i, j, kind, k) in goals.items()]
    return out, seconds


def clusters(name, codes, vectors, keep=None):
    """Groups joined only by a proved equivalence, largest first, plus the comparison records."""
    records, seconds = compare(name, codes, vectors, keep) if len(codes) > 1 else ([], 0.0)
    group = {i: i for i in range(len(codes))}
    for r in records:
        if r["status"] == "equivalent":
            group[r["j"]] = r["i"]
    out = {}
    for i, g in group.items():
        out.setdefault(g, []).append(i)
    return sorted(out.values(), key=lambda c: (-len(c), c[0])), records, seconds
