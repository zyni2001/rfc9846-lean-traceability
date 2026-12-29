"""Evaluate the pinned Axiom model, the reference, and the unresolved mask on every domain."""
import re
from concurrent.futures import ThreadPoolExecutor

from . import domains, lean
from .common import LEAN, LOGS, RESULTS, write_json

EXECUTED = "executed: Axiom's own functions run on concrete messages and states"
GRADES = {name: EXECUTED for name in domains.DOMAINS}
GRADES["ClientCertificate"] = "transcribed: read from the end of `handshake`; not executed"
GRADES["SignatureCheck"] = "partly transcribed: scheme legality executed, order of checks read from source"


# Domains whose bridge computes shared messages once before the enumeration.
VECTORS = {"ProtectedRecord", "RetryRequest", "ServerHelloChecks", "HelloAfterRetry", "SecondClientHello"}


def evaluate(name):
    prefix = (LEAN / "AxiomBridge.lean").read_text()
    call = f"Bridge.{name}.vector" if name in VECTORS else \
        f"Bridge.bits {name}.points Bridge.{name}.model"
    path = lean.BUILD / f"Bridge_{name}.lean"
    path.write_text(prefix + f'\n#eval IO.println ("@@" ++ {call})\n')
    ok, text, seconds = lean.run(path, timeout=300)
    match = re.search(r"@@([01]+)", text)
    return name, (match[1] if ok and match else None), seconds, "" if ok else text[-1500:]


def mask(names):
    body = "import Reference\n" + "\n".join(
        f'#eval IO.println ("@@{n} {kind} " ++ String.ofList ({n}.points.map fun x => '
        f"if Reference.{n}.{kind} x then '1' else '0'))" for n in names for kind in ("ok", "unresolved"))
    path = lean.BUILD / "Masks.lean"
    path.write_text(body)
    ok, text, _ = lean.run(path)
    if not ok:
        raise RuntimeError(text[:1500])
    return {(m[1], m[2]): m[3] for m in re.finditer(r"@@(\w+) (\w+) ([01]+)", text)}


def points(names):
    """Printable form of every point, in enumeration order."""
    body = "import Domains\n" + "\n".join(
        f'#eval do for x in {n}.points do IO.println ("@@{n} " ++ (toString (repr x)).replace "\\n" " ")' for n in names)
    path = lean.BUILD / "Points.lean"
    path.write_text("set_option maxRecDepth 100000\n".join(["", ""]) and body)
    ok, text, _ = lean.run(path)
    if not ok:
        raise RuntimeError(text[:1500])
    out = {n: [] for n in names}
    for line in text.splitlines():
        if line.startswith("@@"):
            name, rest = line[2:].split(" ", 1)
            out[name].append(re.sub(r"\s+", " ", re.sub(r"\b\w+\.[\w.]+\.(\w+)", r"\1", rest)))
    return out


def run(only=None):
    domains.emit()
    lean.build("Domains")
    lean.build("Reference")
    names = list(domains.DOMAINS)
    masks, listing = mask(names), points(names)
    old = {}
    with ThreadPoolExecutor(16) as pool:
        done = list(pool.map(evaluate, only or names))
    table, log = {}, []
    for name, vector, seconds, error in done:
        log.append(f"{name}: {seconds:.1f}s {'ok' if vector else 'FAILED ' + error}")
        ok, un = masks[name, "ok"], masks[name, "unresolved"]
        table[name] = {"split": domains.DOMAINS[name]["split"], "unbounded": bool(domains.DOMAINS[name].get("unbounded")),
                       "grade": GRADES[name], "size": len(ok), "model": vector, "reference": ok, "unresolved": un,
                       "points": listing[name]}
        if vector:
            assert len(vector) == len(ok) == len(listing[name])
            decided = [i for i in range(len(ok)) if un[i] == "0"]
            r_not_l = sum(ok[i] == "1" and vector[i] == "0" for i in decided)
            l_not_r = [i for i in decided if ok[i] == "0" and vector[i] == "1"]
            log.append(f"   size {len(ok)} model {vector.count('1')} ref {ok.count('1')} unresolved {un.count('1')} "
                       f"R\\L {r_not_l} L\\R {len(l_not_r)} e.g. {[listing[name][i] for i in l_not_r[:3]]}")
    LOGS.mkdir(exist_ok=True)
    (LOGS / "bridge.log").write_text("\n".join(log) + "\n")
    print("\n".join(log))
    if not only:
        write_json(RESULTS / "semantic_tables.json", table)
    return table


if __name__ == "__main__":
    import sys
    run(sys.argv[1:] or None)
