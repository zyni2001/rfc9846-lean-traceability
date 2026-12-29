"""Stage F on the real sources: rebuild the refined client, re-check its theorems, and compare it with the pinned one.

    REFINED_CHECKOUT=<copy of the pinned checkout with the patch applied> python3 -m refine.preserve"""
import os
import re
import subprocess
import time
from pathlib import Path

from . import lean
from .common import LEAN, RESULTS, write_json, write_log


def in_checkout(base, path, timeout=600):
    """Run one Lean file against the given checkout's build products."""
    saved = os.environ.get("AXIOM_CHECKOUT")
    os.environ["AXIOM_CHECKOUT"] = str(base)
    lean._path = None
    try:
        return lean.run(path, timeout=timeout)
    finally:
        lean._path = None
        if saved is None:
            del os.environ["AXIOM_CHECKOUT"]
        else:
            os.environ["AXIOM_CHECKOUT"] = saved


def statements(base, modules):
    """Named theorems and checked examples in the rebuilt modules."""
    names, examples = [], 0
    for m in modules:
        path = Path(base) / "spec" / (m.replace(".", "/") + ".lean")
        text = path.read_text() if path.exists() else ""
        names += [f"{m}:{n}" for n in re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:public |private |protected )*(?:theorem|lemma)\s+(\S+)",
                                                 text, re.M)]
        examples += len(re.findall(r"^example\b", text, re.M))
    return names, examples


def run():
    env, spec = lean.environment()
    pinned, refined = spec.parent, Path(os.environ["REFINED_CHECKOUT"])
    patch = (LEAN / "patches/refined_client.patch").read_text()
    applied = subprocess.run(["git", "diff"], cwd=refined, capture_output=True, text=True).stdout
    if applied.strip() != patch.strip():
        raise SystemExit("the refined checkout does not contain exactly lean/patches/refined_client.patch")
    changed = re.findall(r"^\+\+\+ b/(\S+)", patch, re.M)
    products = refined / "spec/.lake/build/lib/lean/tls"  # rebuild every TLS module, not only changed interfaces
    for old in list(products.rglob("*")) + list(products.parent.glob("tls.*")) + list(products.parent.glob("Spec.*")):
        if old.is_file():
            old.unlink()
    env2 = dict(env, ELAN_HOME=str(refined / "elan"))
    began = time.time()
    build = subprocess.run(["lake", "build", "TlsSpec", "Spec"], cwd=refined / "spec", env=env2, capture_output=True, text=True)
    seconds = time.time() - began
    text = build.stdout + build.stderr
    write_log("refined_build.log", f"exit {build.returncode}, {seconds:.1f} s\n{text}")
    rebuilt = re.findall(r"Built (\S+)", text)
    names, examples = statements(pinned, [m for m in rebuilt])
    kept, kept_examples = statements(refined, [m for m in rebuilt])
    ok, checks, _ = in_checkout(refined, LEAN / "refined/Refined.lean")
    write_log("refined_checks.log", f"ok: {ok}\n{checks}")
    logs = {}
    for label, base in (("pinned", pinned), ("refined", refined)):
        good, out, _ = in_checkout(base, LEAN / "refined/Differential.lean")
        logs[label] = [l for l in out.splitlines() if l.startswith("@@")] if good else None
        if not good:
            write_log(f"differential_{label}.log", out[:4000])
    same = logs["pinned"] is not None and logs["pinned"] == logs["refined"]
    result = {
        "changed_files": changed, "build_exit": build.returncode, "build_seconds": round(seconds, 1),
        "rebuilt_modules": rebuilt, "failed_modules": re.findall(r"✖ \[\S+ (?:Building|Built) (\S+)", text),
        "existing_theorems_in_rebuilt_modules": len(names), "existing_examples_in_rebuilt_modules": examples,
        "theorems_unedited": names == kept and examples == kept_examples,
        "proof_preservation_rate": 1.0 if build.returncode == 0 and names == kept else None,
        "refined_theorems_and_checks_ok": ok, "refined_checks": re.findall(r"@@R (\S+) (true|false)", checks),
        "differential_scenarios": len(logs["pinned"] or []), "differential_equal": same,
        "not_covered": ["completed handshakes (they need a server signature)",
                        "the Wasm equivalence proof, which is not part of the pinned checkout",
                        "the tls-app package, which was not built here"]}
    write_json(RESULTS / "refinement.json", result)
    for k, v in result.items():
        print(k, v)


if __name__ == "__main__":
    run()
