"""Run Lean against the pinned, already built Axiom checkout."""
import os
import subprocess
import time
from pathlib import Path

from .common import LEAN, LOGS, config

BUILD = LEAN / ".build"


def environment():
    cfg = config()
    base = Path(cfg["axiom_checkout"])
    env = dict(os.environ)
    env["ELAN_HOME"] = str(base / "elan")
    env["PATH"] = str(base / cfg["lean_bin"]) + ":" + env["PATH"]
    return env, base / "spec"


_path = None


def lean_path():
    global _path
    if _path is None:
        env, spec = environment()
        _path = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=spec, env=env,
                               capture_output=True, text=True, check=True).stdout.strip()
    return _path


def run(path, *, output=None, timeout=600):
    """Check one file. Returns (ok, combined output, seconds); a timeout is not ok."""
    env, spec = environment()
    env["LEAN_PATH"] = f"{BUILD}:{lean_path()}"
    command = ["lean", str(Path(path).resolve())]
    if output:
        Path(output).parent.mkdir(parents=True, exist_ok=True)
        command[1:1] = ["-o", str(output)]
    began = time.time()
    try:
        done = subprocess.run(command, cwd=Path(path).resolve().parent, env=env, capture_output=True, text=True,
                              timeout=timeout)
        ok, text = done.returncode == 0, done.stdout + done.stderr
    except subprocess.TimeoutExpired:
        ok, text = False, "TIMEOUT"
    return ok, text, time.time() - began


def build(name, timeout=900):
    """Compile lean/<name>.lean to an .olean that later files can import."""
    ok, text, seconds = run(LEAN / f"{name}.lean", output=BUILD / f"{name}.olean", timeout=timeout)
    LOGS.mkdir(exist_ok=True)
    (LOGS / f"lean_{name}.log").write_text(
        f"file: {name}.lean\nok: {ok}\nseconds: {seconds:.1f}\n{text}")
    if not ok:
        raise RuntimeError(f"{name}: {text[:2000]}")
    return text
