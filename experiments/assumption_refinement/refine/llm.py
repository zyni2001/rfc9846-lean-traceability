"""Configurable LLM access with an on-disk cache and a cost ledger.

Backends:
  claude-cli   `claude -p` without tools, settings, MCP servers, or session persistence.
  replay       cache only; a missing entry is an error. Used to reproduce the results offline.
The CLI exposes no temperature or seed. Independent samples differ only by the sample index,
which is part of the cache key but is not shown to the model. The cache omits prompt bodies because
they embed RFC text; the prompt templates in this package rebuild them from a local RFC copy.
"""
import hashlib
import json
import os
import re
import subprocess
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

from .common import DATA, config

CACHE = DATA / "llm_cache"
LEDGER = DATA / "llm_ledger.jsonl"
_lock = threading.Lock()


class BudgetExceeded(RuntimeError):
    pass


def spent():
    if not LEDGER.exists():
        return 0.0
    return sum(json.loads(l)["cost_usd"] for l in LEDGER.read_text().splitlines() if l)


def key_of(model, system, prompt, sample):
    raw = json.dumps([model, system, prompt, sample], ensure_ascii=False)
    return hashlib.sha256(raw.encode()).hexdigest()[:24]


def _cli(model, system, prompt, timeout):
    env = {k: v for k, v in os.environ.items() if not k.startswith("CLAUDE_CODE_CHILD")}
    command = ["claude", "-p", "--model", model, "--tools", "", "--system-prompt", system,
               "--setting-sources", "", "--strict-mcp-config", "--no-session-persistence",
               "--disable-slash-commands", "--output-format", "json"]
    with tempfile.TemporaryDirectory() as empty:
        run = subprocess.run(command, input=prompt, capture_output=True, text=True,
                             timeout=timeout, cwd=empty, env=env)
    start = run.stdout.find("{")
    if start < 0:
        raise RuntimeError("no JSON from CLI: " + (run.stdout + run.stderr)[:300])
    reply = json.loads(run.stdout[start:].strip().splitlines()[0])
    if reply.get("is_error"):
        raise RuntimeError(str(reply.get("result"))[:300])
    return reply


def ask(prompt, *, model, system, purpose, sample=0):
    """Return a record with the reply text, usage, and cost. Cached calls cost nothing."""
    settings = config()["llm"]
    key = key_of(model, system, prompt, sample)
    path = CACHE / f"{key}.json"
    if path.exists():
        return json.loads(path.read_text(encoding="utf8"))
    backend = os.environ.get("REFINE_BACKEND", settings["backend"])
    if backend == "replay":
        raise RuntimeError(f"replay cache has no entry {key} ({purpose})")
    if backend != "claude-cli":
        raise ValueError("unknown backend " + backend)
    with _lock:
        if spent() >= settings["budget_usd"]:
            raise BudgetExceeded(f"budget of ${settings['budget_usd']} reached")
    error = None
    for attempt in range(3):
        began = time.time()
        try:
            reply = _cli(model, system, prompt, settings["timeout_s"])
            break
        except (RuntimeError, subprocess.TimeoutExpired, json.JSONDecodeError) as exc:
            error = exc
            time.sleep(5 * (attempt + 1))
    else:
        raise RuntimeError(f"{purpose}: {error}")
    usage = reply.get("usage", {})
    record = {
        "key": key, "purpose": purpose, "model": model, "sample": sample, "backend": backend,
        "sampling": "CLI defaults; temperature and seed are not exposed",
        "system": system, "prompt_chars": len(prompt), "text": reply.get("result", ""),
        "input_tokens": usage.get("input_tokens", 0) + usage.get("cache_read_input_tokens", 0)
        + usage.get("cache_creation_input_tokens", 0),
        "output_tokens": usage.get("output_tokens", 0),
        "cost_usd": reply.get("total_cost_usd", 0.0),
        "seconds": round(time.time() - began, 2),
    }
    with _lock:
        CACHE.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(record, ensure_ascii=False, indent=1), encoding="utf8")
        row = {k: record[k] for k in ("key", "purpose", "model", "sample", "input_tokens",
                                      "output_tokens", "cost_usd", "seconds")}
        with LEDGER.open("a", encoding="utf8") as fp:
            fp.write(json.dumps(row) + "\n")
    return record


def ask_many(jobs):
    """Run ask() over keyword dictionaries concurrently, keeping order. Failures become None."""
    def one(job):
        try:
            return ask(**job)
        except BudgetExceeded:
            raise
        except RuntimeError as exc:
            print("LLM failure:", exc, flush=True)
            return None
    with ThreadPoolExecutor(config()["llm"]["concurrency"]) as pool:
        return list(pool.map(one, jobs))


def json_block(reply):
    """The last JSON value in a reply, fenced or bare; None when there is none."""
    blocks = re.findall(r"```(?:json)?\s*\n(.*?)```", reply, re.S)
    for raw in reversed(blocks or [reply]):
        starts = [i for i in (raw.find("["), raw.find("{")) if i >= 0]
        if not starts:
            continue
        try:
            return json.JSONDecoder().raw_decode(raw[min(starts):])[0]
        except json.JSONDecodeError:
            continue
    return None


def lean_block(reply):
    blocks = re.findall(r"```(?:lean4?)\s*\n(.*?)```", reply, re.S)
    return blocks[-1].strip() if blocks else None
