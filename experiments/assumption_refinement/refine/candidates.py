"""Stage C: independent candidate formalizations over a shared domain.

A candidate is LLM output. The deterministic keyword baseline at the end is not, and is labeled so."""
import hashlib
import re
from concurrent.futures import ThreadPoolExecutor

from . import domains, lean, rfc
from .common import config
from .llm import ask_many, lean_block

SYSTEM = ("You are an expert in Lean 4 and in protocol standards. You formalize requirements exactly as the standard "
          "states them. Answer in English and end with exactly one ```lean code block.")

STRATEGIES = {
    "direct": "Translate the relevant clauses directly into one Boolean definition.",
    "assume-guarantee": "First list the assumptions (triggering situations) and, for each, the guarantee the client owes. "
                        "Encode each pair as an implication and return their conjunction.",
    "exceptions": "First list every rule together with its stated exceptions and scope conditions, including those in "
                  "cross-referenced sections. Encode the exceptions explicitly.",
    "relational": "Treat the definition as a relation of permitted behaviors, not a function that computes one behavior. "
                  "List every behavior the text permits in each situation, then encode the relation.",
    "policy-split": "Separate what the RFC requires from what is left to the environment or to implementation policy. "
                    "Encode only the RFC part. Leave every policy choice open.",
    "weaken-strengthen": "Draft a definition. Then look for a permitted behavior it rejects and weaken it, and for a "
                         "prohibited behavior it accepts and strengthen it. Return the final version.",
}
POOL = ["direct", "assume-guarantee", "exceptions", "relational", "policy-split",
        "weaken-strengthen", "direct", "relational", "exceptions"]

PROMPT = """Formalize what RFC 9846 (TLS 1.3) requires of a client on the Lean 4 domain below.

Define `def S (x : {name}) : Bool`. A value `x` describes a situation together with the client's behavior in it.
`S x = true` exactly when that behavior violates no mandatory rule of the RFC (MUST, MUST NOT, SHALL, REQUIRED, or an equivalent unconditional statement or syntax bound).
- Behavior that merely departs from a SHOULD or RECOMMENDED conforms.
- Behavior that the RFC permits or leaves open conforms, even if common implementations never do it.
- Follow the RFC's own definitions of its phrases, including what an endpoint may send when it aborts.

DOMAIN (already declared and imported; do not repeat these declarations):
```lean
{domain}
```

RFC TEXT:
{text}

METHOD: {strategy}

Use only core Lean 4 (no Mathlib, no imports, no axioms, no `sorry`). Field access is `x.field`; constructors are written `.name` and compare with `==`. Helper definitions are allowed before `S`. Put `S` at the top level, outside any namespace, and use `DecidableEq` for an enumeration of your own if you compare its values. Think briefly, then give the code.
"""
REPAIR = """
Your previous code did not compile.

```lean
{code}
```

Lean reported:
{error}

Return the corrected complete code."""

FORBIDDEN = re.compile(r"#|\b(import|IO|unsafe|macro|elab|syntax|notation|axiom|sorry|native_decide|initialize|run_cmd|"
                       r"run_tac|implemented_by|extern|opaque|partial|Lean|System|Process|set_option|instance|attribute)\b")


def domain_text(name):
    """The structure and its enumerations, without enumeration machinery."""
    keep = []
    for block in domains.lean_domain(name).split("\n\n"):
        if re.search(r"^(inductive|structure|/-- .*\n(inductive|structure))", block.strip(), re.M) and "def " not in block:
            keep.append(block)
    return f"namespace {name}\n" + "\n\n".join(b for b in keep if "structure " not in b) + f"\nend {name}\n\n" + \
        "\n\n".join(b for b in keep if "structure " in b)


def context_text(name, full=True):
    d = domains.DOMAINS[name]
    return "\n\n".join(rfc.text(k) for k in d["sections"] + (d["context"] if full else []))


def prompt(name, strategy, full=True):
    return PROMPT.format(name=name, domain=domain_text(name), text=context_text(name, full),
                         strategy=STRATEGIES[strategy])


def compile_one(name, code):
    """Return {ok, vector, error}. LLM code runs at elaboration time, so it is filtered first."""
    if not code:
        return {"ok": False, "vector": None, "error": "no Lean code block"}
    if FORBIDDEN.search(re.sub(r"--.*|/-.*?-/", "", code, flags=re.S if "/-" in code else 0)):
        return {"ok": False, "vector": None, "error": "forbidden construct"}
    tag = hashlib.sha256((name + code).encode()).hexdigest()[:16]
    path = lean.BUILD / "cand" / f"C{tag}.lean"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"import Domains\nnamespace C\n{code}\nend C\n#eval IO.println (\"@@\" ++ String.ofList "
                    f"({name}.points.map fun x => if (C.S x : Bool) then '1' else '0'))\n")
    ok, text, _ = lean.run(path, timeout=60)
    match = re.search(r"@@([01]+)", text)
    if ok and match:
        return {"ok": True, "vector": match[1], "error": ""}
    return {"ok": False, "vector": None, "error": text.replace(str(path), "S.lean")[:1500]}


def compile_many(pairs):
    with ThreadPoolExecutor(24) as pool:
        return list(pool.map(lambda p: compile_one(*p), pairs))


def generate(names, model, replicate, count, full=True):
    """`count` candidates per domain, with one repair call for code that does not compile."""
    slots = [(n, i) for n in names for i in range(count)]
    base = [dict(prompt=prompt(n, POOL[i], full), system=SYSTEM, model=model, sample=1000 * replicate + i,
                 purpose=f"stage_c:{n}:{POOL[i]}:{'full' if full else 'narrow'}:r{replicate}") for n, i in slots]
    out = []
    replies = ask_many(base)
    results = compile_many([(n, lean_block(r["text"]) if r else None) for (n, _), r in zip(slots, replies)])
    for (n, i), reply, result in zip(slots, replies, results):
        out.append({"domain": n, "index": i, "strategy": POOL[i], "replicate": replicate, "model": model,
                    "full_context": full, "code": lean_block(reply["text"]) if reply else None,
                    "calls": [reply["key"]] if reply else [], "repaired": False, **result})
    broken = [c for c in out if not c["ok"] and c["code"]]
    jobs = [dict(prompt=prompt(c["domain"], c["strategy"], full) + REPAIR.format(code=c["code"], error=c["error"]),
                 system=SYSTEM, model=model, sample=1000 * replicate + c["index"],
                 purpose=f"stage_c_repair:{c['domain']}:r{replicate}") for c in broken]
    replies = ask_many(jobs)
    results = compile_many([(c["domain"], lean_block(r["text"]) if r else None) for c, r in zip(broken, replies)])
    for c, reply, result in zip(broken, replies, results):
        if reply:
            c["calls"].append(reply["key"])
            c["first_error"] = c["error"][:300]
            if result["ok"]:
                c.update(result, code=lean_block(reply["text"]), repaired=True)
    return out
