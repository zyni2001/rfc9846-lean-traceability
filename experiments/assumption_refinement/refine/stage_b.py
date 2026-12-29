"""Stage B: constraint extraction from Lean's elaborated declarations, without pattern rules
that name known findings. The detectors are generic properties of the dependency graph."""
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from . import lean, rfc
from .common import LEAN, RESULTS, config, write_csv, write_json

SPEC_ROOT = "Spec.TlsConn.spec"
# Functions that construct client output. Everything they reach is the outgoing path.
SEND_ROOTS = ["buildClientHello", "buildClientHello2", "emptyCertificate", "clientFinished", "sendKeyUpdate",
              "sendApplicationData", "writeChangeCipherSpec", "sendCloseNotify", "sendFatalAlert"]
ENUMS = ["HandshakeType", "ExtensionType", "SignatureScheme", "NamedGroup", "CipherSuite", "ContentType",
         "AlertDescription", "ProtocolVersion"]
MARK = re.compile(r"--\s*(Unspecified in|OpenSSL deviates from) RFC 9846\b")


def source(module):
    base = Path(config()["axiom_checkout"]) / "spec"
    return (base / (module.replace(".", "/") + ".lean")).read_text().splitlines()


def permalink(module, line):
    return (f"https://github.com/AxiomMath/lean-openssl/blob/{config()['axiom_revision']}/spec/"
            f"{module.replace('.', '/')}.lean#L{line}")


def load():
    ok, text, seconds = lean.run(LEAN / "Extract.lean")
    if not ok:
        raise RuntimeError(text[-2000:])
    rows = [json.loads(line[2:]) for line in text.splitlines() if line.startswith("@@")]
    axioms = [line for line in text.splitlines() if "axioms" in line]
    return rows, axioms, seconds


def closure(graph, roots):
    seen, todo = set(), [r for r in roots if r in graph]
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(d for d in graph[node] if d in graph)
    return seen


def comment_context(module, line, end=None, before=14):
    """Comments attached to a declaration: the block above it and comments inside it."""
    text = source(module)
    end = end or line
    first = line - 1
    while first > 0 and first > line - before and text[first - 1].strip() and not re.match(
            r"(public |private )?(def|structure|theorem|instance|inductive)", text[first - 1]):
        first -= 1
    return "\n".join(l for l in text[first:end] if re.search(r"--|/-|-/", l) or l.startswith(" "))


def run():
    rows, axioms, seconds = load()
    # Compiler-generated helpers stay in the graph: dropping them would cut real dependency paths.
    graph = defaultdict(list)
    for r in rows:
        graph[r["name"]].extend(r["deps"])
    helpers = {r["name"]: r["deps"] for r in rows if r["internal"]}
    rows = [r for r in rows if not r["internal"]]
    index = {r["name"]: r for r in rows}
    reach = closure(graph, [SPEC_ROOT])
    send = closure(graph, ["Spec.TlsConn." + r for r in SEND_ROOTS])
    users = defaultdict(set)
    for row in rows:
        if row["kind"] == "def":
            for dep in row["deps"]:
                users[dep].add(row["name"])
                for inner in helpers.get(dep, ()):
                    users[inner].add(row["name"])
    found = []

    def add(detector, row, constraint, detail=""):
        found.append({"detector": detector, "declaration": row["name"], "module": row["module"],
                      "line": row["line"], "constraint": constraint, "detail": detail,
                      "source": permalink(row["module"], row["line"])})

    for row in rows:
        # 1. Propositional invariants of structures on the specification's path.
        for inv in row["invariants"]:
            if row["module"].endswith("Theorems"):
                continue
            for part in inv["prop"].split(" ∧ "):
                add("structure-invariant", row, part, inv["field"])
        # 2. Hypotheses of definitions, which restrict their input domain.
        if row["kind"] == "def" and row["name"] in reach and row["hypotheses"]:
            for hyp in row["hypotheses"]:
                add("hypothesis", row, hyp)
        # 3. Nullary constants on the send path: values no configuration can change.
        if (row["kind"] == "def" and row["arity"] == 0 and row["name"] in send
                and row["name"].split(".")[-2] not in ENUMS
                and not re.search(r"Type|Op\b|Codec|Monad", row["type"]) and not row["name"].split(".")[-1].startswith("inst")):
            add("fixed-constant", row, "constant value on the outgoing path",
                ",".join(d.split(".")[-1] for d in row["deps"])[:300])
    # 4. Vocabulary that the wire layer defines but the outgoing path never constructs.
    for row in rows:
        parts = row["name"].split(".")
        if row["kind"] == "def" and len(parts) > 2 and parts[-2] in ENUMS and row["arity"] == 0:
            direct = sorted(users[row["name"]])
            if row["name"] not in send:
                add("absent-alternative", row, f"{parts[-2]}.{parts[-1]} is never on the outgoing path",
                    "used by: " + ",".join(u.split(".")[-1] for u in direct))
    # 5. Configuration fields: which definitions read each field.
    for name, row in index.items():
        if name.startswith("Spec.TlsConn.Config.") and row["kind"] == "def":
            readers = sorted(u for u in users[name] if not u.startswith("Spec.TlsConn.Config"))
            if len(readers) > 1:
                add("shared-field", row, "one configuration field serves several uses",
                    ",".join(u.split(".")[-1] for u in readers))
    # 6. The application interface: capabilities the environment can exercise.
    for row in rows:
        if row["kind"] == "constructor" and ".Call." in row["name"]:
            add("interface-alternative", row, "application call available in the model")

    links = trace(index, reach)
    write_json(RESULTS / "lean_declarations.json",
               [{k: r[k] for k in ("name", "module", "kind", "line", "endLine", "arity", "hypotheses", "invariants")}
                | {"reachable_from_spec": r["name"] in reach, "on_send_path": r["name"] in send}
                for r in rows if r["kind"] != "recursor" and r["line"]])
    write_csv(RESULTS / "static_constraints.csv",
              ["detector", "declaration", "module", "line", "constraint", "detail", "source"],
              [[f[k] for k in ("detector", "declaration", "module", "line", "constraint", "detail", "source")]
               for f in found])
    write_csv(RESULTS / "traceability.csv",
              ["section", "declaration", "module", "line", "basis", "source"], links)
    summary = {"declarations": len(rows), "kinds": Counter(r["kind"] for r in rows),
               "reachable_from_spec": len(reach), "on_send_path": len(send),
               "detectors": Counter(f["detector"] for f in found),
               "traceability_links": len(links), "sections_linked": len({l[0] for l in links}),
               "spec_axioms": axioms, "seconds": round(seconds, 1)}
    write_json(RESULTS / "stage_b_summary.json", summary)
    print(summary)


def trace(index, reach):
    """Section to declaration links from citations written next to or inside each declaration."""
    cite = re.compile(r"§§?\s*((?:\d+|[A-F])(?:\.\d+)+|\d+)|Appendix ([A-F](?:\.\d+)*)")
    known, links = set(rfc.sections()), []
    for row in index.values():
        if row["name"] not in reach or not row["line"] or row["kind"] in ("recursor", "constructor"):
            continue
        for match in cite.finditer(comment_context(row["module"], row["line"], row["endLine"])):
            line = match[1] or match[2]
            if line in known:
                links.append((line, row["name"], row["module"], row["line"], "citation at declaration",
                              permalink(row["module"], row["line"])))
    modules = {r["module"] for r in index.values() if r["name"] in reach}
    for module in modules:
        header = "\n".join(source(module))
        block = header[header.find("/-!"):header.find("-/")]
        for entry in re.split(r"\n- ", block)[1:]:
            names = re.findall(r"`([\w.*?]+)`", entry.split("]")[0])
            for number in {m[1] or m[2] for m in cite.finditer(entry)} & known:
                for name in names:
                    hits = [r for r in index.values() if r["module"] == module and r["line"]
                            and r["name"].endswith("." + name.rstrip(".*"))]
                    for r in hits[:1]:
                        links.append((number, r["name"], module, r["line"], "module header table",
                                      permalink(module, r["line"])))
    order = list(rfc.sections())
    return sorted(set(links), key=lambda l: (order.index(l[0]), *l[1:]))


if __name__ == "__main__":
    run()
