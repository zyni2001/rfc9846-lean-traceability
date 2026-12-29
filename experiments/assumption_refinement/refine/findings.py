"""Assemble the final table of restrictions that survived every documentation check.

Discovery, citations, and the first two status passes are automatic (`discover.py`, `recheck.py`). The fields below are the
research agent's review of each survivor against the source, and `CHECKS` ties a finding to the Lean evidence that was run.
No row has been reviewed by a human."""
import re

from . import discover, lean, rfc
from .common import LEAN, RESULTS, config, read_json, write_csv, write_json, write_log

C = {"choice": "Implementation-specific choice", "unsupported": "Unsupported assumption", "open": "Unresolved interpretation",
     "environment": "Environmental assumption"}
# id: proposals, class, confidence, direction, witness, refinement
FINDINGS = {
    "U1": ([157, 158], "unsupported", "high", "admits prohibited behavior",
           "groups = keyShareGroups = [x25519, x25519] is a Config; the first ClientHello carries two shares for x25519",
           "Require `groups.Nodup`; uniqueness of the shares follows. Applied in refined_client.patch."),
    "U2": ([137], "unsupported", "high", "admits prohibited behavior",
           "a Config with 9001 repeated groups makes the client emit one plaintext handshake record longer than 2^14 bytes",
           "Fragment every flight, not only the retry. Applied in refined_client.patch."),
    "U3": ([38], "choice", "high", "excludes permitted behavior",
           "SSL_shutdown after connect has sent the ClientHello returns -1 and sends nothing; RFC 9846 lets either party send close_notify",
           "Keep as OpenSSL policy; the general relation should permit close_notify in every state."),
    "U4": ([132], "choice", "high", "neither (the alert is a SHOULD in section 6.2)",
           "first server record 16 02 00 00 01 00: the connection fails and no alert is sent",
           "Keep as OpenSSL policy and annotate the silent case."),
    "U5": ([96], "open", "medium", "accepts a block that the peer must not send",
           "a CertificateRequest or NewSessionTicket block with two extensions of the unrecognized type 0xFFAA is accepted",
           "Extend the existing annotation in `extensionsAnswer`, which covers the same behavior only for two other messages."),
    "U6": ([146], "open", "medium", "alert choice when two errors coincide",
           "protected record header with version 0x0301 and length 0xFFFF: decode_error, not record_overflow",
           "State the check order as policy; the relation should allow either alert when both conditions hold."),
    "U7": ([115], "open", "medium", "alert choice when two errors coincide",
           "ServerHello with a 33-byte legacy_session_id_echo: illegal_parameter, although the vector bound is 32",
           "State the choice as policy; decode_error and illegal_parameter are both defensible."),
    "U8": ([113], "choice", "medium", "alert choice when two errors coincide",
           "HelloRetryRequest without supported_versions that also selects an already shared group: illegal_parameter, not missing_extension",
           "Extend the existing check-order annotation of `checkRetryFields`."),
    "U9": ([143], "choice", "high", "excludes permitted behavior",
           "40000 bytes are always cut as 16384 + 16384 + 7232; any smaller cuts are permitted",
           "Model fragmentation as a relation (any cuts within the limit) with the maximal cut as OpenSSL policy."),
    "U10": ([117], "choice", "medium", "alert choice",
            "a ServerHello without an extensions block is not a decode_error; the version check rejects it afterwards",
            "Annotate; the handshake fails either way."),
    "U11": ([101], "open", "medium", "alert choice when two errors coincide",
            "an unrequested extension in the wrong message gets illegal_parameter, not unsupported_extension",
            "State the precedence as policy."),
    "U12": ([13], "choice", "medium", "excludes permitted behavior",
            "when the first path fails validation, no alternative path through the same certificates is tried",
            "Specify acceptance as the existence of a valid path, with the builder's choice as policy."),
    "U13": ([17], "choice", "medium", "excludes permitted behavior",
            "the key-strength floor also applies to the configured trust anchor's key",
            "Make the anchor exemption a policy parameter."),
    "U14": ([14], "environment", "medium", "neither (the RFC gives only a lowercase should)",
            "a revoked but otherwise valid server certificate is accepted; Config has no revocation input",
            "Add revocation status as an environment input."),
    "U15": ([77], "choice", "medium", "excludes permitted behavior",
            "one unparseable extra certificate aborts the handshake even when the path does not use it",
            "Parse only the entries that the path uses, or record the strictness as policy."),
}
CHECKS = {
    "U1": ("kernel", "theorem config_admits_repeated_groups; theorem group_lists_characterized", "U1"),
    "U2": ("executed", "Axiom's connect", "U2"), "U3": ("executed", "Axiom's connect and shutdown", "U3"),
    "U4": ("executed", "Axiom's connect", "U4"), "U5": ("executed", "readExtensions", "U5"),
    "U6": ("kernel", "theorem version_hides_overflow", None), "U7": ("executed", "readHello", "U7"),
    "U8": ("executed", "checkRetryFields", "U8"), "U9": ("executed", "fragments", "U9"),
}
CONFIG = "https://github.com/AxiomMath/lean-openssl/blob/{}/spec/tls/Config.lean#L45-L48"
WHY = {"unsupported": "The configuration type admits values for which the client breaks a MUST-level sender rule.",
       "choice": "The RFC leaves the behavior open and the model fixes one option.",
       "open": "The RFC gives no precedence or no receiver action, and the model fixes one reading.",
       "environment": "The model has no input for information that a real deployment may have."}


def located(proposal):
    """The section that really contains the quotation. The model sometimes names a neighboring one."""
    sections = [proposal["section"]] + discover.linked_sections()[proposal["module"]]
    return next(k for k in sections if k in rfc.sections() and rfc.quote_in(proposal["quote"], [k]))


def run():
    ok, text, seconds = lean.run(LEAN / "Findings.lean", timeout=300)
    write_log("lean_Findings.log", f"ok: {ok}\nseconds: {seconds:.1f}\n{text}")
    executed = {}
    for tag, value in re.findall(r"@@(U\d+) \S+ (true|false)", text):
        executed[tag] = executed.get(tag, True) and value == "true"
    by_id = {r["id"]: r for r in read_json(RESULTS / "discovery.json")["proposals"]}
    rows = []
    for key, (ids, kind, confidence, direction, witness, refinement) in FINDINGS.items():
        lead = by_id[ids[0]]
        section = located(lead)
        for i in ids:
            assert by_id[i]["recheck"]["status"] == "undocumented" and by_id[i]["recheck"]["valid"] is True, i
        level, how, tag = CHECKS.get(key, ("source-reviewed", "not executed: read from the source only", None))
        good = ok and (tag is None or executed.get(tag, False))
        status = f"{level}: {how}" if level == "source-reviewed" or good else f"FAILED: {how}"
        rows.append({
            "id": key, "rfc_section": section, "rfc_clause": " ".join(lead["quote"].split()), "rfc_url": rfc.url(section),
            "lean_source": " ".join(by_id[i]["source"] for i in ids), "root_cause": CONFIG.format(config()["axiom_revision"]) if key in ("U1", "U2") else "", "declaration": lead["declaration"],
            "constraint": lead["constraint"], "why_it_matters": WHY[kind], "direction": direction, "witness": witness,
            "documentation": "none found in the module comments, all other TLS module comments, the technical report, or cases A-I",
            "classification": C[kind], "model_classification": lead["recheck"]["class"], "confidence": confidence,
            "refinement": refinement, "verification": status, "proposal_ids": " ".join(map(str, ids)),
            "review": "agent-reviewed; not human-reviewed"})
    write_json(RESULTS / "findings.json", rows)
    header = list(rows[0])
    write_csv(RESULTS / "findings.csv", header, [[r[h] for h in header] for r in rows])
    kinds = {}
    for r in rows:
        k = r["verification"].split(":")[0]
        kinds[k] = kinds.get(k, 0) + 1
    moved = sum(located(r) != r["section"] for r in by_id.values())
    print("quotations found in another linked section than the one named:", moved, "of", len(by_id))
    print("findings", len(rows), kinds)


if __name__ == "__main__":
    run()
