# RFC 9846 and Axiom's Lean specification of TLS 1.3

[Axiom's Lean specification](https://github.com/AxiomMath/lean-openssl/tree/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls) describes the OpenSSL TLS 1.3 client. This repository compares it with [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846.html) and lists 15 behaviors whose relationship to the RFC does not seem to be fully documented in the comments of the TLS modules or in [Axiom's report](https://axiommath.ai/research/technical-report-openssl/).

| Type | Cases |
| --- | --- |
| [1. The RFC is clear, but the Lean code does not follow it](#1-the-rfc-is-clear-but-the-lean-code-does-not-follow-it) | 5 (2 clear, 3 possible) |
| [2. The RFC is ambiguous, and the Lean code picks one reading](#2-the-rfc-is-ambiguous-and-the-lean-code-picks-one-reading) | 6 |
| [3. The RFC allows several behaviors, and the Lean code models only one](#3-the-rfc-allows-several-behaviors-and-the-lean-code-models-only-one) | 4 |

**Status.** The results are preliminary, and a TLS expert has not reviewed them. They concern the Lean specification at commit `a539d74`. OpenSSL itself was not tested.

## What this means for Axiom's proof

Axiom's report says that OpenSSL, compiled to Wasm, produces the same output as the Lean specification in a fixed configuration. These cases do not invalidate that proof. They matter for a different question: whether matching the Lean specification also means following the RFC.

- **Cases 1.3 and 1.4** can be triggered by a server's message. If the proof covers these inputs, OpenSSL should behave the same way. The handshake fails either way, so no direct security impact is known.
- **Cases 1.5 and 3.4** are outside what the proof can show. It compares output bytes, so it says nothing about erasing keys, and the specification does not consider certificate revocation.
- **Cases 1.1 and 1.2** do not arise in Axiom's fixed configuration. They matter if others reuse the specification with a different one.

## The 15 cases

An *alert* is the short message that a TLS endpoint sends to say why it is closing the connection. Several cases change only which alert is sent.

Each case says how the behavior of the Lean code was checked:

- **Proved:** the Lean kernel checked a theorem about Axiom's own definitions.
- **Executed:** Axiom's own function was run on a concrete input.
- **Source review:** the code was read, but not run.

### 1. The RFC is clear, but the Lean code does not follow it

Cases 1.1 and 1.2 are concrete counterexamples, under configurations that the Lean type admits. Cases 1.3 to 1.5 are possible departures that depend on how the rule is read.

#### 1.1 Two key shares for the same group

- **RFC:** [Section 4.3.8](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.8) says "Clients MUST NOT offer multiple KeyShareEntry values for the same group."
- **Lean:** [Config.lean, line 48](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L48) requires a nonempty sublist of the groups, but not distinct entries. `[x25519, x25519]` is a valid configuration, and the client then sends two shares for one group.
- **Check:** proved that the configuration type admits the repeat, and executed the ClientHello construction ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U1).

#### 1.2 First ClientHello longer than a record

- **RFC:** [Section 5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.1) says of the record length: "The length MUST NOT exceed 2^14 bytes."
- **Lean:** [Output.lean, line 47](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Records/Output.lean#L47) splits only the ClientHello sent after a HelloRetryRequest. A comment states this choice, but not that the limit can be exceeded.
- **Check:** executed. With 14 copies of X25519MLKEM768 in both group lists, the first record carries 17246 bytes. With 13 copies, it carries 16024, which is within the limit of 16384 ([MinHello.lean](experiments/two_direction_audit/lean/MinHello.lean)).

#### 1.3 ServerHello version checked after the extensions (possible)

- **RFC:** [Section 4.3.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.1) says that clients "MUST check for this extension prior to processing the rest of the ServerHello", where the extension is supported_versions.
- **Lean:** [KeyExchange.lean, line 42](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/KeyExchange.lean#L42) rejects an unrequested extension while it reads the extensions, before the version is checked. With an old version and an unrequested extension, the client sends unsupported_extension instead of illegal_parameter. A comment attributes the order of the later ServerHello checks to OpenSSL, but does not mention this one.
- **Why only possible:** the RFC also says that clients need to parse the ServerHello to read the version. Rejecting an extension could count as parsing.
- **Check:** proved for one concrete ServerHello ([Verify.lean](experiments/two_direction_audit/lean/Verify.lean), N2).

#### 1.4 Missing version in a HelloRetryRequest noticed late (possible)

- **RFC:** [Section 4.2.4](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.2.4) says to process the extensions "starting with determining the version using "supported_versions"".
- **Lean:** [HelloChecks.lean, lines 231 to 242](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/HelloChecks.lean#L231-L242) checks supported_versions first when it is present, but reports its absence only after checking key_share and cookie. A comment documents a different deviation in the order of these checks.
- **Why only possible:** the RFC does not say that a missing version must be reported before other errors.
- **Check:** executed with a missing version and an invalid group selection ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U8).

#### 1.5 Keys kept after a failed connection (possible)

- **RFC:** [Section 6](https://www.rfc-editor.org/rfc/rfc9846.html#section-6) says that servers and clients "MUST forget the secret values and keys established in failed connections".
- **Lean:** [State.lean, line 163](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Connection/State.lean#L163) marks the connection as failed and leaves the record keys in the connection state. Later connect, read, write, and shutdown calls are rejected.
- **Why only possible:** whether keeping keys in an abstract state violates the rule is a matter of interpretation. This says nothing about OpenSSL's memory.
- **Check:** proved for every connection state that the failure step preserves the record keys ([Verify.lean](experiments/two_direction_audit/lean/Verify.lean), N1).

### 2. The RFC is ambiguous, and the Lean code picks one reading

In these cases, two rules interact and the RFC does not say which one prevails. The Lean behavior is defensible in each case.

#### 2.1 Finished message of the wrong length

- **RFC:** [Section 4.5.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.3) requires decrypt_error for an incorrect Finished message, but also fixes its length. [Section 6](https://www.rfc-editor.org/rfc/rfc9846.html#section-6) requires decode_error for a message that cannot be parsed.
- **Lean:** [Authentication.lean, line 198](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L198) sends decode_error when the length is wrong. This is a natural reading, so the ambiguity is weak.
- **Check:** executed with a SHA-256 cipher suite. Wrong contents of 31 or 33 bytes give decode_error, and 32 bytes give decrypt_error ([More.lean](experiments/two_direction_audit/lean/More.lean), N4).

#### 2.2 Malformed NewSessionTicket

- **RFC:** [Section 4.7.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.7.1) says that clients that do not support resumption "MUST silently ignore this message". [Section 6](https://www.rfc-editor.org/rfc/rfc9846.html#section-6) requires an alert for a message that cannot be parsed. It is open whether "ignore" also covers the syntax checks.
- **Lean:** [Messages.lean, line 22](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages.lean#L22) validates the ticket and aborts if it is malformed. A comment says that the ticket is validated and not kept.
- **Check:** proved for concrete messages with an empty ticket, a misplaced extension, and a repeated extension ([Verify.lean](experiments/two_direction_audit/lean/Verify.lean), N3).

#### 2.3 Session ID echo longer than 32 bytes

- **RFC:** [Section 4.2.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.2.3) limits the field to 32 bytes, which suggests decode_error. An echo that does not match the client's value requires illegal_parameter. Both apply.
- **Lean:** [KeyExchange.lean, line 36](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/KeyExchange.lean#L36) sends illegal_parameter.
- **Check:** executed with a 33-byte echo ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U7).

#### 2.4 Repeated extension of an unrecognized type

- **RFC:** [Section 4.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3) says "There MUST NOT be more than one extension of the same type in a given extension block." [Section 9.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-9.3) says that a client receiving a CertificateRequest or NewSessionTicket "MUST also ignore all unrecognized extensions". It is open whether a client must look for duplicates among the extensions that it ignores.
- **Lean:** [Extensions.lean, line 93](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Extensions.lean#L93) ignores unrecognized extensions without a duplicate check. Axiom documents related behavior for two other messages.
- **Check:** executed ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U5).

#### 2.5 Unrequested extension in the wrong message

- **RFC:** [Section 4.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3) requires unsupported_extension for a response extension that was not requested, and illegal_parameter for a recognized extension that is not specified for the message. It gives no order when both apply.
- **Lean:** [Extensions.lean, line 96](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Extensions.lean#L96) checks the message first, so illegal_parameter wins for a recognized extension.
- **Check:** executed for EncryptedExtensions ([More.lean](experiments/two_direction_audit/lean/More.lean), U11).

#### 2.6 Record with a wrong version and an excessive length

- **RFC:** [Section 5.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.2) requires record_overflow for an excessive length. [Appendix E](https://www.rfc-editor.org/rfc/rfc9846.html#appendix-E) lets a receiver ignore or validate the version of an encrypted record. Neither gives an order when both are wrong.
- **Lean:** [Protection.lean, line 152](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Records/Protection.lean#L152) checks the version first and sends decode_error. A comment says that checking the version is OpenSSL's choice, but does not mention the order.
- **Check:** proved for one concrete record header ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U6).

### 3. The RFC allows several behaviors, and the Lean code models only one

These are implementation choices or assumptions, not errors. They appear to follow OpenSSL's behavior or the scope of the specification.

| Case | RFC | Lean | Check |
| --- | --- | --- | --- |
| 3.1 No orderly close before the handshake completes | [Section 6.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-6.1): either party MAY send close_notify | [Connection.lean, line 67](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Connection.lean#L67) makes shutdown fail and sends nothing. A comment covers a related case | Executed ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U3) |
| 3.2 Long data is always cut at the maximum size | [Section 5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-5.1): chunks of 2^14 bytes or less | [Output.lean, line 41](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Records/Output.lean#L41) never uses smaller chunks, except for the last | Executed ([Findings.lean](experiments/assumption_refinement/lean/Findings.lean), U9) |
| 3.3 No second certificate path after a failure | [Section 4.5.1.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1.2) does not prescribe a search | [CertificatePolicy.lean, line 133](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/CertificatePolicy.lean#L133) builds one path, and does not try another if that path fails validation | Source review |
| 3.4 Certificate revocation is not an input | [Appendix C.2](https://www.rfc-editor.org/rfc/rfc9846.html#appendix-C.2): implementations should generally support revocation messages | [CertificatePolicy.lean, line 123](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/CertificatePolicy.lean#L123) has no parameter for it | Source review |

## How the cases were found

LLM agents compared the RFC and the Lean code in two directions. Starting from the RFC, they took each of 1020 extracted client requirements and asked whether the Lean code satisfies it, which can reveal rules that the code misses. Starting from the Lean code, they listed constraints in the 27 TLS modules and asked whether the RFC requires each one, which can reveal restrictions that the code adds. Each direction can overlook what appears only on the other side.

After a first round, two agents (Codex and Grok) repeated the comparison independently. They listed 563 and 471 constraints, so neither list should be taken as complete. Each candidate was then compared with the RFC text and Axiom's comments. For 13 of the 15 cases, the behavior of the Lean code was confirmed by running it or proving it in Lean. The reading of the RFC remains a judgment.

## Repository contents

- [experiments/two_direction_audit](experiments/two_direction_audit/): the comparison by Codex and Grok, with its [summary](experiments/two_direction_audit/SUMMARY.md) and [all findings](experiments/two_direction_audit/combined.csv), including withdrawn ones.
- [experiments/assumption_refinement](experiments/assumption_refinement/): the first round, a refined client configuration, and a comparison of autoformalization methods. See its [report](experiments/assumption_refinement/REPORT.md).
- [REVIEW.md](REVIEW.md) and [FOLLOWUP.md](FOLLOWUP.md): an earlier manual review, cases A to I. They are separate from the 15 cases above.
- `trace.py`, `scope.py`, and the CSV files: an index from RFC clauses to candidate source locations. A match does not establish conformance, and a missing match does not establish an omission.

## Reproduce

To rerun a Lean check, build lean-openssl at the pinned revision with Lean 4.35.0, then run:

```bash
AXIOM=/path/to/lean-openssl experiments/two_direction_audit/run_lean.sh experiments/two_direction_audit/lean/Verify.lean
```

To rebuild the index, use Python 3.10 or later and the [plain-text RFC](https://www.rfc-editor.org/rfc/rfc9846.txt), then run `python3 trace.py /path/to/lean-openssl /path/to/rfc9846.txt`. Run `python3 test_trace.py` to check the output.

## License

The original work in this repository is under the [MIT License](LICENSE). Material from other sources keeps its own terms:

- Code from lean-openssl, such as the context lines in [refined_client.patch](experiments/assumption_refinement/lean/patches/refined_client.patch), is under the [Apache License 2.0](LICENSES/Apache-2.0.txt).
- Excerpts from RFC 9846 are subject to the [IETF Trust's terms](https://trustee.ietf.org/license-info).
