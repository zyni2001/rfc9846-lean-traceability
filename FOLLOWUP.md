# RFC 9846 client profile review

This pass checks outbound client behavior against RFC 9846 at Axiom revision `a539d749c64cc7b23d894fa443c4c766e073c321`. See [REVIEW.md](REVIEW.md) for cases A–G and [clauses.csv](clauses.csv) for the occurrence IDs. The technical report describes equivalence for a standalone client with fixed configuration and memory BIOs. The findings below concern behaviors expressible by that model. [Axiom technical report](https://axiommath.ai/research/technical-report-openssl/)

## H. Middlebox compatibility is fixed on the client handshake path

RFC 9846 gives the client a choice of compatibility mode and specifies an empty legacy session ID for the branch without compatibility mode or a cached legacy session. Lean's generic wire field can hold an empty value. The configured handshake always asks for 32 bytes for the initial session ID, reuses the original value on retry, and schedules the dummy CCS before the second client flight. The configuration has no choice for the mode, and the CCS helper tracks whether it already sent the record. The comment identifying OpenSSL's default explains the selected behavior. The conjunction of the fixed session-ID path and the absent mode selector makes the alternative unexpressible through this client configuration. RFC occurrence `E.4-1` concerns the server's response. The client choice appears in the surrounding prose and in §4.2.2. [RFC §4.2.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.2.2) · [RFC Appendix E.4](https://www.rfc-editor.org/rfc/rfc9846.html#appendix-E.4) · [Config](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L33-L56) · [Wire field](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Wire.lean#L262-L270) · [Initial and retry builders](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L114-L134) · [Handshake scheduling](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L23-L61) · [CCS helper](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Records/Output.lean#L53-L58)

## I. A separate outbound certificate-signature offer is unexpressible

The RFC defines `signature_algorithms_cert` so that implementations can signal different capabilities for certificate signatures and for TLS handshake signatures. Lean's wire table recognizes both extensions. Its initial and retry ClientHellos share an offer builder with one configurable list, serialized as `signature_algorithms`. The builder has no `signature_algorithms_cert` variant. The incoming CertificateRequest path separately decodes that extension. The modeling restriction is directional and concerns the advertised capability. Section 9.2's default-profile implementation requirement and §4.3.3's conditional permission to omit the extension need separate treatment. This finding establishes neither the equivalence of the two internal signature policies nor the capabilities of OpenSSL outside the model. [RFC §4.3.3](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.3.3) · [RFC §9.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-9.2) · [Config](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L34-L51) · [Wire applicability](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Wire.lean#L197-L201) · [Outbound builder](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L60-L82) · [Incoming request parser](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L42-L47)

## Refinements to A–G

- **B.** The client implements an unconditional empty credential response for the main-handshake request branch. This is evidence of an uncredentialed client profile. The existence of an appropriate credential in a deployment is external to this model. `neg HasSuitableClientCertificate` is one way to describe the scoped environment, with no corresponding Lean predicate or hypothesis in that branch. [RFC §4.5.1](https://www.rfc-editor.org/rfc/rfc9846.html#section-4.5.1) · [Client.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L41-L61)
- **C.** The ordinary comment documents the reuse of one host value. A distinct consequence is that a successful offer always contains SNI because the host is required and the common builder appends it unconditionally. RFC §9.2 makes support mandatory for suitable applications and separately permits servers to require the extension. Its text does not require every client deployment to send SNI. The RFC 6066 deviation annotation concerns the encoding of the configured value and is separate from presence. [RFC §9.2](https://www.rfc-editor.org/rfc/rfc9846.html#section-9.2) · [Config.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Config.lean#L43-L56) · [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L65-L81)

## Indexed occurrences reviewed in this pass

The counts below are keyword occurrences. The original segments sometimes combine several obligations and may split related prose across segments. The review reads the full section around each occurrence and follows client construction and configuration where relevant. A reference to a source branch records how the model expresses that behavior and leaves protocol-wide conformance open.

| Occurrence IDs | Subject and finding |
| --- | --- |
| 4.2.2-1 | The handshake starts by constructing and sending ClientHello. [Client.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L23-L28) |
| 4.2.2-2 | Retry uses the same builder and configuration, reuses the first random and session ID, and selects requested cookie and share changes. PSK binders and early data are absent from the initial offer. The profile has no ClientHello padding control. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L60-L82) · [Retry code](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L123-L134) |
| 4.2.2-3 through 4.2.2-5 | Server obligations for handling renegotiation after an established connection. The reviewed entry point models a TLS 1.3 client. [Spec.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/Spec.lean#L7-L12) |
| 4.2.2-6 | The builder emits legacy version 0x0303 and a separate singleton TLS 1.3 version offer. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L63-L81) |
| 4.2.2-7 | The explicit keyword governs a server receiving ClientHello. The segment also joins eligible prose on client random, which the client obtains separately from the session ID. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L114-L121) |
| 4.2.2-8 through 4.2.2-12 | Cached legacy-session branch outside the profile. The initial ID is drawn from the public DRBG in the fixed compatibility branch. The configuration cannot request the normal empty-ID branch. The DRBG call is source evidence about data flow. See H. |
| 4.2.2-13 | Server handling of unsupported cipher suites. The client sends its configured profile's fixed offer. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L47-L51) |
| 4.2.2-14 | A client PSK-establishment condition. The builder has no PSK identity offer, even though it emits a modes extension. See D. |
| 4.2.2-15 | The client emits the required singleton null compression method. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L80-L82) |
| 4.2.2-16 through 4.2.2-20 | Server handling of compression and extensions, including earlier-version branches. Outside the client actor under review. |
| 4.2.2-21 | Permission to abort when the peer fails to supply requested functionality. The model's offer is profile-specific. The occurrence establishes neither a blanket abort requirement nor a blanket capability result. |
| 9.2-1 | Application-profile-qualified implementation requirement. Separate outbound extension selection from inbound decoding and from the capabilities of the full library. See I. |
| 9.2-2 through 9.2-6 | Feature-conditional presence. The ClientHello builder emits `supported_versions`, `signature_algorithms`, `supported_groups` and `key_share`. An HRR or ServerHello sent by the server is a separate actor. [ClientHello.lean](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L63-L81) |
| 9.2-7 through 9.2-8 | PSK feature conditions are inactive on the outbound offer. The fixed modes extension alone does not activate PSK. See D. |
| 9.2-9 through 9.2-11 | The emitted non-PSK offer has both required extensions and the supported-groups/key-share pair. The same passage permits an empty share list in ordinary prose. The type excludes that case. See A. |
| 9.2-12 | Missing-extension alert is a server obligation for receiving an incomplete ClientHello. |
| 9.2-13 | Mandatory SNI support for capable applications. The fixed builder always sends it. See the refinement to C. |
| 9.2-14 through 9.2-15 | Server policy to require SNI and its recommended response to absence. |
| E.4-1 | The indexed MUST is a server obligation. The client opt-out is in the surrounding prose. See H. |

This table accounts for 37 indexed occurrences across §4.2.2, §9.2 and Appendix E.4. Thirty-six previously had topic labels only. The remaining rows in the original ledger retain their original review status. Cases H and I identify model scope. They do not attribute those choices to Lean, to a particular formalization tool, or to an error in OpenSSL.

## Index reproduction

The upstream checkout regenerated 137 sections and 511 normative keyword occurrences in 445 segments. The three Python tests passed. The same scan found 32 RFC 9846 choice annotations and 35 deviation annotations. The 27 entries in `blobs.json` cover the `Spec.lean` entry point and its TLS import closure. The pinned `spec/tls` directory also contains six theorem modules outside that closure. Repository-wide proof coverage therefore cannot be inferred from the 27 hashes.

## Lean check on BWRC

Lean 4.35.0 built the dependency closure of `tls.Config` and checked the unchanged [Profile.lean](Profile.lean). `initialSharesNonempty` projects the explicit configuration predicate. Lean reports `propext`, `Classical.choice` and `Quot.sound` for that declaration. `emptyRespectsOrder` has no axiom dependencies. The checks establish the two local facts used in A. They leave the RFC interpretation, the complete sending path, the contents of the environment and the upstream equivalence proof open.

From the pinned upstream checkout's `spec` directory with Lean 4.35.0 selected, run these commands. No Z3 invocation is involved.

```sh
lake build +tls.Config
lake env lean /absolute/path/to/Profile.lean
```

The fresh BWRC run produced this output.

```text
Host: bwrcr740-8.EECS.Berkeley.EDU
Upstream revision: a539d749c64cc7b23d894fa443c4c766e073c321
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)
Build completed successfully (62 jobs).
'RfcTrace.initialSharesNonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RfcTrace.emptyRespectsOrder' does not depend on any axioms
```
