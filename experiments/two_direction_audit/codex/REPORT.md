# RFC 9846 client audit

## New findings without a matching annotation, comment or report statement

**I1 · Failed connections retain traffic secrets.** Section 6 says “Servers and clients MUST forget the secret values and keys established in failed connections”. With both key slots populated, `markFailed none` returns a failed state retaining both. The kernel checked the entire state transition. This concerns logical retention in Lean. [State.lean 163](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Connection/State.lean#L163)

**I32 · Version selection follows extension rejection.** Section 4.3.1 says “clients MUST check for this extension prior to processing the rest of the ServerHello.” With unsolicited ALPN and selected version 0x0302, `readHello` returns unsupported_extension before checking the selection. Kernel-checked. The later check-order comment does not describe this earlier exit. [KeyExchange.lean 42](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/KeyExchange.lean#L42)

**I3 · Alert logging.** Section 6.2 says “The implementation SHOULD provide a way to facilitate logging the sending and receiving of alerts.” A received fatal handshake_failure produces `failed none`. The event interface exposes only the local fatal description. Source-reviewed. [Events.lean 79](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Events.lean#L79)

**I42 and I34 · Competing alert rules.** Section 4.5.3 says “if incorrect MUST terminate the connection with a "decrypt_error" alert.” A 31-byte SHA-256 Finished gives decode_error, consistent with the general syntax rule. Source-reviewed. [Authentication.lean 198](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L198) Section 4.3 says “receivers MUST abort the handshake with a "decode_error" alert if there is data left over after parsing the structure.” A GREASE retry group with a trailing byte gives illegal_parameter. Kernel-checked. Both cases have competing grounds for rejection. [HelloChecks.lean 236](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/HelloChecks.lean#L236)

### Permitted alternatives excluded by the model

| ID | RFC quotation | Witness and evidence |
|---|---|---|
| I4 | §4.7.3 “This message can be sent by either peer” | No voluntary update without peer debt. Source-reviewed. [Client.lean 86](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Client.lean#L86) |
| I62 | §2.2 “PSKs can be used with asymmetric key exchange” | No external identity in the offer. Kernel-checked. [ClientHello.lean 74](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74) |
| I63 | §4.3.10 “the client can send Application Data in its first flight of messages” | An eligible ticket cannot enable early_data. Kernel-checked. [ClientHello.lean 74](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74) |
| I64 | §4.3.7 “MAY use the information learned from a successfully completed handshake” | A duplicate X25519 hint passes. No preference is saved. Kernel-checked parser. [Authentication.lean 32](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L32) |
| I70 | §4.2.2 “Optionally adding, removing, or changing the length of the "padding" extension” | CH2 cannot add padding. Kernel-checked offer. [ClientHello.lean 74](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74) |
| I71 | §4.2.2 “the client MAY abort the handshake” | Missing SNI acknowledgement cannot trigger a configured refusal. Source-reviewed. [Authentication.lean 32](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L32) |
| I72 | §4.1 “keeping a running transcript hash value” | A digest-only transcript is unavailable. Source-reviewed. [Session.lean 32](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Session.lean#L32) |
| I73 | §6.2 “the senders wishes to conceal the specific error code” | No general_error emission for a local error. Source-reviewed. [Wire.lean 520](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Wire.lean#L520) |
| I74 | §6.1 “need not wait to receive a "close_notify" alert before closing their read side” | No independent read closure call. Source-reviewed. [Calls.lean 12](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Calls.lean#L12) |
| I76 | C.3 “Certificate compression as defined in [RFC8879] can be used” | No compressed certificate request. Source-reviewed. [ClientHello.lean 74](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74) |
| I77 | F.9 “using the "external_id_hash" extension” | No option to send the tag. Source-reviewed. [ClientHello.lean 74](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/ClientHello.lean#L74) |

## Earlier findings disputed

**U4** cites orderly closure for a fatal failure. Section 6.2 recommends an alert. The clear-version rejection itself is documented. **U10** overstates the later rejection. Legacy 0x0304 can pass without supported_versions. **U14** establishes missing revocation input. Acceptance of a specific revoked chain remains unverified. **U15** assumes an undecodable extra object qualifies as a valid extraneous certificate. Section 4.5.1 still requires DER.

**U5, U6, U7, U8 and U11** need narrower interpretations. Unknown duplicates have a sender prohibition and an uncertain receiver duty. U6 and U11 show competing errors without specified priority. U7 has both an out-of-range length and a mismatched echo. U8 has an explicit version-first instruction. I retained the other earlier findings within their stated scope.

## Counts

| Pass | Verdict counts |
|---|---|
| A | 575 satisfied, 67 too loose, 69 too strict, 263 not modelled, 7 not applicable, 39 unclear |
| B | 230 RFC required, 83 RFC derived, 36 too loose, 33 too strict, 136 open choice, 38 environment, 7 unclear |

All 332 priority 1 and 688 priority 2 rows answered. All 27 modules covered. **87 retained issues**, including 16 new and undocumented. **26 candidate claims refuted** in [refuted.md](refuted.md). The mechanical checker reported zero problems.

## Verification limits

The [issue ledger](issues.csv) distinguishes helper checks from source review. The [Lean checks](lean/Checks.lean) and [state proofs](lean/StateChecks.lean) passed. I did not verify full connection traces for every witness, imported PKI behavior, physical erasure, host entropy, extreme counter runs or the Wasm equivalence proof. Results concern the pinned Lean client.
