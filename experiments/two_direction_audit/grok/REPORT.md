# RFC 9846 audit of the Lean TLS client

## 1. New and undocumented issues

**I01. ServerHello extensions are validated before supported_versions** (kernel-checked).
RFC 4.3.1: "After checking ServerHello.random to determine if the server handshake message is a ServerHello or HelloRetryRequest, clients MUST check for this extension prior to processing the rest of the ServerHello."
Code: [KeyExchange.lean:42](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/KeyExchange.lean#L42).
Witness: a ServerHello with selected_version 0x0303 and an unsolicited pre_shared_key yields unsupported_extension instead of illegal_parameter. The existing check-order annotations cover only `checkServerHello` and HelloRetryRequest.

**I02. DSA and SHA-224 are accepted in certificate chains** (kernel-checked).
RFC 4.3.3: "In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT be used."
Code: [CertificatePolicy.lean:71](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/CertificatePolicy.lean#L71).
Witness: `weakSignature` returns false for sha224WithRSAEncryption and dsa-with-sha256, and the key library verifies both. The clause sits inside a paragraph on TLS 1.2 negotiation, so its scope is open to interpretation.

**I03. Traffic keys remain in state after failure** (kernel-checked).
RFC 6: "Servers and clients MUST forget the secret values and keys established in failed connections".
Code: [State.lean:163](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Connection/State.lean#L163).
Witness: after `markFailed`, `records.writeKeys` is still present. Failed connections refuse further calls, so this is a modelling gap.

**I05. The server's supported_groups is discarded** (source-reviewed).
RFC 4.3.7: "MAY use the information learned from a successfully completed handshake to change what groups they use in their "key_share" extension in subsequent connections."
Code: [Authentication.lean:33](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Messages/Authentication.lean#L33).
Witness: EncryptedExtensions with supported_groups [x25519, x25519] is accepted and nothing is retained.

**I07. general_error is never sent** (source-reviewed).
RFC 6.2: "Sent to indicate an error condition in cases when either no more specific error is available or the senders wishes to conceal the specific error code."
Code: [Wire.lean:500](https://github.com/AxiomMath/lean-openssl/blob/a539d749c64cc7b23d894fa443c4c766e073c321/spec/tls/Wire.lean#L500).
Witness: no failure path can emit general_error.

## 2. Earlier findings I dispute

- **U4.** The cited clause from 6.1 governs orderly closure with close_notify. A silent fatal failure is governed by Sections 2 and 6.2, which allow omitting the alert.
- **U15.** Section 4.5.1 says each CertificateEntry contains a DER-encoded X.509 certificate. Rejecting an unparseable entry follows that rule, and the advice about extraneous certificates concerns valid certificates outside the path.
- **U2.** The behavior is right, but Output.lean:43 documents that "Only the retry ClientHello is fragmented." The root cause is also wider than repeated groups, because repeated signatureAlgorithms can inflate the ClientHello too.
- **U3 and U8.** Both behaviors are right, but each has a related annotation that the documentation field omits: Connection.lean:65 for shutdown during a partial message, and HelloChecks.lean:220 for HelloRetryRequest check order.
- **U13.** Applying the key-strength floor to the trust anchor agrees with C.2, which speaks of whole certification paths. I would not count it as a disagreement.

## 3. Counts

Requirements (A, 1020 rows): satisfied 614, not_modelled 297, too_loose 71, too_strict 26, not_applicable 6, unclear 6.
Constraints (B, 471 rows): rfc_required 273, too_loose 57, open_choice 54, rfc_derived 45, too_strict 20, environment 18, unclear 4.
Issues: 62 merged issues in `issues.csv`. Five disagreements were refuted and are listed in `refuted.csv`.

## 4. Unfinished or unverified work

All 1020 requirements were answered. Lean checks in `lean/Checks.lean` and `lean/Cert.lean` cover the pure functions. Stateful operations and cryptographic computations could not be reduced by the kernel or run with `#eval` in this setup, so those issues rest on source review. External libraries such as CertChain, X25519 and X25519MlKem768 were inspected only where an issue depended on them. The 10 unclear rows remain open.
