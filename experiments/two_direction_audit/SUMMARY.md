# Combined result of the two-direction audit

> **Later revision.** The [main README](../../README.md#the-15-cases) has the current list of 15 cases. It drops U10, whose looser parser has no effect because a later check rejects the message, and it treats N1, N2, and U8 as possible rather than clear departures from the RFC. This file describes the audit and uses the audit's IDs. `combined.csv` maps them to the case numbers.

Codex and Grok each checked 1020 RFC 9846 client requirements against the Lean model (direction A) and the constraints they listed in the 27 Lean modules against the RFC (direction B). Codex listed 563 and Grok 471, so neither list should be taken as complete. The code they read had its comments removed. This summary merges their issues with the 15 findings of round 1 (U1 to U15). Each new or disputed item was checked again against the RFC, all comments, and the technical report. No human has reviewed it.

These are statements about the Lean model at commit a539d74, not about OpenSSL.

## Result
- 16 restrictions remain without a statement by Axiom that covers them: 12 from round 1 and 4 added now. Some have a related comment, given in `combined.csv`.
- 2 of them are concrete counterexamples to an explicit MUST: U1 and U2. N1, N2, and U8 are possible departures that depend on how the rule is read.
- 3 round 1 findings are withdrawn: U4, U13, U15.

| ID | Restriction | RFC | Found by |
|---|---|---|---|
| U1 | The configuration admits repeated groups, so the client sends two key shares for one group | 4.3.8 | round 1, Codex, Grok |
| U2 | The first ClientHello is never fragmented, so it can exceed the record limit | 5.1 | round 1, Codex, Grok |
| N1 | A failed connection keeps its traffic keys in the model state | 6 | Codex, Grok |
| N2 | ServerHello extensions are judged before the version, which changes the alert | 4.3.1 | Codex, Grok |
| N3 | A malformed ticket aborts the connection although the client does not support resumption | 4.7.1, 6 | Codex |
| N4 | A Finished of the wrong length gets decode_error | 4.5.3, 6 | Codex |

Only N1 is wholly new. Round 1 had proposed N2, N3, and N4 and then dismissed them; dismissing N2 was a mistake.

## Items reported as new and not counted
- Optional features that the client lacks: voluntary KeyUpdate, external PSKs, early data, use of the server's group hints, added padding in the second ClientHello, a policy that requires a requested extension, a digest-only transcript, general_error, separate read closure, certificate compression, external_id_hash. The RFC permits omitting them, and the report limits the model to a fixed configuration and seven library functions.
- Alert logging (Codex I3): a SHOULD about the interface, outside the seven modeled functions.
- SHA-224 and DSA in certificate chains (Grok I02): the quoted sentence concerns TLS 1.2 negotiation, and CertificatePolicy.lean:113 states that the client accepts every signature it knows.
- Trailing bytes after a GREASE group (Codex I34): HelloChecks.lean states this order.

## Agreement
The two auditors gave the same verdict on 888 of 1020 requirements. They flagged 155 as a disagreement in at least one audit and 78 in both. After merging, 44 of Codex's 87 issues and 42 of Grok's 62 are restrictions that Axiom already annotates.

## Evidence
`lean/Verify.lean` contains kernel-checked theorems for N1, N2, and N3. `lean/More.lean` runs Axiom's functions for N4, U10, and U11. `lean/MinHello.lean` finds the smallest number of repeated X25519MLKEM768 entries that makes the first record too long (U2). The Lean files of both auditors were rerun and pass. The auditors were told not to read earlier findings before freezing their answers, but nothing enforced it.
