# Phase 3 review of rejected candidates

The items below count distinct rejected claims. Related narrower findings remain in issues.csv.

1. **U4, missing closure alert on a fatal failure.** The first-record failure can be silent. Section 6.2 recommends a fatal alert. The orderly write-side closure rule in §6.1 is a poor basis for that claim. The independent clear-version check survives in I47.
2. **U6, mandatory overflow precedence.** The two-fault header produces decode_error. Appendix E permits checking the protected version and §5.2 gives the size rule. Neither specifies priority. The kernel checks the normal-version overflow control too.
3. **U11, mandatory unsolicited-extension precedence.** Section 4.3 supplies both alert rules. A misplaced, unsolicited recognized tag meets both. The kernel checks the misplaced signature tag and the correctly placed unsolicited ALPN control separately.
4. **U15, mandatory tolerance of undecodable extra certificates.** Section 4.5.1 requires DER X.509 entries in this profile. The recommendation on extraneous certificates and order covers usable certificates. An undecodable object is outside that permission.
5. **Unconditional acceptance of an absent ServerHello extension block.** The live grammar accepts the missing block but the normal 0x0303 legacy path subsequently rejects it. I12 records the narrower 0x0304 case.
6. **Unconditional failure to respond to KeyUpdate before a write.** A prior debt is normally settled at the next handshake header or before an ordinary write. I85 concerns a debt newly created while completing a partial update.
7. **Arbitrary clear-record version rejection throughout the handshake.** The check is bypassed in the clear retry window. The first-record and clear CCS cases survive separately.
8. **Absent boundary enforcement for server Finished and KeyUpdate.** Client.lean checks endsRecord in both cases. Driver.nextMessage supplies the actual remainder test.
9. **Missing retry group validation.** SelectableRetryGroup combines membership and absence from the initial shares. The second hello uses a singleton and the final server group must match it.
10. **Missing extension duplicate tests for all tags.** The early return in extensionAlert is restricted to unknown tags. Known tags reach the seen-list test.
11. **Unsolicited SCT accepted by the certificate parser.** The generic exception is followed by a specific check in certificateEntries.
12. **Mandatory separate signature_algorithms_cert on every hello.** Section 4.3.3 allows omission under a common policy. Section 9.2 separately requires implementation absent a different profile. I24 concerns the missing option.
13. **Missing mandatory response to an offered post-handshake request.** Neither hello advertises the capability. The connected receiver rejects an unsolicited request as required.
14. **Client credential omission violates an unconditional requirement.** Section 4.5.1 requires an empty list if no suitable credential exists. Config supplies no credential. I17 records the restricted environment.
15. **Missing zero-length record support in the encoder.** protect permits empty application data. The limitation occurs in the client fragment loop.
16. **Missing peer update epoch enforcement.** Section 4.7.3 expressly forbids receiving implementations from enforcing the sender bound.
17. **Mandatory use of the last UInt64 sequence value.** Section 5.3 permits termination before wrap. The guard refuses the final value, which is an earlier safe stop.
18. **Required ciphertext version tolerance.** Appendix E expressly permits validating that version. The clear-record rule differs.
19. **An initial client must offer every listed cipher suite.** Section 9.1 gives a mandatory suite and two recommendations. Those are offered. The excluded CCM variants are optional.
20. **Unconditional violation of the fallback certificate-signature rule.** Section 4.5.1.2 permits alternatives where the sender lacks a matching chain. The receiver cannot infer the sender's available alternatives from this model.
21. **Every rejected malformed ticket establishes a mandatory protocol violation.** The unconditional silent-ignore text and general syntax rule overlap. I25 retains the observed rejection with medium confidence.
22. **The client must provide an empty session ID.** The compatibility mode is always enabled. Section 4.2.2 requires a nonempty ID in that branch. The missing opt-out is H.
23. **A mandatory padding policy for every handshake.** Section 5.4 expressly permits zero padding. Appendix F.1 describes achieving length privacy. I55 records the fixed choice.
24. **Missing client response to a server-side OCSP request.** Section 4.5.1.1 gives the client a choice. No certificate entry exists in this client profile.
25. **An accepted revocation status follows from the absence of a revocation input.** The interface restriction is visible. Actual validation of a particular chain depends on the imported validator and other rejection conditions.
26. **An application cannot learn initial handshake completion.** The original successful connect requires handshakeDone. A subsequent incomplete post-handshake message can affect the current predicate, as recorded in I86.

## Earlier findings

A–I are represented by I16–I24. U1–U3, U5, U7–U10 and U12–U14 are represented by I5–I15. U4, U6, U11 and U15 were reviewed above. U5 concerns a sender constraint with an uncertain receiver duty. U7 has overlapping syntax and echo errors. U8 has specific order language. U10's normal-version rejection is real but its unconditional conclusion is too broad. U12 and U13 describe local policy. U14 establishes the absence of a revocation input.

## Evidence boundaries

Checks.lean uses the pinned functions for local parser, configuration, offer, header and alert results. StateChecks.lean proves equalities for synthetic states. The kernel examples use concrete data or quantified configuration and state values. The single innerSplit evaluation demonstrates only payload and padding lengths. A successful helper result is not proof of a successful complete handshake. Imported verification algorithms, memory erasure, host entropy, time and the outer Wasm equivalence proof were outside the checks.
