# Report: finding and refining assumptions in a formalized RFC

## Summary

We compared Axiom's Lean 4 model of the OpenSSL TLS 1.3 client with RFC 9846, looked for assumptions that Axiom does not document,
and tested whether counterexample-guided refinement improves autoformalized requirements.

1. **Fifteen restrictions had no documentation that we could find** in the source comments, the technical report, or this repository's cases A-I.
   Two are type-level gaps that admit a violation of an RFC sender rule. The rest are fixed choices, alert choices, or open readings.
   Lean theorems back two findings, runs of Axiom's own functions back seven, and six rest on source review alone.
2. **The two gaps can be closed without changing the modeled OpenSSL profile, as far as we tested.** A small patch adds the missing rules and three
   general behaviors. All 33 TLS modules rebuild with their theorems and examples unedited, and 96 differential scenarios give identical
   output. No scenario completes a handshake.
3. **Counterexample-guided refinement did not show a reliable gain.** On held-out domains it changed balanced accuracy by +0.004 against
   nine-sample majority voting with the small model (95% interval -0.004 to +0.013) and by -0.010 with the larger one (-0.025 to 0.000).
4. **RFC context and model choice mattered far more.** Removing cross-referenced sections cost 0.10 to 0.11. The larger model's single direct
   translation scored 0.962, the small model's 0.885.
5. **The loop cannot see a mistake that all candidates share.** On 754 settled points, over 80% of the Haiku candidates contradict our reference in the same way.

The reference relations were written by the research agent, a language model, after it had read Axiom's code. No human has reviewed them, so
every accuracy below is agreement with that reference and not with established ground truth.

## What was run

| Item | Result | Evidence |
| --- | --- | --- |
| RFC sections processed | 134 of 137, appendices included (section 12 holds only references) | mechanical |
| Structured requirements | 1502: 1020 client, 335 server-only, 95 out of scope, 39 application, 13 environment | model-extracted; every quotation found in its section |
| Requirements from prose, grammar, or state machines | 993 of 1502 | model-labeled |
| Earlier keyword segments covered | 443 of 445 | mechanical |
| Elaborated Lean declarations | 1612; 1017 reachable from `Spec.TlsConn.spec` | Lean metaprogram |
| Axioms of the specification | `propext`, `Classical.choice`, `Quot.sound` | Lean |
| Shared semantic domains | 15: 3 development, 12 held out | 13 executed, 1 partly and 1 fully transcribed |
| LLM candidates | 945 (810 from Haiku 5.5, 135 from Sonnet 5.6); 942 compiled | Lean |
| LLM cost | about $29 in 1486 calls | ledger |

## Undocumented restrictions

> **Corrections from a later audit.** This table and `results/findings.csv` keep the first round's results. The
> [two-direction audit](../two_direction_audit/SUMMARY.md) withdraws U4, U13, and U15, because the RFC permits or supports those behaviors. It also finds that a comment
> in `Records/Output.lean` states the fragmentation choice behind U2, narrows U10, and adds four restrictions, of which three had been proposed and dismissed here.
> The [main README](../../README.md#the-15-cases) has the current list of 15 cases.

`results/findings.csv` has the RFC clause, the pinned source line, the witness, the classification, and the proposed refinement for each row.

| ID | Restriction | RFC | Class | Evidence |
| --- | --- | --- | --- | --- |
| U1 | `Config` allows repeated groups, so the ClientHello can carry two shares for one group | 4.3.8, 4.3.7 | Unsupported assumption | kernel-checked |
| U2 | The first ClientHello is never fragmented, and a long list makes a record over 2^14 bytes | 5.1 | Unsupported assumption | executed |
| U3 | Shutdown before the handshake completes fails and sends no close_notify | 6.1 | Implementation-specific choice | executed |
| U4 | A bad version in the first server record closes the connection without an alert | 6.1, 6.2 | Implementation-specific choice | executed |
| U5 | Repeated unrecognized extensions pass in CertificateRequest and NewSessionTicket | 4.3 | Unresolved interpretation | executed |
| U6 | A wrong record version hides an oversized length | 5.2 | Unresolved interpretation | kernel-checked |
| U7 | A session ID echo over 32 bytes gets illegal_parameter, not decode_error | 6.2 | Unresolved interpretation | executed |
| U8 | A HelloRetryRequest without supported_versions can get the alert for a later check | 4.2.4 | Implementation-specific choice | executed |
| U9 | Fragments are always cut at the maximum size | 5.1 | Implementation-specific choice | executed |
| U10 | A ServerHello without an extensions block is not a decode error | 4.2.3 | Implementation-specific choice | source review |
| U11 | The wrong-message check precedes the unsolicited-extension check | 4.3 | Unresolved interpretation | source review |
| U12 | Only one certification path is tried | 4.5.1.2 | Implementation-specific choice | source review |
| U13 | The key-strength floor applies to the trust anchor | C.2 | Implementation-specific choice | source review |
| U14 | Revocation status is not an input | C.2 | Environmental assumption | source review |
| U15 | One unparseable extra certificate aborts the handshake | 4.5.1 | Implementation-specific choice | source review |

**U1** is the clearest result. The invariant is `keyShareGroups.Sublist groups`, and neither list must be free of repeats. `[x25519, x25519]` satisfies it, and
the modeled client then sends two x25519 shares. RFC 9846 section 4.3.8 says: "Clients MUST NOT offer multiple KeyShareEntry values for the same group."
**U2** shares the cause, because unbounded lists need repeated entries. Both concern values that the Lean type admits. The fixed configuration in Axiom's
report repeats no group, so neither is evidence of a bug in OpenSSL or an error in Axiom's equivalence proof.

A related point came from reading the code, not from the tool, and is not counted: a configuration that offers only PKCS#1 schemes is accepted although no
CertificateVerify can then succeed (theorem `pkcs1_only_accepts_no_signature`).

### How discovery performed

A model read each module with all comments removed and proposed restrictions. Later passes checked documentation and validity.

| Measure | Result |
| --- | --- |
| Proposals with a verified code excerpt and RFC quotation | 166 (20 more were rejected) |
| Recall on Axiom's 67 hidden annotations | 41 of 67 (61%) |
| Recall on cases A-I | 5 of 9 (B, E, F, H, I); the static detectors also list the declarations behind A and C |
| Final verdict on the 166 proposals | 109 valid, 45 invalid, 12 unclear |
| Precision | 66% of all proposals, 71% of the decided ones |
| Valid and undocumented | 16 proposals, merged into 15 findings |

Matches and verdicts are model-judged. Recall may be inflated, because the RFC sections given to the model were chosen from citations in Axiom's comments.
The models may also have seen the public repository in training.

The documentation check needed the whole project. A per-module check left 54 proposals as undocumented and not invalid. With the complete source, 38 of them turned out
to be documented elsewhere, reported earlier, or discharged by a caller. One example is the change_cipher_spec window: it is implemented in `Records/Input.lean` and
documented in `Connection/State.lean`.

## Recovering the general specification

For each domain we wrote a policy and a set of deviations and had the Lean kernel check, on every listed point:

```text
model x = ((reference x or unresolved x) and policy x) or deviation x
```

This holds on all 15 domains. Every policy is satisfiable, and in 14 domains the reference admits settled behavior that the policy excludes.
In the fifteenth, AlertReceive, the policy only picks among unresolved points. The policies were written after seeing the model, so the equation shows a factorization and
not a prediction. In the three list or number domains it is checked on a finite sample.

Only three domains have deviations: repeated groups (U1), legacy_version 0x0304 standing in for a missing supported_versions extension, and the change_cipher_spec window.
Axiom documents the last two.

`lean/patches/refined_client.patch` applies the refinement to the real source. It requires distinct groups, fragments every flight, allows an empty initial share list, and makes
compatibility mode a setting that defaults to on.

| Check | Result |
| --- | --- |
| TLS modules rebuilt | 33 of 33, no failure |
| Existing theorems and examples in those modules | 9 theorems and 52 examples counted in the source, unedited, all pass (preservation rate 1.0) |
| Old group invariants recovered from the new ones plus the OpenSSL policy, for lists without repeats | kernel-checked |
| ClientHello construction unchanged under the policy | kernel-checked |
| Messages up to 2^14 bytes are not fragmented; every fragment respects the limit | kernel-checked |
| Outputs and return values equal to the pinned client | 96 of 96 scenarios |
| New behaviors run: empty share list, retry answered with one share, no session ID or CCS with the mode off, long hello fragmented | 5 of 5 checks |

The nine theorems concern wire formats and record protection and do not depend on the patched definitions, so the preservation rate is weak evidence. The examples in
`ConnectionTheorems.lean`, which quantify over every `Config`, are the more relevant part.

Not covered: a completed handshake (it needs a server signature), Axiom's Wasm equivalence proof (not in the pinned checkout), and the `tls-app` package (not built).
Whether the refined model still matches the OpenSSL binary is therefore open.

## Does the framework improve faithfulness?

Each candidate defines which client behaviors conform to the RFC on a shared domain. Positive examples conform to the reference, and negative examples violate it.
Unresolved points are excluded. The reference and domains were committed before any candidate was generated, and prompts were tuned on the three development domains only.
Values are means over the 12 held-out domains, and over three replicates for Haiku.

| Method | Model | Legal accepted | Illegal rejected | Balanced accuracy | Calls per domain |
| --- | --- | --- | --- | --- | --- |
| Axiom model (one OpenSSL profile) | none | 0.506 | 0.991 | 0.749 | 0 |
| Direct translation | Haiku 5.5 | 0.867 | 0.904 | 0.885 | 1.0 |
| Majority of 5 | Haiku 5.5 | 0.889 | 0.888 | 0.889 | 5.0 |
| Majority of 9 | Haiku 5.5 | 0.889 | 0.891 | 0.890 | 9.1 |
| Largest proved cluster of 9 | Haiku 5.5 | 0.889 | 0.888 | 0.889 | 9.1 |
| Counterexample-guided | Haiku 5.5 | 0.907 | 0.881 | 0.894 | 6.1 |
| Direct translation | Sonnet 5.6 | 0.976 | 0.949 | 0.962 | 1.1 |
| Majority of 9 | Sonnet 5.6 | 0.979 | 0.945 | 0.962 | 9.3 |
| Largest proved cluster of 9 | Sonnet 5.6 | 0.975 | 0.949 | 0.962 | 9.3 |
| Counterexample-guided | Sonnet 5.6 | 0.979 | 0.925 | 0.952 | 6.1 |

Over-specification is one minus the third column, and under-specification is one minus the fourth.

**Axiom's row is not a quality ranking.** Axiom models one client, so rejecting other legal behaviors is its purpose. The 0.991 rejection rate is the relevant number: outside
the documented and listed deviations, the modeled client stays within the reference.

**The loop's advantage is not established.** With Haiku it beat direct translation by 0.009 (0.000 to 0.018), but it used six times the calls and lost on the development domains
(0.931 against 0.958). With Sonnet it was 0.010 below direct translation. The intervals resample 12 domains and are not adjusted for the many comparisons.

A second judge (Opus 5.6) labeled 265 sampled settled points from the RFC alone and agreed with the reference on 252 (95%). On the agreed held-out points, the loop scores 0.931 against
0.923 for majority voting with Haiku, and both score 1.000 with Sonnet. The judge is a related model, so this is not independent human evidence.

### Ablations (Haiku, held-out)

| Change to the loop | Balanced accuracy | Loop minus variant (95% interval) |
| --- | --- | --- |
| None | 0.894 | |
| One candidate instead of five | 0.894 | 0.000 (-0.006 to 0.004) |
| Random points instead of distinguishing witnesses, no use of clusters to pick them | 0.898 | -0.004 (-0.013 to 0.003) |
| No counterexamples: largest cluster of 5 | 0.889 | +0.006 (-0.003 to 0.015) |
| No quotation check | 0.894 | 0.000: the check never fired |
| Primary sections only, no cross-references | 0.791 | +0.103 (0.048 to 0.159) |

The quotation check rejected none of the 329 judgments in the full loop, so its ablation says nothing about its value elsewhere.

### Why the loop does not help

- **Distinguishing witnesses are the hard points.** The loop's own judgments agree with the reference on 64% of the settled witnesses it selects (138 of 214) and on 89% of random points
  (715 of 806). Judge and generator are the same model, so the judge is weakest exactly where the candidates disagree.
- **Shared readings are invisible.** The 754 contested points fall mostly into two questions: may a client abort on a valid message, and which alert is allowed when two errors coincide?
  Candidates agree with each other there, so no witness exists. The cause may be a common translation error or a mistake in our reference. Nine of the second judge's thirteen
  objections concern the same two questions.
- **Little room was left.** Seven of the 12 held-out domains score 1.0 with a single Sonnet translation.

Equivalence checking itself worked. Of 454 comparisons between Haiku candidates, Lean proved 225 equivalent and 183 different, and 46 stayed unknown. All unknowns are in the two domains of
unbounded lists, where agreement on the sample was not accepted as equivalence. Clustering did not choose better than voting.

## Limits

- **Reference.** One agent wrote it, not blind to Axiom, with no human review. `data/human_review.csv` is ready for that review.
- **Coverage.** A model judged that the domains can decide 107 of 1020 client requirements (10%), and 75 of 237 at MUST level (32%). Certificate validation, the key schedule, PSK, and 0-RTT
  have no domain. Coverage says that a check exists, not that the model is faithful there.
- **Domains.** They are small abstractions chosen by the agent. Bridge code maps them to concrete messages and could itself be wrong. ClientCertificate is transcribed, and the check order in SignatureCheck was read from source.
- **Classification.** The classes in `assumptions.csv` and `static_classification.csv` are model-judged. Only the 15 findings were reviewed further, by the agent.
- **Documentation.** "Undocumented" means not found in the pinned TLS comments, the technical report, or cases A-I. We did not ask Axiom or search issues and other files.
- **Sampling.** The CLI exposes no temperature or seed. There are three replicates with Haiku and one with Sonnet.
- **Manual effort.** No human review time was spent, and the agent's own reading and token use were not measured.

## Next steps

1. Have a person label `data/human_review.csv`, starting with the two contested questions.
2. Ask Axiom whether U1 and U2 are intended, and offer the patch.
3. Use a stronger or different model as the judge, and compare candidates with an independent formalization to expose shared readings.
4. Add domains for certificate paths, tickets, and PSK, where coverage is lowest.
5. Run the refined client through a complete handshake with a test server.
