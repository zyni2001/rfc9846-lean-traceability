# RFC 9846 and the Lean TLS client

Which constraints come from the standard, and which ones come from the OpenSSL client's configuration, environment, or modeling scope? An executable client can choose one policy. A general specification can represent several.

- [RFC 9846](https://www.rfc-editor.org/rfc/rfc9846.html)
- [Axiom's Lean model at the reviewed revision](https://github.com/AxiomMath/lean-openssl/tree/a539d749c64cc7b23d894fa443c4c766e073c321/spec)
- [Project scope](https://axiommath.ai/research/technical-report-openssl/)

Start with [REVIEW.md](REVIEW.md) for cases A–G. [FOLLOWUP.md](FOLLOWUP.md) documents two additional client profile restrictions, the follow-up clause review, and the BWRC Lean check. The code and tables trace requirements to candidate source locations. A match does not establish conformance. A missing match does not establish an omission.

[experiments/assumption_refinement](experiments/assumption_refinement/) extracts requirements from the full RFC, searches the Lean model for undocumented assumptions, refines its configuration, and compares autoformalization methods. Its [report](experiments/assumption_refinement/REPORT.md) lists the results and their limits.

[experiments/two_direction_audit](experiments/two_direction_audit/) checks the model again with two other agents, from the RFC to the Lean and from the Lean to the RFC. Its [summary](experiments/two_direction_audit/SUMMARY.md) corrects some of the earlier findings.

## Reproduce the index

With Python 3.10 or later, run `python3 trace.py /path/to/lean-openssl /path/to/rfc9846.txt` from this repository. Use the pinned revision above and the [plain-text RFC](https://www.rfc-editor.org/rfc/rfc9846.txt). The script reads local files only. Run `python3 test_trace.py` to check the output. The manifest records Git blob hashes. The repository does not redistribute the RFC text.

The scan follows Spec.lean and its tls.* imports. Inspecting proof dependencies requires the upstream Lean 4.35.0 toolchain and Lake dependencies. The follow-up used Lean 4.35.0 to check the two local declarations in `Profile.lean`.
