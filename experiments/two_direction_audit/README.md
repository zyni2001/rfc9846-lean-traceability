# Two-direction audit by Codex and Grok

Two independent agents compared the pinned Lean client with RFC 9846, from the RFC to the Lean and from the Lean to the RFC. Start with [SUMMARY.md](SUMMARY.md). [combined.csv](combined.csv) lists every finding, including the ones withdrawn from [the first round](../assumption_refinement/REPORT.md).

- `PROMPT.md`: the task that both agents received.
- `codex/`, `grok/`: their answers per requirement (`A.csv`) and per constraint (`B.csv`), merged issues, refuted claims, reports, and Lean checks. These are unreviewed model output. The only edit turns local links in the Codex report into permalinks.
- `lean/`: the checks written for the summary (`Verify.lean`) and for the later revision (`More.lean`, `MinHello.lean`).

The user started both agents interactively, so model versions, sampling settings, and cost were not recorded.

To repeat the audit, run `python3 prepare.py FOLDER`, give an agent `PROMPT.md`, and run `python3 check.py out/NAME` in that folder. To rerun a Lean file, use `AXIOM=/path/to/lean-openssl ./run_lean.sh FILE.lean` with a built checkout.
