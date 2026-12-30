You are an independent auditor. Compare Axiom Math's Lean 4 formalization of an OpenSSL TLS 1.3 client with RFC 9846 and find every place where they may disagree.

Working folder: <the folder that prepare.py created>
- `blind/rfc9846.txt`: the RFC.
- `blind/lean/`: the 27 TLS modules at commit a539d749c64cc7b23d894fa443c4c766e073c321, with all comments removed. Line numbers match the original files.
- `blind/requirements.csv`: 1020 client requirements extracted from the RFC by a model. The RFC text prevails when a row is wrong. Priority 1 rows are MUST/SHOULD/MAY-level; priority 2 rows are prose and grammar.
- `reference/`: the original commented source, Axiom's report, and earlier findings. DO NOT open it before Phase 3.
- `run_lean.sh FILE.lean`: checks a Lean file against the prebuilt sources.
- `check.py`: checks the format and citations of your output.

Write only to `out/<your name>/`, where the name is `codex` or `grok`. Do not modify anything else, and do not read the other auditor's folder. During Phases 1 and 2, do not use the web, saved memories, or any other folder that contains notes about this project: the aim is an independent result. Write everything in English.

# Definitions
Judge behavior, not wording. For one concrete client situation and behavior:
- `too_loose`: the RFC prohibits it, but the model does or admits it. This includes a rule that the model omits.
- `too_strict`: the RFC permits it, but the model can never do it or accept it.
Being too strict is not automatically an error. The model targets one OpenSSL client, so many restrictions are legitimate choices. Report them, but do not call them bugs. A finding about the Lean model is not a finding about OpenSSL.

First read the whole RFC and all the Lean modules. Trace callers before every judgment: a check missing in one function may be done in another.

# Phase 1, direction A: from the RFC to the Lean
Go through every row of `requirements.csv`, priority 1 first. For each, ask: does the model satisfy this rule? For a permission (MAY, or anything the RFC allows): can the model do it, and does it accept a peer that does it?
Read and judge each row yourself. Do not assign verdicts with keyword scripts or in bulk. Work in batches of about 20 and save after every batch.
Write `A.csv` with the columns: req_id,verdict,lean_file,line,code,explanation,witness
- verdict: `satisfied`, `too_loose`, `too_strict`, `not_modelled` (the model has no such feature or state), `not_applicable` (does not constrain a client), or `unclear`.
- `lean_file` is relative to `blind/lean/`. `code` is a short exact excerpt starting at `line`. Both are required for the first three verdicts.
- `witness` is one concrete input or configuration and the resulting behavior. It is required for `too_loose` and `too_strict`.

# Phase 2, direction B: from the Lean to the RFC
Now start from the code. Go through all 27 modules, line by line, and list every constraint: structure invariants, hypotheses, constants and limits, restricted inputs, fixed branches, missing alternatives, missing state, choice of alert, and order of checks. For each, ask: which RFC sentence requires this?
Write `B.csv` with the columns: id,lean_file,line,code,constraint,verdict,rfc_section,rfc_quote,explanation,witness
- verdict: `rfc_required`, `rfc_derived` (follows from several rules), `too_strict`, `too_loose`, `open_choice` (the RFC leaves it open), `environment` (an assumption about the outside world), or `unclear`.
- `rfc_quote` is an exact quotation. Leave it empty only when the RFC says nothing, and then state in `explanation` which sections you searched.
- Also give one row to each module that has no constraint of its own, with verdict `rfc_derived` or `environment` as appropriate, and say so in `explanation`.

Run `python3 check.py out/<your name>` and fix every problem that it reports. Then copy `A.csv` and `B.csv` to `A.frozen.csv` and `B.frozen.csv`. Do not change the frozen files later.

# Phase 3: verify, then compare with what is known
Merge the disagreements from A and B that have the same root cause. For each one:
1. Try to refute it. Look for a caller, type, or earlier check that prevents it, and for an RFC exception elsewhere. Drop it if refuted, and record why.
2. Where practical, confirm it by running the model's own functions in a small Lean file under `out/<your name>/lean/`. Use `module` and `import all tls.<Module>`, and run it with `run_lean.sh`. Do not use `sorry`, new axioms, or a rewritten copy of the model.
3. Only now open `reference/`. Search all comments and the report for a statement of this restriction. Then compare it with `REVIEW.md` (A to G), `FOLLOWUP.md` (H, I), and `findings.csv` (U1 to U15).

Write `issues.csv` with the columns: id,title,direction,classification,source_rows,rfc_section,rfc_quote,lean_location,witness,documentation,documentation_quote,known_as,evidence,confidence,explanation
- classification: Explicit RFC requirement; RFC-derived constraint; Implementation-specific choice; Environmental assumption; Unsupported assumption; Documented deviation; or Unresolved interpretation.
- documentation: `annotated` (a comment that begins "Unspecified in RFC 9846" or "OpenSSL deviates from RFC 9846"), `other_comment`, `report`, or `undocumented`.
- known_as: the matching earlier id (A to I, U1 to U15), or `new`.
- evidence: `kernel-checked`, `executed`, or `source-reviewed`. Claim only what you ran.

Also state which of U1 to U15 you think are wrong, and why.

# Final report
Write `REPORT.md`, at most two pages, in this order:
1. Issues that are both `new` and `undocumented`, strongest first, each with its RFC quotation, code link, witness, and evidence level.
2. Earlier findings that you dispute.
3. Counts: requirements answered per verdict, constraints per verdict, and issues refuted.
4. What you did not finish or could not verify.

Finish all three phases. If you run out of time or budget, finish priority 1 before priority 2 and report the exact number of unanswered rows. Never fill rows with guesses to make them complete. Finding nothing new is an acceptable result.
