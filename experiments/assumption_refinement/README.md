# Counterexample-guided assumption refinement

An experiment on the semantic faithfulness of a formalized RFC. The case study is Axiom's Lean 4 model of the OpenSSL TLS 1.3 client
([lean-openssl at `a539d74`](https://github.com/AxiomMath/lean-openssl/tree/a539d749c64cc7b23d894fa443c4c766e073c321)) and
[RFC 9846](https://www.rfc-editor.org/rfc/rfc9846.html). Results and limitations are in [REPORT.md](REPORT.md).

Axiom's model targets one OpenSSL configuration on purpose. A restriction listed here is not a defect report about Axiom or OpenSSL.

## Pipeline

| Stage | Module | Output |
| --- | --- | --- |
| A. Requirement extraction | `refine/stage_a.py` | `results/requirements.json`, `coverage_ledger.csv` |
| B. Lean constraints and traceability | `lean/Extract.lean`, `refine/stage_b.py` | `static_constraints.csv`, `traceability.csv` |
| Shared domains, reference, executed model | `refine/domains.py`, `lean/Reference.lean`, `lean/AxiomBridge.lean`, `refine/bridge.py` | `semantic_tables.json` |
| Second judge | `refine/review.py` | `reference_review.json`, `data/human_review.csv` |
| C. Candidate formalizations | `refine/candidates.py`, `refine/stage_c.py` | `candidates_*.json` |
| D. Equivalence checking | `refine/equivalence.py` | `lean/equivalence/`, comparison records in `methods_*.json` |
| E. Counterexample-guided loop, baselines, ablations | `refine/aggregate.py`, `refine/experiment.py` | `methods_*.json` |
| Assumption discovery | `refine/discover.py`, `refine/recheck.py` | `discovery.json` |
| F. Classification and findings | `refine/classify.py`, `refine/findings.py`, `lean/Findings.lean` | `assumptions.csv`, `findings.csv`, `witnesses.csv` |
| F. Policies and refined client | `lean/Profiles.lean`, `lean/patches/`, `lean/refined/`, `refine/preserve.py` | `profiles.json`, `refinement.json` |
| Evaluation | `refine/evaluate.py`, `refine/coverage.py` | `comparison.csv`, `paired_differences.csv`, `scores.csv`, `llm_cost.csv` |

All files under `results/` are generated. Lean output is in `logs/`.

## Evidence labels

- **Kernel-checked**: a Lean theorem without `sorry` or `native_decide`.
- **Executed**: Axiom's own functions ran on concrete inputs. This is a test, not a proof.
- **Model-judged**: decided by a language model. Quotations are checked mechanically against the source text.
- **Agent-reviewed**: read and decided by the research agent (Claude), which also wrote the reference relations.
- **Human-reviewed**: nothing yet. `data/human_review.csv` holds the sampled points with empty label columns.

## Reproduce

Requirements: Python 3.11 or later (standard library only), a built checkout of the pinned Axiom revision with Lean 4.35.0, and a local copy
of the RFC text. Paths, models, budgets, and the seed are in `config/default.json`; `AXIOM_CHECKOUT` and `RFC_PATH` override the two paths.
In the Axiom checkout, run `lake build TlsSpec Spec` once in `spec/`.

```sh
./run_all.sh                             # replay the recorded model replies; no network access
REFINE_BACKEND=claude-cli ./run_all.sh   # call the models for anything not in data/llm_cache
```

The replay needs the same RFC text, technical report text, and prompts, because they are part of each cache key. The technical report is not
redistributed; `report_path` names a plain-text copy of
[the published page](https://axiommath.ai/research/technical-report-openssl/). The CLI backend exposes no temperature or seed, so new calls
will not repeat the recorded replies.

To rebuild the refined client, copy the pinned checkout, apply the patch, and name the copy:

```sh
cp -a "$AXIOM_CHECKOUT" /tmp/refined && git -C /tmp/refined apply "$PWD/lean/patches/refined_client.patch"
REFINED_CHECKOUT=/tmp/refined ./run_all.sh
```

Tests: `python3 -m unittest discover -s tests`.

LLM-written Lean runs at elaboration time. `refine/candidates.py` refuses code with commands, imports, `IO`, macros, axioms, or `sorry`
before it reaches Lean. That filter is a precaution, not a sandbox.
