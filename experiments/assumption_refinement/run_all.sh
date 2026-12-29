#!/usr/bin/env bash
# Reproduce the experiment. By default every LLM reply comes from data/llm_cache and no network access is needed.
#   ./run_all.sh                          replay the recorded replies, rerun all Lean checks and the evaluation
#   REFINE_BACKEND=claude-cli ./run_all.sh   call the models for replies that are not cached (costs money)
#   REFINED_CHECKOUT=<dir> ./run_all.sh   also rebuild the refined client; see README.md
set -euo pipefail
cd "$(dirname "$0")"
export REFINE_BACKEND="${REFINE_BACKEND:-replay}" PYTHONPATH=.
step() { echo "== $1"; python3 -m "refine.$1" "${@:2}"; }

step stage_a                      # requirements and full-RFC ledger
step stage_b                      # elaborated declarations, detectors, traceability
step bridge                       # shared domains, reference relations, executed Axiom model
step review                       # blind second judge, human review sheet
step stage_c                      # candidate pools
step experiment                   # equivalence checking, aggregation, counterexample-guided loop, ablations
step discover                     # blinded assumption discovery and documentation check
step recheck                      # whole-project documentation and validity check
step findings                     # Lean evidence for the surviving restrictions
step classify                     # provenance classes and semantic witnesses
step coverage                     # requirement coverage and recall on cases A-I
step profiles                     # model = reference restricted by policy, plus deviations
if [ -n "${REFINED_CHECKOUT:-}" ]; then step preserve; fi
step evaluate                     # comparison, ablations, paired differences, cost
python3 -m unittest discover -s tests
