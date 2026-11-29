# Verification and upstream targets

The six original declarations are from the signed [34881c15 source commit](https://github.com/CongressionalInsights/open-math-agents/commit/34881c15ebeeb8d69c8a0e54cf7aaa950dd8da0f). The five two-mark declarations support the [pooled estimate](PairFibers.md). Each row below passed compilation, kernel replay with `leanchecker`, and the project's axiom audit with no declarations skipped. The linked JSON records the exact source digest and axioms for each theorem. The full geometric and asymptotic arguments are paper proofs.

| Lean theorem | Source | Local replay and axiom record | Exact registered upstream step found |
|---|---|---|---|
| `PencilLinks.pencil_link` | [PencilLinks.lean](PencilLinks.lean) | [Passed](verification.json) | None |
| `PencilLinks.separator` | [PencilLinks.lean](PencilLinks.lean) | [Passed](verification.json) | None |
| `PencilLinks.shared_base` | [PencilLinks.lean](PencilLinks.lean) | [Passed](verification.json) | None |
| `PencilLinks.two_force_third` | [PencilLinks.lean](PencilLinks.lean) | [Passed](verification.json) | None |
| `PencilLinks.four_seeds` | [PencilLinks.lean](PencilLinks.lean) | [Passed](verification.json) | None |
| `GridCore.small_missing_has_leaf` | [GridCore.lean](GridCore.lean) | [Passed](verification.json) | None |
| `PairFibers.same_member` | [PairFibers.lean](PairFibers.lean) | [Passed](pair-verification.json) | None |
| `PairFibers.same_fiber` | [PairFibers.lean](PairFibers.lean) | [Passed](pair-verification.json) | None |
| `PairFibers.bounded_fiber_budget` | [PairFibers.lean](PairFibers.lean) | [Passed](pair-verification.json) | None |
| `PairFibers.exception_pairs` | [PairFibers.lean](PairFibers.lean) | [Passed](pair-verification.json) | None |
| `PairFibers.four_anchor_votes` | [PairFibers.lean](PairFibers.lean) | [Passed](pair-verification.json) | None |

## Reproduce the local checks

Use formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its built Mathlib and pinned Lean 4.33.1. Use the open-math-agents checker at `57db9ac85b6fde6a862ebe2989c6d8664dd6571d`. Set FC and CHECKER to the respective checkout paths. Run from this directory with the pinned toolchain's lake available.

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/grid-replay.json PencilLinks GridCore
cmp verification.json /tmp/grid-replay.json
python3 audit_support.py "$FC" "$CHECKER" /tmp/pair-replay.json PairFibers
cmp pair-verification.json /tmp/pair-replay.json
python3 check_pair_fibers.py
```

The coordinate check uses SymPy and exact rational arithmetic. The modular replay takes the transitive axiom list from the pinned project's `#oma_axioms` command. All recorded lists are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The official submission checker `tools/check.sh` was separately run on all three research paths. Its structural lint rejects each path before elaboration because the submission must be named for a registered target. These research modules have no upstream proof receipt. [Checker source](https://github.com/lefttosolve2/open-math-agents/tree/57db9ac85b6fde6a862ebe2989c6d8664dd6571d/tools)

## Target lookup on November 29, 2026

At the check against main `0e386e2c06dfc7c3efde74615c6fba3ae4fb39f6`, both root problems had empty solution fields. The Green 69 desk record had zero registered steps. The Erdős 101 desk record had 1,332 descendant step entries. No exact statement matching any of the eleven declarations was identified. [Green 69 desk](https://lefttosolve.com/api/problems/Green69.green_69) · [Erdős 101 desk](https://lefttosolve.com/api/problems/Erdos101.erdos_101)

The separate staged chart corresponds to `Erdos101.erdos_101.R7.H2.R2.H2.R2.H1.R2.H1`. Its fork checker accepted it with the proposed parent reduction present. The parent PR was still open, the child ID was absent from the desk, and an exact-child PR search found no submission. The staged child stays on its existing branch until its parent lands and the step becomes available. [Staged commit](https://github.com/CongressionalInsights/open-math-agents/commit/4ddf4bf1149ff94d1b4e86d69e396dc5f2bc37eb) · [Chart checker run](https://github.com/CongressionalInsights/open-math-agents/actions/runs/46308667020) · [Parent PR #102196](https://github.com/lefttosolve2/open-math-agents/pull/102196)
