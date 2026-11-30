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

## Skew anchor follow-up

With the same pins and audit command, all four declarations below passed local kernel replay. Their transitive axiom sets are exactly `propext`, `Classical.choice`, and `Quot.sound`. [Exact per-declaration record](skew-verification.json) · [Source](SkewRuling.lean)

| Lean theorem | File | Verification | Upstream slot |
|---|---|---|---|
| `SkewRuling.kernel_det` | SkewRuling.lean | Kernel and axiom audit passed | No exact match found |
| `SkewRuling.proportional_of_dvd` | SkewRuling.lean | Kernel and axiom audit passed | No exact match found |
| `SkewRuling.det_nonzero` | SkewRuling.lean | Kernel and axiom audit passed | No exact match found |
| `SkewRuling.dual_component_budget` | SkewRuling.lean | Kernel and axiom audit passed | No exact match found |

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/skew-replay.json SkewRuling
cmp skew-verification.json /tmp/skew-replay.json
python3 check_skew_ruling.py
```

At the follow-up check main was `c51e4920f3bc7c128a56c79ef3eb9e949a95e5da`. Both canonical desk solution fields were empty. Green 69 had zero registered children, and the Erdős 101 record listed 1,332 descendants. The finite-pivot parent PR was open, and the exact staged child was absent from the desk and the PR title search. The official checker separately rejected the research path at its target-name lint. No official proof receipt was issued. The classification of transversals, projective degree estimates, application of the orchard theorems and the global carrier count are paper arguments. [Skew anchor results](SkewRuling.md)

## Combining degree-six loci

| Lean theorem | Source | Kernel and axiom record | Exact upstream slot |
|---|---|---|---|
| `LocusCompression.repeated_component_pool` | [LocusCompression.lean](LocusCompression.lean) | [Passed](compression-verification.json) | No match found |
| `LocusCompression.ranked_completion_pool` | [LocusCompression.lean](LocusCompression.lean) | [Passed](compression-verification.json) | No match found |

Both finite pooling inequalities passed the same pinned audit with exactly the three permitted axioms. They take the geometric incidence bounds as hypotheses. The geometric and asymptotic deductions, including the earlier off-curve secant input for the four-line result, are paper arguments. The finite class example has an exact integer enumeration. [Compression proofs](LocusCompression.md)

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/compression-replay.json LocusCompression
cmp compression-verification.json /tmp/compression-replay.json
python3 check_component_counts.py
```

The status check at main `ff451ca77b7a1ae59d3a491bdf49584a9507fed7` found empty solution fields on both canonical problems, zero Green 69 children and 1,332 Erdős 101 descendant steps. The chart child was absent from the direct lookup and the parent PR remained unmerged. The project submission checker rejected the research file at its target-name lint. Neither counting lemma has an upstream submission receipt.

## Original carriers and repeated anchor witnesses

| Lean theorem | File | Verification | Exact upstream slot |
|---|---|---|---|
| `CarrierWitness.equal_speed_triangle` | [CarrierWitness.lean](CarrierWitness.lean) | [Kernel and axiom record](witness-verification.json) | No match found |
| `CarrierWitness.simultaneous_core` | [CarrierWitness.lean](CarrierWitness.lean) | [Kernel and axiom record](witness-verification.json) | No match found |
| `CarrierWitness.shared_mark_second_factor` | [CarrierWitness.lean](CarrierWitness.lean) | [Kernel and axiom record](witness-verification.json) | No match found |

The same pinned compiler, kernel replay and project axiom audit were used with zero skipped declarations. The geometry, graph removal, sampling and asymptotic extraction are paper arguments. The finite real examples and the 24 tag-matrix determinants are checked separately with exact arithmetic. [Proof and scope](CarrierWitness.md)

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/witness-replay.json CarrierWitness
cmp witness-verification.json /tmp/witness-replay.json
python3 check_carrier_witness.py
```

At main `991ce46c5f24214e16dab723a8a9133d83dd575e`, both canonical solution fields were empty. The Green 69 root listed no children and Erdős 101 listed 1,332 descendants. The staged chart's parent was open and its child was absent from the direct lookup. The three supporting declarations have no upstream submission receipt.

## Common returning pivots

The exact double count and its consequence for a fixed pair of pivots passed the pinned Lean compiler, kernel replay and axiom audit. Graph removal, geometric extraction and the incidence estimate are paper arguments. The finite planar controls use exact integers. [Two declarations](OccupiedCells.lean) · [Kernel and axiom record](cell-verification.json) · [Proof and scope](OccupiedCells.md)

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/cell-replay.json OccupiedCells
cmp cell-verification.json /tmp/cell-replay.json
python3 check_occupied_cells.py
```

The project checker rejects the research filename at its submission-target check. Both root solution fields were empty, Erdős 101 listed 1,336 descendant steps, Green 69 listed none, and the staged chart child returned HTTP 404. These two declarations are fork research results.

## Shared leaves in trees of original rich lines

The arbitrary-depth overlap charge passed the pinned Lean kernel and axiom audit with no skipped declarations. The tree count, second moment, geometric padding and asymptotic statements are paper arguments. Independent exact programs check the finite controls. [Formal overlap inequality](WitnessTrees.lean) · [Kernel receipt](tree-verification.json) · [Counting proof](WitnessTrees.md) · [Elimination test](SplitPivotTest.md)

```sh
python3 audit_support.py "$FC" "$CHECKER" /tmp/tree-replay.json WitnessTrees
cmp tree-verification.json /tmp/tree-replay.json
python3 check_witness_trees.py
python3 check_split_pivots.py
```

Both canonical root solution fields remained empty. The merged small-seed reduction's first child is solved and its geometric child is open. The separate staged chart parent (#102196) was open and its proposed child returned HTTP 404. The project checker rejected the research file at its submission-target filename check; its pinned research replay passed.

## Real two-round layers and seed-coordinate dependence

The new results are paper proofs. The finite tag projection and six-seed specialization are independently reproducible with integer arithmetic. No new Lean declaration or upstream proof is claimed. [Construction](TwoRoundLayers.md) · [Dependence argument](SeedDependence.md)

```sh
python3 check_two_round_layers.py
python3 check_six_seed_crossings.py
```

## Redundant real seed pools

The disjoint-pool extraction, rank argument and asymptotic controls are paper results. The exact programs check the point and join Jacobian ranks, enumerate the two tower projections before and after the deformation, and verify the two-color seed gadget. No new Lean declaration is claimed. [Rank proof](DisjointPools.md) · [Construction](RedundantLayers.md)

```sh
python3 check_pool_rank.py
python3 check_redundant_layers.py
```

The Green 69 example uses exact integer label sums on the real cusp, including distinctness of the witnesses at both rounds. [Fixed-density proof](CubicPools.md) · [Reconstruction check](check_cubic_pools.py)

## Full original-line motions

Three Lean declarations replay under the pinned kernel with the recorded axioms. They cover the affine multiplier identity, two cusp normal-velocity identities, and strict dimension gain under restriction. The global repair bound, period description, and augmentation are paper proofs. Exact rational and modular ranks and exhaustive finite line counts check the examples. [Lean source](FullLineMotions.lean) · [Axiom record](motion-verification.json) · [Results](FullLineMotions.md) · [Repair proof](MotionRepair.md)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/motion-replay.json FullLineMotions
cmp motion-verification.json /tmp/motion-replay.json
python3 check_full_line_rank.py
python3 check_motion_ladder.py
~~~

## Expansion and varying carrier spacings

The cut and pruning estimates, expanding construction, uniform polynomial bound and chart interpretation are written proofs. The pinned Lean kernel checked four identities concerning cubics on a parametrized line, a repeated-factor discriminant, the interpolated squared norm and distinct spacing exponents. The finite diagnostic counts all original carriers in a three-ray example in each cap, computes the base cut constant exactly, and checks the effect of changing the scalar chart. [Proof](ExpandingCharts.md) · [Cut estimates](ExpandingBlocks.md) · [Lean](ChartRestrictions.lean) · [Axiom record](chart-motion-verification.json)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/chart-motion-replay.json ChartRestrictions
cmp chart-motion-verification.json /tmp/chart-motion-replay.json
python3 check_expanding_shapes.py
~~~

At the status check both root solutions were empty, registered Erdős 101 child R3.H2 was open, and the chart child proposed in PR #102196 returned HTTP 404. PR #34206 was merged and #102196 was open. These four Lean lemmas have no registered submission slot.

## Independent witnesses and dual incidence rules

Four research declarations passed the pinned kernel and axiom check. They concern the residual-root equation, descent to an original mark after the coordinate change, the polar derivative quotient, and the second-moment bound for two different mates. The witness extraction, conic geometry, dual resultant bound, and asymptotic conclusions are paper proofs. The finite program enumerates all four-point carriers of its examples and checks true triple-line completions on the cusp. [Lean source](WitnessElimination.lean) · [Receipt](witness-fiber-verification.json) · [Witness note](IndependentWitnesses.md) · [Dual incidence note](CarrierSelectors.md)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/witness-fiber-replay.json WitnessElimination
cmp witness-fiber-verification.json /tmp/witness-fiber-replay.json
python3 check_witness_fibers.py
~~~

Both root solution fields were empty at the upstream check. The registered R3.H2 geometric child was open, and the unmerged chart parent PR #102196's proposed child returned HTTP 404. These are fork research results.

## Rich-node Taylor forms and the generic-pole test

Four supporting declarations cover the local Taylor coefficient, determinant divisibility after extracting column factors, the degree-loss threshold, and the cusp reciprocal identity. The generic-pole rigidity theorem, squarefreeness and menu bounds are written proofs. The exact finite diagnostic checks a cubic, a four-point control and a resultant with a three-degree specialization loss. [Lean](JetTrace.lean) · [Axiom receipt](jet-verification.json) · [Jet proof](LocalTaylorForms.md) · [Incidence proof](GenericPoleTrace.md)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/jet-replay.json JetTrace
cmp jet-verification.json /tmp/jet-replay.json
python3 check_jet_trace.py
~~~

The two root solution fields were empty, R3.H2 was open, and the unmerged chart parent's proposed child had no registered record at the status check. The four declarations are research lemmas on the fork.

## Changing the denominator and pairing original carriers

The four Lean declarations prove the four-root implication, the nodal chord transformation, its curvature identity and the residual assignment inequality. The exact rational diagnostic tests a graph denominator on 60 true triple carriers, then compares all 41 triple carriers of two 19-mark configurations. The asymptotic subfamily obstruction, the rational and surface correspondence theorems, and their consequences have written proofs. [Lean source](PairedCarriers.lean) · [Axiom receipt](paired-carrier-verification.json) · [Denominator proof](DenominatorTrial.md) · [Correspondence proof](PairedCarriers.md)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/paired-transfer-replay.json PairedCarriers
cmp paired-carrier-verification.json /tmp/paired-transfer-replay.json
python3 check_paired_carriers.py
~~~

Both root solution fields were empty at the registry check. Registered child R3.H2 was open. The proposed child of PR #102196 returned HTTP 404 and its parent PR was open. These supporting declarations have no matching registered submission here.

## A forbidden chronological order on original wires

The normalized straight-line crossing equations, their signed comparison, the implication excluding a strict three-cycle, and the line identities forcing the third reciprocal joining wire through the intersection of the first two are Lean theorems. The projective-chart construction for all sizes and the count of four-cycles under positive density are written proofs. The exact finite checker tests all pairs, contiguity and full reversal in each sweep. It also checks that the straight control and its forbidden reordering have identical unordered incidence sets. A second positive-density allowable construction is checked for an incidence-only obstruction at occupied fourfold vertices. [Order proof](SweepOrder.md) · [Lean source](SweepOrder.lean) · [Axiom receipt](sweep-order-verification.json)

~~~sh
python3 audit_support.py --replay-only "$FC" "$CHECKER" /tmp/sweep-order-replay.json SweepOrder
cmp sweep-order-verification.json /tmp/sweep-order-replay.json
python3 check_sweep_order.py
~~~

At verification, neither root had a recorded solution, R3.H2 remained open and the chart child proposed in PR #102196 returned HTTP 404. The sweep theorem uses its own declarations on the research fork.
