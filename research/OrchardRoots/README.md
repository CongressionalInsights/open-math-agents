# Four-point lines and Green's cubic problem

This directory contains Lean lemmas for [Erdős 101](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean) and [Green 69](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean). Both original questions remain open in these files.

## A sufficient pair of geometric claims

[From the R5 count to disjoint families of joins](Energy.md) gives the quantitative argument, with links to the Lean statements. [Joint](Joint.lean) proves that the two original questions together are equivalent to the aligned-joins hypothesis of [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977) and the low-energy hypothesis R5.H4. Both hypotheses still require proofs.

[Green](Green.lean) is a copy of the submitted reduction. [Cube](Cube.lean), [Transfer](Transfer.lean) and [Family](Family.lean) prove the disjointness and counting estimates. [High](High.lean) proves that the aligned-joins hypothesis alone would settle R5.H3.

## Other verified results

- [Roots](Roots.lean) proves `OrchardRoots.green_implies_erdos` for the two statements in Formal Conjectures. It suffices to prove the weaker `BoundedCapture 4` of [RootTransfer](RootTransfer.lean). The degree may depend on the density, and the conclusion need only hold for sufficiently large sets.
- [FewSecants](FewSecants.lean) proves `OrchardRoots.Secants.few_secants`. Fix a degree bound and a positive ε. In any sufficiently large set of n real plane points with no five collinear, fewer than εn² four-point lines have at least two of their four points on a given nonzero curve of that degree or lower. The size threshold is uniform over the curve. [TwoMarks](TwoMarks.lean) spells out the remaining capture hypothesis.
- [Both](Both.lean) proves that Green 69 is equivalent to the conjunction of the high and low energy cases in Green reduction R5. Proving those two cases would settle both questions.
- [Pattern](Pattern.lean) counts triples of positions within a key. A sufficiently large sum of binomial coefficients forces a common triple at many keys, with unique original records at each position. [Positions](Positions.lean), [Triples](Triples.lean) and [IntervalCount](IntervalCount.lean) give related counting lemmas. The hypothesis on the sum still needs a geometric proof.
- [Frame](Frame.lean), [Moments3](Moments3.lean), [Ordered](Ordered.lean), [FourCells](FourCells.lean) and [Polar](Polar.lean) give identities and inequalities for configurations of points and directions. [AnchorBudget](AnchorBudget.lean) and [CutBudget](CutBudget.lean) track counts through refinements. [ConvexReduction](ConvexReduction.lean) is conditional on its stated hypotheses.

## Reproduce the checks

The base repository is [open-math-agents at 2f52d55](https://github.com/lefttosolve2/open-math-agents/tree/2f52d550c3075b4e38624fc69d743235682d3ccf). Use Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Build the two Formal Conjectures modules in that checkout first. Run the following here with absolute paths.

```bash
FC_ROOT=/path/to/formal-conjectures LEAN_BIN=/path/to/lean/bin ./verify.sh
```

[prepare.py](prepare.py) verifies the Git blob IDs of nine files already in the repository. To import several solutions into the same environment it renames each shared `OMA.solution` declaration in a temporary copy. The script leaves the original sources untouched. [verify.sh](verify.sh) compiles the nine staged modules and twenty-three local modules in a fresh directory, runs `leanchecker` on each, and prints the axiom dependencies of selected theorems. Local modules compile with warnings treated as errors.

The proofs use [Green R1](../../reductions/Green69.green_69.R1.lean) by @LordMike and [its case k ≤ 2](../../proofs/Green69.green_69.R1.H1.lean). They build on the Erdős reductions and external secant argument by @ubuwaits, the all-four estimate and Green R5 reduction by @julianibarz, and the first two R5 steps by @leandromusser. See [Erdős R1](../../reductions/Erdos101.erdos_101.R1.lean), [Erdős R1.H2](../../proofs/Erdos101.erdos_101.R1.H2.lean), and [Green R5](../../reductions/Green69.green_69.R5.lean) for the upstream statements.
