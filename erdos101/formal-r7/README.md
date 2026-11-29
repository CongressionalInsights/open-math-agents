# Erdős 101 and the oblique four-point-line step

The [candidate reduction](Erdos101.erdos_101.R7.H2.R2.H2.R2.lean) proves a conditional statement about the canonical four-direction step of Erdős 101. It leaves two hypotheses open.

1. For one prescribed ordered cross-ratio, four-point lines in any no-five-collinear set have density tending to zero, uniformly in the ratio.
2. In a hypothetical dense canonical configuration, enough carriers have a common cross-ratio on the lists of two of their marks. The lists have only linearly many entries in total.

Two distinct marks determine a carrier. This bounds the number of carriers of a listed shape by the square of the number of marks listing it. Summing the resulting inequalities forces a single shape to occur on quadratically many carriers, contradicting the first hypothesis. The Lean files give the [finite count](ListCapture.lean), its [geometric statement](ShapeCapture.lean), and the [specialization to the project's real plane](PlaneCapture.lean).

The official upstream checker accepted the second-slot file with Lean 4.33.1, including the statement guard and axiom audit. The audit reported only `propext`, `Classical.choice`, and `Quot.sound`. The exact one-file submission is on the fork. To reproduce the check, place the candidate in the upstream checkout’s `reductions/` directory and run `bash tools/check.sh reductions/Erdos101.erdos_101.R7.H2.R2.H2.R2.lean` against the pinned formal-conjectures checkout. [Checker record](OfficialCheck.json) · [Exact submission](https://github.com/CongressionalInsights/open-math-agents/commit/f8839a2c3f564de4c1c33bb1316e26d7f9131e42) · [Upstream target](https://github.com/lefttosolve2/open-math-agents/blob/4ef8a913fa03b911418e82c040f01d6956d630db/reductions/Erdos101.erdos_101.R7.H2.R2.lean)

For every real cross-ratio except 0 and 1 there are examples with at least $n^{2-\varepsilon}$ four-point lines of that shape for any fixed $\varepsilon>0$ and arbitrarily large $n$. We prove sparsity when one marking pole lies on a prescribed line, and when both poles lie on a curve of bounded degree. For a nonsingular conic the sharper bound is $n$. The individual notes identify their paper arguments and Lean-checked statements. [Construction](PrescribedShapes.md) · [Pole lines and conics](FixedPoles.md) · [Poles on a bounded-degree curve](AlgebraicPoles.md)

A monodromy and incidence argument improves the general two-pole estimate to $O_d(n^{4/3})$. It also gives this bound when two of the actual four marks are on the curve and the ordered cross-ratio is prescribed. [Two points on a curve](TwoCurveMarks.md)
