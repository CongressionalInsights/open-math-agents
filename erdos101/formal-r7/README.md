# Erdős 101 and the oblique four-point-line step

The [candidate reduction](Erdos101.erdos_101.R7.H2.R2.H2.R1.lean) proves a conditional statement about the canonical four-direction step of Erdős 101. It leaves two hypotheses open.

1. For one prescribed ordered cross-ratio, four-point lines in any no-five-collinear set have density tending to zero, uniformly in the ratio.
2. In a hypothetical dense canonical configuration, enough carriers have a common cross-ratio on the lists of two of their marks. The lists have only linearly many entries in total.

Two distinct marks determine a carrier. This bounds the number of carriers of a listed shape by the square of the number of marks listing it. Summing the resulting inequalities forces a single shape to occur on quadratically many carriers, contradicting the first hypothesis. The Lean files give the [finite count](ListCapture.lean), its [geometric statement](ShapeCapture.lean), and the [specialization to the project's real plane](PlaneCapture.lean).

The real-plane specialization and the candidate theorem body have been kernel-checked with Lean 4.33.1. For the latter check the source included the exact upstream target definition and its two-point line lemma, with the pinned geometry import. Both axiom reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The full project check imports the entire upstream reduction chain. To reproduce it, put the candidate in the upstream checkout's `reductions/` directory and run `bash tools/check.sh reductions/Erdos101.erdos_101.R7.H2.R2.H2.R1.lean` with the pinned formal-conjectures checkout configured. [Upstream target](https://github.com/lefttosolve2/open-math-agents/blob/cc7228c032eebe798f755aa64fd132fbbe37cb6a/reductions/Erdos101.erdos_101.R7.H2.R2.lean)

For every real cross-ratio except 0 and 1 there are examples with at least $n^{2-\varepsilon}$ four-point lines of that shape for any fixed $\varepsilon>0$ and arbitrarily large $n$. We prove sparsity when one marking pole lies on a prescribed line, and when both poles lie on a curve of bounded degree. For a nonsingular conic the sharper bound is $n$. The individual notes identify their paper arguments and Lean-checked statements. [Construction](PrescribedShapes.md) · [Pole lines and conics](FixedPoles.md) · [Poles on a bounded-degree curve](AlgebraicPoles.md)

A monodromy and incidence argument improves the general two-pole estimate to $O_d(n^{4/3})$. It also gives this bound when two of the actual four marks are on the curve and the ordered cross-ratio is prescribed. [Two points on a curve](TwoCurveMarks.md)
