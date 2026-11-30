# Forcing triangle products to equal one

A family of ordered triples records three marked points on each selected line. In an affine chart, write each original triple as \(z=a(x,z)x+b(y,z)y\), where \(a+b=1\), and give its base \(xy\) the weight \(d(x,y)=b(y,z)/a(x,z)\). All weights are nonzero. A *shadow triangle* \((x,y,z)\) is any triple whose three pairs occur in their respective positions on selected lines. Its gain is \(G=a(x,z)d(x,y)/b(y,z)\). Every original triple has gain one. Other shadow triangles can have different gains. [Original witness convention](OffWitnessFiber.md)

**Theorem.** Suppose the gains of all shadow triangles of a finite family \(U\) belong to one menu of size \(k\). There is a subfamily \(T\subseteq U\) with
\[
  |T|\ \ge\ \frac{|U|}{(2\cdot 8^k)^2}
\]
such that **every** shadow triangle of \(T\) has gain exactly one. The bound is uniform in the values on the menu. The theorem applies to signed real weights and arbitrary finite triple families satisfying the carrier identity. [Lean proof](GainThinning.lean) · [Verification receipt](gain-thinning-verification.json)

## How the colors force equality

For each positive menu value \(g\ne1\), use the scale \(s_g=4/\log g\). Color a side weight \(v\) by its sign and by the residues \(\lfloor s_g\log |v|\rfloor\bmod 8\) at the selected scales. Give each carrier the ordered pair of colors of its two side weights \(a,b\). The largest color class has the stated size.

Take a shadow triangle \((x,y,z)\) in that class. Choose a retained original triple \((x,y,w)\) on its base and write \(a_0=a(x,w)\), \(b_0=b(y,w)\). The base weight cancels to give
\[
   G=\frac{a(x,z)}{a_0}\frac{b_0}{b(y,z)}.
\]
Both quotients are positive. At any selected scale, the two \(a\)-weights have equal floor residues. Their scaled logarithms therefore differ from a multiple of eight by strictly less than one. The same holds for the two \(b\)-weights. Consequently \(s_g\log G\) is within strictly less than two of a multiple of eight. If \(G=g\ne1\), then \(s_g\log G=4\), a contradiction.

This also proves a weaker sufficient hypothesis for the fourth step of the upstream reduction. On a positive-density subfamily it suffices to find a bounded number of real scales such that, for each positive non-unit gain, at least one scaled logarithm is at distance at least two from \(8\mathbb Z\). A scale can exclude an entire interval of gain values. Lean checks the implication from this hypothesis to the exact upstream finite-menu conclusion with the singleton menu \(\{1\}\).

## A quadratic bound in the menu size

A finite counting argument improves the retained fraction to \(1/(256\max(1,h)^2)\), where \(h\) counts just the distinct positive non-unit gains. This quantitative refinement has a written proof here. The Lean theorem above gives the exponential bound.

For \(h>0\), list the nonzero logarithms \(u_1,\ldots,u_h\) of these gains and take \(Q=8h\). For an integer vector \(m\in\{0,\ldots,Q-1\}^h\), set \(s(m)=\sum_i m_i/u_i\). With every coordinate except \(m_i\) fixed, \(s(m)u_i\) runs through \(Q\) translates of consecutive integers modulo \(Q\). At most four of them have distance strictly less than two from \(Q\mathbb Z\), since the forbidden interval is open and has length four. The union of all forbidden choices has size at most \(4hQ^{h-1}=Q^h/2\). Choose one of the remaining vectors. Its single scale separates every positive non-unit gain.

Color each side weight by its sign and its one floor residue modulo \(Q\). The preceding base cancellation then gives gain one on the largest class of carriers, at a loss of at most \((2Q)^2\). For \(h=0\), coloring by the two side signs alone costs at most a factor of four.

## Concurrence on the original marked points

For a noncollinear shadow triangle in the retained family, choose homogeneous representatives \(X,Y,Z\) with final coordinate one. Its other marked witnesses on the three sides have representatives proportional to \(X+dY\), \(Z-aX\), and \(Z-bY\). Since \(ad=b\), the point represented by
\[
  P=Z-a(X+dY)=(Z-aX)-bY=(Z-bY)-aX
\]
lies on each line joining a vertex to its opposite marked witness. Noncollinearity makes \(P\ne0\). This includes parallel cevians in the original affine chart. The vector identity and nonvanishing are checked in Lean. [Lean proof](GainThinning.lean)

## What a hypothetical dense configuration must contain

Fix a carrier density \(\eta>0\) and a number \(m\) of scales. For all sufficiently large \(n\), a configuration of the kind in the upstream reduction with at least \(\eta n^2\) pairwise edge-disjoint carrier triples and no five collinear would have the following property. For **every** list of \(m\) real scales there would be **one** shadow triangle of positive gain \(g\ne1\) satisfying
\[
  \operatorname{dist}\big(s_i\log g,8\mathbb Z\big)<2
  \qquad\text{for every }i.
\]
Indeed, put \(M=(2\cdot8^m)^2\). The upstream sparsity theorem applied with the singleton menu and density \(\eta/M\) bounds every subfamily whose shadow gains are all one by strictly fewer than \(\eta n^2/M\) carriers. The thinning theorem would exceed that bound if the chosen scales separated every positive non-unit gain. The Lean lemma `near_unit_shadow` proves the finite implication from this bound, with the same triangle working for all scales. [Finite implication](GainThinning.lean) · [Upstream sparsity theorem](https://github.com/lefttosolve2/open-math-agents/blob/da9812d82419e832f9c46a318d738ffd2f53bf7b/proofs/Erdos101.erdos_101.R2.H2.lean)

The geometric question still open is whether quadratic density of four-point lines with no five collinear supplies such a subfamily and scales. The upstream tree already proves sparsity once a bounded gain menu is available. [Upstream sparsity proof](https://github.com/lefttosolve2/open-math-agents/blob/da9812d82419e832f9c46a318d738ffd2f53bf7b/proofs/Erdos101.erdos_101.R2.H2.lean) · [Erdős problem 101](https://www.erdosproblems.com/101)
