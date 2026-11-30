# One curve mark on a four-point line

Let \(P\) be \(N\) real planar marks with at most four on a line. Suppose \(M\) distinct four-point lines have exactly one of their marks on a fixed bounded-degree curve \(C\). A second hit means an **off-\(C\) original mark** on one of these same lines, lying on a common curve chosen for the whole family. A bounded collection of bounded-degree curves is covered by the product of its equations.

## Scope of the orchard theorem

In the published Elekes–Szabó Theorem 4.1 the three marked sets are already on irreducible real plane curves of degree at most \(d\), each set of size at most \(n\). The three input components need not be distinct, but no two may be identical straight lines. The count is of distinct lines with three distinct marked representatives, one from each set. At the stated \(cn^{2-\eta(c,d)}\) threshold for large \(n\), the union of the input curves is a cubic. Repeating a nonlinear component is permitted. A repeated straight-line role with distinct marks can only select that line itself.

Published Theorem 2.4 excludes quadratic quadruple-line density when the whole marked set lies on one irreducible curve of fixed degree. Theorem 4.3 treats a potentially reducible curve containing the marked set. At its threshold it concludes that there are four distinct straight-line components, each carrying \(\Omega_{c,d}(n^{1-\eta})\) marks. The proof first assigns four component roles, initially allowing repetitions. A repeated nonlinear component of degree at most three cannot itself contain four distinct points on a noncomponent line; this Bézout restriction also rules out using a conic three times. More explicitly, any repeated nonlinear component of degree at least three must by Theorem 4.1 be the whole cubic in any triple containing it, forcing all four roles onto that cubic. A repeated conic forces the other roles to be lines by taking triples with both conic roles, and two different lines together with the conic have degree four; a third conic role is excluded by Bézout. If all four components are different, the three-role degree sums force all four degrees to be one. For fixed positive quadratic density, the uses of Theorem 4.1 after pigeonholing can absorb the fixed losses by choosing its input constant for the retained pattern. The cap excludes the four rich straight-line conclusion for large \(n\).

In the one-hit problem only one of those roles is supplied. Even obtaining a second curve-supported role leaves two unrestricted marks. [Published theorems and proof, Sections 2 and 4](https://link.springer.com/article/10.1007/s00454-023-00556-3)

## A power saving as soon as two off-curve marks are captured

For fixed degree bounds \(d,D\), let \(\deg C\le d\) and \(\deg F\le D\). Uniformly in their coefficients, the number of selected carriers with **at least two off-\(C\) marks on \(F\)** is
\[
                         O_{d,D}(N^{2-\epsilon(d,D)})
\]
for some \(\epsilon(d,D)>0\). The fourth mark is completely unrestricted. In particular if a second-hit curve serves quadratically many selected carriers, all but a subquadratic number of those carriers have *exactly one* off-\(C\) mark on it.

To prove this, factor the curves and assign three marked representatives: the anchor on a component of \(C\), and two off-\(C\) marks each on a component of \(F\). There are at most \(dD^2\) patterns. Line components of either curve support at most four original marks apiece and hence account for only \(O_{d,D}(N)\) carriers. Geometrically nonreal components contribute only boundedly many real marks by intersection with their conjugates. In the remaining patterns the anchor component and the first off-curve component are **distinct nonlinear irreducibles**, because no off-\(C\) mark can lie on a component of \(C\). Their union already has degree at least four, even if both off-curve marks lie on the very same component of \(F\). Theorem 4.1 with input constant one and degree bound \(\max(d,D)\) rules out \(N^{2-\eta}\) distinct carriers of any such pattern for large \(N\). Take \(\epsilon=\min(\eta,1/2)\) and sum the finitely many bounds. This applies to a union of any bounded collection via its total degree.

Equivalently, if \(I(F)\) counts the off-\(C\) mark incidences on \(F\) along the selected carriers, then \(0\le I(F)-L(F)\le O_{d,D}(N^{2-\epsilon})\), where \(L(F)\) counts carriers with any off-\(C\) mark on \(F\). Each carrier with multiple hits contributes at most two to the difference. This mixed bound leaves open whether a single second hit occurs frequently. [Elekes–Szabó, Theorem 4.1](https://link.springer.com/article/10.1007/s00454-023-00556-3)

## The mixed incidence count reduces to the remaining triples

Put \(B=P\setminus C\). Each selected carrier gives a distinct triple on \(B\); the three off-curve marks already determine that line. Write \(d(b)\) for the number of selected carriers through \(b\). The other two off-curve points on each such carrier are different across carriers, so \(2d(b)\le |B|-1\). For a candidate curve \(F\), the number \(L(F)\) of carriers with a second hit on \(F\) satisfies
\[
 \tfrac13\sum_{b\in B\cap F} d(b)\le L(F)\le\sum_{b\in B\cap F}d(b)
 \le \tfrac{|B|-1}{2}|B\cap F|.
\]
These inequalities use marked incidences; extra geometric intersections with \(C\) or \(F\) do not count.

Successively remove residual marks on fewer than \(M/(2|B|)\) surviving selected carriers and discard the incident carriers. Assume \(M>0\). Fewer than \(M/2\) carriers are discarded if any removals occur. In the remaining set \(B_*\), every mark has degree at least \(M/(2|B|)\) and at least \(M/2\) distinct original triples survive. Thus **every** subsequent curve \(F\) hits an off-curve mark on at least
\[
                     \frac{M}{6|B|}\,|B_*\cap F|
\]
of the original selected lines. At \(M\ge\delta N^2\), the core has at least \(3M\) ordered pairs whose line has a third core point, and has linear size by pair uniqueness. Green 69 at cap four, if true, would give a cubic with \(\Omega_\delta(N)\) core marks and hence the desired second hit on \(\Omega_\delta(N^2)\) of the same lines. Conversely, a sequence at fixed density where every cubic gives only \(o(N^2)\) second hits would furnish actual counterexamples to Green 69 on these cores. The remaining geometry is to derive capture from the fact that each of the surviving triple lines also contains a selected mark of \(C\). The orchard theorem does not use this information with two unrestricted roles.

## A real finitary obstruction to using anchor popularity alone

Fix \(m\) general-position points on the parabola and \(m\) generic off-parabola centers, with no three of these \(2m\) points collinear. Join every anchor to every center. On each of the \(m^2\) joins place two private real marks, generically on that line, away from the parabola. Now \(N=2m+2m^2\). The only lines with at least three marks are the prescribed four-lines: when adding a private mark exclude the finitely many intersections with other prescribed joins and with other lines already determined by two marks. Every anchor and every center serves \(m\) four-lines and the bipartite graph of their incidences is complete.

Fix \(D\ge1\) and put \(s=\binom{D+2}{2}\). The placements can be made so that **even a degree-\(D\) curve chosen afterwards** supplies a second hit on at most
\[
                         (s-1)m+2D+s-1
\]
of the four-lines. Indeed generic centers put at most \(s-1\) of themselves on such a curve (the monomials are linearly independent, so generic \(s\)-point evaluation is invertible). For the private marks fix the supporting joins first. In the projective coefficient space of degree-at-most-\(D\) polynomials, dimension \(s-1\), consider the locus containing none of the supporting lines. For any fixed coefficient point there, each selected private mark has only finitely many positions on its supporting line. For any choice of \(s\) private labels their joint incidence set with the coefficient has dimension at most \(s-1\), so its projection is contained in a proper closed subset of their \(s\)-dimensional placement space after taking closure. This dimension argument is over the complex numbers; the complement of the finite exclusions contains generic real placements. It allows two private labels to have the same support. From an arbitrary curve factor off its at most \(D\) distinct supporting-line components with multiplicities. These cover at most \(2D\) private marks, and the residual polynomial covers at most \(s-1\). A private mark serves only its own line. Summing with the center contribution proves the bound. Generic choices can be made simultaneously for all \(D\le m\) at each size.

Thus every four-line has exactly one parabola mark and the best fixed-degree second-hit fraction tends to zero. The density is \(M=\Theta(N)\), while \(M/N^2\to0\). One can instead use any fixed \(r\)-regular bipartite graph on the two \(m\)-sets for \(m\ge r\), putting private marks only on its edges. Both roles then have positive mark density, and the same proof bounds the number of served lines by \((s-1)r+2D+s-1\) out of \(rm\). Neither example decides the positive quadratic-density case. They identify the failure of a deduction from one-hit coverage, anchor degrees, or density measured only between anchor and center sets.
