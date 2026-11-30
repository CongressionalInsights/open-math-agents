# When dense triples force the conic patch

A selected carrier contains one marked anchor on a nonsingular real conic and three marked points off it. The line cap is four. The patch uses one anchor role and two off-conic roles with incidences of the form \(A_i,B_j,C_{i+j}\). The three roles are disjoint sets of marks. The fourth mark on a carrier can be forgotten.

## Dense triples with real additive labels

**Theorem.** Let \(A,B,C\subset\mathbb R\) each have size at most \(N\), and let \(E\subset A\times B\) satisfy \(a+b\in C\) for every \((a,b)\in E\). Fix \(\delta>0\). If \(|E|\ge\delta N^2\) and \(N\) is sufficiently large in terms of \(\delta\), there are \(a_0,b_0,d\in\mathbb R\), \(d\ne0\), such that
\[
 (a_0+i d,\ b_0+j d)\in E\qquad (0\le i,j\le 6).
\]
Consequently a real conic-anchored arrangement as above admits only \(o(N^2)\) carriers on which three disjoint roles have injective real labels satisfying \(c=a+b\). This holds uniformly over the choice of roles and labels. The \(7\times7\) square supplies all 28 carriers of the forbidden patch, and equal sums give the same mark by injectivity of the third labeling. Distinct selected cells give distinct carriers when each carrier has a single assigned triple. [Finite geometric obstruction](ConicPatch.lean)

**Concentrating rows.** Keep rows \(R\subset A\) of degree at least \(\delta N/2\). At least \(\delta N^2/2\) edges remain. Write \(E^+(U,V)\) for the number of equalities \(u+v=u'+v'\). Cauchy–Schwarz on the restricted sums in \(C\) gives \(E^+(R,B)\ge\delta^2N^3/4\). Counting instead by the common difference \(u-u'=v'-v\) gives
\[
 E^+(R,B)^2\le E^+(R,R)E^+(B,B).
\]
Since \(E^+(B,B)\le N^3\), the rows have energy at least \(\delta^4N^3/16\). The energy form of the Balog–Szemerédi–Gowers theorem gives a subset \(R'\subset R\) of size at least \(c_\delta N\) and doubling \(|R'+R'|/|R'|\le K_\delta\). Every row in this subset still has its original degree. [Tao and Vu, *Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149)

**Capturing columns in the same progression.** At least \(\delta N|R'|/2\) edges are incident with \(R'\). Keep columns with at least \(\delta |R'|/4\) neighbors there. These columns retain at least \(\delta N|R'|/4\) edges. Averaging over the at most \(N\) possible sums gives a sum \(s\) on at least \(\delta |R'|/4\) of these edges. Their columns are distinct and belong to \(s-R'\). Each such column has at least \(\delta |R'|/4\) neighbors in \(R'\). Thus \(E\) has at least \((\delta |R'|/4)^2\) edges inside \(R'\times(s-R')\).

**Extracting the square.** Freiman's theorem in a torsion-free abelian group puts \(R'\) inside a proper generalized arithmetic progression \(P\) of rank bounded in terms of \(\delta\) and volume \(O_\delta(N)\). Let \(L\) be its longest side length. Since \(|R'|\ge c_\delta N\), \(L\) tends to infinity. Partition \(P\) and \(s-P\) into progressions of length \(L\) along this side. Reverse the ordering in \(s-P\) so both sets of progressions have the same nonzero step. The retained edges have positive density in \(P\times(s-P)\), so some pair of length-\(L\) progressions gives a square of positive edge density depending only on \(\delta\). Multidimensional Szemerédi on its two integer indices gives a translated, positively dilated copy of \(\{0,\ldots,6\}^2\). Multiplying that dilation by the common real step gives \(d\). [Green and Ruzsa, *Freiman's theorem in an arbitrary abelian group*](https://doi.org/10.1112/jlms/jdl021) · [Furstenberg and Katznelson, *An ergodic Szemerédi theorem for commuting transformations*](https://doi.org/10.1007/BF02790016)

The extra hypothesis can be tested on a finite family. Over the rationals take the matrix with one row \(e_a+e_b-e_c\) for each assigned triple, using separate coordinates for the roles. Injective real labels within each role exist exactly when the row space contains no difference of two distinct coordinate vectors from the same role. Indeed the solution space is the kernel, and it has a vector avoiding every same-role equality unless it is contained in one of those finitely many hyperplanes. Row-space membership over the rationals and reals agrees for this rational matrix. Thus any fixed-density family of such triples in a sufficiently large real arrangement must force at least one same-role equality. Establishing the opposite condition on a dense subfamily from geometry, or finding a different geometric contradiction, remains open here.

## What real incidence alone says about the labels

In a hypothetical dense conic-anchored arrangement, disjoint off-conic roles can always be selected on a positive fraction of the carriers. Color each off-conic mark independently with three colors and keep the carriers seeing all three. The expected retained fraction is \(6/27\). Use the first two colors for the two off-conic roles. The row-space conclusion above applies to every fixed-density subfamily of the resulting triples.

Even real collinearity with the four-point cap can force a same-role equality. Consider the four lines \(x=0,\ y=0,\ x+y=1,\ x+2y=3\), in that order. Mark
\[
 A_0=(0,0),\ A_1=(-1,2),\quad B_0=(0,1),\ B_1=(3,0),\quad C_0=(0,3/2),\ C_1=(1,0).
\]
Only the two anchors are on \(y=2x^2\). Add the respective fourth marks \((0,4),(4,0),(5,-4),(7,-2)\) to the lines. Each listed line now contains four marks. Any other line meets each listed line at most once, and their union contains every mark. The four triples have the form \(A_i,B_j,C_{i+j\bmod 2}\). The two equations for \(C_0\) give \(a_0-a_1=b_1-b_0\), while those for \(C_1\) give \(a_0-a_1=b_0-b_1\). They force \(a_0=a_1\) and \(b_0=b_1\) over the reals. Thus choosing additive labels for an arbitrary family of real carriers already fails on four lines. The example leaves open which subfamilies of an asymptotically dense arrangement can be chosen.

## A fixed-density incidence system that misses seven cells

Let \(U=\mathbb F_4^m\), \(n=4^m\). Use \(n\) anchor labels \(a\in U\) and \(3n\) center labels \((t,y)\) with \(t\in\{0,1,\omega\}\), \(y\in U\), where \(\omega^2+\omega+1=0\). Each \((a,b)\in U^2\) specifies a four-element block containing the anchor \(a\) and the three centers \((t,b+ta)\). Each anchor meets every center once, and two centers of distinct layers determine at most one block by subtraction. Thus no pair occurs in two blocks. There are exactly \(N^2/16\) selected blocks for \(N=4n\) marks.

Consider just the cells \((i,j)\in\{0,1,2\}^2\) with \(1\le i+j\le3\), labeled \(A_i,B_j,C_{i+j}\). Shifting the row index up by one puts all seven cells inside the 28-carrier patch. There is no copy with three distinct anchors, even when the layer of every \(B_j\) and \(C_k\) is chosen independently.

Write \(b_j,c_k\) for their layers. Normalize the layer coordinate affinely so \(b_1=0\) and \(c_2=1\), which are distinct because the central cell contains both marks. An affine change of layer rescales every slope by the same nonzero scalar and adjusts the block intercepts. The third layer is \(\tau\in\{\omega,\omega^2\}\). Subtract the affine function of the layer defining the middle-anchor block through \(B_1,C_2\) from every center ordinate. The middle anchor now has zero slope and the ordinates of \(B_1,C_2\) are zero. Denote the other anchor slopes by \(e,f\in U\) in row order. Both are nonzero.

Row one equates the ordinates of \(B_0,C_1\) and of \(B_2,C_3\), since each pair belongs to a block of slope zero. Computing those same ordinates using rows zero and two gives
\[
 c_1 e=(b_0+1)f,\qquad (b_2+1)e=c_3 f.
\]
All coefficients are nonzero. For \((b,c)=(b_0,c_1)\) and \((b_2,c_3)\), the incidences require \(b\ne1,\ c\ne0,\ b\ne c\). The three possible pairs \((0,1),(0,\tau),(\tau,1)\) give \(c/(b+1)\) equal to \(1,\tau,\tau\), respectively, since \(\tau(\tau+1)=1\). Hence \(f=r e\) and \(e=r'f\) for \(r,r'\in\{1,\tau\}\). Their product must be one, and \(\tau\) has order three. This forces \(e=f\), contradicting distinct anchors.

This example rules out forcing even those seven cells from quadratic density, pair uniqueness and block sizes alone. Its blocks are abstract incidences. Whether an arbitrary dense **real straight-line** configuration with the conic and line-cap conditions forces a contradiction remains unresolved.
