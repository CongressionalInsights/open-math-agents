# What original collinearities and cross-ratios detect

The following calculations use the actual coordinates of every point on each original carrier. A flex means a velocity preserving those collinearities to first order. All dimensions in the comparisons exclude the eight global projective motions where indicated. The configurations have a projective frame. [Error correction on a dense subfamily](MotionRepair.md)

## Three contributions to the nullity

For marks \(p=(x_p,y_p)\) and a chosen family of original carriers, let \(S\) consist of scalar functions on the marks whose values interpolate affinely on each carrier. Write \(\ell=\dim S\) and let \(c\) count connected components after joining all pairs of marks on each carrier, including isolated marks. For \(f,g,h\in S\) the velocities
\[
 v_p=(f_p,g_p)+h_p p
\]
are exact. Indeed the homogeneous coordinates \((p+\eta(f_p,g_p),1-\eta h_p)\) vary affinely in the line parameter on each carrier. At small \(\eta\) this gives a real projectivity from the original marked line to its image, preserving each cross-ratio. The kernel in \(S^3\) consists precisely of componentwise constant \(h\) with \((f,g)=-hp\). On each carrier at least one of \(x,y\) varies, and a linear \(h(t)\) with \(t h(t)\) affine at three distinct marks is constant. The dimension of these projection-induced velocities is therefore \(3\ell-c\). They include every infinitesimal projective transformation. [Lean interpolation lemma](FullLineMotions.lean)

On a four-mark line write \(p(t)=p_0+tD\). For an exact velocity the normal component is affine in \(t\). Choose \(t=x\) or \(t=y\) varying on the line. The derivative of the four-mark cross-ratio vanishes precisely when the corresponding coordinate velocities interpolate quadratically in \(t\). Infinitesimal projectivities of a projective line are quadratics in an affine coordinate, and the first three distinct marks determine one uniquely. The cross-ratio has nonzero derivative in its fourth coordinate when the other three are held fixed. Thus on a line with fixed cross-ratio the velocity has the form
\[
 A+B t+\kappa_e D t^2.
\]
On three-mark lines this holds for every exact velocity. The same assertion for longer lines requires fixing the cross-ratio of each additional mark against the first three.

For exact motions with fixed cross-ratios define the oriented edge weight from \(p\) to \(q\) on carrier \(e\) by \(\omega(p,q)=\kappa_e(t_q-t_p)\). An affine reparametrization leaves this quantity unchanged. When it sums to zero around every cycle in the graph of joined marks, integration along paths gives a scalar function \(h\) with differences \(\omega\). Its slope on each carrier is \(\kappa_e\), so \(h\in S\) and \(v-hp\) is affine on every carrier. Conversely any projection-induced velocity has these exact differences. This proves the identity
\[
 \dim\ker J=(3\ell-c)+
 \operatorname{rank}(\text{periods on cross-ratio-preserving flexes})+
 \operatorname{rank}(\text{cross-ratio derivatives on all flexes}).
\]

| Full system at the given coordinates | Marks | Lines | Rank of \(J\) | Flexes beyond projective | Projection-induced beyond projective | Period rank | Cross-ratio rank |
|---|---:|---:|---:|---:|---:|---:|---:|
| Four-time product | 96 | 48 | 96 | 88 | 26 | 14 | 48 |
| Intact arithmetic cusp | 51 | 313 | 92 | 2 | 0 | 2 | 0 |
| Three separately translated classes | 51 | 96 | 72 | 22 | 16 | 6 | 0 |
| Two 17-mark cusps joined by one triple | 34 | 65 | 49 | 11 | 6 | 5 | 0 |

The program enumerates all lines and computes the ranks of \(J\), the affine interpolation matrix, and \(J\) with cross-ratio rows by both rational and modular elimination. Period rank then follows from the identity. Triple lines carry no four-mark cross-ratio. On the finite four-time product \(J\) is surjective onto all 96 scalar residuals, so exactly one chosen four-line can fail while all others pass. [Exact coordinate program](check_full_line_rank.py)

## The intact and split cuspidal cubic

Let \(P(t)=(t,t^3)\) and take all distinct triples with label sum zero. These are exactly the original collinear triples by the secant equation. In addition to the projective fields, the following two velocities are exact on every triple:
\[
 v_2(t)=(2t^5,t^7),\qquad v_3(t)=(3t^7,2t^9).
\]
On a carrier \(y=mt+b\) reduce \(v_y-mv_x\) modulo \(t^3=mt+b\). Both remainders are affine. The two fields are independent modulo the projective fields on intervals of at least 17 labels, by polynomial degrees. A projective field restricted to this parametrization has second coordinate of degree at most six. [Lean polynomial identities](FullLineMotions.lean)

For \(t=3u+j\), \(-s\le u\le s\), \(j=-1,0,1\), each class has nullity exactly ten for \(s\ge8\). Rational rank calculation establishes this at \(s=8\). Each new extreme \(w=\pm(s+1)\) in the \(u\)-coordinate is on two distinct old pair lines, since \(u+v=-j-w\) has at least two unordered distinct pairs in \([-s,s]\). A velocity zero on the old marks must therefore vanish on both new marks. The same argument works for consecutive \(t\) (use the \(j=0\) class and affine scaling of both planar coordinates). With \(t=x\) the quadratic coefficients of \(v_{2,x}\) and \(v_{3,x}\) on each triple are \(2b\) and \(6mb\). For the cycles of labels \((0,1,2)\) and \((0,1,3)\) the respective period rows are \((-12,-252)\) and \((-48,-1872)\). Their determinant is \(10368\).

In the balanced union of the three classes there are consequently ten exact directions before splitting and thirty after generic independent translations remove mixed triples. Only eight of either set are global projective motions. One can also quantify the cost on the *original*, intact configuration of an internally exact velocity that fails to extend. Parametrize the mixed triples by labels \(3u-1,3v,3w+1\) with \(w=-u-v\). On each class its velocity equals a projective field plus a linear combination of the displayed fields. Differentiating the collinearity determinant on such a triple gives a polynomial in \(u,v\) of degree at most ten (one difference in \(t\) times a normal velocity, using the quadratic secant slope). A failed mixed triple makes this polynomial nonzero. On the square of side \(2s+1\), a nonzero polynomial of total degree ten vanishes at at most \(10(2s+1)\) grid points, by univariate root counting on slices. Hence all but \(O(s)\) of the \(\Theta(s^2)\) mixed genuine triples detect every such motion. Independently translating the blocks changes the configuration and its full list of original lines.

## Four copies at vanishing density

Take the four-time source with constant-time layers on spheres, append one extra spatial label \(j=0,1,2,3\), include all four copies, and project generically. If there are \(M\) original four-lines and \(n\) original marks in the source, the enlarged configuration has exactly \(4M\) same-copy four-lines, \(2M\) mixed sections and \(n\) fibers. On a changing-time line the four copy labels are affine in the successive times. Nonconstant labels must be the times in increasing or decreasing order. At fixed time a line whose old spatial coordinate varies meets the sphere at most twice. Generic projection preserves the census by avoiding every originally noncollinear triple. [Source and projections](RedundantLayers.md)

A translation \(v_j\) constant within each copy preserves the whole system if it is affine in \(j\). Otherwise at least one of its two second differences is nonzero. Every mixed section that survives must be parallel to that difference (reversing the sequence only interchanges the two tests). At most \(4n/4=n\) distinct parallel four-lines exist. Thus at least \(2M-n\) mixed sections fail. In the near-quadratic source this is asymptotically one third of all the original lines. In the finite 384-mark example a single translation fails all 96 mixed and all 96 fiber lines while preserving all 192 internal lines. This lower bound concerns copy translations. The surjectivity in the 96-mark example illustrates the much greater freedom when all marks can move independently.

## A small augmentation makes cross-ratios detect every nonprojective flex

Let a finite cap-four set with a projective frame have full four-line Jacobian nullity \(h\). There is an augmentation by \(O(h+1)\) actual marks with three properties.

- Every original four-line remains, and every new four-line is explicitly prescribed.
- Every old collinearity-preserving velocity extends to the augmented collinearity system.
- The only augmented flexes that also preserve the cross-ratios of the new four-lines are the eight global projective motions.

Choose at most \(h\) original marks \(Q\) whose velocities determine an old exact motion. Choose scalar coordinate evaluations forming a basis on the dual of the kernel and use their marks. Change affine axes so all original \(x\)-coordinates are distinct and all original \(y\)-coordinates are distinct. Add the horizontal and vertical ideal points \(H,V\). Form a sequence of corners \(a_i=(X_i,Y_i)\) starting with two free corners, visiting each mark of \(Q\) once with a free corner between successive prescribed ones, and ending at a free corner. Use generic independent coordinates for free corners. Include every cell \((X_i,Y_j)\) with \(|i-j|\le1\). At each end add one extra point to its row and one to its column, using a fresh free coordinate in each. Every prescribed row and column now has three finite marks and its ideal point.

There are no accidental rich lines involving a new mark. In any nonaxis collinear triple of finite marks the \(x\) entries are distinct and the \(y\) entries are distinct. Any added finite mark has a free coordinate, since no two prescribed corners are adjacent. This coordinate occurs in neither of the other points of the triple (all free scalar choices are independent). Its coefficient in the determinant is a nonzero coordinate difference. Excluding finitely many proper conditions gives the claim. Triples involving an ideal point are precisely axis triples. The original marks have distinct coordinates on either axis, which also prevents unwanted fifth marks. A generic projective rechart makes every point finite. Rational choices suffice for a rational source.

Given an old flex, hold \(H,V\) fixed and at each cell use velocity \((\dot X_i,\dot Y_j)\), taking both components from the old velocity at a prescribed corner. Free components can be chosen arbitrarily, including the unmapped endpoint coordinates. On each row the normal velocity is constant, and likewise on each column. This extends every old flex; the same independent coordinates also extend any actual nearby incidence-preserving path.

Conversely, subtract the unique projective field agreeing with an augmented flex at the frame \(H,V,a_0,a_1\). The two cross cells of its first square are fixed as intersections of fixed lines. For each subsequent corner, the preceding row has two fixed finite cells and its fixed ideal point. Constancy of its cross-ratio fixes its third finite cell. The preceding column gives the other new cell in the same way. Their known vertical and horizontal lines then fix the new corner. This induction fixes all the cells, and the endpoint extras are fixed by their cross-ratios. All of \(Q\) is now fixed, forcing the old flex to vanish. This proves the three assertions.

The graph is connected since the original kernel contains independent translations of each original component, so \(Q\) must meet every component. The dimension identity now gives \(\ell=3\) and zero period rank on the cross-ratio kernel. On a minimum-degree \(N^{1-o(1)}\) four-time source \(h= N^{o(1)}\) by the design matrix bound, so the number of added marks is subpolynomial. On a hypothetical fixed-density core it is bounded. Thus injectivity of cross-ratio measurements on the nonprojective modes can coexist with every old incidence motion and near-quadratic growth. It does not distinguish that growth from fixed density. The newly introduced low-degree marks matter if one subsequently prunes the configuration.

For a finite check use all 96 old marks as pins. The program enumerates every rich projective line of the 586-mark augmentation, checks its old incidences, and independently propagates fixation from one frame to all 586 marks. There are 388 added four-lines. [Exact augmentation and propagation](check_motion_ladder.py)
