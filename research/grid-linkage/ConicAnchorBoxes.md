# Four marked corners shared by two conic anchors

Let \(A\) be the marked anchors on a nonsingular real conic and \(S\) the off-conic marks, with \(N=|A|+|S|\) and no five original marks collinear. Select \(M\) four-lines, each with one anchor and three off-conic marks. At each anchor the selected lines partition the participating centers into disjoint triples.

For distinct anchors \(r,a\), consider two selected lines at \(r\) and two at \(a\). Call this a box if all four cross-intersections are original off-conic marks. This locks two pairs across the two partitions. The four third marks required to complete the sides may lie outside the box. The total number of such boxes in a real configuration is \(O(|A|\,|S|^{5/3})\), hence \(O(N^{8/3})\). The elementary bound from the cap alone for *real configurations* is \(O(|A|\,|S|^2)\): choose ordered pairs of centers on each of two lines through \(r\); the two connector lines determine \(a\). The improvement below uses the conic. In contrast, even a complete incidence graph of anchors versus centers at fixed quadratic density need not supply one box in an abstract incidence system.

## What the dense bipartite graph supplies

Join \(a\) to \(p\) when its selected line through \(p\) exists. There are \(3M\) graph edges. At \(M\ge\delta N^2\), for any fixed positive \(s,t\) there are \(\Omega_{\delta,s,t}(N^{s+t})\) injective labeled copies of \(K_{s,t}\), with \(s\) anchors and \(t\) centers. For instance, pad both sides to size \(N\), average the common neighborhood of \(s\) independent anchors, then take its \(t\)-th moment. Two applications of convexity give the homomorphism bound \((3M/N^2)^{st}N^{s+t}\); repeated labels cost \(O_{s,t}(N^{s+t-1})\).

In all but \(O_{s,t}(N^{s+t-1})\) of those copies, the two additional centers completing each of the \(st\) incidences are outside the copy and all different. For one anchor, two displayed centers in the same block cost one free choice, since the first determines its at most two mates. For two different anchors and the same displayed center, the corresponding lines have no other common point. For two different anchors and two different displayed centers, a common mate can be chosen first along with the two anchors; then there are at most two choices for each displayed center on its specified line. These are \(O(N^3)\) choices for the four displayed labels. Only boundedly many cells and pairs of cells need be tested. In particular the two-input algebraic coincidence between two specified involutions yields at most one *marked* anchor here: the second conic root on a selected nontangent line is unmarked.

An actual finite illustration with no restriction on the positions of the displayed generic centers is the private-mark construction. Join each of any fixed number of generic conic anchors to each of any fixed number of generic centers; place two private generic marks on each join. No other triple line is introduced, and there is no box: a private mark participates at only one anchor and each selected line has only one nonprivate center. The total number of marks grows with the number of joins. [Construction and density bookkeeping](OneCurveHit.md)

## A fixed-density incidence system with no box at any pair of anchors

For a prime \(p>7\), use anchor labels \(a\in\mathbb F_p\) and centers \((i,y)\in\{0,1,3\}\times\mathbb F_p\). For every \(a,x\), the four-element block consists of \(a\) and the three centers \((i,x+ia)\). Each anchor serves every center exactly once. No pair of labels is used in two blocks: two centers from different layers recover \(a\) from their difference and then recover \(x\). Same-layer centers and pairs of anchors are unused, and unused pairs can be declared ordinary.

At anchors \(a\ne b\) the blocks labeled \(x\) and \(y\) meet when \(y-x=i(a-b)\) for one layer \(i\). If blocks \(x\ne x'\) at \(a\) meet a common block at \(b\), then \((x'-x)/(a-b)=i-j\). The six ordered nonzero differences from \(\{0,1,3\}\) are distinct modulo \(p\). This determines the layers, then the common block, uniquely. There cannot be two common blocks, so there is no box. Here \(N=4p\) and \(M=p^2=N^2/16\). The example concerns abstract incidences, not real point coordinates. It excludes deductions of these locks from density, pair uniqueness, complete bipartite incidence and the three-center block sizes alone.

## A bound using the real conic

Fix a first anchor \(r\). Choose projective coordinates sending its tangent to infinity, the conic to \(y=x^2\), and \(r\) to vertical infinity (choose a basis of the binary quadratic parametrization with \(r\) at its infinite parameter). All other conic points are finite. The nontangent selected lines of \(r\) are vertical. If the tangent is itself selected, boxes using it contribute only \(O(|S|)\): choose the other vertical block and two ordered points on each; the connectors determine the second anchor.

Form vertices from ordered pairs \(P=(x,y), P'=(x,y+d)\) of distinct off-conic marks on a selected vertical, so \(d\ne0\). There are at most \(2|S|\) ordered pairs. To another pair \(T=(u,v),T'=(u,v+e)\) on a different vertical, associate the connectors \(PT\) and \(P'T'\). For \(e\ne d\) their intersection is
\[
                  ((ex-du)/(e-d),\ (ey-dv)/(e-d)).
\]
It is on the conic exactly when \((e-d)(ey-dv)=(ex-du)^2\). If \(e=d\) the connectors meet at infinity away from \(r\), and the last equality also fails. For the upper bound this second anchor may be *any* point of the conic, even unmarked, and the connector lines need not already be selected.

Lift the ordered pair to \(L=(1/d,x/d,y/d)\). The lift is injective. The test is precisely
\[
                      Q(L-L')=0,\qquad Q(U,V,W)=UW-V^2.
\]
Every affine line in lift space contains at most eight lifted vertices. Indeed central projection \([U:V:W]\) sends points of an affine line into a projective line or point, and the projected point is the original mark \([1:x:y]\). At most four such marks lie on a projective line, with at most two partner choices each. This statement also holds for lines through the origin.

**Any three distinct lifted vertices have at most eight common neighbors** in the graph of null differences. For three noncollinear lifts, subtract their three cone equations pairwise. This gives two independent affine planes since the polar form of \(Q\) is nondegenerate. Their intersection is a line, which contains at most eight lifts. For collinear lifts on \(L_0+tD\), a common neighbor \(H\) makes \(Q(H-L_0-tD)\) vanish at three distinct values of \(t\). All coefficients vanish. Hence \(D\) and \(H-L_0\) are null and orthogonal. Over the reals this forces proportionality: if \(D_U\ne0\), scale \(D\) to \((1,z,z^2)\); eliminate the last coordinate of \(H-L_0\) by orthogonality to get \(-(V-zU)^2=0\). If \(D_U=0\), then \(D_V=0\), and orthogonality followed by nullity gives the same two vanishing coordinates for \(H-L_0\). Again every common neighbor lies on one line.

With \(m\le2|S|\) lifts, double counting three neighbors of a vertex gives \(\sum_L\binom{\deg L}{3}\le8\binom m3\). Convexity gives \(O(m^{5/3})\) edges (the bounded-average-degree case costs \(O(m)\)). This is the common-neighbor proof of the Kővári–Sós–Turán bound for the excluded \(K_{3,9}\). Each actual box has such an edge; for fixed \(r\) and ordered endpoint pairs its second anchor is uniquely determined. Summing proves the bound.

Thus at fixed density most bicliques have completely private completions on their displayed cells, and even unrestricted choices of outside witnesses supply only \(O(N^{8/3})\) of this particular two-anchor pattern. No lower bound contradicting this estimate follows from the biclique count. The known near-quadratic cap-four construction captures only \(N^{o(1)}\) marks on any fixed-degree curve. It consequently offers at most \(N^{1+o(1)}\) lines anchored on any one conic and does not realize the fixed-density conic hypothesis. [Near-quadratic construction and curve bound](ExpandingCharts.md)

The counting theorem, finite-field example and geometric lift are written proofs. The Lean file checks the cleared connector polynomial, the affine cone difference and the null-orthogonality calculation. Neither the conic case at fixed quadratic density nor either root conjecture is settled. [Lean source](ConicAnchorBoxes.lean) · [Kernel and axiom receipt](conic-anchor-box-verification.json)
