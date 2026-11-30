# Triangle gains in a dense family of conic-anchored four-point lines

Let \(n\) be the total number of real planar marks, with at most four on any line. Suppose at least \(\delta n^2\) distinct lines each contain one marked point of a fixed nonsingular conic and three off-conic marks. The following necessary condition uses all those lines. The bound is conditional on the written incidence estimate in [ConicDiagonal](ConicDiagonal.md).

Color the off-conic marks independently with three colors. Some coloring keeps at least \(2/9\) of the lines with three distinct colors. Alternatively start with any already typed, fixed-positive-density subfamily. Write \(X,Y,Z\) for the roles, and \(\beta n^2\) for a lower bound on the number of retained lines. Delete off-conic vertices with fewer than \(\beta n/2\) surviving lines, discarding those lines. At least \(\beta n^2/2\) lines remain. On these marks form the tripartite graph of pairs joined by retained lines. The three edges of each retained line form a triangle, and these triangles are edge-disjoint. The triangle removal lemma, padding to \(n\) vertices, therefore supplies \(\Omega_\beta(n^3)\) triangles. At most \(O(n^2)\) are collinear, since the line of a pair determines the third off-conic mark. The rest are noncollinear triangles of actual original marks, with three distinct carriers and three distinct marked conic anchors.

For an oriented edge \(u v\) and its witness \(w=(1-t)u+t v\), put \(R_{uv}(w)=t/(1-t)\). All the witnesses below are distinct from the endpoints. For a noncollinear triangle \(x,y,z\) in role order, multiply the three ratios along \(xy,yz,zx\), using the marked conic anchor on each side. Call this product \(G_Q\).

**Bound.** Allow each ordered base \(xy\) its own set of at most \(K\) nonzero values. Among the surviving noncollinear triangles, at most \(O_{\beta,\epsilon}(K n^{11/4+\epsilon})\) have \(G_Q\) in their base's set. In particular a menu covering all triangles requires \(K\gg_{\beta,\epsilon} n^{1/4-\epsilon}\). Here and below densities are relative to the original \(n^2\), even when passes to subfamilies are made.

## A fixed base and product put the third vertex on a conic

Use homogeneous representatives \(X_0,Y_0,Z_0\) with last coordinate one. Write the anchors on \(zx\) and \(yz\) as \(C,B\) respectively. Choose affine coefficients \(a,b\) so that \(z=a x+(1-a)C=b y+(1-b)B\). For \(d=R_{xy}(\text{anchor on }xy)\), the directed product is \(d a/b\): the other two directed ratios are \(-1/b\) and \(-a\). The homogeneous vectors \(Z_0-aX_0\) and \(Z_0-bY_0\) represent \(C,B\). Their difference gives the intersection of \(BC\) and \(xy\) as
\[
                    D=[bY_0-aX_0].
\]
These lines differ because \(x,y,z\) are noncollinear and the anchors differ from the vertices. Fixing the base and product fixes \(D\), including the case when this is an ideal point of the original affine chart. Neither \(B\) nor \(C\) lies on \(xy\), so \(D\notin Q\): the line \(BC\) already meets the nonsingular conic in its two distinct anchors.

In a new affine chart send \(xy\) to infinity. The points \(x,y,D\) now give three directions; \(B,C,z\) remain finite. The chord from \(C\) to \(B\) is parallel to \(D\). For a quadratic equation \(f\) of \(Q\), write \(q\) for its homogeneous quadratic part and take a direction vector \(v\) for \(D\). We have \(q(v)\ne0\) because \(D\notin Q\). Substitution of \(C+t v\) into \(f\) gives the other root at
\[
                    t=-\nabla f(C)\cdot v / q(v).
\]
Thus \(B\) depends affinely on \(C\). The point \(z\) is the intersection of the parallel to \(x\) through \(C\) and the parallel to \(y\) through \(B\). In coordinates along these two independent directions, its two coordinates are drawn one from each point. Hence \(z\) itself is an affine function of \(C\). The image of \(Q\) under this map lies on a curve of degree at most two, also for a singular affine map whose image lies on a line or is a point. Projective change back preserves the degree bound. [Checked coordinate identities](TriangleAnchorGain.lean) · [Pinned kernel and axiom receipt](triangle-anchor-gain-verification.json)

The pruned-core occupancy estimate from ConicDiagonal now gives at most \(O_{\beta,\epsilon}(n^{3/4+\epsilon})\) eligible vertices \(z\) on each such conic or line. Its constants are uniform over the base, value and coefficients of the conic. Summing over the at most \(n^2\) bases proves the bound. The pencil calculation identifies the curve; the high minimum degree across the whole arrangement and the global triangle count make the power saving meaningful.

## Comparison with the upstream coefficient condition

Use instead the third **off-conic** mark of each edge's carrier as witness in the same directed product, obtaining \(G_O\). On a typed shadow triangle this is exactly the coefficient expression \(a(x,z)d(x,y)/b(y,z)\) with that off-conic witness convention. For an oriented edge put
\[
       \chi_{uv}=R_{uv}(\text{anchor})/R_{uv}(\text{off-conic witness}).
\]
This is an ordered cross-ratio of the original four marks. Edge by edge,
\[
        G_Q=G_O\,\chi_{xy}\chi_{yz}\chi_{zx}.
\]
In particular, a bounded menu for \(G_O\) alone does not provide one for \(G_Q\).

More quantitatively, choose any nonzero real weight \(h_u\) per vertex. Suppose the surviving noncollinear triangles have at most \(k\) possible values of \(G_O\) per base. Suppose the values \(\chi_{uv} h_u/h_v\) range over at most \(s_1\) possibilities on \(YZ\) edges and \(s_2\) on \(ZX\) edges, oriented in cyclic order. The weights telescope. On a fixed base its own factor is fixed, so the anchor product has at most \(k s_1 s_2\) values there. Consequently
\[
                k s_1 s_2 \gg_{\beta,\epsilon} n^{1/4-\epsilon}.
\]
There is no restriction on the spread of the base edges' cross-ratios. This also applies to any fixed-density extracted family satisfying the indicated bounds before pruning. Thus success on the upstream finite-value extraction would force increasing variation in the other two edge families even after arbitrary vertex rescalings. A way to bound that variation on a dense real subfamily, or to convert its growth into a contradiction, is still missing. The argument does not produce the required lower bound for points on one fixed-degree curve.

## Scope and upstream snapshot

At upstream main `418a28943d0271944e318ce847e26676c45addd9`, #106413 supplies H3 of the reduction below: differentiation in coordinate zero does not increase the total degree of a real bivariate polynomial. H1, a per-point four-line count, also has a merged proof. The reduction still requires H2 (coordinate one) and H4 (the conditional dense coefficient extraction). A proof of the derivative estimate gives no bounded menu for any triangles on its own. Both root API records returned a null solution. This checkpoint concerns the conic-anchored case only. Lean checks the displayed local algebra; the global inequalities use the written incidence bound and the triangle removal lemma. [Merged leaf](https://github.com/lefttosolve2/open-math-agents/pull/106413) · [Exact reduction](https://github.com/lefttosolve2/open-math-agents/blob/418a28943d0271944e318ce847e26676c45addd9/reductions/Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3.R3.lean)
