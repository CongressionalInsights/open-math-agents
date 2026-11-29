# Induced pencil orders and weighted triples

## Restricting the rank-gap inequality

Keep the notation of the [many-center estimate](../pencil-gap-budget/README.md), and restrict the \(p\)-pencil to any \(s>0\) rays. Keep a transition precisely when both its endpoints are retained. Deleting vertices splits each old path into subpaths, still monotone in the restricted chart order. The orders for the different partners still come from cuts of one circular order, now restricted to the retained rays. Distinct transitions still use distinct ordered pairs. Writing \(E_U\) for the retained transitions and \(h\) for the total number of fourth centers, the same cyclic rank argument gives
\[
E_U^2\le 8s^2\bigl(s(h-1)-E_U\bigr).
\]
For \(s\le 8(h-1)/9\), the inequality follows from \(E_U\le s(s-1)\) alone. In fact its left side increases and its right side decreases with \(E_U\), and it holds even at \(E_U=s^2\). Thus keeping all \(h\) centers while passing to small arcs does not add an edge-count restriction at the new scale.

Even jointly real pencil orders permit positive density if the ambient cap on collinear marks is omitted. For a concrete family, mark integer heights \(1,\ldots,4m\) on each of the four vertical lines \(x=0,1,2,3\). All \(m^2\) lines \(y=u+vx\) with \(1\le u,v\le m\) are carriers with one mark in each class. The density relative to the square of the total number of marks is at least \(1/256\).

For fourth marks \(p=(3,d)\) and \(q=(3,e)\), index the \(p\)-rays by their slopes in the same real chart for every \(q\). Take outer roles on support lines \(x=a\) and \(x=b\) with \(a\ne b\). A transition from the \(B\)-mark on slope \(v\) to the \(A\)-mark on slope \(w\) lies on a \(q\)-carrier only if
\[
w-v=(d-e)\left(\frac1{b-3}-\frac1{a-3}\right).
\]
Indeed the slopes from \(q\) to these two marks are \(v+(d-e)/(b-3)\) and \(w+(d-e)/(a-3)\). For fixed \(p,q,a,b\), each transition is a translation by the same nonzero amount. All paths are monotone in the one slope order. This calculation still holds on every induced subconfiguration of the marks.

There is also an obstruction to a uniform induced density increment that uses only membership in this class. Let \(a_N\) be the supremum of the number of rainbow carriers divided by \(N^2\), over \(N\) marks on the four fixed supports. An outer pair determines its line, so \(a_N\le 1\). Write \(d_*=\limsup_{N\to\infty}a_N\), which is at least \(1/256\) by the construction. Choose configurations of sizes \(N_j\to\infty\) whose densities tend to \(d_*\). For any fixed \(c>0\), every induced subconfiguration on at least \(cN_j\) marks has density at most \(\sup_{N\ge cN_j}a_N=d_*+o(1)\). There can be no fixed positive increment in this class, even with arbitrary induced subsets of linear size. An increment argument for Erdős #101 must use more than the pencil orders, for example by using the bound on marks on the support lines in a capture alternative.

## Sparsity for homotheties with bounded line occupancy

Let \(X,Y\subset\mathbb R^d\) have at most \(Cn\) points each and at most \(K\) points on every affine line. Let \(\mathcal F\) consist of at most \(Cn\) distinct maps \(f(x)=s x+t\), with \(s\in\mathbb R\setminus\{0\}\) and \(t\in\mathbb R^d\). Then
\[
\#\{(f,x)\in\mathcal F\times X:f(x)\in Y\}=o_{C,K}(n^2).
\]
The bound is uniform in the coordinates and in \(d\). It imposes no line occupancy bound on the map parameters \((s,t)\).

**Rich maps.** If the count is at least \(\delta n^2\), discard maps with fewer than \(\delta n/(2C)\) matches. The remaining maps account for at least \(\delta n^2/2\) matches, and there are \(\gg_{\delta,C}n\) such maps since one map accounts for at most \(Cn\) matches. Choose one linear functional \(\ell:\mathbb R^d\to\mathbb R\) that is injective on \(X\cup Y\), gives distinct projected parameters \((s,\ell(t))\), and preserves noncollinearity of any triple of parameters whose slopes are not all equal. For the last requirement, a noncollinear triple with varying slopes satisfies
\[
(s_2-s_1)(t_3-t_1)-(s_3-s_1)(t_2-t_1)\ne0.
\]
The projected determinant is \(\ell\) of this vector. The injectivity requirements and the determinant requirements exclude only finitely many proper hyperplanes in the dual space. Consequently the real graphs \(y=sx+\ell(t)\) are distinct, have nonzero slopes, and have \(\gg_{\delta,C}n\) grid points each in \((\ell(X)\cup\ell(Y))^2\). The side length of this grid is \(\Theta_{\delta,C}(n)\). The real rich-line theorem gives a subfamily of \(\gg_{\delta,C}n\) graphs that are parallel or pass through a common point. [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.3](https://arxiv.org/abs/1911.03401)

**Concurrent graphs.** Their slopes are distinct, and their projected parameters are collinear. By the choice of \(\ell\), the original parameters are collinear as well. The varying slope lets us write \(t=v-su\) for fixed \(u,v\in\mathbb R^d\). For \(x\ne u\), all possible images \(f(x)\in Y\) lie on the affine line through \(v\) in direction \(x-u\), and each possible image determines at most one slope \(s\). There are at most \(K\) such images. The single source \(x=u\), if present, contributes at most one match per map. Thus the subfamily has \(O_{C,K}(n)\) matches in total, contradicting its size and richness.

**Parallel graphs.** Their maps have a common slope \(s\ne0\) and distinct translations in a set \(B\) of size \(O_C(n)\). If \(M\) counts their original matches \(y-sx\in B\), Cauchy–Schwarz gives
\[
M^2\le |B|E(Y,-sX)\le |B|\sqrt{E(X)E(Y)}.
\]
Here \(E(U,V)\) counts equal sums \(u+v=u'+v'\) and \(E(U)=E(U,U)\). The second inequality follows by counting equal differences and applying Cauchy–Schwarz, since dilation by \(-s\) preserves energy.

For bounded line occupancy, \(E(X)=o_{C,K}(n^3)\). Otherwise Balog–Szemerédi–Gowers gives a subset of size \(\gg n\) with bounded doubling. Work in its finitely generated torsion-free additive group. Freiman's theorem places it at density \(\eta>0\) in a proper generalized arithmetic progression of bounded rank and size \(O(n)\). The constants depend only on the assumed energy lower bound and \(C\). Every fiber along a side of length \(L\ge2\) consists of distinct points on a single affine line. The subset occupies at most \(K\) points on every fiber, so \(\eta\le K/L\). This bounds every side length, contradicting the progression's containment of \(\gg n\) points. With \(E(Y)\le |Y|^3\), the mixed-energy bound gives \(M=o(n^2)\), again contradicting the size and richness. [Tao and Vu, *Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149)

## Application to the two-gain selection step

Take three disjoint classes of marked real planar points in an \(n\)-point set with no five collinear. Let \(T\) consist of collinear triples \((a,b,c)\), one point from each class and at most one triple on each real line. For each mark \(p\), allow a finite set \(H_p\subset\mathbb R\setminus\{0\}\) of weights. For each first-role mark \(a\), allow a finite set \(P_a\subset H_a\times(\mathbb R\setminus\{0,1\})\) of first weights and slopes. Suppose
\[
\sum_p |H_p|\le Cn,\qquad \sum_a |P_a|\le Cn.
\]
Say a triple is captured if there are \((h_a,s)\in P_a\), \(h_b\in H_b\), and \(h_c\in H_c\) satisfying
\[
h_c(1,c)=(1-s)h_a(1,a)+s h_b(1,b).
\]
The number of captured triples is \(o_C(n^2)\), uniformly in the choices of weights and slopes.

If there were at least \(\delta n^2\) captured triples, discard marks with more than \(L\) weights, for an integer \(L>2C/\delta\). At most \(Cn/L\) marks are discarded. Since a mark occurs on at most \(n-1\) selected carriers, at least \(\delta n^2/2\) captured triples survive. Let \(X\) be the lifts \(h_b(1,b)\) of surviving second marks and \(Y\) the lifts \(h_c(1,c)\) of surviving third marks. They each have size at most \(Cn\). The directions of nonzero vectors on an affine line in \(\mathbb R^3\) belong to a projective line or a single projective point. In the chart containing \([1:p]\), they therefore give at most four original marks by the no-five condition. Each has at most \(L\) lifts. Hence \(X,Y\) have line occupancy at most \(4L\).

The first-mark choices give the maps \(x\mapsto sx+(1-s)h_a(1,a)\). These maps are distinct for distinct choices of \((a,h_a,s)\), because \(s\ne1\) lets us recover \(h_a(1,a)\) from the translation, and that vector determines both \(h_a\) and \(a\). There are at most \(Cn\) maps. Every captured triple supplies a match, and each match determines the original triple by reading its map, input and output. The homothety bound gives a contradiction.

For a collinear triple with \(c=(1-t)a+tb\), the two scalar gain identities on the registered branch are \(h_c=(1-s)h_a+sh_b\) and \(th_c=sh_b\). These give precisely the displayed lift equation, and the equation implies both identities since \(a\ne b\). Thus the argument also covers the registered single-weight conclusion, even when a linear total number of alternative local assignments is permitted. The missing step is to derive sufficient compatible assignments, or another geometric contradiction, from a hypothetical dense unrestricted input. The incidence and energy arguments above are paper proofs. [Registered two-gain step](https://lefttosolve.com/p/Erdos101.erdos_101.R2.H1.R1.H1.R2.H2) · [Lean checks of the coordinate identities](PaletteIdentities.lean)
