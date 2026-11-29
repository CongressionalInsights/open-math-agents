# Complete quadrilaterals cannot have many marks on a fixed-degree curve

A complete quadrilateral consists of four distinct projective lines with no three concurrent. It is marked in $S$ if all six pairwise intersections lie in the finite set $S$. Let $S$ consist of $n$ real plane points, with at most $k$ points on any line. For every nonzero polynomial $F$ of degree at most $d$, the number of marked complete quadrilaterals with **at least one** of their six marks on $Z(F)$ is
$$
 O_{d,k,\epsilon}\bigl(n^{5/2+\epsilon}\bigr)
$$
for every $\epsilon>0$. The estimate is uniform in the coefficients of $F$. Removing the marks on any one fixed-degree curve therefore preserves all but $o_{d,k}(n^3)$ of the complete quadrilaterals. This bound does not require a positive proportion of the quadrilateral's other marks to be on a curve.

This addresses the transversal branch $\mathrm{R1.H1.R1.H1.R1.H2.R2.H1}$ of [PR #47289](https://github.com/lefttosolve2/open-math-agents/pull/47289). Its noncollinear triangle and collinear side witnesses are the six marks of a complete quadrilateral. A witness line misses each corner: for example, if it passed through $a$, its witness on $ac$ would make it equal $ac$, contradicting its distinct witness on $ab$. Different registered triples of corners can give the same quadrilateral only a bounded number of times. Thus a positive cubic density in that branch must persist after deletion of every bounded-degree curve. The argument below does not supply a curve or prove unrestricted transversal sparsity.

## A fixed opposite vertex and the row-pair lift

Fix one of the two opposite intersection points $p,q$ of the quadrilateral, with $q\in Z(F)$. Choose a projective chart sending $p$ to horizontal infinity and keeping all other marked points finite. The carriers through $p$ become two horizontal rows, each with two other marked points. Label the two ordered row pairs $(a,b)$ and $(c,e)$ so that $q=ac\cap be$. Denote homogeneous representatives of finite points $a,b,c,e$ by $A,B,C,E$, with last coordinate one. There are nonzero signed differences $s=b_x-a_x$ and $t=e_x-c_x$. Writing $H=(1,0,0)$,
$$
 B=A+sH,\qquad E=C+tH,\qquad
 \frac{A}{s}-\frac{C}{t}=\frac{B}{s}-\frac{E}{t}.
$$
This nonzero vector lies on the homogeneous lines for both cross carriers, so its projective direction is $q$. The equality after clearing denominators is [checked in Lean](OppositeVertex.lean).

Encode every ordered pair of distinct marks on the same horizontal row by $A/s\in\mathbb R^3$. There are at most $(k-2)n$ lifts, because each row already contains $p$ at infinity and can have at most $k-1$ finite marks. The encoding is injective: the direction of the lift gives $a$ and its last coordinate determines $s$. Every affine line in the lift space contains at most $K=k(k-2)$ lifts. Its projective directions lie on one projective line or all coincide, so there are at most $k$ distinct first row endpoints, each repeated at most $k-2$ times.

The ordered pair of row lifts determines the four finite row endpoints and the two carrier rows. If it arises from a quadrilateral, the point $q$ and both other carriers are then determined. Thus it suffices to count ordered pairs of lifts $v,w$ for which the direction $[v-w]$ belongs to the transformed curve.

## Difference pairs in a nonlinear cone

We use the following claim. Let $\Sigma\subset\mathbb C^3$ be an irreducible hypersurface defined by a nonzero homogeneous polynomial of degree $b\ge2$. Let $U\subset\mathbb R^3$ be finite and assume at most $K$ points on any affine line. Then the number of ordered pairs $v,w\in U$ with $v-w\in\Sigma$ is $O_{b,K,\epsilon}(|U|^{3/2+\epsilon})$ for each $\epsilon>0$.

First, distinct translates of $\Sigma$ are distinct hypersurfaces. Otherwise their defining irreducible polynomials would differ by a scalar, and the leading homogeneous parts show that scalar is one. Translation invariance along a nonzero vector implies the directional derivative vanishes, by iterating the translation and using a polynomial identity in the integer iterate. In suitable coordinates the defining polynomial would then be homogeneous in two variables, which factors over $\mathbb C$ in degree at least two.

Take the bipartite graph given by $v-w\in\Sigma$. Choose an integer $h>b^2\max(K,b^3)$. Suppose there is a complete bipartite graph with $h$ distinct vertices on each side. The common neighbors of two distinct vertices on the first side lie on the intersection of two distinct translates of $\Sigma$. By Bézout, it has at most $b^2$ irreducible components, each of degree at most $b^2$. Some component $\Gamma$ therefore contains more than $\max(K,b^3)$ vertices from the second side. It is a nonlinear irreducible curve, since a complex line containing two real points is the complexification of a real line. For each vertex $v$ on the first side, $\Gamma\subset v+\Sigma$ by Bézout, since otherwise that translate could contain at most $b\deg\Gamma$ points of $\Gamma$. Here $-\Sigma=\Sigma$ by homogeneity.

Now use two distinct vertices of the second side on $\Gamma$ and apply the same reasoning to the first side. There is a nonlinear irreducible curve $\Delta$ containing more than $\max(K,b^3)$ vertices from the first side. For **every** $w\in\Gamma$, each of these vertices is in $w+\Sigma$. Bézout now gives $\Delta-\Gamma\subset\Sigma$.

### A nonlinear cone cannot contain sums of two nonlinear curves

For completeness, suppose curves $\Delta$ and $-\Gamma$ of the indicated kind have their sum in $\Sigma$. Use local complex analytic parametrizations $f(u),g(v)$ of smooth arcs. Generically $f'$ and $g'$ are independent. Otherwise, fixing any one nonzero derivative would force the other curve to be a line. The map $z=f(u)+g(v)$ therefore has differential of rank two and its image is Zariski dense in the irreducible surface $\Sigma$. Work on a connected product of small parameter disks where the image points are smooth, nonzero and have rank two.

Let $P$ define $\Sigma$ and let $N=\nabla P(z)$. Homogeneity gives $N\cdot z=0$ and $\operatorname{Hess}(P)(z)z=(b-1)N$. In particular $z$ is a nonzero vector in the radical of the Hessian bilinear form restricted to the tangent plane. The tangent plane is spanned by $f',g'$. Differentiating $P(f+g)=0$ in both parameters shows that the mixed Hessian entry is zero. The two diagonal entries are $-N\cdot f''$ and $-N\cdot g''$. Their product vanishes, so one of the analytic factors vanishes identically on the product of disks. After exchanging the curves suppose it is $N\cdot f''$.

Then $\det(f',g',f'')=0$ identically, since the tangent plane is the kernel of $N$. For some $u$ the vectors $f',f''$ are independent. Otherwise the direction of $f'$ would be locally constant and the algebraic curve would be a line. The vectors $g'(v)$ thus lie in one fixed two-dimensional vector plane $W$. Their span is exactly $W$ since the second curve is nonlinear. At each $u$ where $f',f''$ are independent their span must also be $W$. Hence all the $f'$ and $g'$ on these disks lie in $W$, by continuity in $u$. The local image $f+g$ lies in an affine plane, contradicting its density in the irreducible nonlinear surface.

This rules out the complete bipartite graph above. The relation $P(v-w)=0$ has bounded semialgebraic complexity in $\mathbb R^3\times\mathbb R^3$. Theorem 1.1 of Fox, Pach, Sheffer, Suk and Zahl gives the difference-pair estimate by taking the two ambient dimensions equal to three. The classical Kővári–Sós–Turán bound alone also gives a power saving, with exponent $2-1/h$. [Fox, Pach, Sheffer, Suk and Zahl](https://arxiv.org/abs/1407.5705)

## Finishing the planar bound

Apply the cone estimate to each nonlinear absolutely irreducible real component of the transformed curve, homogenizing its defining polynomial to get the cone. The curve may be singular. Linear components contain at most $k$ marked points each, and components different from their complex conjugate contain only $O_d(1)$ real marks by Bézout. Directions belonging to these exceptions can be counted individually. For a fixed direction $q$, each lift $v$ has at most $K-1$ other lifts on the affine line through $v$ in that direction, so those directions cost $O_{d,k}(n)$ pairs. Summing over factors gives $O_{d,k,\epsilon}(n^{3/2+\epsilon})$ quadrilaterals for each fixed $p$ opposite a vertex on the curve. Summing over $p\in S$ proves the claim.

The fixed-$p$ bound also controls the set of frequently opposite marks. If $\alpha>0$ and $p$ is fixed, define this set by requiring each $q$ to be opposite $p$ in at least $\alpha n$ quadrilaterals. Every degree-at-most-$d$ curve contains $O_{d,k,\epsilon}(\alpha^{-1}n^{1/2+\epsilon})$ of those $q$. On the other hand, a family of at least $\delta n^3$ quadrilaterals supplies $\Omega_{k,\delta}(n^2)$ such opposite pairs for a suitable fixed $\alpha=\alpha(k,\delta)>0$. For the latter count, each quadrilateral contributes three unordered opposite pairs and a fixed pair contributes at most $O_k(n)$ quadrilaterals by the fixed-direction lift estimate.

In the exact live transversal branch, one can prune to a core where each vertex is incident to $\Omega_\delta(n^2)$ retained quadrilaterals: prune below half the original density times $n^2$, charging each lost quadrilateral at its first deleted vertex. There are at most $O_k(n^2)$ quadrilaterals through any fixed point by the row-pair lift, so the core has linear size. Any fixed-degree curve capturing a linear fraction of such a core would touch cubically many retained quadrilaterals, against this estimate. Thus any proposed finite-incidence extraction in this branch needs geometry strong enough to exclude a dense quadrilateral core, since such a core cannot admit that concentration.

An [abstract design example](FiniteDesigns.md) shows why finite grid overlap and density alone cannot force seed growth.

The homogenized lift equality was checked in Lean 4.33.1. The cone argument, incidence bound and pruning argument are paper proofs.
