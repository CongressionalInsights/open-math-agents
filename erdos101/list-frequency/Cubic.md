# Partial transversals of a cubic grid

Suppose the $A,B,C$ marks of the grid are on a single geometrically irreducible real projective cubic, with $m$ marks in each of these three classes. Then any fourth mark is on at most
$$
 \left\lfloor\frac{6m+6}{7}\right\rfloor
$$
grid carriers. Consequently the fourth pool has size at least $\lceil 7m^2/(6m+6)\rceil$. This bounds the reuse of **each** fourth mark even when the grid has many different cross-ratios. For a fixed cross-ratio orbit, whether or not there is a grid, a point off such a cubic lies on at most six lines with three distinct real cubic marks of that shape.

Bogya, Korchmáros and Nagy proved constant cross-ratio for a 3-net in perspective position (Proposition 2.3). Their Proposition 5.1 and Theorem 5.2 analyze seven constant-shape secants of an irreducible cubic, using a binary invariant of degree six. The argument here combines that degree with the $m-k$ interpolation bound on a **partial** transversal, where the shape can vary. [Classification of k-nets](https://arxiv.org/abs/1601.08009) · [Rational shape map on a partial transversal](Grids.md)

## An interpolation bound for a cubic pencil

Fix a real point $O$ off an irreducible real cubic. Parameterize its pencil by $v\in\mathbf P^1$. Suppose that on $k>0$ distinct directions there are three distinct real cubic points. Order them on each such line. With $O$ as infinity, use any affine coordinate on that line and write the three values as $z_1,z_2,z_3$. The number
$$w=(z_3-z_1)/(z_2-z_1)$$
does not depend on the affine coordinate. If these ordered values agree on the $k$ directions with a real rational map $w(v)$ of degree $u$, then $k\le6+6u$. Ordering may vary from line to line. A constant map has degree zero.

Take projective coordinates with $O=[0:0:1]$. The cubic has nonzero coefficient of $z^3$ because $O$ is off it. Make that term monic and translate $z$ by a linear form in $x,y$ to obtain
$$ z^3+p(x,y)z+q(x,y)=0,$$
where $p,q$ are binary forms of degrees two and three. On each direction the translation preserves the normalized value $w$. For the normalized triple $(0,1,w)$, translating by its mean gives depressed-cubic coefficients
$$S(w)=-(w^2-w+1)/3,\qquad T(w)=(1+w)(2-w)(2w-1)/27.$$
Indeed the centered roots are $-(1+w)/3,(2-w)/3,(2w-1)/3$. Scaling by $z_2-z_1$ multiplies $S,T$ by the square and cube of that scale respectively. Consequently
$$q(v)^2 S(w(v))^3=p(v)^3 T(w(v))^2$$
on each selected direction.

Represent $w=a/b$ by relatively prime binary forms of degree $u$, choosing the same convention for the constant case. Replacing $S,T$ by $b^2 S(a/b),b^3 T(a/b)$ makes the difference of the two sides a homogeneous binary form of degree $6+6u$. We show it is nonzero. Pick an affine chart of the direction pencil and work in the real rational function field. The polynomial $z^3+pz+q$ is irreducible there: a factor over the fraction field would give one after dehomogenization by Gauss's lemma and then a projective factor. The constant coefficient $q$ is therefore nonzero. Also $p$ is nonzero, since on a direction with three distinct centered real roots it is minus half the sum of their squares. The rational function $S(w)$ is nonzero over this formally real field. If the displayed identity held identically, it would also force $T(w)\ne0$.

Set $\lambda=qS(w)/(pT(w))$. The identity gives $\lambda^2S(w)=p$ and $\lambda^3T(w)=q$. Then $-\lambda(1+w)/3$ would be a root of $z^3+pz+q$ in the rational function field, a contradiction. The nonzero binary form thus has at most $6+6u$ distinct projective zeros. This proof covers singular irreducible cubics as well. [Lean verification of the root reconstruction and counting implication](ListFrequency.lean)

For one fixed orbit choose an ordering on each of its lines giving a single $w$, so $u=0$. This bounds that carrier count by six per fourth mark, or $6b$ for $b$ possible off-cubic marks. In the grid, any fourth mark on at least one carrier is off the cubic by the degree-three line section. For its $k$ carriers the partial-transversal theorem gives a rational shape map of degree $u=m-k$, including the constant case $k=m$. Passing to the convention with $O$ last composes with a fixed fractional linear transformation, preserving degree. Substitution gives $k\le6+6(m-k)$, as claimed.

For instance, with $m=20$, no single fourth point can cover more than 18 grid carriers, and at least 23 fourth points are necessary (using the integer cap $\lceil400/18\rceil$). This is a local obstruction. An arbitrary dense four-point-line family need not carry a cubic grid.
