# A fixed-density limit on seed propagation, and a way to join local cubics

## Nine initial marks can reach a vanishing fraction

Take $r=10$, $m\ge 3$, $q=2m+1$, and $D=\{-m,\ldots,m\}^r$. Make three copies of $D$ labeled $A,B,C$. There is an integer planar realization in which $a_x,b_y,c_z$ form an original three-point line exactly when $x+y+z=0$. Take $b=6m+5$, encode $x$ by $\sum_{i=0}^{r-1}x_i b^i$, and add $b^r$, $3b^r$ or $-4b^r$ according to the role. Map the resulting integer $t$ to $(t,t^3)$. Three distinct such marks are collinear exactly when their three parameters sum to zero, by the Vandermonde determinant. Reducing modulo $b$ and dividing through successively shows that the three coordinate sums must each vanish in every position. The three role tags must then sum to zero, which requires one of each role. The same positional argument gives injectivity. Every selected line is exact-three in the entire original ambient set.

There are $n=3q^r$ marks and $L=(3m^2+3m+1)^r$ original lines. In one coordinate there are $\sum_{i=-m}^m(q-|i|)=3m^2+3m+1$ permitted pairs. The least degree of a mark is $(m+1)^r$. Thus $L/n^2\to(3/4)^r/9>0$ and the minimum degree is a fixed positive fraction of $n$. The six ordered pairs per original carrier can all be used in Green's input.

Start with **any** nine original marks. Even if one may add the third mark on *every* original line with two reached marks, all reached coordinate vectors stay in the rational linear span of the initial vectors. Each new vector is minus the sum of two old ones. This includes every eight-of-nine completion on a grid of original lines, because the missing mark shares a row with two reached marks. The span is proper in $\mathbb Q^{10}$. Some coordinate axis has its standard vector outside the span, so deleting that coordinate is injective on the span. There are at most $q^9$ reached marks per role, a fraction at most $1/q$ in that role. This bound applies to seeds chosen after inspecting the entire configuration. More generally, $s$ seeds admit the same obstruction in dimension $s+1$. The fixed density in that statement is allowed to depend on $s$. [Kernel-checked closure and cardinal bound](SeedClosure.lean)

The original marks all lie on $y=x^3$. A pencil from six core carriers already detects all their pairs. Use consecutive indices $1,2,3$ in a single coordinate at zero in every other coordinate, taking $m\ge 6$ so that the third indices occur. The cyclic and reverse cyclic triples of carriers have the same nine marks. The cubic is a member of their pencil. Evaluating the equation detects points that no seed-propagation certificate can reach.

## Simultaneous obstruction to complete rectangles and propagation

The box can be combined with the residue construction in [the main note](README.md). In the identity circle of a real elliptic curve with a flex as origin, choose an element of order $p\equiv1\pmod{120}$ prime and $r$ real angles rationally independent together with $1$. They give an injective homomorphism $\mathbb Z/p\mathbb Z\times\mathbb Z^r\to\mathbb R/\mathbb Z$. Use the index set $Q\times D$ in each of three cosets with offsets $u,v,-u-v$. Choose offsets independent modulo the index subgroup to exclude other role patterns. In the third role as well as the first two use $Q$ for the nonzero quadratic residues. The chord law gives the simultaneous zero-sum tests on the torsion and free indices. A real projective transformation with line at infinity missing all finitely many marks yields a configuration in the affine plane.

The number of ambient marks is $n=3(p-1)q^r/2$. The selected original family has size
$$
 L=\frac{(p-1)(p-5)}8 (3m^2+3m+1)^r .
$$
Its minimum degree is $(p-5)(m+1)^r/4$. As $m,p$ tend to infinity, $L/n^2\to (3/4)^r/18>0$. In any two roles, a complete original rectangle projects to a complete residue rectangle. It therefore has at most $p q^{2r}$ pairs, or $O(n^2/p)$. The rational-span argument on the free indices bounds any nine-mark chord closure by $(p-1)q^9/2$ marks per role, at most a $1/q$ fraction. Both limitations hold simultaneously for every choice of roles and seeds. With free index zero, the six original carriers from the residue seed generate one shared pencil that agrees on all $L$ selected pairs.

## Joining local cubics across ten common marks

Suppose an ambient realization has fixed line cap $k$. Split two roles into disjoint blocks of $t$ marks each, taking $t\ge\max(10,k+2)$. Join a pair of blocks when their $t^2$ original carriers realize an interval addition table as in [the propagation argument](README.md), with $2t-1$ distinct third marks in the third role. The third marks of different block pairs may overlap. The local cubic passes through all $t$ marks of each block and all $2t-3$ interior third marks.

This cubic is geometrically irreducible. Its $4t-3$ distinct certified marks exceed the capacity $3k$ of three lines. For a line plus an irreducible conic, every carrier with three certified marks must have a certified mark on the line. Only the two extreme sums can lack a certified third mark. At most $k$ marks on the line account for at most $kt$ carriers in this block pair, whereas $t^2-2>kt$. Lower degrees are excluded by the same counts. Any two incident block edges have $t\ge10$ shared marks on their cubics. Bézout forces these two irreducible cubics to agree. An entire connected component of the block graph therefore lies on one cubic, which belongs to the seed pencil of any edge of that component. This implication uses collections of independently constructed cubics. Its proof can certify marks beyond the rational span of a single seed.

For example, if a fraction $\gamma>0$ of all possible block pairs are edges and the two roles have $a,b$ blocks, write $e_i,a_i,b_i$ for the edge and side sizes in each component. Then
$$
 \sum_i\sqrt{e_i}\le\sum_i\sqrt{a_i b_i}\le\sqrt{ab},
 \qquad \max_i e_i\ge \frac{(\sum_i e_i)^2}{ab}\ge\gamma^2 ab .
$$
This gives at least $\gamma^2 abt^2$ original matching endpoint pairs in a *single core-chosen pencil*. Whenever $at$ and $bt$ are fixed positive fractions of the original $n$, this supplies the desired $\beta n^2$ witness. All counts refer to the original carriers of the block edges.

This criterion applies to the simultaneous obstruction even if its real realization is supplied only through the stated incidences and the line cap. In each of the first two roles keep the inner free box $[-\lfloor m/2\rfloor,\lfloor m/2\rfloor]^r$. Partition each fiber in the first free coordinate into intervals of length $t$, omitting fewer than $t$ indices per fiber. Both retained roles have linear size for fixed $r,t$. For any compatible pair of torsion indices, *every* pair of their blocks gives a full local interval table: the other coordinates are fixed and every sum stays in $D$. All torsion fibers have the same number of blocks. The edge density in the resulting block graph is therefore $(p-5)/(2(p-1))$, tending to $1/2$. Cubic agreement follows from the component estimate despite the absence of large complete rectangles and despite the failure of all nine-mark chord closures.

For a general dense core, the missing implication is still the existence of sufficient local cubic agreement. Density forces many finite complete bipartite graphs, but it does not prescribe the third-mark coincidences in an interval addition table. The argument above uses those coincidences.
