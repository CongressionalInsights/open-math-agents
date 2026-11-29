# Supported pairs in projected grids

Suppose a finite planar configuration has $n\ge2$ marks and maximum line occupancy $k\ge3$. Encode the marks injectively in a real coordinate space, with at most $q\ge2$ distinct values in each coordinate. Assume every original collinear triple stays collinear in the encoding. The encoding may introduce extra collinearities. The number $L$ of original lines with at least three marks satisfies
$$
 L\le 8(k-2)n^2\frac{\log q}{\log n},
 \qquad
 P(S)\le k(k-1)L.
$$
Thus every sequence admitting an incidence-preserving encoding with $q=n^{o(1)}$ has $P(S)=o(n^2)$ for fixed $k$.

## Proof

Assume $L>0$. Treat the marked points on each of the $L$ lines as a labeled edge of size between three and $k$. Distinct edges share at most one vertex. Delete vertices with current degree less than $L/(2n)$, discarding original edges at the first deletion of any of their marks. At most $L/2$ edges are lost and all surviving ones retain all their marks. Let $s$ be the size of the core. Surviving edges consume three or more pairs each, so $\binom{s}{2}\ge3L/2$.

Construct a matrix with columns indexed by surviving vertices. For every unordered triple of a surviving edge, encode its three points and take their affine dependency as a row. The three row coefficients are all nonzero because the encoded points are distinct and collinear. Each row has three nonzero entries. At any vertex each surviving edge through it contributes a triple containing it, so the corresponding column has at least $L/(2n)$ entries. Two columns share at most $k-2$ rows, because their two vertices share at most one original edge and that edge has only $k-2$ possible third vertices.

The vector of ones and the vectors of all encoded coordinate evaluations lie in the nullspace. If the affine dimension of the encoded core is $r$, these vectors span a space of dimension $r+1$. The scalar design-matrix rank theorem bounds that dimension by
$$
 r+1\le \frac{s}{1+L/(4n(k-2))}\le \frac{4(k-2)n^2}{L}.
$$
The affine dimension bound here follows from the design-matrix theorem. This is the same type of dimensional conclusion as the average-case Sylvester–Gallai theorem cited by Green. [Dvir, Garg, Oliveira and Solymosi, Theorem 1.4](https://arxiv.org/abs/1610.08923) · [Barak, Dvir, Wigderson and Yehudayoff](https://arxiv.org/abs/1009.4375)

The additional input is the range of the coordinates. Some $r$ coordinate axes give an injective projection on the $r$-dimensional affine span, by taking a nonsingular minor of a basis of its direction space. There are at most $q^r$ values of these $r$ coordinates, so $\log_q s\le r$. If $L\ge n$, then $s\ge\sqrt n$, and the two inequalities give the claimed bound. If $L<n$, the bound follows from $\log_2 n\le n$ for $n\ge2$. Each original line contributes at most $k(k-1)$ ordered pairs to $P(S)$.

## Application to the escape family

The two-sphere family uses points in dimension $D$ with at most $3M$ values per coordinate, starting from the integer box of side length $M$. Each line meets each sphere in at most two points, so $k=4$. The number $n$ of marks is at least $M^D/(DM^2+1)$. The generic planar projection used in the construction preserves precisely its collinear triples. For $M=2^D$, the displayed bound gives $P(S)=O(n^2/\sqrt{\log n})$. When $M$ is fixed at each stage and $D$ is chosen sufficiently large to obtain the earlier slowly growing cap on intersections with curves, $\log(3M)/\log n$ also tends to zero by construction. Thus the escape family has small fixed-degree intersections and nearly quadratic counts, but its normalized ordered-pair density tends to zero even after including all lines with exactly three marks. [Escape construction and its parameters](../curve-extraction/CurveAvoidance.md) · [Solymosi and Stojaković](https://doi.org/10.1007/s00454-013-9526-9)

The rank estimate in the given plane controls the dimension of an affine span. To bound the cardinality through that dimension, the proof also needs an encoding with few values in each coordinate. No such encoding for arbitrary positive-density configurations follows here. Bounded-degree extraction for occupancy four is a separate open step.
