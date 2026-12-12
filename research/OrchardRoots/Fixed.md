# Fixing one mark on each line

Take a family of records $(x_i,y_i,z_i)$ on a set $A$ of at most $n$ points, with at most $k$ on a line. Each record consists of three distinct collinear points. Require only that $(x_i,z_i)$ identify the record. We call $y_i$ its pivot. No betweenness is assumed.

Keep each pivot fixed. Assign a velocity $u(x)$ to each first endpoint and $g(z)$ to each last endpoint. At a repeated mark in a given role the velocity must be the same. Even if a point occurs in different roles, the variables of those roles are separate. Write $[a,b]$ for the determinant of two planar vectors. The test on each record is the first derivative of collinearity,

$$
 [u(x_i),z_i-y_i]+[x_i-y_i,g(z_i)]=0.
$$

Call a first endpoint **mobile** if every vector in the plane is possible as its velocity in some solution of *all* these linear equations. Different endpoints may use different solutions. No claim of finite deformation is needed.

## Results

Fix $k$ and $\delta>0$. For sufficiently large $n$, if there are at least $\delta n^2$ records and every first endpoint is mobile, there are two nonzero polynomials $F,G$ of total degree at most six each, such that

$$
 F(x_i)=G(z_i)=0
$$

for at least $c(k,\delta)n^2$ of the **same indices**. This is [mobile_curves](MobileCurves.lean).

* [mobile_cubic](MobileCubic.lean) applies to the planar partial Latin tables used in Green 69. Under the same density and mobility conditions, a single cubic of degree at most three contains **all three marks together** on a positive fraction of the specified records. It uses [same_triples](SameTriples.lean) without any advance information about the pivot marks.
* [few_mobile](MobileFour.lean) applies to arbitrary selections of three marks on each of distinct four-point lines in a real plane set with no five collinear. The number of such lines with mobility on the family is $o(n^2)$. The product $FG$ has degree at most twelve and hits two marks of each retained line. This contradicts [few_secants](FewSecants.lean) at any fixed positive density.

One can first restrict to any subfamily. A motion on the whole family is still a motion on the restriction, and testing mobility just on the restriction allows still more velocities.

## 1. One pair of motions

By [simultaneous_motion](MobilePoints.lean) we may take two solutions $(u,g),(v,h)$ with $[u(x),v(x)]\ne 0$ at **every** designated mobile first endpoint simultaneously. First choose a solution with nonzero horizontal component at every such point. Then choose a second solution with nonzero determinant against the first at all of them. Each step avoids finitely many proper linear subspaces. In the proof we add a scalar multiple of a new solution and exclude at most one bad scalar per old test.

Represent the records by their endpoint pairs $E$. Put $z-y=s(x,z)(x-y)$ on each edge. Then $s$ is nonzero and the velocity equations are equivalent to

$$
 s(x,z)[x-z,u(x)]=[x-z,g(z)]
$$

and the same identity for $v,h$. See [AtRest](AtRest.lean).

## 2. Avoid a constant ratio before choosing the reference rows

For a fixed row $a$, call another row $x$ exceptional if for at least $n/R$ common neighbors $z$ one has $s(x,z)=t_x s(a,z)$ with the same nonzero $t_x$. There are uniformly $o(n)$ exceptional rows for fixed $R$. Otherwise the actual marked triples would give quadratically many agreements

$$
 t_x(x-y)=s(a,z)^{-1}(z-y),
$$

contradicting the [spatial bound](Spatial.md). See [RatioNeighbors](RatioNeighbors.lean).

Select $k+3$ distinct rows with no exceptional pair among them. At each step delete rows already chosen and their exceptional rows, then select a new row and retain edges whose column is a neighbor of that row. If the remaining graph has $e$ edges, averaging gives a row retaining at least $e^2/n^2$ edges. In [choose_frame](ChooseFrame.lean) the resulting denominator $K$ in $n^2\le K|U|$ is fixed independently of $R$. This lets us use $R=2K$ from the outset. Every column of $U$ is adjacent in the original graph to all the reference rows.

## 3. Two velocities give a polynomial test on the columns

For reference rows $a,b$, form

$$
 P_{ab}(z)=[a-z,b-z],\qquad
 Q_{ab}(z)=
 \det\begin{pmatrix}
 [a-z,u(a)] &[a-z,v(a)]\\
 [b-z,u(b)] &[b-z,v(b)]
 \end{pmatrix}.
$$

$P$ has degree one and $Q$ has degree at most two. When $a\ne b$, the linear term of $Q$ about $a$ cannot vanish identically. Indeed the first row ranges over the plane to first order and the second row at $a$ is nonzero. The velocity equations give

$$
 s(a,z)s(b,z)Q_{ab}(z)=[g(z),h(z)]P_{ab}(z).
$$

These calculations are in [TwoFrames](TwoFrames.lean).

On every common column, $Q_{ab}Q_{cd}P_{ad}P_{cb}=Q_{ad}Q_{cb}P_{ab}P_{cd}$. If an equality fails as a polynomial identity, its nonzero difference of degree at most six contains all the common columns. Otherwise the factor argument in [FactorPattern](FactorPattern.lean) gives distinct $a,b,c$ with $Q_{ab}P_{ac}=tQ_{ac}P_{ab}$ for a nonzero constant $t$. Away from $Q_{ac}P_{ab}=0$ we get $s(c,z)=t s(b,z)$. By construction fewer than $n/(2K)$ columns can remain off this curve. Each such column costs at most $n$ edges. See [SexticRatios](SexticRatios.lean) and [ColumnSextic](ColumnSextic.lean).

## 4. The same edges in both roles

On a positive density of original pairs the last endpoints now lie on some $G=0$ of degree at most six. If $[g(z),h(z)]\ne0$ on a positive density of these, apply the column result with the two roles reversed. It gives a second curve through the first endpoints on a further dense subset.

In the singular case suppose a positive density has $G(x)\ne0$ and $[g(z),h(z)]=0$. Select two rows $a,b$ with more than $2k+12$ common columns there. At those columns $Q_{ab}=G=0$. A reducible quadratic covers at most $2k$ such points and Bézout forces an irreducible conic to divide $G$ if there are more than twelve common points. But $Q_{ab}(a)=0$ and $G(a)\ne0$. This gives the contradiction in [SingularSextic](SingularSextic.lean), completing [both_sextics](BothSextics.lean).

## Scope

Positive density alone has not been shown to imply mobility. These results constrain the possible loss of rank when a pivot is held fixed. They leave the unconditional Green and Erdős problems open.
