# Bounded-degree capture from aligned joins

**Later result.** [Two curves suffice](Cross.md) proves the cubic conclusion for aligned joins and reduces both original questions to sparse pairing alone.

## What this settles

Fix a positive integer $k$ and $\delta>0$. Take at most $n$ points in the real affine plane, with at most $k$ on a line. Suppose a table contains at least $\delta n^2$ records. Each record has a row $a$, a column $b$, and a pivot $y$. Each row supplies an ordered list of $m=k+3$ points $x_i(a)$, and each column an ordered list $z_i(b)$ of the same length. All these points and the pivots belong to the original set.

* Each pair $(a,b)$ and each pair $(a,y)$ determines at most one record.
* For any fixed $i$, the point $x_i(a)$ identifies the row and $z_i(b)$ identifies the column.
* In each record, the joins $x_i(a)z_i(b)$ are distinct lines through the same $y$, with three distinct marks on every join.

**Theorem.** There are constants $D,c>0$ and $N$, depending only on $k,\delta$, such that for $n\ge N$ a nonzero real polynomial of total degree at most $D$ vanishes on at least $cn$ original points.

[Table](DenseRows.lean), [Cell](RayQuadrics.lean) and [table_curve](AlignedCapture.lean) give the hypotheses and conclusion. The encoded row and column labels are the lists themselves. The theorem allows the lists and graph to vary with $n$.

The applications use the exact conjecture statements and the reductions in this repository.

* [Physical](Physical.lean) and [WeakJoins](WeakJoins.lean) convert the marked lines of [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977) into this table. The theorem **erdos_of_pairing** deduces Erdős 101 from the sparse-pairing hypothesis H1 alone.
* [EnergyCapture](EnergyCapture.lean) proves **high_energy_curve**. In a tripartite partial Latin table of collinear triples, Reidemeister energy $\ge\eta n^5$ for fixed $\eta>0$ forces bounded-degree capture. [The counting argument](Energy.md) provides the necessary joins. Only the low-energy branch remains for this approach to Erdős 101. Its conclusion can also allow any fixed degree depending on the density.
* [R5Bridge](R5Bridge.lean) proves **erdos_of_r5_low**. The exact hypothesis H4 of [Green R5](../../reductions/Green69.green_69.R5.lean) would suffice by itself.

The two sufficient hypotheses are still open here. In particular, the fixed degree $D$ need not be three. Green 69 asks for a cubic. [The subsequent proof](Web.md) achieves degree three in the high-energy case by following the same cube IDs through eight applications of an endpoint estimate.

## 1. Keeping a bounded list of actual neighbors

Work by contradiction with a set on which each nonzero polynomial of any of the bounded degrees used below vanishes on at most $\epsilon n$ points. The proof chooses $\epsilon$ after fixing the counting losses. It will give a uniform degree and a uniform positive fraction.

Write a marked pivot on a join as

$$
y=s_i x_i+(1-s_i)z_i,\qquad s_i\ne0,\quad s_i\ne1.
$$

The coefficients may depend on the entire record. For planar vectors let $[p,q]$ denote their determinant. Three joins through $y$ satisfy the polynomial equation

$$
\sum_{\mathrm{cyc}(i,j,h)} [x_i,z_i]\,[x_j-z_j,x_h-z_h]=0.
$$

Move the row to $x+\varepsilon u$ with $\varepsilon^2=0$. Regard the left side as a function of the entire moving row and the indices $i,j,h$, while holding the column fixed. As the column varies, these functions span a finite-dimensional real vector space of dimension at most $M=M(m)$. This follows just by expanding sums and products of coordinate functions, as checked in [JoinTests](JoinTests.lean). A linear dependence between column tests holds for all first-order motions.

[SpanSelection](SpanSelection.lean) and [Prepared](Prepared.lean) keep a positive fraction of the original records and select at most $M$ actual columns. Every retained row is adjacent in the original graph to every selected column. The tests for these columns span the test for every retained column.

Here is the count. Start with an empty list. If half the remaining edges have their tests in the current span, keep those edges and finish. Otherwise take the edges whose tests are outside. If there are $e$ such edges, summing squared row degrees gives at least $e^2/n$ ordered pairs sharing a row. Fixing the column of the first edge retains at least $e^2/n^2$ second edges, all with that column as an actual neighbor of their row. Add this column to the list. The dimension increases strictly, so there are at most $M$ such steps. At every step the surviving edge count is still at least a fixed positive multiple of $n^2$.

## 2. Moving one endpoint in two directions

Fix one slot, say slot $0$. For the selected columns the following fact is uniform in their coordinates.

**Motion lemma.** There is one nonzero polynomial of bounded degree in the two coordinates of $x_0$ such that, off its zero set, every row satisfying the selected concurrence equations can be moved to first order with any prescribed velocity of $x_0$. All selected equations remain true to first order and all selected columns are held fixed.

The proof in [Infinitesimal](Infinitesimal.lean), [AvoidCurve](AvoidCurve.lean) and [MovingJoins](MovingJoins.lean) is algebraic. Suppose there is no such degree bound. For each degree $d$ choose a system for which the obstructed rows escape every nonzero polynomial of degree at most $d$ in $x_0$. Form a limit field with a coefficient subfield containing all sequences depending only on $d$, in particular all selected columns.

One can choose an obstructed row whose $x_0$ is algebraically independent over that subfield. To see the simultaneous choice, index the limit by finite sets of polynomial tests with sequence coefficients. For each finite set take $d$ equal to the sum of the degrees and specialize the tests at that $d$. The product of the nonzero specializations is nonzero and has degree at most $d$. Some obstructed row avoids it. An ultrafilter containing the tails of the finite-set order gives the desired independence, since every polynomial over the coefficient subfield lifts to a test.

Now send the independent pair to itself plus the prescribed velocity times $\varepsilon$. This homomorphism extends to the limit field by formal smoothness, using localization and characteristic zero. Its reduction modulo $\varepsilon$ is the identity and it fixes the coefficient field. Applying it to the concurrence equations gives the required motion. The equations and indices involved are finite, so they also hold at an actual obstructed row, a contradiction. This is a first-order argument, with no claim that finite motions integrate to a smooth family.

Each exceptional value of $x_0$ accounts for at most $n$ records. After removing the exceptional rows, choose two motions $u,v$ on each remaining row with

$$
u_0=(1,0),\qquad v_0=(0,1).
$$

They preserve concurrence to first order at **every retained neighbor** by the span property. The geometric pivot itself can change differently at each neighbor.

## 3. A polynomial identity in the pivot

Fix a remaining row. In the variable $Y\in\mathbb R^2$ put

$$
P_{ij}(Y)=[x_i-Y,x_j-Y],\qquad
r_i(Y)=([x_i-Y,u_i],[x_i-Y,v_i]),\qquad
Q_{ij}(Y)=[r_i(Y),r_j(Y)].
$$

For distinct slots, $P_{ij}$ has degree one and $Q_{ij}$ has degree at most two. Both vanish at $x_i$ and $x_j$. At any actual neighboring pivot $y$, $P_{ij}(y)\ne0$ by distinctness of the joins.

Translate the origin to $y$ in the three-join equation. Its derivative for the first motion, multiplied by $(1-s_i)(1-s_j)(1-s_h)$, gives

$$
s_i[x_i-y,u_i]P_{jh}(y)+s_j[x_j-y,u_j]P_{hi}(y)
+s_h[x_h-y,u_h]P_{ij}(y)=0.
$$

Use the same equation for $v$ and take the determinant with $r_i(y)$. This gives

$$
s_j Q_{ij}(y)P_{ih}(y)=s_h Q_{ih}(y)P_{ij}(y). \tag{1}
$$

[Linearization](Linearization.lean) derives this directly in the ring of dual numbers. Multiplying by the corresponding equation with indices $(k,h,j)$ and canceling $s_js_h$ gives

$$
Q_{ij}Q_{kh}P_{ih}P_{kj}=Q_{ih}Q_{kj}P_{ij}P_{kh}. \tag{2}
$$

Each side has degree at most six. A row with more than $\epsilon n$ records has that many **distinct** pivots. Thus (2) is an identity of polynomials on every such row by the avoidance assumption. Discarding all shorter rows costs at most $\epsilon n^2$ records.

Some $Q_{0j}$ is a nonzero polynomial. Indeed, if $Q_{0j}$ vanishes identically, evaluation at $Y=x_0-w$ for $w=(\pm1,0),(0,\pm1),(1,1)$ forces $u_j=v_j=0$, using $x_j\ne x_0$. Two stationary slots would force the two independent velocities of slot zero to be parallel to the same join. See [RayQuadrics](RayQuadrics.lean). At an actual pivot off the zero set of this one nonzero quadratic, (1) propagates nonvanishing to **every** $Q_{ij}$ for $i\ne j$. Such a pivot exists on each retained row. Discard the zero set, losing at most another $\epsilon n$ records per row.

## 4. Factoring the identity

We show that some indices $i,j,h$, all distinct, give a constant nonzero factor between $Q_{ij}P_{ih}$ and $Q_{ih}P_{ij}$. Equation (1) then makes $s_h/s_j$ constant along the surviving part of this row.

**Case A.** Suppose $P_{ij}$ does not divide $Q_{ij}$. Choose three slots off the line $x_i x_j$. This is possible since $m=k+3$. Take any two of them, $a,b$. Apply (2) with $k=a,h=b$. The prime $P_{ij}$ divides neither $P_{ib}$ nor $P_{aj}$, so it divides $Q_{ab}$. The remaining factor has degree at most one and vanishes at $x_a,x_b$. Consequently

$$
Q_{ab}=\lambda_{ab} P_{ij}P_{ab}\qquad(\lambda_{ab}\ne0).
$$

Use two such pairs with a common slot.

**Case B.** Otherwise write $Q_{ij}=P_{ij}B_{ij}$ for every distinct pair. The nonzero factors $B_{ij}$ have degree at most one. For any four distinct indices, (2) gives $B_{ij}B_{kh}=B_{ih}B_{kj}$. If $B_{ij}$ has degree one, primality forces one of the two factors on the right to be proportional to it. If $B_{ij}$ is constant, one factor on the right is constant by degree. Either way two proportional factors share an index.

[DegreeOne](DegreeOne.lean), [FactorPattern](FactorPattern.lean), [Margin](Margin.lean) and [RowRatio](RowRatio.lean) check both cases. [DenseRows](DenseRows.lean) and [DenseRatio](DenseRatio.lean) sum the losses over rows and select one **fixed** distinct pair of slots $i,j$ with

$$
s_i=\alpha(a)s_j
$$

on a positive density of the original records. The value of $\alpha$ may vary by row.

## 5. Getting the other ratio from one column

Use the same squared-degree count as in Section 1 to pick a column $b_0$ whose adjacent rows still carry a positive density of records with this ratio. Write $\ell$ for a nonzero affine linear equation of the line $z_i(b_0)z_j(b_0)$. For every affine linear form $\phi$ we have

$$
s_j(\alpha(a)\phi(x_i)-\phi(x_j))=
(1-s_j)\phi(z_j)-(1-s_i)\phi(z_i).
$$

At $b_0$ the right side vanishes for $\phi=\ell$. The expression in parentheses depends only on the row. Hence it vanishes at every retained record of that row. At most $k$ columns have $\ell(z_i)=0$, so after dropping at most $kn$ records we have

$$
1-s_i=\beta(b)(1-s_j),\qquad
\beta(b)=\ell(z_j)/\ell(z_i).
$$

Take $\phi$ among $1,X,Y$ so that $A(a)=\alpha(a)\phi(x_i)-\phi(x_j)\ne0$. Such a coordinate exists since $x_i\ne x_j$. Keep a most frequent choice of coordinate. Then $B(b)=\phi(z_j)-\beta(b)\phi(z_i)$ satisfies $s_j A(a)=(1-s_j)B(b)$, and is nonzero. Thus

$$
\frac{1}{A(a)}(x_j-y)=-\frac{1}{B(b)}(z_j-y).
$$

Each weight is a function of its own endpoint. The ordered pairs $(x_j,z_j)$ still distinguish the original records. This contradicts [the spatial sparsity theorem](Spatial.md) when $n$ is sufficiently large. [TwoRatios](TwoRatios.lean), [Separate](Separate.lean) and [AlignedCapture](AlignedCapture.lean) give the final deduction.

## Related work in the repository

The application to Erdős 101 uses the external-secant and all-four estimates cited in [the overview](README.md). The energy application uses the Green R5 reduction by @julianibarz and the corresponding verified inputs by @leandromusser. The geometric [Pasch proof](../../proofs/Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1.R2.H2.lean) also uses rich homotheties obtained from two anchors, with an integer modeling and progression argument. Our [homothety bound](RichMaps.lean) uses a direct finite pigeonhole argument. See [the replay instructions](README.md#reproduce-the-checks) for the complete dependencies.
