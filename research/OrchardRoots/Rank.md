# Algebraic constraints inside dense samples

## Two bounds with different quantifiers

Let $B$ consist of $b$ distinct points of the real plane. Choose any set $U$ of lines with exactly four points of $B$ each. Assume every point of $B$ is on at least $d\ge2$ lines of $U$.

* [Pointwise bound](PinDegrees.lean). If $r$ of the $2b$ scalar coordinates are algebraically independent over $\mathbb Q$, then
  $$dr\le 48 b.$$
  In fact the inequality holds for any list of $r$ coordinates to which arbitrary first derivatives can be assigned while preserving the collinearities to first order. Every coordinate in the list can come from a different point.
* [Common polynomial](TupleEquation.lean). Fix only $M$ and $r$. There is **one nonzero polynomial** $P\in\mathbb Q[X_1,\ldots,X_r]$ that vanishes on every ordered list of $r$ scalar coordinates from **every** such sample with $b\le M$ and $dr>48b$. Both coordinate choices and point labels are arbitrary. No bound on the sizes of the real coordinates is needed. The degree here may depend on $M$ as well as $r$.

The rank argument adapts the block design matrix method of [Dvir, Garg, Oliveira and Solymosi](https://doi.org/10.19086/da.3118). The proof below uses an elementary potential bound for real two-column blocks. The motions and the passage to a common polynomial use the [first-order extension lemma](Infinitesimal.lean).

## Using only the original incidence density

Suppose $S$ is an $n$-point set with no five collinear. Fix $C>0$ integral and take any set $T$ of at least $n^2/C$ four-point lines of $S$. Fix $j\ge1$ and a starting size $a\ge1120C$. Put

$$
R=560C,\qquad H=a(338\cdot280 C+1)^{2j},\qquad r=624 R+1.
$$

[common_equation](DenseEquations.lean) gives a single nonzero polynomial over $\mathbb Q$ in $r$ variables **before** $S$ and $T$ are chosen. For $n\ge H$, at least half the lines $L\in T$ have $j$ dense samples $(B_i,U_i)$ through $L$ as in the [sweep theorem](Sweep.md). The samples for $L$ share exactly $L$ and its four marks pairwise. In each one, **every ordered list** of $r$ scalar coordinates satisfies this same polynomial. It even applies to all qualifying samples on other input sets. The bound on the number of variables is independent of $a,j,n$. The degree can depend on $a$ and $j$.

Indeed a sample at scale $m$ has at most $13m$ points, and its minimum degree is at least $\lceil m/R\rceil\ge2$. Thus the number of freely assignable derivatives is at most $48\cdot13R$. Use $M=13H$ in the common polynomial bound. The starting size can be taken as large as desired to ensure enough distinct labels.

This equation constrains a list of coordinates jointly. It gives no two-variable equation for a positive fraction of the individual points. In particular, one cannot fix $r-1$ variables without proving both that the resulting polynomial is nonzero and that the fixed entries apply to many more points than its degree. The original sparsity problem remains open here.

## 1. The equations and their overlaps

Use one row for each incidence $(p,L)$, anchored at $p$. Choose two distinct other marks $q,s$ of $L$ in $B$. Differentiate the signed double area $[q-p,s-p]$ with respect to the three velocities. Writing $N(x,y)=(y,-x)$, the equation is

$$
 N(q-s)\cdot u_p+N(s-p)\cdot u_q+N(p-q)\cdot u_s=0.
$$

For a fixed anchor the coefficient vectors at that anchor have pairwise nonzero determinant, since the corresponding lines are distinct. A pair of different points occurs in at most four rows. Indeed any supporting line must be their unique common line, which has only four possible anchors. See [PinGeometry](PinGeometry.lean), [PinRows](PinRows.lean) and [PinFrame](PinFrame.lean).

## 2. Normalizing two columns at a time

Let $f_p(t)\in\mathbb R^2$ denote the coefficient pair at point $p$ in row $t$, zero for a missing entry. Choose row weights $0<w_t\le1$. Write

$$
 \Delta_p=\tfrac12\sum_{t,s} w_t w_s [f_p(t),f_p(s)]^2,\qquad
 E_p(t)=\sum_s w_t w_s [f_p(t),f_p(s)]^2 .
$$

The quantity $\Delta_p$ is positive. For each pair of distinct rows $t,s$ anchored at $p$, $\log\Delta_p$ is at least $\log w_t+\log w_s$ plus a constant independent of the weights. Average over the pairs. Since there are at least $d$ rows anchored at $p$ and the logs of weights are nonpositive, the following potential is bounded below.

$$
 \Phi=\sum_p\log\Delta_p-\frac2d\sum_t\log w_t .
$$

Choose weights within $1/d$ of the infimum. Halving any one weight $w_t$ decreases each $\Delta_p$ by $E_p(t)/2$. The inequality $\log(1-x)\le-x$ therefore gives

$$
 \sum_p E_p(t)/\Delta_p \le (2+4\log 2)/d\le6/d .
$$

See [BlockMass](BlockMass.lean), [BlockLog](BlockLog.lean) and [BlockScale](BlockScale.lean).

Scale each row by $\sqrt{w_t}$, then orthonormalize the two columns at each point. This invertible operation on the two columns multiplies both determinant sums by the same factor. After normalization the full determinant sum $\Delta_p$ equals one and $E_p(t)$ is the squared Euclidean length of the new coefficient pair. Consequently each row in the normalized matrix $A$ has squared length $s_t\le6/d$. Also $\sum_t s_t=2b$. See [WhitePair](WhitePair.lean) and [UnitColumns](UnitColumns.lean).

## 3. Bounding the kernel

$G=I-A^\mathsf{T}A$ acts as the identity on $\ker A$. Bessel's inequality on an orthonormal basis of that kernel bounds its dimension by the squared Frobenius norm of $G$. Within a two-column block the entries of $G$ vanish. For any two columns from different blocks the inner product involves at most four overlapping rows. Cauchy–Schwarz entry by entry now gives

$$
 \dim\ker A \le \sum_{i,j}G_{ij}^2 \le 4\sum_t s_t^2
 \le 4\cdot(6/d)\cdot2b.
$$

[GramNull](GramNull.lean), [GramBound](GramBound.lean), [BlockBound](BlockBound.lean) and [BlockRank](BlockRank.lean) include the explicit injective transport from original velocities to the normalized kernel. For overlap at most $t$ the same proof gives $12tb/d$.

## 4. From motions to an equation shared across samples

[PinMotions](PinMotions.lean) and [PinDegrees](PinDegrees.lean) give the pointwise result. For any algebraically independent tuple, the field extension lemma assigns arbitrary velocities by a homomorphism to the dual numbers. Taking the infinitesimal coefficient of each signed-area identity shows that the velocities satisfy the linear system. Reading the chosen coordinates is therefore a surjective linear map to $\mathbb R^r$.

For the common polynomial, first fix a finite label set and the coordinate slots being read. Suppose that samples where arbitrary velocities are impossible escape every nonzero polynomial over $\mathbb Q$. For each finite set of tests choose one such sample avoiding every nonzero test in it, using their product. In an ultraproduct containing the tails of this ordering, the selected coordinates are algebraically independent by [GenericTuple](GenericTuple.lean).

Take a forbidden vector of velocities at each sample. The extension lemma realizes the resulting vector in the ultraproduct. Choose real representatives of the velocities. Each collinearity constraint is an implication between two polynomial equalities. [LiftMotions](LiftMotions.lean) transfers all these implications and prescribed velocities back to a single sample, since the label set is finite. This contradicts the choice of forbidden vectors.

Finally embed any label set of size at most $M$ into $M$ slots, padding unused slots by zero. A motion of the enlarged list would restrict to a motion of the original list. Multiplying the finitely many nonzero polynomials for all choices of slots and coordinates proves [all_samples](TupleEquation.lean).
