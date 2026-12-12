# A finite list from earlier lines at one point

[AngularPrediction.lean](AngularPrediction.lean) gives an unconditional local consequence of the original four-point density. The bound uses scalar observations on other **physical lines**. All input lines are distinct.

## What is predicted

Fix an integer $C>0$. Let $S$ be $n$ points of the real plane, no five collinear, and let $T$ be any family of lines containing four marks of $S$ each. Use a nonvertical coordinate chart and sweep in slope order. At each point $p$ read only those lines of $T$ that contain $p$. Parallel lines elsewhere need no ordering relative to each other. The formal order uses increasing $t$ for level sets of $y+t(x+h y)$, where the shear $h$ can be chosen to make the first coordinates $x+h y$ distinct. See [PencilOrder](PencilOrder.lean).

For each incidence $(p,L)$ record one number $x(p,L)$. Choose **any one** of the four original marks on $L$ and either of its two original coordinates. This choice can vary from incidence to incidence, with no consistency requirement between different points on $L$. For instance, record the first coordinate of the farthest of the other three marks, breaking ties arbitrarily.

Put
$$
 r=624(140 C)+1,\qquad m=148 C r.
$$
There are a single nonzero polynomial $F\in\mathbb Q[X_1,\ldots,X_r]$, a rational tuple $w$ with $F(w)\ne0$, and a finite bound $K$, all chosen before the points, lines, order and readings. For $n\ge m$, **at most $n^2/C$ lines** have any failure at any of their four points. A success at $(p,L)$ means the recorded value is in a list of at most $K$ numbers computed using just $F,w$ and the preceding $m-1$ readings through $p$, or all preceding ones if fewer. The list can use the set of these values without multiplicities or order. The point $p$ and the current direction are unnecessary inputs to the calculation once the preceding values are given.

In particular, if $|T|\ge n^2/C$ apply the bound at $2C$. This succeeds at all four points simultaneously on at least half the original lines. The histories still use the original $T$. By increasing the parameter one can make the discarded fraction arbitrarily small.

The list bound is existential and may be very large. It does not imply that a single candidate is forced, that two points see the same list, or that the list is determined by the coordinates of the current point. No proof of sparsity or of a common plane curve is obtained here.

## The list calculation

Take $A$ to be the set of earlier scalar readings in the window. For each $i$ substitute $i-1$ elements of $A$ in the first $i-1$ slots of $F$, allowing repetition. Leave the $i$th slot as a variable and substitute the fixed suffix of $w$ in the remaining slots. Include all real roots of every resulting nonzero univariate polynomial. The implementation also permits zero as an input. Padding the tuple with zeros gives at most $(|A|+1)^r r$ polynomials to consider. Each has degree at most some $D(F)$. The zero polynomial contributes an empty root list.

Suppose $v$ is a tuple with $F(v)=0$. Replace entries of $w$ by those of $v$ in increasing order of their indices. At the first zero, the univariate polynomial just used is nonzero since its value before that replacement was nonzero. Consequently at least one entry is in the list calculated from its predecessors. See [Substitute](Substitute.lean) and [FiniteRule](FiniteRule.lean).

## Keeping the history short

Choose one point on each failed line at which the prediction fails. Choose any incident point on the other lines. Use the [sweep partition](Sweep.md) at scale $m$. It has at most $5 n^2/m^2$ parts, each using at most $13m$ points. Refine the label of a line by its chosen point $p$ and one additional integer.

At step $i$ let $z_p(i)$ be the number of lines of $T$ through $p$ strictly earlier in the sweep. Let $a_p(i)$ be the cumulative total variation of the height rank of $p$ up to step $i$. Each quantity is nondecreasing and bounded by $n$. The additional integer is

$$
 s_p(i)=\left\lfloor\frac{z_p(i)+a_p(i)}{m}\right\rfloor .
$$

If two lines have the same refined label, they have the same chosen point and their positions in its order differ by less than $m$. Thus every earlier line with that label is visible in the later line's history. This is checked in [PencilWindow](PencilWindow.lean) and [PencilPartition](PencilPartition.lean).

The number of refined labels is at most $74n^2/m$. To see this, fix $p$ and a rank band. The original time index of that band and the new integer $s_p(i)$ are both nondecreasing in time. The number of occupied pairs of indices is at most the sum of the two projection counts. [MonotonePairs](MonotonePairs.lean) proves this by charging a pair to its first coordinate when it has the smallest second coordinate over the first, and to its second coordinate otherwise. Summing over points and rank bands gives two costs.

* Original parts with a chosen point cost at most $(5n^2/m^2)(13m)$.
* Each interval of constant $s_p(i)$ visits at most three rank bands because the variation of the rank in that interval is less than $m$. This costs at most $3n(2n/m+1)\le9n^2/m$.

See [Track](Track.lean), [TwoClocks](TwoClocks.lean) and [StampCount](StampCount.lean).

## Why one equation works across the entire order

Put $R=140C$. In each original sweep part keep only failed lines. Prune points of degree below $m/R$ and discard any remaining set of fewer than $m^2/R$ lines. This costs at most $14 m^2/R$ lines per part. Each nonempty remainder is supported on at most $13m$ points with minimum degree at least $m/R$. The [uniform algebraic bound](Rank.md) supplies **one** polynomial $F$ for every ordered selection of $r$ coordinates from any such remainder. This choice is made for all potential remainders in advance, so defining failures in terms of $F$ is legitimate.

If $r$ surviving failed lines had the same refined label, put them in order at their common chosen point. Their readings would form an ordered zero of $F$. The list calculation would predict at least one of those readings successfully because all preceding readings in this tuple are visible to it. This contradicts the choice of its point. See [Previous](Previous.lean).

Thus the number of failed lines is bounded by
$$
 \frac{5n^2}{m^2}\frac{14m^2}{R}+\frac{74n^2}{m} r
 = \frac{n^2}{C}.
$$
[HistoryCost](HistoryCost.lean) and [AngleBudget](AngleBudget.lean) check this accounting without changing the previous-line lists when pruning. The final constants and quantifiers are in [AngularPrediction](AngularPrediction.lean).
