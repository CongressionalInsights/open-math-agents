# Counting pairs of lines by their sign distance

Use the [same codes and shear](Bands.md) throughout. Let $T$ be any subset of the four-point lines of $S$, and $P_d$ the ordered pairs in $T^2$ at distance at most $d$, including the diagonal. For a directed relation $E\subseteq S^2$, count a pair once in $P_d(E)$ if **any** of the 16 ordered choices of marks, one on each line, lies in $E$.

## Two complementary estimates

1. [NearDensity](NearDensity.lean) gives $|P_d|\ge n^2d^2/L(C)$ for $C|T|\ge n^2$ and $26\le d\le n$, with $L(C)=4100000\cdot52^2 C^2$. Use the [block count](Bands.md) at reference radius $n$ and block width $\lfloor d/26\rfloor$. Every line gets that many copies, and each ordered pair shares at most that many blocks. Sum squares of occupancies and apply Cauchy–Schwarz.
2. [EventBudget](EventBudget.lean) proves $|P_d|=O(n^2d^2)$ for large $n,d$. For any $C>0$ there are $M,K$ such that $n,d\ge M$ imply

$$ C|P_d(E)|\le4(n^2+K(|E|+n))d^2. $$

Indeed, fix a mark $a$ of the first line. The second line is within $d$ of the pencil through $a$ and meets $E(a)$. Apply the [arbitrary-pencil bound](Sight.lean). For each such second line, there are at most $2d+2$ first lines at $a$. Between the earliest and latest, each intervening line changes at least one distinct coordinate of the code. See [MarkWindow](MarkWindow.lean).

In particular, $|P_d(E)|=o(n^2d^2)$ if $|E|=o(n^2)$ and $n,d\to\infty$. The relation can depend on the configuration and the scale.

## Selecting pairs with bounded reuse

[FlowSelection](FlowSelection.lean) gives positive integers $J,H$ depending on $C$ alone. Assume $C|T|\ge n^2$, $J\le d\le n$ and $J|E|\le n^2$. There is a subfamily of at least $n^2d^2/(2L(C))$ pairs whose two lines have disjoint sample marks. Every cross pair of marks avoids $E$ and occurs on at most $Hd^2$ pairs in **all** of $P_d$.

To obtain it, enlarge the forbidden relation by the diagonal and the pairs of points with excessive use. Total use is at most $16|P_d|$, so the enlarged relation is still sufficiently sparse for the second estimate.

## Keeping track of all changing signs

For a center $l$ take all $a\in S$ whose pencils have some code within $d$ of the center. This set contains every mark on every line within that distance. It also contains every coordinate that changes, by interpolation on the segment between events in the dual plane. By summing the pencil estimate over $a$, for each $K>0$ at most $n^2/K$ centers need more than $H(K)d$ such points when $n,d$ are large. See [VisiblePoints](VisiblePoints.lean) and [LocalViews](LocalViews.lean).

There is also a separate bound for arbitrary crossing events indexed injectively by ordered pairs of $b$ wires. If each of finitely many upper half-plane tests of the form $w<g(t)$ covers at most $k$ events, their union covers at most $4bm+2bk/m$ events for every positive integer $m$. The weak inequality works too. Choose two controls per wire at extreme covered events according to relative slope, taking controls maximal there. In slope order all stored controls between the two witnesses for one event cover it. Short intervals cost few pairs and long ones cost many incidences. See [ShallowEnds](ShallowEnds.lean).

Applying this on both sides, [CommonSigns](CommonSigns.lean) shows that if all $N$ event codes are within $D$ of a fixed code, one may discard at most $12bm$ events so that all deviations occur in a common set of at most $ND/m^2$ coordinates. This last result does not require four-point lines.
