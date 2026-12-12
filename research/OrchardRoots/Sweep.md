# Dense subconfigurations through an original four-point line

Let $F(n)$ be the supremum in [Erdős 101](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean). Impose the original condition of no five collinear throughout. All labels in the subconfigurations are original points.

## One size per tolerance

[Comparison across sizes](SweepScale.lean) gives, whenever $1\le m$ and $13m\le t\le n$,

$$m^2 F(n) \le 5 n^2 F(t).$$

In particular, for $n\ge t\ge13$ take $m=\lfloor t/13\rfloor$, so $t\le25m$. Then

$$\frac{F(n)}{n^2} \le 3125\,\frac{F(t)}{t^2}.$$

Thus the original little-$o$ statement is equivalent to finding, for every positive tolerance, just **one** size $t\ge13$ with $F(t)/t^2$ at most that tolerance. The proof leaves this existence question open.

## The same lines at many scales

Take any family $T$ of at least $n^2/C$ distinct four-point lines, with $C$ a positive integer. Choose any finite nonempty set of scales $M\subseteq\{1,\ldots,n\}$ and any positive integer $h$. By [same_lines](SweepActual.lean) all but at most $|T|/h$ lines $L$ of $T$ have the following property at all but at most $|M|/h$ scales $m$.

There is a subset $U\subseteq T$ containing $L$, supported on a subset $B$ of at most $13m$ sample points. Every point of every line of $U$ in the sample belongs to $B$. With $R=70Ch^2$ we have

$$ |U|\ge m^2/R,\qquad
\min_{p\in B}|\{\ell\in U:p\in\ell\}|\ge m/R.$$

[shared_root](SweepTogether.lean) doubles $R$ in these bounds and obtains simultaneous witnesses intersecting **exactly on $L$**, provided each scale is at least $338R$ times the sum of all smaller scales. The scale condition here uses the original $R$. Intersections of their point sets consist exactly of the four original points on $L$, and intersections of their line sets consist exactly of $L$.

In particular [attached](SweepLadder.lean) works with any positive integers $j,d$. Set $q=338\cdot280C+1$. If $n\ge d q^{2j}$, then at least half the original lines each have at least $j$ such simultaneous witnesses. The scales belong to $d,dq,\dots,dq^{2j-1}$ and the denominator in both bounds is $560C$, independent of $j,d,n$.

## A rank sweep

The partition uses the geometry of the original events. It works as well for any line cap $k$ and any marked lines with at least two distinct sample points each, including the triples of Green 69.

1. Choose coordinates so the first coordinates of the points are distinct. At slope $t$ give a point $(x,y)$ height $y-tx$. Evaluate at the sorted slopes of the marked lines, allowing ties. The rank of a point counts strictly lower heights. All marks of a line have the same rank at its event. The relative order of each pair changes at most once, so each point's rank has total variation at most $n$. At any step a single rank contains at most $k$ points. See [SweepCost](SweepCost.lean) and [SweepPlane](SweepPlane.lean).
2. For a block of ranks $bm,\dots,bm+m-1$, give each point weight $m$ on this block. Decrease the weight by one per rank of distance from the block down to zero. At most three blocks give a point positive weight at a given rank. In each block keep a running count of all **positive** changes in weight. The sum of the final counts is at most $3n^2$ by the variation bound. See [SweepBands](SweepBands.lean).
3. Split the timeline of each block according to the integer part of its count divided by $m^2$. Assign each event to the block of its rank and the resulting time interval. There are at most $5n^2/m^2$ occupied parts. Indeed the initial count of blocks is at most $n/m+1$, and further parts cost at most the total final count divided by $m^2$. In a part, total weight at its first step is at most $3km^2$. Growth in the part is at most $m^2$. Each distinct point used by a marked event reaches weight $m$ at least once. Thus at most $(3k+1)m$ distinct points occur. See [SweepLoad](SweepLoad.lean) and [SweepBoxes](SweepBoxes.lean).
4. For $k=4$ extend each part's labels to exactly $t$ points by taking extra points from the original sample. The lines stay four-point lines and the cap stays valid. Each part has at most $F(t)$ distinct lines, proving the comparison by [SweepErdos](SweepErdos.lean).

## Pruning and preserving the root

For each part, remove records incident to a point of degree less than $m/R$ until none remain. At most $13m^2/R$ records are lost, then discarding a remnant smaller than $m^2/R$ costs at most another $m^2/R$. [SweepCore](SweepCore.lean) implements this by maximizing $R|U|-m|\bigcup_{\ell\in U}(\ell\cap S)|$ over subfamilies. The total cost at one scale is at most $70n^2/R$. Sum over scales and count by line ID as in [SweepMany](SweepMany.lean).

For each surviving root and each successful scale, exclude every point outside the root line used in the smaller successful witnesses. If $z$ points are excluded, fixing any surviving point shows that at most $z$ of its lines are lost. Each removed point costs at most $13m$ lines in total. Scale separation ensures $26Rz\le m$. This preserves at least half both bounds and keeps the original line and all four of its marks. See [SweepFresh](SweepFresh.lean).

The witnesses for one root need not use the same sets as those for another root. Using this information to obtain repeated matches between different roots, or to contradict the density in some other way, remains open here.
