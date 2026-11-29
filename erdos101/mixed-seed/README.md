# Mixed seed secants in the four-color Erdős 101 step

H2 of upstream PR #76667 concerns $n$ real marks, four disjoint target classes $A_i$, and four disjoint seed classes $W_i$ of total size $w$, with $w^3\le n^2$. Every original carrier in $F$ is a graph meeting all four target classes. Graphs have at most four ambient marks, and rows and columns have at most three. Each target has two distinct four-rich graph secants, each through two other seeds of its own color. Rows and columns through the first two target classes are full. The goal is $|F|=o(n^2)$. The following estimates count **original graph indices**. The unrestricted H2 remains open. [Exact parent, H2](https://github.com/lefttosolve2/open-math-agents/blob/efb9ce4640faf11ee8143116d52e1c69407454b0/reductions/Erdos101.erdos_101.R19.H2.R1.H3.R1.lean)

## A bounded-multiplicity alternative for any choice of witnesses

Fix two qualifying witness secants at each target once for the entire family. If $|F|\ge\delta n^2$ for fixed $\delta>0$ and $n$ is sufficiently large, there is a subfamily of size $\Omega_\delta(n^2)$ such that the following hold simultaneously.

* Every crossing of two chosen secants from different roles on a retained carrier is unmarked and belongs to at most $K_\delta$ distinct chosen secants in the full arrangement.
* The sets of those mixed crossings belonging to **different** retained carriers are disjoint. A single carrier has at most 24 mixed crossings. Coincidences within one carrier are allowed.

To prove this, remove carriers meeting the seeds. They cost at most $w(n-1)/3$, since the other three marks on four-point graphs incident with a fixed seed are disjoint. Now each carrier has four uniquely determined targets, one of each color. Chosen witnesses at two different colors on that carrier are distinct: a shared witness would contain four distinct seeds and an additional nonseed target.

Let $\mathcal L$ consist of all distinct chosen witnesses. Its size is at most $2n$. For a finite or ideal point $z$ let $r(z)$ count lines of $\mathcal L$ through it. Then $r(z)\le w$: on each such line choose a seed different from $z$. These seeds must be distinct. For a fixed role pair, if $l_i,l_j$ of their respective chosen lines pass through $z$, at most $16l_i l_j$ **original carriers** can have that mixed crossing. Each line offers at most four target choices; a pair of distinct targets determines its original graph. The Lean lemma permits every witness in either list. Summing over the six unordered role pairs gives the bound $96r(z)^2$. [Lean original-index bound](MixedPencils.lean)

The real Szemerédi–Trotter theorem bounds the number of points on at least $t\ge2$ lines of $\mathcal L$ by $O(n^2/t^3+n/t)$. The projective version here follows by moving the finite collection of lines and their pairwise intersection points to a generic affine chart. On each dyadic range $t\le r(z)<2t$ the number of original indices lost is thus $O(n^2/t+nt)$. Summing over $t=K,2K,\ldots\le w$ gives **$O(n^2/K+nw)$**. Take $K$ sufficiently large in terms of $\delta$. Among the remaining crossings, those at the $n$ marked points cost at most $96K^2n$ indices. This leaves at least half the starting carriers for sufficiently large $n$. Greedily keep carriers with disjoint crossing sets. Each retained carrier removes at most $1+24\cdot96K^2$ original indices including itself. The packing statement and the finite fiber bound are kernel checked. The rich-point estimate and its dyadic application here are paper deductions. Low multiplicity at these unmarked points alone supplies no upper bound below quadratic for the original family. [Finite packing theorem](CrossingPacking.lean) · [Szemerédi and Trotter](https://doi.org/10.1007/BF02579194)

## A crossing test using saturation

For a target $p$ of role zero choose any other mark on its row and any other mark on its column. Their joining line misses $p$ and is called a diagonal below. The full fibers give four possible diagonals. For a carrier through $p$ and a different-role target $q$, test whether a seed witness of $p$ and a seed witness of $q$ meet on one of these diagonals. The meeting point can be at infinity.

Fixing two witnesses at $p$ gives at most eight candidate centers there. All qualifying witnesses at $q$ may still be used. At any one candidate center the second-color witnesses through two seeds cover at most $4|W_j|$ possible targets. The center and one seed different from it determine such a witness. Thus the successful original carrier count is at most $32|A_0||W_j|$. More generally a list of $k$ centers per first target gives at most $4k|A_0||W_j|$ carriers, whose cube is at most $(4k)^3n^5$. Lean proves the strict epsilon conclusion for each fixed $k$. The H2 inputs do not impose this additional crossing test. [Checked restricted H2](MixedPencils.lean)

Even if **both sides may choose any qualifying seed secant separately for each original carrier**, only $O(n^{17/9})$ original carriers can pass this test for a given ordered role pair. Here is the paper argument. Remove the $O(nw)$ carriers touching seeds. For each remaining eligible first target $p$, each first-color witness $g$ through it and each of its four diagonals $D$, put one unit of weight at $z=g\cap D$. Let $m(z)$ be the resulting weight. The total weight is $O(w^2)$, because a pair of seeds determines its witness, and such a line contains at most two nonseed targets. There are at most $4n$ distinct diagonals. A particular diagonal has at most four ambient marks, so at most twelve ordered choices of its two defining peers. This pair recovers $p$ as the intersection of their row and column. At fixed $p,D,z$ there is at most one $g$, since $p\notin D$. Consequently a point of weight at least $t$ belongs to at least $t/12$ distinct diagonals and $m(z)\le 4n$. For $t\ge24$ we get
$$
 |Z_{\ge t}|=O(n^2/t^3+n/t),\qquad |Z_{\ge t}|\le O(w^2/t).
$$

The second witness family contains $O(w^2)$ distinct lines. Each second witness gives at most four targets. The weighted point-line incidence sum therefore majorizes the original carrier count up to a factor four. Set $J=\lceil n^{1/3}\rceil$ and $T=\lfloor\sqrt n\rfloor$. For weights at most $T$, sum the point-line incidence bound over integer levels $1\le j\le T$. The sum of the point terms is at most total weight, and the sum of the line terms is $O(Tw^2)$. The nonlinear term is bounded by
$$
 O\!\left(w^{4/3}\left[
     w^{4/3}\sum_{j\le J}j^{-2/3}
     + n^{4/3}\sum_{J<j\le T} j^{-2}
 \right]\right)=O(n^{17/9}).
$$
Here the first range uses $|Z_{\ge j}|=O(w^2/j)$ and the second uses $|Z_{\ge j}|=O(n^2/j^3)$ since $j^2\le n$. For weights above $T$, at most $w$ distinct second witnesses go through a center. The dyadic sum of $t|Z_{\ge t}|$ over $t\ge T$ is $O(n^2/T^2+n\log(2n))$. With $w\le n^{2/3}$ all remaining terms are $O(n^{17/9})$. All counts use the *same* two ends of an original carrier. The stronger count still requires the extra geometric incidence. [Failure of forced crossing and rational test](SquareExample.md)
