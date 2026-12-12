# A uniform estimate for angular windows

Let $S$ be $n$ points with no five collinear. Choose any set $T$ of their four-point lines, with one pivot $y(l)$ per line and any two other distinct sample points marked. Count rank at each point in the pencil of **all** lines in $T$ incident to it. Use the order from [Angular](Angular.md).

For a directed relation $E\subseteq S\times S$, let $N_g(E)$ count ordered pairs $(l,j)$ of original lines at a common chosen pivot with $1\le r(l)-r(j)<g$ where at least one of the nine pairs of nonpivot marks, later mark first, belongs to $E$. Even with several witnesses, count the pair just once.

[UniformWindows.lean](UniformWindows.lean) gives two bounds.

* **Linear dependence on width.** For each positive integer $C$ there are $b,M,D$ depending on $C$ alone such that $n\ge M$, $g\ge b$ imply
$$C N_g(E)\ \le\ 7n^2g + Dg(|E|+n).$$
* **One threshold.** For every $K\ge1$ there is $J>0$ such that $n,g\ge J$ and $J|E|\le n^2$ imply $K N_g(E)<n^2g$.

Thus if $|E|=o(n^2)$ and $g\to\infty$, then $N_g(E)=o(n^2g)$. The width, point set, selected lines, pivots and relation can all vary. The earlier [fixed-width argument](Broad.md) allowed the sparsity threshold to deteriorate with $g$.

## 1. Two sets for a short segment

Take $N$ affine functions $q(t)$ with distinct slopes and at most four graphs through any point. Give $(t,w)$ the binary code $\{q:q(t)>w\}$. Distance means the number of coordinates where codes differ. Classes are convex, including the assigned boundaries.

For fixed $k,d$ there is a collection of at most $80000(N+1)(k+d+1)$ sets, each of size at most $L(k)$, with the following property. Consider any two endpoints whose codes differ in at most $k$ coordinates. Suppose the first code is within distance $d$ of the code at **some** $(s,0)$. Then two members of the collection cover every coordinate differing at the endpoints. See [Belt.segment_catalog](ZoneSize.lean).

Here are the two ingredients.

### Reaching a common region

For a finite set of convex regions, consider straight segments visiting only those regions. Record the set visited, including both endpoint regions. For any terminal subset $A$, a family of segments with distinct unordered pairs of different endpoints in $A$, no other terminals visited, and disjoint sets of nonterminal regions has size at most $3|A|$. To see this, put each segment endpoint and every intersection of two segments into the common terminal region it belongs to. Within that region, join these compact sets to one chosen point. The resulting compact connected patches are disjoint. Slightly enlarge them, then trim each segment to join its two enlarged patches while missing the original patches. The trimmed connectors are disjoint. [PlanarReach](PlanarReach.lean) applies the planar bound from the imported proof of Erdős 1069 through [SegmentBound](SegmentBound.lean).

For paths visiting at most $s$ regions, each terminal $x$ can be assigned a set meeting every path from $x$ to another terminal, at some region different from $x$. The sum of these set sizes is at most $c_s |A|$, where $c_0=0$ and $c_{s+1}=12+(1+3(s+1))c_s$. For the induction, take a maximal family as above and add its visited regions to the terminals, obtaining at most $(1+3(s+1))|A|$ enlarged terminals. Cut any path at its first other original terminal. Its endpoint pair was already used, or the path meets the inside of a selected path, in which case a shorter prefix suffices for the enlarged set. See [PathBlockers](PathBlockers.lean).

Repeatedly take a terminal of cost at most $c_s$ as last in order among those remaining. From either endpoint of any path using at most $s$ regions, one can list its least region among at most $(1+c_s)^s$ candidates. If that endpoint is not least, the path to its minimum meets a member of the assigned set. The remaining suffix omits the initial region by convexity. This proves the list claim by induction, as formalized in [WeakReach](WeakReach.lean).

For our segment only coordinates differing at its endpoints can change, so at most $2^k$ regions occur and all are within $k+d$ of a code on the reference line. On the finite set of those nearby regions use the preceding lists with $s=2^k$. For each region take the union of its differences with its candidates at distance at most $k$. The least region on the segment is a candidate for **both** endpoints. Their two sets therefore cover the desired differences, with $L(k)=k(1+c_s)^s$. See [TwoContainers](TwoContainers.lean).

### Counting the nearby regions

[Belt.zone_bound](ZoneSize.lean) bounds the number of codes at distance at most $D$ from some code on the reference line by $80000(N+1)(D+1)$.

For every nonempty proper code, move to a vertex at which a graph from either side of the cut meets one from the other side. Only the at most four ties can differ from the original code. Thus we need at most 16 codes per relevant vertex. For $N>D+1$, group reference positions into at most $3N/(D+1)$ representatives, increasing the distance bound by at most $D+1$. This is possible because each sign at height zero changes monotonically. See [FirstVertex](FirstVertex.lean) and [ReferenceTimes](ReferenceTimes.lean).

At each representative call the graphs strictly above zero positive. A relevant vertex has at most $u=2D+9$ positives weakly below it and at most $u$ nonpositives weakly above it. For two positive graphs meeting there, use the nested families from [Zone](Zone.md) separately for positive and nonpositive speeds. Equal speed signs cost at most $4Nu$ over all representatives. Opposite speed signs cost at most $2u^2$ per representative. Repeat for negative graphs by negation, with a separate count for the at most four zero graphs.

For a positive and a nonpositive graph split by their speed order. Among a nonempty subfamily take the first crossing for one order, the last for the other. There the positive graph of every pair is weakly below its partner. Hence either its first graph belongs to the small lower set or its second belongs to the small upper set. Applying the same argument to pairs with one fixed graph bounds the number of partners by $u$. This costs at most $2u^2$ per order. [ZoneCorners](ZoneCorners.lean) sums the counts and gives the vertex bound $5000N(D+1)$, including the easy case $N\le D+1$.

## 2. Applying the catalog to actual lines

Fix $C$, set $f=\operatorname{width}(C)$ as in [Broad](Broad.md), $H=16C(f+1)$ and choose **one fixed** $b$ large enough for [RobustPencil](RobustPencil.lean). Let $m=fb$ and allow any $g\ge b$. A line is light at width $w$ if the earlier window of $w$ ranks sees at most $Cw$ actual points in $S$, including directions outside $T$. At most $n^2/C$ lines fail at any one width.

For each later anchor $a$ use the dual graphs of the points in $E(a)$ after subtracting the graph of $a$. Take the catalog of Section 1 with $k=Cm+4$ and $d=C(m+g)+4$. For each catalog member $P$, apply the fixed iterated algebraic rule of the pencil theorem to $P$. For each listed $p$ and $q\in P$, record the ordered pair of lines $(ap,qp)$ when defined. The number of records per member is bounded in terms of $C$ alone. The number of members per anchor is at most a constant times $(|E(a)|+1)g$. Thus the whole record set has size $O_C(g(|E|+n))$. See [TicketCount](TicketCount.lean).

Now consider a robust group from that pencil theorem. It has a center $k_0$ light at width $m$, a set $V$ of at least $2b$ earlier lines at the same pivot within $m$ ranks, and support $B$ containing all their marks and the center's marks. Any subset $Y\subseteq B$ with $H|Y|\ge b$ lists all of $B$ by the same rule. Suppose a later line $l$ light at width $m+g$ sees a member of $V$ within $g$ ranks. Use the segment of the pivot graph from just before the first member of $V$ to the center. Its endpoint distances meet the two bounds in Section 1. Indeed every changed coordinate comes from a point in the indicated interval or a tie at its end. At the time of $l$ the pivot meets every anchor graph of $l$. Every nonpivot on a member of $V$ changes sign strictly between the segment endpoints. See [SignDistance](SignDistance.lean), [PencilInterval](PencilInterval.lean) and [GroupCatalog](GroupCatalog.lean).

For each of at most four choices of $a$, take the two catalog sets. In a set listing the pivot, any witnessing $q$ gives an already recorded pair. A set missing the pivot has at most $b/H$ members of $B$, by recovery and monotonicity. Each such $q$ determines its line with the pivot. Therefore $l$ makes at most $8b/H$ unrecorded conflicts with $V$. See [UnpaidGroups](UnpaidGroups.lean).

## 3. Two widths in one count

Call an earlier line crowded if it has at least $g/C$ unrecorded conflicts with later lines light at width $m+g$. If there were more than $2n^2/C$ crowded lines, take a robust group among them, paying $n^2/C$ for each of two exceptions, failure of robustness and failure of lightness at width $m$. The group supplies at least $2bg/C$ unrecorded conflicts. All possible later lines are within $m+g$ ranks of its center. By Section 2 their contribution is at most
$$
2(m+g)\cdot 8b/H\le bg/C,
$$
a contradiction. See [WideWindow](WideWindow.lean).

Exceptional later lines, crowded earlier lines and all remaining earlier lines cost at most $2n^2g/C$, $4n^2g/C$ and $n^2g/C$, respectively. Add the record set to obtain the first estimate. Taking $C=10K$ gives the second. This leaves open whether positive density can persist under these constraints.
