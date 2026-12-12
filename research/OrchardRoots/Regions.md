# Recovering the true join from an arbitrary sign neighborhood

Let $S$ have $n$ points in the plane with no five collinear, and let $T$ be any subset of its four-point lines. Use the notation of [Locality](Locality.md). The code of a line is the set of points strictly above it in the fixed chart. A point is visible at $X$ within width $d$ if some line through it has code within $d$ sign changes of $X$. Call the visible set $V_S(X,d)$.

## Original lines

**[Shore.original_visibility](OriginalVisibility.lean).** For every positive integer $C$ there is $L=L(C)$ such that for every positive integer $d$, at most $n^2/C$ lines of $T$ fail the following statement.

For **every** $X\subseteq S$ and any two distinct sample marks $p,q$ on the line, if $p,q\in V_S(X,d)$ then
$$
\mathrm{dist}(X,J_S(p,q))\le Ld.
$$

Here $J_S(p,q)$ is the code of their true join. The two witnesses of visibility can be different. The number of points visible from $X$ can be arbitrarily large. The exceptional lines can change when the width changes.

**[Shore.lift_busy](LiftedPairs.lean).** For $A\subseteq S$ with every point of $A$ on at least $|A|/R$ four-point lines of $A$, there is also an all-pairs version with $L=L(C,R)$. At most $n^2/C$ ordered pairs of distinct points of $A$ fail the test, even including pairs which lie on no four-point line. All signs are measured on $S$.

## 1. An incidence bound for separated centers

Let $m$ centers have pairwise distance greater than $100d$ and each see at least $k$ points within $d$. If $k\ge384\cdot64d$, then [SeparatedSites](SeparatedSites.lean) proves

$$
 mk\le4n\qquad\text{or}\qquad mk^3\le768^2\cdot64\cdot16\,d n^2 .
$$

This step uses no four-point degree assumption. Work in the dual plane where each sample point gives an affine wire with a distinct slope.

**Drawing edges.** For each center $X$, choose a contact on each visible wire with code within $d$ of $X$. Join one contact to the others by segments. On this connected compact star the code is within $3d$ of $X$ because a coordinate which agrees at both endpoints stays fixed. Stars are disjoint. On every wire use all stars it meets, including incidental contacts. Their contact sets are ordered without interleaving. Indeed the code distance along a wire is additive in time order and the diameter of each star is at most $6d$. Connect consecutive stars, using one chosen time per meeting. No other star is visited. The total number $e$ of edges satisfies $mk\le n+e$. See [ContactStars](ContactStars.lean), [OrderedStars](OrderedStars.lean), [StarQueue](StarQueue.lean) and [StarBudget](StarBudget.lean).

**Neighbors.** Each endpoint has one of four tags recording arrival or departure and membership of its wire label in the center. Charge an ordered conflict when a different wire on an adjacent edge has a tied or incorrect sign at this endpoint. There are at most $3d+4$ such labels and at most two incident edges per label. Thus the number $a$ of conflicts is at most $32de$. See [JointEdges](JointEdges.lean).

When the tags at a shared site agree and neither conflict occurs, the two wire heights switch order strictly between the two contact times there. The two outgoing segments therefore do not meet, nor do two incoming ones. Such edges also cannot connect the same two sites. Otherwise the crossing is after the second contact of one wire and before the first of the other. If the centers are $X,Y$ in travel order and the crossing code is $Z$, additivity along the first wire gives
$$
 \mathrm{dist}(X,Y)+\mathrm{dist}(Y,Z)\le\mathrm{dist}(X,Z)+12d.
$$
The second gives the same inequality with $X,Y$ exchanged, contradicting separation. See [WireGeodesic](WireGeodesic.lean), [CleanNeighbors](CleanNeighbors.lean) and [SimpleJumps](SimpleJumps.lean).

**Other crossings.** For edges with disjoint endpoints, each ordered pair of distinct wires contributes at most four intersections of arcs since each crossing time is covered by at most two consecutive segments on each wire. A single wire contributes none. Thus the corresponding count $c$ is at most $4n^2$. See [CrossedEdges](CrossedEdges.lean).

**Two sampling rates.** Delete one edge for each remaining conflict or disjoint-endpoint intersection. Independently choosing a tag at each site keeps one sixteenth of the remaining edges on average. These edges form a simple planar drawing with compact connected terminals. [StarDrawing](StarDrawing.lean) uses the [planar segment bound](SegmentBound.lean) to bound their number by three times the number of sites. Thus before deletions there were at most $48m+a+c$ edges.

Keep sites at rate $1/r$ and wires at rate $1/b$ independently. Edges require two sites and one wire. A conflict costs at most two specified sites and two wires in the counting bound, where just the two sites of the first edge need to be retained. A disjoint-endpoint crossing requires four sites and two wires. Summing the drawing inequality over the finite colorings gives
$$ b r^2 e\ \le\ 48 b^2 r^3 m+r^2a+c . $$
See [PenCost](PenCost.lean) and [DualSampling](DualSampling.lean). Now take $b=64d$ to absorb the term in $a$. If $mk>4n$, take $r=\lfloor k/(384b)\rfloor$ to absorb the site cost. This gives the second claimed inequality by [WeightedSites](WeightedSites.lean).

## 2. Counting pairs over all possible centers

Assume first that each point of $S$ lies on at least $n/R$ lines of $T$. Count pairs admitting any common observation of width $D$ with at least $k$ visible points. Write this count as $P(D,k)$.

Among centers with at least $k$ visible at width $D$ but fewer than $256k$ at width $128D$, choose a maximal separated subcollection as in Section 1. Each omitted center is within $100D$ of one selected center. Thus its visible pairs are covered by the enlarged neighborhood of that selected center. All other witnesses move to the next scale. With $m$ selected centers, [VisibleCrowds](VisibleCrowds.lean) gives
$$
 P(D,k)\le m(256k)^2+P(128D,256k).
$$

The separated contribution is $O(kn+(D/k)n^2)$. The ratio $D/k$ halves at each step. To pay for the increasing first term, take any small fixed $\eta>0$. By [UniformView](UniformView.lean) there is $N=N(\eta,R)$ with $|V_S(X,D)|\le\eta n$ when $N(D+1)\le n$. Start with $k\ge 2ND$. Then whenever a witness exists this condition holds because $k\le n$. Thus the increasing thresholds have sum at most $2\eta n$. The formal induction in [GrowingBudget](GrowingBudget.lean) and [LargeRegions](LargeRegions.lean) uses an integer potential for both terms.

Starting at $D=9d$, $k=Hd$, first choose $\eta$ small, then $H$ large. The resulting pair count is at most any prescribed positive multiple of $n^2$. This handles the large neighborhoods. The bound in [Locality](Locality.md) covers all others, proving [confinement](NoSizeCondition.lean).

## 3. Putting back the points outside a dense subset

Take $A\subseteq S$ and a pivot $p\in A$. For each $q\in A$ different from $p$, count $a\in S$ for which the crossing of $p,a$ in the dual plane is within $k$ signs of the join of $p,q$ when tested just on $A$. Use the same algebraic time formula for $a=p$, which can only overcount. At most $2k+8$ choices of $q$ work for each $a$ by [JoinSight](JoinSight.lean).

Every sign change along the wire of $p$ starting at the join of $p,q$ and traveling at most $k$ signs on $A$ is counted here. This uses the crossing time between the two positions, allowing ties at either endpoint. The sum over ordered $p,q\in A$ is at most $|A|n(2k+8)$. Consequently outside at most $n^2/C$ pairs every such trip costs at most $C(2k+8)$ signs in $S$. See [LostSigns](LostSigns.lean) and [HiddenIntervals](HiddenIntervals.lean).

Restrict $X$ to $A$. If the estimate on $A$ has constant $L$, the trip from the true join to the contact on $p$ costs at most $(L+1)d$ on $A$. Apply the preceding estimate and add $d$ for the distance from this contact to $X$ on $S$. Splitting the error budget proves [lift_busy](LiftedPairs.lean).

Finally [dense restriction](PinnedDensity.lean) removes at most $n^2/(2C)$ lines and supplies the required degree on the remaining support. The support contains all four original marks of every retained line. Charge each failing retained line to one failing pair. Two distinct lines cannot charge the same pair. This proves the [original statement](OriginalVisibility.lean).

This controls which points can be observed together near a join. It does not establish a common low-degree curve or subquadratic growth of the number of four-point lines.
