# Eighteen separated lines on a small set of marks

[Spacing.angular_sample](AngularSample.lean) combines the [mixed-join theorem](Transverse.md) with a separation estimate and [recovery from a subset](Broad.md).

Fix a positive integer $C$. There are positive integers $H,K$, chosen **before** the recovery proportion, such that for every $J\ge1$ we can choose a threshold $N$, an iteration count $M$ and a finite family of algebraic tests. Use the [same setup](Bands.md) on any $n$ real points with no five collinear and any collection $T$ of their four-point lines. Take integers

$$N\le d,\qquad Hd\le n,\qquad 1\le r,\qquad Kr\le d.$$

All but fewer than $n^2/C$ lines $l\in T$ admit a set $W\subseteq S$ with $|W|\le Hd$ and a family $G\subseteq T$ of at least $d^2/(2H)$ partners.

* All original marks on $l$ and every member of $G$ belong to $W$.
* For each $k\in G$, the two lines have disjoint sample marks and distance at most $d$. Every one of the 16 mixed joins is within $Hd$ of $l$.
* The **18** lines from this one pair have pairwise code distance strictly greater than $r$. In particular we can take $r=\lfloor d/K\rfloor$ when $d\ge K$.
* From **any** $A\subseteq W$ with $J|A|\ge|W|$, applying the fixed tests for $M$ rounds gives a list containing all of $W$. The size bound is the $M$-fold iterate of the one-round cost at $|A|$.

Separation is asserted for each pair $(l,k)$ separately. The list may include extraneous points. The set $W$ can change with $l$.

## The loss from poorly separated lines

For a fixed mark $p$, at most $10000 n(r+1)$ ordered pairs of distinct points determine a join within $r$ of the pencil at $p$. For any fixed code there are at most $2r+8$ choices of a second point $q$ with $pq$ within $r$ of that code. See [JoinSight](JoinSight.lean).

Consider a close pair $(l,k)$ with disjoint marks.

* If $l,k$ are within $r$ of each other, or if a mixed join is within $r$ of a carrier, that carrier is within $r$ of a pencil through a mark on the other. Fix this mark. There are $O(n(r+1))$ choices of carrier, then at most $2d+2$ choices of the other line through the mark.
* If the two close joins are $pq,pq'$ with a common mark $p$, then for each $p,q$ there are $O(r+1)$ choices of $q'$. Now $qq'$ fixes the opposite carrier. The same $2d+2$ bound applies.
* If the close joins are $pq,p'q'$ with no common mark, fix $p$. The first estimate bounds the choices of $(p',q')$ and the second bounds the choices of $q$. Both carriers are determined. This costs $O(n^2(r+1)^2)$.

[JoinPressure](JoinPressure.lean) and [SeparatedJoins](SeparatedJoins.lean) give one exceptional set of size at most $140040 n^2(r+1)(d+1)$ for $r\le d$. [ClashingRows](ClashingRows.lean) counts centers losing too many partners. Choosing $K$ large enough keeps at least half of the required partner count at the remaining centers.

## Why recovery still works

[RootedPatch](RootedPatch.lean) first takes a dense subconfiguration with the expansion property used in [Broad](Broad.md), inside the region of fixed outside signs. It finds a center and partners **within** this subconfiguration. [ManySeparated](ManySeparated.lean) discards the exceptional partners without changing the supporting set. The recovery theorem therefore applies to the entire set $W$ even after those deletions.

A remaining difficulty is that local lists need not agree at different centers. No common cubic or contradiction to fixed positive density follows here.
