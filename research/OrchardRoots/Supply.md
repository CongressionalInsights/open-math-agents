# Three marks with disjoint algebraic witnesses

This result uses both the [angular prediction](Angular.md) and the [cubic argument](Cross.md). It concerns arbitrary four-point line families in the original Erdős 101 problem.

## Statement

Fix an integer $C>0$. Choose once and for all a window length $m$, the arity $r=624(140\cdot 10C)+1$, a nonzero polynomial $F$ over $\mathbb Q$ in $r$ variables, and a rational tuple $w$ where $F$ is nonzero. The theorem gives choices of these data that work as follows.

For **every** positive integer $J$, take a sufficiently large set $S$ of $n$ real plane points with no five collinear. Let $T$ be any set of four-point lines of $S$. Sweep in any of the orders in [PencilOrder](PencilOrder.lean). There is a set $A\subseteq S$ such that

* At most $n^2/C$ lines of $T$ have fewer than three of their marks in $A$.
* Make at most $J$ requests. Each asks for one of the two original scalar coordinates of a point of $A$. The points, the coordinates and even the entire requests may repeat. Also give up to $J$ points to avoid. The following witnesses can be chosen **simultaneously** for every request.

For a request at $q$ choose a line $L\in T$ through $q$, a different mark $p$ on $L$, and fewer than $r$ distinct lines from the preceding $m-1$ positions through $p$ in the full $T$ order. On each preceding line use one mark other than $p$. Read the **same** coordinate at all of these input marks as the one requested at $q$. The requested scalar belongs to the [fixed finite list](Angular.md#the-list-calculation) computed from just those scalar inputs by $F,w$. All inputs are off $L$ and distinct within this request by [Route.outside and Route.distinct](Supply.lean).

Across requests the sets of physical lines, including $L$, are pairwise disjoint. The sets consisting of the input marks and the three marks of $L$ other than $q$ are pairwise disjoint too. None of those sets uses any requested point or any of the points to avoid. The pivot and original line may change from request to request. Other, unused marks of the preceding lines have no disjointness guarantee.

[ThreeMarks.lean](ThreeMarks.lean) proves **OrchardRoots.History.simultaneous**. The set $A$ and the lower threshold on $n$ may depend on $J$. The window, polynomial, bound on the input count and bound on the list size are independent of $J$. The rule allows the empty input set in case a requested scalar is already on its fixed list.

For example, from $|T|\ge n^2/C_0$ take $C=2C_0$. At least half the original lines retain three points in $A$. Pick three such points on any retained line. With $J=6t$ one can ask for each of their two coordinates $t$ times and put all four original marks on the avoid list, for any fixed $t\ge 1$.

## 1. Simultaneous moves along seven lines

Give each line three distinct designated marks $(y,x,z)$. Fix a directed relation $E$ on points with at most $Bn$ pairs. The parameter $B$ may be any fixed natural number. A line is counted if it has six distinct earlier lines in its window at $y$ with the same designated $y$ and both of the following relations on each earlier line $M$,
$$
(x(L),x(M))\in E,\qquad (z(L),z(M))\in E.
$$
[Few_foci](RankGaps.lean) bounds the count by $o(n^2)$ uniformly in all choices for fixed $m,B$.

Indeed, take the line itself in slot zero and choose six such earlier lines in the remaining slots. Partition by the seven position differences to the reference line. Within any class each slot is injective as a function of the reference ID. Knowing that slot recovers the exact pivot, the slot's position and then the position of the reference. At each pivot positions identify the actual lines. See [Focal](Focal.lean) and [RankGaps](RankGaps.lean).

For each side and each slot, only $(B+1)n$ pairs with slot zero occur. On a positive-density subfamily the second moment argument in [SparseWords](SparseWords.lean) makes all these correspondences preserve and reflect equality. [GroundFans](GroundFans.lean) then gives a table of seven distinct concurrent joins. [SparseFans](SparseFans.lean) rules out a dense such table via [no_completion](Completion.lean). This last step uses the cubic proof and the fact that slot zero comes from actual four-point lines.

## 2. A rule that survives forbidden pairs

[RobustPrediction](RobustPrediction.lean) proves a separate statement. Given $H>0$ integral there are $F,w,m$ of arity $624(140\cdot 2H)+1$ such that **for every** fixed $B$ and sufficiently large $n$, at most $n^2/H$ lines have both their designated $x$ and $z$ fail the following test. Choose one scalar coordinate per side per line arbitrarily. A successful $x$ is predicted from fewer than $r$ previous $x$ readings in the window at its designated $y$, on lines with that same designated $y$, with each pair of target and input marks **outside** $E$. Likewise for $z$.

Choose a Ramsey threshold $k\ge 2$ from [OrderedPairs](OrderedPairs.lean), so every list of $k$ lines contains either $r$ with all ordered pairs unblocked at $x$, $r$ with all unblocked at $z$, or seven with all ordered pairs blocked on both sides. Pairs are tested later to earlier. Use the angular partition at $m=148(2H)k$ and set $R=140(2H)$. Use the universal equation for cores of this size.

Discard the exceptional lines of Section 1, at cost at most $n^2/(2H)$. In a core of the remaining double failures, lines with the same refined key have the same $y$ and every earlier one is visible in the window of every later one. A seven-line block is excluded by its latest member. On an unblocked $r$-tuple, the first zero of the common equation predicts a scalar from an earlier part of the tuple. This contradicts failure on that side. See [Guarded](Guarded.lean) and [TwoFailures](TwoFailures.lean).

Every key thus has at most $k$ remaining failures per core. [ZoneCost](ZoneCost.lean) bounds the number $d$ of these double failures, including the losses in forming cores, by
$$
 Rm d\le (74Rk+70m)n^2.
$$
This is at most $n^2/(2H)$ failures. The value of $B$ affects the threshold from Section 1 only.

## 3. From two failures to three good marks

Set $H=5C$ and take any fixed deletion budget $D$. Say $q$ is ready if for either choice of coordinate and after excluding any $D$ points from the inputs, at least $n/H$ **distinct** original lines $L$ through $q$ admit the requested witness with some pivot on $L$. [Supply](Supply.lean) defines this with the original IDs.

Choose a failing coordinate and a failing exclusion set once per deficient point. Collect all their forbidden pairs in one relation of size at most $Dn$. All successful lines for these deficient points with the chosen coordinates and exclusions have union of size at most $n^2/H$. On lines with two deficient points choose them as $x,z$ and any third mark as $y$. Keep this assignment on all of $T$. Outside the small union just counted both sides must fail the test in Section 2 with their chosen coordinates. Apply Section 2 four times, once per choice of a constant coordinate on each side. This costs another $4n^2/H$. Thus at most $n^2/C$ lines have two deficient marks. See [GlobalMask](GlobalMask.lean) and [ActualSupply](ActualSupply.lean).

Finally take $D=2J+4rJ$ and $n>HD$. Include all requested points, all points to avoid and every sample mark of every already used line in the next exclusion set. At most $r$ lines were used per request. Of the at least $n/H$ possible new reference lines, at most $D$ contain an excluded point other than the target, by uniqueness of joins. Using one of the others keeps all new inputs and all three other reference marks fresh. Any reuse of an old physical line would use at least one old point. See [SecondUse](SecondUse.lean) and [DisjointRoutes](DisjointRoutes.lean).

## What remains

The finite lists can have many elements. The supports can be different at different targets, and the number of disjoint witnesses is fixed before the sample size. A deduction that these constraints force a common low-degree curve, or otherwise rule out positive density, remains open here.
