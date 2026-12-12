# Comparing nearby lines across different pivots

Let $S$ be $n$ real plane points with no five collinear. Let $T$ be any collection of their four-point lines, and choose three distinct marks $y,x,z$ of each. At a pivot $y$ take the rank of each line in the full pencil of $T$ using a shear with distinct first coordinates, as in [Angular](Angular.md). Only lines having the same chosen pivot are used together.

## A bounded interval with many distinct pairs

[Grouping.local_groups](LocalGroups.lean) proves the following. Fix positive integers $C,j$ and a group size $r\ge1$. There are positive constants $d,H,K$ such that, for $n\ge H$, we may forbid any directed relation on the points of $S$ of size at most $n^2/H$. We write $E(a)$ for the points forbidden from $a$. In **every** subfamily $A\subseteq T$, all but fewer than $n^2/C$ lines $l\in A$ can be the last member of a group of $r$ lines with these properties.

* All $r$ lines belong to $A$ and have the same marked pivot as $l$.
* Their angular ranks have diameter strictly below $d$ and pairwise distances at least $j$.
* For every later member $p$ and earlier member $q$, the pair $(x(p),x(q))$ avoids the forbidden relation. In particular, an undirected obstruction can be used by including both orientations.
* For **each** ordered pair of first marks of distinct group members, fewer than $K$ ordered pairs of lines of $T$ realize those two marks at a common chosen pivot within rank distance $<d$. This counts all pivots and all the lines of $T$, whether or not the lines participate in chosen groups.

The group can depend on the target. The bound on reuse concerns line pairs, so the theorem does not count identical choices of the same line pair by several overlapping groups as different occurrences. The bound is independent of $n$.

For example, choose any common total ordering of the points. One can forbid two marks being within $\lfloor n/(2H)\rfloor$ positions of one another in this ordering, excluding the point itself. Thus the first marks can be separated by a positive fraction of the whole sample in an independently chosen order while the lines are close together in the angular order. Distinctness follows by uniqueness of the line through a point and its pivot. This observation requires no compatibility between the two orders.

## 1. Covering all short windows relative to one point

[Zone.shallow_windows](ShallowWindows.lean) is a general lemma on affine functions of one real variable. Start with $N$ functions of distinct slopes, at most $d_0$ of them equal at any given time and height. At time $t$ keep the active set $B$ of functions strictly above zero. At any other time $s$ cut $B$ from below at any height $w$. Consider only cuts containing at most $M$ functions. With $k=M+d_0$, all these sets lie in a collection of at most
$$
(N+1)(2+4k+4k^2)
$$
containers, each of size at most $2k$. The active set, times and cut height vary freely. Here is the proof.

1. In a fixed set $B$, call a pair crossing shallow if at most $k$ of $B$ are weakly below the meeting point. Each function belongs to at most $2k$ such pairs. Among meeting partners of greater slope take the earliest meeting. All these partners are then weakly below the function. Use the latest meeting for smaller slopes. See [ZoneWires](ZoneWires.lean).
2. As $t$ increases, the positive-slope part of $B$ increases by inclusion and the nonpositive-slope part decreases. Hence there are at most $2N+1$ active sets, using the sum of the first count and the complement of the second as an injective code. For either slope class alone the sets form a chain. Charge a pair in that class to the endpoint inserted last along the increasing order of sets. The pair is shallow in the smallest member containing that endpoint, so step 1 gives at most $2kN$ charged pairs per class. See [ZoneActive](ZoneActive.lean) and [ZoneChain](ZoneChain.lean).
3. For mixed pairs in a fixed $B$, choose a shallow crossing of greatest height among mixed pairs, if there is one. Every earlier shallow mixed crossing has its nonincreasing member weakly below this chosen height at the chosen time. For a later one the increasing member is weakly below. At most $k$ functions therefore touch every mixed pair in the sense of a vertex cover. Step 1 gives at most $2k^2$ pairs per $B$. See [ZoneMixed](ZoneMixed.lean) and [ZonePairs](ZonePairs.lean).
4. For a fixed pair, both the meeting time and the height are fixed. Over all $B$ witnessing shallowness, the union of their closed lower sets there has size at most $2k$. Each slope class is nested and contributes at most $k$. See [ZoneLevel](ZoneLevel.lean).
5. For a nonempty cut smaller than $B$, move from $s$ to the nearest meeting time between one included and one excluded member. No excluded value can have fallen strictly below an included one before this. At the meeting the closed lower set contains the original cut and gains at most $d_0$ members. Thus one of the pairs just counted supplies its container. Add the empty set and the possible small $B$ themselves. See [ZoneSupport](ZoneSupport.lean).

## 2. Applying the cover to original lines

**Counting other points.** In looking back fewer than $m$ ranks of $T$ through a pivot, a target may pass many additional directions to ordinary points. Count all other points whose direction is earlier within this window, measuring the position of any direction by the number of strictly earlier lines of $T$ in the pencil. For each ordered pair of distinct points, at most $m$ targets count the second point from the first. Summing gives total cost at most $n^2m$ in [AllEarlier](AllEarlier.lean).

**One common input pool.** Fix a first mark $a$ and its pool $E(a)$. Split the family by the sign of the sheared abscissa of $x$ relative to $y$. In one class, write $f_p(t)$ for the swept height of $p$, subtract the height of $a$ from every function, and multiply them all by the same sign so that the first mark moves upwards relative to the pivot. Apply step 1 of this note to these functions for the points of $E(a)$. Their slopes are distinct and at most four coincide. See [ZoneChart](ZoneChart.lean).

For a target with $x(l)=a$, its pivot is at height zero at time $v(l)$. The earlier source marks through that pivot have positive height at this time. At the earliest input time they were weakly below the pivot. Every active point below this cut must have crossed the pivot in the intervening interval. Thus when the full count of other points is at most $M$, the earlier marks from the pool lie in one of the containers for $a$. This remains valid after imposing the blank interval of [Gap](Gap.md). See [ActiveReadings](ActiveReadings.lean).

Apply the finite menu of [Gap](Gap.md) to each container. The union contains at most $L(|E(a)|+1)$ possible last marks, with $L$ depending only on $M$ and the menu. This one list serves **all** pivots and subfamilies at the given first mark. The two marks $a,z(l)$ determine the original physical line, so the same bound counts targets. See [ZoneMenu](ZoneMenu.lean).

**Escape.** For $C>0$ there are $b,s,f>0$ so that for any fixed $g\ge s$ there is $J>0$ with the following conclusion. Suppose $n\ge J$ and
$$
J \sum_{a\in S}|E(a)|\le n^2 .
$$
In any subfamily, except for fewer than $n^2/C$ targets $l$, the number $u$ of distinct first marks outside $E(x(l))$ from earlier lines with the same pivot at rank distances in $[2g,(f+2)g)$ satisfies $b(u+1)>g$. In particular $2bu\ge g$. The constants $b,s,f$ are independent of $g$.

Indeed in each sign class use [Gap](Gap.md) with tolerance $1/(8C)$. Put $m=(f+2)g$ and $M=8Cm$. Discard targets failing recovery and those counting more than $M$ points in the full window. Each cost is at most $n^2/(8C)$, the first strictly. If $b(u+1)\le g$, erase those $u$ marks and use just the pool. The preceding common-list bound totals at most $L(n+\sum_a|E(a)|)$, at most $2n^2/(8C)$ by choice of $J$. Add the losses for both signs. See [EscapeCost](EscapeCost.lean), [OneSideEscape](OneSideEscape.lean) and [LinearEscape](LinearEscape.lean).

## 3. Keeping every pair of a group

First ignore the bound on reuse. For a family $A$ of size at least $n^2/C$ use escape with parameter $2C$. At least half of $A$ consists of good centers having at least $g/(2b)$ earlier neighbors outside their pool in the required interval. Choose a maximal collection of centers separated by at least $2m$ positions whenever they have the same pivot. Each chosen center accounts for at most $4m$ good centers by rank injectivity. The sets of legal earlier neighbors are disjoint, so their union $W$ has size at least
$$
n^2 / \big(16 C b(f+2)\big).
$$
This denominator is independent of $g$. Moreover any group in $W$ at one pivot with diameter less than $m$ lies under a **single** chosen center. See [PackCenters](PackCenters.lean), [EarlierBatches](EarlierBatches.lean), [PackCost](PackCost.lean) and [SupplyPacks](SupplyPacks.lean).

Apply induction for one fewer line at the new density. Choose $g$ only **after** the induction has supplied its diameter, taking $g$ at least that diameter, $j$ and $s$. Take the new pool and size thresholds large enough for both applications. Append the common center. All its links to earlier members are legal, its spacing is sufficient and the enlarged diameter is below $m$. This proves [PencilClusters](PencilClusters.lean).

Finally the total number of ordered pairs with common chosen pivot and distance below $d$ is at most $2dn^2$. Put every first-mark pair used at least $4dH_0$ times into the forbidden relation in addition to the prescribed pairs, where $H_0$ is the induction threshold. This costs at most $n^2/(2H_0)$ entries. Take $H=2H_0$. Apply the existence result to the set of failing targets itself. Its last member would then succeed, a contradiction. See [PairBudget](PairBudget.lean), [ThinBatches](ThinBatches.lean) and [LocalGroups](LocalGroups.lean).

The result gives bounded repetition for **one** projected mark per line. It gives no rule relating the other marks on two different lines and does not prove either original conjecture.
