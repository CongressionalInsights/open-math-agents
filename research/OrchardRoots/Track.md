# Six possible positions at each label

All declarations here are in `OrchardRoots.Track`.

Take $n$ distinct points $S$, any collection $T$ of their exact four-point lines and one chosen pivot $q_\ell\in S\cap\ell$ on each. An [admissible placement](Placements.lean) injects the labels into a plane set with no five collinear. It keeps each pivot at its original coordinates and takes all four labels on each selected line to a line. The other incidences can change.

**[Six choices](SixChoices.lean).** For every positive integer $C$, once $n$ is sufficiently large, assign to every label $p$ a set $R_p$ of at most six plane points. The sets can be chosen so that *every* admissible placement $g$ satisfies

$$
C\,\#\{\ell\in T:\exists p\in S\cap\ell,\ g(p)\notin R_p\}<n^2.
$$

The lists are common to all the placements. The exceptional lines can depend on $g$. The bound counts original lines, even if one point lies on many of them. The different images of $S$ need no common line cap. The theorem gives no reason why a given dense collection would admit many different placements. In particular, it is compatible with a completely rigid example.

## Three positions on each of two straight lines

[Three positions](StraightMatches.lean) is a geometric input of independent interest. An [input record](AxisRecords.lean) has a pivot $y$ and two lists

$$
(x,x+v,x+s v),\qquad (z,z+w,z+t w).
$$

Each list consists of three distinct points. For each of the three slots the two points and $y$ are distinct and collinear. The three joining lines are pairwise distinct. Each first position determines the rest of its own list within its role. The pair $(x,z)$ determines the record. Only $x,z,y$ need to belong to the common set of at most $n$ points with line cap $k$. For at least $n^2/K$ records and $n$ large, some nonzero polynomial of bounded degree vanishes on the first positions of one of the roles on a positive fraction of the records. Bounds depend on $k,K$.

Write $[a,b]$ for the determinant, $P=[x-z,w]$, $Q=[x-z,v]$ and $R=[v,w]$. The [concurrence polynomial](ThreePositions.lean) is

$$
(t-s)PQ+s(t-1)RQ+t(1-s)RP.
$$

It becomes $h(1-t)s[v,w]^2$ at $x=z+h w$. This square is useful even when none of the original $x$'s lies on that axis.

* [Select](TrackFrame.lean) a bounded set of neighboring columns spanning the tests of all retained columns. Every retained row passes the selected tests. Linear combinations may be evaluated on hypothetical rows.
* At a variable point $p$, test rows $(p,v,s)$ and multiply the expressions by each coordinate of $v$. [Elimination](RankLocus.lean) gives a nonzero bounded-degree polynomial outside whose zeros membership of a prescribed function of $(v,s)$ in that span is constant. Use $s[v,a]^3$ with $a$ avoiding all the actual directions. At an actual retained row membership is impossible by evaluation. Either the base points are already captured or every point with membership is exceptional.
* At a proper intersection of two nonparallel column axes away from both bases, the span contains $s$ times each of the two independent squared linear forms times any linear form in $v$. This generates [every binary cubic](BinaryCubic.lean). Thus the [proper crossings](AxisIntersections.lean) lie on the exceptional curve.
* [Intersecting the curve with one axis](AxisCurve.lean) and using the line cap gives a large pencil, possibly parallel, unless base points are already captured. For a pencil represented by $G(p)=u-bp$, [restrict the probes](OppositePencil.lean) to directions $\alpha G(p)$. The test function is now $s\alpha^2$. Transverse axes on the opposite side force another curve. If both sides share the pencil, write $G(x)=\lambda_x v$, $G(z)=\lambda_z w$. The two distinct joins give the [identity](PencilWeights.lean)
  $$(\lambda_x-b)(x-y)=(\lambda_z-b)(z-y).$$
  [Accounting for zero weights](AxisRecords.lean) and the [spatial estimate](Spatial.md) excludes a dense common-pencil case.

## Seven placements

[Seven slots](SevenSlots.lean) handles the three nonpivot roles on a four-point line. For each role either every secant of the list misses at least three positions, or deleting at most two positions leaves a collinear list. There is a common slot outside all three deletion sets. For any two roles the first case gives [a curve at that slot](RoomCapture.lean), and in the other case at least three common collinear slots including the chosen one remain. Apply the three-position result.

[Layered capture](LayeredCapture.lean) first makes the slot common to many records, then applies this argument twice, the second time to the remaining two roles on the retained records. Multiplying the two polynomials gives a bounded-degree curve containing two real marks together in a single layer on a positive fraction of the original records. [Few secants](FewSecants.lean) excludes this in a no-five layer. This proves [seven placements](SevenPlacements.lean) when all seven image lines of each record are different.

## From seven placements to simultaneous lists

Count flags $(\ell,p)$ with $p\in S\cap\ell$ and $\ell\in T$. There are at most $n^2$. If the seven point positions differ but a pair of image lines agree, the two distinct point positions determine that image line. For each fixed label and pair of placements this costs at most one flag since the action on lines is injective. Thus the cost is at most $49n$ flags. By [seven flags](SevenFlags.lean), any seven placements separate the label on only $o(n^2)$ flags, uniformly.

[Uniform lists](ListGrowth.lean) is a general counting argument. Start with no placements and keep a sample of at most $m=14C+1$ placements. Each label uses the positions in the sample if there are at most six, and an empty list otherwise. The flags whose label has seven or more values are contained in the [union over at most $m^7$ ordered tuples](LargeLists.lean). For sufficiently large $n$ there are at most $n^2/(2C)$ such flags. If a placement misses the current lists on at least $n^2/C$ flags, add it. The sum over flags of the number of sample values capped at seven increases by at least $n^2/(2C)$. It can never exceed $7n^2$. The process must succeed before $m$ additions. Every missed line gives at least one missed flag.
