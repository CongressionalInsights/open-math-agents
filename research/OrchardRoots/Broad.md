# Recovery from any large subset and a count over whole angular windows

The last theorem is [Broad.all_windows](AllWindows.lean). It controls every pair of nearby lines with a common marked pivot. No selection of pairs is required. The argument uses all four points on each line.

## Statement

Let $S$ be a set of $n$ points in the real plane with no five collinear and $T$ any set of its four-point lines. Choose a pivot $y(l)$ and two other distinct points on each $l\in T$. Use the angular order of [Angular](Angular.md) and write $r(l)$ for its rank at $y(l)$ among **all** lines of $T$ there. The rank includes lines that chose a different pivot.

Let $E\subseteq S\times S$ be any directed relation. A conflict is an ordered pair $(l,j)$ such that

* $y(j)=y(l)$ and $1\le r(l)-r(j)<g$,
* some nonpivot point $a$ on $l$ and some nonpivot point $q$ on $j$ have $(a,q)\in E$.

Count the pair once, even if all nine possible point pairs belong to $E$.

For each positive integer $K$ there exists $t>0$ such that for every $g\ge t$ there exists $J\ge g$ with the following property. When $n\ge J$ and $J|E|\le n^2$, the number of conflicts is strictly smaller than $n^2 g/K$.

For instance, partition the points into arbitrary classes of size at most $n/J$. Taking $E$ to mean membership in the same class bounds how many nearby pairs can share even one nonpivot class. Alternatively one may forbid any set of $o(n^2)$ pairs. The quantifier order matters. The threshold $J$ can depend on $g$.

## 1. How a fraction of the points determines all the others up to finite lists

[Broad.positive_inputs](PositiveInputs.lean) applies to any $T$ with $n^2\le C|T|$. For fixed positive integers $C,H$ and all sufficiently large $n$, find $B\subseteq S$ and $U\subseteq T$ with all four points of each $U$-line in $B$, such that
$$
 n\le 2C|B|,\qquad n|B|+|B|^2\le 2C|U|.
$$
For **every** $Y\subseteq B$ with $H|Y|\ge |B|$, iterating a fixed algebraic list operation on $Y$ gives a finite set containing all of $B$. The rule and number of iterations depend only on $C,H$. The set $Y$ may miss entire lines. A list can contain extraneous points.

Here is the proof with scale $m$ and denominator $R$. Take an inclusion-minimal nonempty support $B$ with $m|B|+|B|^2\le R|U|$. See [ExpandSupport](ExpandSupport.lean). Splitting $B=Y\sqcup Z$ and subtracting the two separate upper bounds shows that at least $2|Y||Z|/R$ lines of $U$ meet both parts. Deleting a single point shows that every point belongs to at least $(m+|B|)/R$ lines. See [Expansion](Expansion.lean).

While there remain at least $|B|/(2R)$ unknown points, the crossing family has at least $|B|^2/(HR^2)$ lines. Prune this family to high minimum degree. Each retained line has a known point, so [Recovery](Recovery.md) lists its entire support. Every retained line also contains an unknown point and each such point accounts for at most $|B|$ lines. Hence one step adds a fixed fraction of $B$. When fewer points remain unknown, discarding all lines missing the known set costs at most $|B|/(2R)$ lines at each unknown point, by uniqueness of joins. One last recovery step suffices. See [GrowStep](GrowStep.lean), [LastStep](LastStep.lean) and [AllRounds](AllRounds.lean). Use $m=n,R=2C$ for the global result.

## 2. An angular group that any sufficiently large subset can recover

For positive integers $C,H$ choose $f=f(C)$ and the list operation before choosing $g$. At every sufficiently large $g$ with $fg\le n$ and for every $A\subseteq T$, fewer than $n^2/C$ members $k\in A$ lack the following witnesses.

* There is a set $V\subseteq A$ of at least $2g$ earlier lines with the same pivot as $k$, each at rank difference at least $2g$ and below $fg$.
* The points of $V$ and $k$ lie in a set $B\subseteq S$, $|B|\le13fg$.
* Any $Y\subseteq B$ of size at least $g/H$ gives an iterated list containing **all** of $B$.

To prove [Broad.pencil](RobustPencil.lean), suppose there are at least $n^2/C$ failures. Apply [BalancedCell](BalancedCell.lean) to these lines at scale $m=fg$. A cell contains at least $m^2/(10C)$ failures on at most $13m$ points, with at most $169000Cm$ angular keys. Inside this cell take a minimal support as in Section 1 with $R=1820C$. It still has at least $m^2/R^2$ lines. Choosing $f=4(169000C)R^2$ gives at least $4g$ lines at one key. Their pivot is common and the rank diameter is below $m$. Take the last one for $k$ and discard ranks less than $2g$ steps behind it. The surviving group and its support give the forbidden witnesses, by Section 1 with denominator $13fH$ for the input proportion. See [StrongCell](StrongCell.lean) and [PivotTail](PivotTail.lean).

## 3. Charging the later line from the earlier group

Fix a nonpivot $a$ of a later line $l$. Consider **all** points whose directions from $y(l)$ fall in the preceding window of $g$ ranks of $T$, including points whose lines are outside $T$. Apart from at most $n^2/C$ choices of $l$ this pool has at most $Cg$ points, by [AllEarlier](AllEarlier.lean). Retain its intersection with $E(a)$ and split according to the sign of the relative height at the time of $l$ in the dual sweep.

Each half belongs to a shallow window in the arrangement of $E(a)$ relative to $a$. The equality of heights of $a$ and $y(l)$ at the time of $l$ is what allows $a$ to serve as the reference. The first crossing in the window gives its other time. See [HalfWindow](HalfWindow.lean). By [Zone](Zone.md), iterating the list on every such half gives at most a constant times $|E(a)|+1$ distinct points in total, across **all** the possible pivots and lines through $a$. The constant here depends on $g$.

Call $l$ visible if the list of either half for any such $a$ contains $y(l)$. Each predicted pivot together with $a$ determines at most one line. Summing over $a$ and the two signs gives an exceptional set, including the large pools above, of size at most $5n^2/C$ if $n$ is sufficiently large and $|E|/n^2$ sufficiently small. See [CommonLines](CommonLines.lean) and [HiddenTargets](HiddenTargets.lean). Write $U$ for the remaining lines.

Take **any** group from Section 2. For a line $l\in U$ with its pivot, fewer than $g/H$ points from $B$ can lie in any one of the two halves for any $a$. Otherwise the list would recover that very pivot. Each such point different from the pivot determines at most one earlier line. Therefore $l$ can conflict with at most $8g/H$ lines in the group. The bound uses four choices of $a$ as an upper estimate. See [ArmPairs](ArmPairs.lean).

## 4. Counting in the reverse order

Let $A$ consist of earlier lines $j$ each having at least $g/C$ conflicting later lines in $U$. Set $H=16C(f+1)$. If $C|A|\ge n^2$, take a group in $A$ from Section 2. The group contributes at least $2g^2/C$ conflicts. Every possible later line has the same marked pivot and is within $(f+1)g$ positions of $k$. There are at most $2(f+1)g$ such lines. By Section 3 they give at most $2(f+1)g\cdot 8g/H=g^2/C$ conflicts, a contradiction. This is [ManyConflicts](ManyConflicts.lean).

An exceptional later line or an earlier line in $A$ can see at most $2g$ partners. Each remaining earlier line sees at most $g/C$ remaining later partners. Since $|T|\le n^2$, the total is at most $13n^2g/C$ by [BothCosts](BothCosts.lean). Set $C=14K$.

This estimate alone gives no curve containing a positive fraction of the original points. Both original problems remain open in this argument.
