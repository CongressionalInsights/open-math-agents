# Recovery across an empty interval in a pencil

Fix an error parameter $C\ge 1$. The theorem [Gap.separated](SeparatedPast.lean) gives positive integers $b,s,f$ and two finite algebraic rules $D,F$. They work simultaneously for arbitrarily large scales in the following sense.

Let $S$ be any $n$ real plane points with no five collinear. On each of any set $T$ of distinct four-point lines choose three different sample points $y,x,z$. Use the angular order of [Window](Window.md). At a point $p$, rank **all** lines of $T$ through $p$ in that order, even lines on which $p$ was assigned a different role.

Take any $A\subseteq T$ and $s\le g$ with $fg\le n$. Outside fewer than $n^2/C$ exceptions in $A$, the following holds for a target $l$.

* Look back through the pencil at $y(l)$. Keep just the $x(j)$ on lines $j\in A$ with $y(j)=y(l)$, earlier by at least $2g$ and strictly less than $(f+2)g$ ranks.
* Delete any further marks $W$ satisfying $b(|W|+1)\le g$. Call the surviving set $X$.
* From $X$, apply $D$, then $F$, then $D$, retaining the input points at every step. The final finite list contains $z(l)$.

Only first marks on the specified earlier lines enter the calculation. In particular, no pivot coordinates, marks on the target or lines in the intervening gap are used. An elementary [size bound](FiniteMenus.lean) is $c_D(c_F(c_D((f+2)g)))$, where $c_D(a)=a+(2a)^r(\deg D)^2$ for a rule of arity $r$, and likewise for $F$. One output is obtained from a bounded number of original scalar readings, independently of the size of the gap. The tuple and list entry can change when marks are deleted. The exceptional set can change with $A$ or $g$.

## The last occurrence

First permit both $x$ and $z$ as inputs and allow either as output. Work at radius $m=fg$. If there were at least $n^2/(3C)$ failures in a subfamily, [cross-pair extraction](Window.md) would give a matching $V$ of these failures at one pivot, with angular positions spanning fewer than $m$ ranks. A dense local family of four-point lines has first marks in $x(V)$ and third marks in $z(V)$. Prune it to a family $G$ with large minimum degree on a sample $H$. The set $Y=(x(V)\cup z(V))\cap H$ meets every line of $G$.

Choose the last $l\in V$ with $x(l)$ **or** $z(l)$ in $H$. In [LastRanks](LastRanks.lean) discard both marks of the final $4g$ positions up to and including $l$. This costs at most $8g$ points. Every remaining member of $Y$ comes from a line of $V$ earlier by at least $4g$. Allow another $g$ deletions. The choice of $f$ lets [uniform recovery](Recovery.md) on $H$ tolerate all $9g$ deletions. In particular it recovers whichever of $x(l),z(l)$ belonged to $H$, a contradiction. See [MixedPast](MixedPast.lean) and [MixedUniform](MixedUniform.lean).

## Removing the second input role

Restrict to the purported failures of the final statement. First discard fewer than $n^2/(3C)$ failures of two-sided $D$ recovery of $z$ from $x$ in the original $A$ at radius $g$. Apply the last-occurrence result to the remaining failures, losing fewer than $n^2/(3C)$ more. Replace every earlier $z$ input with its $D$ prediction. This costs at most $g$ ranks on either end of the interval and leaves a lag of at least $3g$. Use the very same deletion set in all these predictions.

If the recovered mark is $z(l)$, this already contradicts failure. Thus all survivors have $x(l)$ in the intermediate list. Apply two-sided $D$ recovery once more, now restricted to these survivors. Substituting their predicted $x$ values costs at most another $g$ ranks on either end and gives the required list for $z(l)$. Hence there were fewer than $n^2/(3C)$ survivors. See [EarlierLines](EarlierLines.lean), [ComposePast](ComposePast.lean) and [GapCount](GapCount.lean).

This is a local constraint on any putative dense example. The sets of earlier marks can differ across pivots, so the bound on list size alone gives no subquadratic global count.
