# One marked point on a bounded-degree curve

[SingleCurve.lean](SingleCurve.lean) proves the following uniform statement, `OrchardRoots.OneCurve.few_touched`.

For all integers $K\ge 1$ and $d\ge 0$ there is $N$ such that if $S$ is a set of $n\ge N$ real plane points with no five collinear and $F$ is any nonzero real polynomial of total degree at most $d$, then

$$
 K \cdot \#\{L: |L\cap S|=4,\ \exists x\in L\cap S,\ F(x)=0\} < n^2.
$$

Here $F$ may depend on $S$. A single sample point on the curve suffices for each counted line. The other three points are unrestricted. All line counts use distinct original lines. The earlier [secant estimate](FewSecants.lean) required two sample points on the curve and is among the ingredients of this proof.

## Why this helps

A proof that a positive density of four-point lines forces *any one* of their sample marks onto a common bounded-degree curve for a positive density of the lines would now give Erdős 101. The same is true if the marks just admit a common order in which all the selected lines have boundedly many crossings, as explained below. This work does not force either phenomenon. The bound here is for fixed $d$, with no claimed rate as $d$ grows.

## The obstruction to having few crossings

[ManyCuts.lean](ManyCuts.lean) proves a statement allowing the groups of points to change with the pivot. Mark three distinct points $y,x,z$ on every line of a family $T$. Give each line a tag. For each first mark $x$, prepare a set $E(x)$ of at most $M$ points, the same across all pivots. The requirement is that when two lines have the same pivot $y$ and the same tag, the second line's $x$-mark belongs to the first line's $E(x)$. This includes the line itself.

A line $l$ **cuts a tag** if there are two lines in $T$ with that tag and pivot $y(l)$ whose $x$-marks are on weakly opposite sides of $l$. They can coincide in case of equality. For any fixed integers $K\ge 1$ and $H\ge0$, there exist $J,a,r$ with $J,a>0$ such that if

* the number of tags is at most $n/J$ and
* $a(M+1)^r\le n$,

then fewer than $n^2/K$ lines of $T$ cut at most $H$ tags. In particular, take one common partition of the first marks into groups of bounded size, let the tags be group IDs and let $E(x)$ be the group containing $x$. For groups formed by taking successive blocks of $2J$ points in any order, including a last partial block, the tag budget holds once $n\ge2J$. Cutting a group requires a segment inside its block to meet the line, or a contact at a sample mark. Thus any fixed bound on the number of crossings, counting contacts too, excludes a positive density of lines. The Lean statement uses tags and cuts directly.

### Counting the lines that cut few groups

Restrict to the family $A$ of lines cutting at most $H$ tags. A cut in $A$ is still a cut in $T$. Use the [angular prediction](Window.md) at tolerance $1/C$, where $C=8K(H+1)$. Take its constant window length $s$ and list $D$ of arity $r$. Put $P=(2M)^r(\deg D)^2$.

1. **One dictionary per mark.** In any subfamily $B$ suppose that for each $l\in B$ all its angular neighbors in $B$ at its pivot have their $x$-marks in $E(x(l))$. Except for fewer than $n^2/C$ lines, $z(l)$ is listed using only $E(x(l))$. For each fixed $x$ there are at most $P$ possible $z$ over all tuples. Since $x,z$ identify the line, $|B| < n^2/C+nP$. See [NeighborList](NeighborList.lean).
2. **Angular intervals.** In the shear coordinates $(t,s')=(X+hY,Y)$ the selected lines have equations $s'+v t=u$. At each pivot split each tag into two classes by the sign of $t(x)-t(y)$. Take the interval of $v$-values spanned by each nonempty class. At a selected direction $v_l$, a spanning class costs a cut. Indeed the signed difference of heights at $x(j)$ and $y(j)$ equals $(v_l-v_j)(t(x(j))-t(y(j)))$. The two extremal directions of the class give weakly opposite signs. Thus at most $2H$ classes overlap there. See [CrossingKeys](CrossingKeys.lean) and [PencilCuts](PencilCuts.lean).
3. **Retaining the neighborhoods.** All left endpoints are selected directions, so a greedy [interval coloring](PencilColors.lean) uses at most $2H$ colors. In each pencil, intervals of the same color are disjoint. Remove the first and last $s$ angular ranks per interval, at most $2s$ lines by [AngularEnds](AngularEnds.lean). Within a color, the remaining neighbors in the window are from the same class. Angular ranks are always calculated in the full original pencil, even after restriction. Apply step 1 separately to each color. See [PencilCover](PencilCover.lean) and [PencilHulls](PencilHulls.lean).
4. **Constants.** For $b$ tags, there are at most $2nb$ classes. This gives
   $$
   C|A|\le 2H(n^2+CnP)+4Cnbs.
   $$
   Take $J=8Ks$ and $a=s+C2^r(\deg D)^2$. The hypotheses imply $CP\le n$ and $8Ksb\le n$, giving $K|A|<n^2$. See [CutDensity](CutDensity.lean).

## How to order the sample points on the curve

A difficulty is that a curve can have many real branches, multiple factors or singularities. We use derivative signs, with an elementary comparison valid for arbitrary real polynomials.

For an abscissa $t$ in the same shear chart, let $p_t(Y)=F(t-hY,Y)$. At each marked root $s'$ record the signs of the values $p_t^{(i)}(s')$ for $0\le i\le d$. There are at most $3^{d+1}$ codes. Keep a largest code class of lines. Use the [ranks](SourceRanks.lean) of **all** the sample points in increasing $t$ order to assign the groups. The shear is chosen to give distinct $t$-coordinates.

**Comparison.** Suppose $\deg p,\deg q\le d$, $p\ne0$, $p(a)=0$, $a<b$ and $c\le w$. If the signs of all the derivatives including order zero agree at $p(a)$ and $q(w)$, they cannot all agree at $p(b)$ and $q(c)$. Indeed, simultaneous agreement in this reversed order would force $p$ on $[a,b]$ and $q$ on $[c,w]$ to have one constant sign in common. Induct on $d$ starting with constants. For the step the derivative signs are constant and the same by induction, hence both functions are monotone in the same direction by the mean value theorem. The reversed endpoint signs agree, forcing all intermediate signs to coincide. This would make $p$ zero on the whole nontrivial interval. See [SignComparison](SignComparison.lean) and [ThomOrder](ThomOrder.lean).

Fix a test line $Y=u-vt$. Suppose one point of a group is strictly below it and another is weakly above it. Apply the comparison to the two slices of $F$ at their abscissas. Since the marked roots share their code, the signs at the test line must differ at some derivative order. Each such test is the evaluation of
$$
 ((\partial_Y-h\partial_X)^i F)(t-h(u-vt),u-vt),
$$
a polynomial in $t$ of degree at most $d$. A change of sign, including a change to or from zero, costs a root of a **nonzero** test polynomial between the two abscissas. The rank group is monotone on all real $t$, so the root lies in the same group. For all derivative orders together there are at most $(d+1)d$ such groups. See [TiltedSlices](TiltedSlices.lean), [SliceDerivatives](SliceDerivatives.lean) and [ProbeSwitch](ProbeSwitch.lean).

If the first slice is identically zero, its abscissa is a root of any fixed nonzero horizontal restriction. Such a restriction exists since $F$ is nonzero. This costs at most $d$ further groups by [ProbeExceptions](ProbeExceptions.lean). Within a pencil, a first mark on the test line itself belongs to the test line's own record by pair uniqueness. Adding its group gives the uniform depth bound $H=(d+2)d+1$ in [CurveCuts](CurveCuts.lean).

Apply the cut obstruction to the chosen code class with tolerance $1/(K3^{d+1})$, using groups of size $2J$ once $J$ has been chosen. [PatternDensity](PatternDensity.lean) handles the size and code counts. [SingleCurve](SingleCurve.lean) takes care of the choice of the marked point and the other two labels on each original line.
