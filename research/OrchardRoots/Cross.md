# From two curves to a cubic

Take a set $A$ of $n$ real plane points, with at most $k$ on any line. A table $T$ consists of triples $(x,y,z)$ in three disjoint subsets of $A$. All three marks in a record are collinear. Any two entries determine the third within $T$.

**Two curves suffice.** Fix $k,d$ and $\delta>0$. Suppose $\delta n^2$ or more records satisfy
$$
 F(x)=H(z)=0
$$
for two nonzero real polynomials of total degree at most $d$. For sufficiently large $n$, a nonzero polynomial of degree at most three vanishes on at least $cn$ original points. The constants depend only on $k,d,\delta$. The two curves may be reducible or equal. We impose no curve condition on $y$.

Both endpoint conditions must hold on the **same** set of at least $\delta n^2$ records. In fact that set by itself contains at least $\eta n^5$ labeled cubes, for a fixed $\eta>0$. The cube-to-cubic implication uses the [high-energy theorem](Web.md). The new step is the lower bound for the cubes. See [TwoCurves.lean](TwoCurves.lean), `curve_cubes` and `two_curves`.

**Aligned joins suffice.** On a dense family of lines, suppose there are $k+3$ distinct joins per record, concurrent at the pivot $y$. The first endpoints are determined by the row and the opposite endpoints by the column. Each slot identifies the row on its side and the column on its side. Row and column together determine the record, as do row and pivot. Then at least $cn$ points of $A$ lie on one cubic or a curve of lower degree.

[AlignedCubic.lean](AlignedCubic.lean) gives this result for the abstract table. [AlignedSolution.lean](AlignedSolution.lean) proves the exact H2 statement in the [sparse-pairing reduction](Green.lean) proposed in [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977). This step is Green R1.H2.R1.H2.

## 1. Why a pair of pivots gives a curve

Restrict the table to the indicated records. On each side pass to a regular part by successively taking partial derivatives if necessary. This retains a fixed positive fraction. Remove joins that are vertical or tangent at an endpoint. The cap and uniqueness of a record from two of its marks bound the loss by $6kn$. See [Regularize](Regularize.lean) and [TwoGuides](TwoGuides.lean).

Fix two pivots $y,b$. Consider the **actual links**
$$
 S_{yb}=\{(x,a): (x,y,z),(a,b,z)\in T\text{ for some }z\}.
$$
We need one nonzero bounded-degree equation on the pairs of **first coordinates** $(x_1,a_1)$ in $S_{yb}$. Its degree must be bounded independently of the curves, pivots and sample size once $d$ is fixed.

Suppose there is no such bound. The [field of samples](AvoidCurve.lean) yields a generic linked pair with $x_1,a_1$ algebraically independent over the coefficient field. Derivations fix $y,b$ and can assign rates $(1,0)$ and $(0,1)$ to these coordinates. Each marked endpoint moves along its tangent. Differentiating a join with the pivot fixed gives a linear relation between the two endpoint speeds, with both coefficients nonzero by transversality.

Under the first motion $x$ moves. This forces $z$ to move and hence $a$ to move. Since the first coordinate of $a$ stands still, its tangent is vertical. The second motion moves $a_1$, which is impossible on a vertical tangent. This proves the uniform equation in [LinkCurve.lean](LinkCurve.lean). The proof never differentiates an assumed equation for the pivots.

## 2. Only linearly many rich curves on a grid

Write $U$ for the set of first coordinates in $A$, and let $D$ bound the degrees of the link equations. For an irreducible polynomial $f$ of degree at most $D$, consider its section
$$
 B_f = \{(u,v)\in U\times U:f(u,v)=0\}.
$$
It contains at most $Dn$ pairs. For any fixed $t>0$, there are only $O_{D,t}(n)$ distinct sections of size at least $n/t$.

Here are the two inputs to [RichSections.lean](RichSections.lean).

* **Intersection.** More than $D^2$ distinct points in common force equality of two such sections. [PlaneRank](PlaneRank.lean) and [PlaneBezout](PlaneBezout.lean) prove the plane intersection bound by linear algebra. Write $V_j$ for polynomials of total degree at most $j$. For $f,g$ of degrees $a,b$ with $f$ irreducible and not dividing $g$, the map
$$
 V_{m+b}\oplus V_{m+a}\longrightarrow V_{m+a+b},\qquad (u,v)\longmapsto fu-gv
$$
has kernel contained in the image of $w\mapsto(gw,fw)$ from $V_m$. Its image vanishes on every common zero. On a finite set of $m$ distinct points the evaluation map is onto by interpolation. The dimension formula $2\dim V_j=(j+1)(j+2)$ now gives $m\le ab$ for any $m$ distinct common zeros.
* **Order.** Divide both axes into consecutive rank blocks of a fixed size $M$. [CurveBoxes](CurveBoxes.lean) uses the polynomial sign tests from [@ubuwaits' external secant proof](../../proofs/Erdos101.erdos_101.R1.H1.R1.H2.lean) to bound the occupied boxes of each section by $O_D(n/M+1)$. An entire vertical fiber is treated separately. Take $M$ sufficiently large compared with the constants, $t$ and $D^2$. A rich section then has $\Omega_{D,t}(n)$ boxes each containing at least $D^2+1$ of its points. There are $O(n^2)$ boxes in all and only a bounded number of ways to specify $D^2+1$ positions in any one. Those positions identify at most one section. The ordered-grid count in the same upstream proof finishes the estimate.

## 3. Returning to the original triples

There are $\Omega(n^3)$ links summed over all ordered pivot pairs. This is Cauchy–Schwarz at the shared third point $z$. Retain the pivot pairs with $|S_{yb}|\ge c_0 n$ for a sufficiently small fixed $c_0>0$. They still contribute $\Omega(n^3)$ links. See [LinkMass](LinkMass.lean).

For each remaining pivot pair, choose an irreducible factor of its equation carrying a fixed proportion of these links. The line cap gives at most $k^2$ original endpoint pairs over one pair of first coordinates. Thus the chosen section is rich, with at most $k^2 Dn$ original pairs above it. Only $O(n)$ distinct sections can be chosen in total. [LinkSections](LinkSections.lean) keeps the actual links lying above each choice.

A pivot pair witnesses an ordered pair of links if it realizes both links. Squaring the retained link counts and summing gives $\Omega(n^4)$ such witnesses, with multiplicity. The ordered pairs being witnessed belong to a set $W$ of size at most
$$
 O(n)\,(k^2 Dn)^2=O(n^3).
$$
Indeed both links in such a pair are above the same chosen section. Write $m(q)$ for the number of pivot pairs witnessing $q\in W$ in the original table. Cauchy–Schwarz gives
$$
 \#\text{cubes}\ \ge\ \sum_{q\in W}m(q)^2\
 \ge\ \frac{(\sum_{q\in W}m(q))^2}{|W|}
 \ \gg\ n^5 .
$$
Each counted cube has two pivot pairs and two endpoint pairs, with four actual shared third marks determined by the table. See [SmallSupport](SmallSupport.lean), [LinkEnergy](LinkEnergy.lean) and [Cube](Cube.lean). This counts full labeled cubes, allowing coincidences. The high-energy proof accepts this count directly.

## 4. Obtaining both curves from an alignment

The [endpoint theorem](Endpoint.lean) takes a dense aligned table and a designated slot. Unless cubic capture already holds, it supplies a regular bounded-degree curve at the first endpoint of that slot on a positive proportion of the records.

To turn the table around, make the opposite endpoint and pivot determine a record as well. For a fixed opposite endpoint and pivot all possible first endpoints in the slot lie on their line. There are at most $k$ choices, each identifying a unique record. Take one representative per pair and keep at least a $1/k$ fraction. See [MirrorJoins](MirrorJoins.lean).

Apply the endpoint theorem on one side. Reverse the table **on its survivors** and use the theorem on the other side. This gives the two regular curves on the same records. A three-color selection retains at least $1/27$ of them with three disjoint role sets. [ColorRoles](ColorRoles.lean) and [SingleSlot](SingleSlot.lean) verify the selection and the Latin table. The two-curve argument now supplies the cubic.

## 5. What remains

[OnlyPairing.lean](OnlyPairing.lean) proves that H1 of [the proposed reduction](Green.lean) **alone would settle both Green 69 and Erdős 101**. In a dense family of distinct lines with three marked points per line, one needs a matching between disjoint subfamilies of quadratic size, with one fixed pivot role preserved and only $O(n)$ distinct pairs of marks in each other role. No matching is supplied by the argument above in an arbitrary dense input family. The two original problems remain open in these files.

## Reproduction

Use the [module replay instructions](README.md#reproduce-the-checks). Run the following from this directory for the single-file proof of H2.

~~~bash
python3 assemble_pair.py /path/to/formal-conjectures > Green69.green_69.R1.H2.R1.H2.lean
~~~

This targets the reduction in [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977), Git blob `49dee666f7744c534f8944ca0d2aa2dd9a353789`. Its matching copy here is [Green.lean](Green.lean). With that prerequisite staged, the single-file solution passed the local project checker, including the statement guard and axiom audit. The single-file proof has Git blob `efabf1e65a41b68dbeb271c87bf98b0572c21b69`.
