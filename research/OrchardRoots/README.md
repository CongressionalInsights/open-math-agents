# Four-point lines and Green's cubic problem

This directory contains Lean lemmas for [Erdős 101](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean) and [Green 69](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/69.lean). Both original questions remain open in these files.

## Consequences of the original four-point density

[Ninety joins on sixteen marks](Frames.md) · [Selection](ManyDiagrams.lean) · [No other collinear triple](NoOtherTriples.lean) · [Transversal bound](SparseTransversals.lean)

Give the four points of every chosen line arbitrary roles 0 through 3. At a typical center, many partners complete all four prescribed connectors to actual lines of the chosen family. With these six lines the sixteen marks span exactly ninety lines. The same choice works with a sparse list of forbidden pairs, lists of forbidden fourth vertices and two widths of the visibility test.

[Removing the local size assumption](Regions.md) · [Original lines](OriginalVisibility.lean) · [All pairs on a dense subset](LiftedPairs.lean) · [Separated neighborhoods](SeparatedSites.lean)

For each fixed error tolerance there is a uniform constant $L$. At any width $d\ge1$, except on the prescribed fraction of $n^2$ original lines, each pair of marks on a line passes the following test. Whenever both marks are visible within $d$ signs of the same code, the line itself is within $Ld$ of that code. The test covers every code simultaneously for that width, including codes visible from many points. The exceptional lines may vary with $d$.

[Orders on a pencil](Orders.md) · [Almost monotone orders](FewOrdered.lean) · [A separate test at each pivot](PrivateViews.lean)

Assign each pivot its own subset of the points and a sign code on that subset. If the first mark can see that code to within $o(n)$ signs, only $o(n^2)$ original lines qualify. On sets with linear minimum four-point degree, every such neighborhood on the full set therefore sees $o(n)$ points.

[One exceptional set for every local observation](Locality.md) · [Counting all point pairs](Straying.lean) · [Two independent scales](AllObservations.lean) · [Almost every neighbor](AlmostEveryNeighbor.lean)

If two points each admit a line whose sign code is near $X$, how far can the line through both of them be from $X$? Under an explicit local size bound the number of point pairs with **any** distant witness has a power bound. On the original four-point lines this controls all but a prescribed multiple of $d^2$ neighbors at almost every center, including separation of the 18 lines below.

[Eighteen separated lines](Spacing.md) · [Simultaneous recovery](AngularSample.lean) · [Keeping all 16 mixed joins close](Transverse.md) · [Line pairs](Pairs.md) · [Arbitrary pencils](Bands.md)

For each sufficiently large scale $d$ with $Hd\le n$, all but fewer than $n^2/C$ centers among any chosen four-point lines have at least $d^2/(2H)$ partners. With each partner the eight sample marks span 18 lines, all within $Hd$ point signs of the center and pairwise separated by a fixed fraction of $d$. A common set of at most $Hd$ points holds the center's marks and all its partners' marks. Every prescribed positive fraction of this set supplies an algebraic list containing the entire set. Both the set and the list can vary across centers.

[One threshold for all window sizes](Uniform.md) · [Uniform estimate](UniformWindows.lean) · [Planar argument](PlanarReach.lean) · [Zone bound](ZoneSize.lean)

The angular conflict estimate now holds uniformly across all widths $g$ above one threshold, even when $g$ grows with the sample. The proof bounds the number of sign regions near an anchor and uses just two bounded sets for the crossings of a short segment.

[Counting all nearby line pairs](Broad.md) · [Window theorem](AllWindows.lean) · [Recovery from arbitrary subsets](PositiveInputs.lean)

For every sufficiently large fixed angular window, a sufficiently sparse directed relation affects an arbitrarily small fraction of the potential line pairs at that scale. The count includes all nine choices of nonpivot points. On a dense subconfiguration, every prescribed positive proportion of its points supplies an algebraic list containing the whole subconfiguration.

[Groups at one pivot](Zone.md) · [Main theorem](LocalGroups.lean) · [Escaping small pools](LinearEscape.lean) · [Short windows](ShallowWindows.lean)

Fix any group size, spacing and error tolerance. Almost every target can end a group of that many lines at one pivot in a bounded angular interval with the prescribed minimum spacing. Every pair of first marks can avoid an arbitrary sufficiently sparse relation. Each such pair is used only boundedly often among nearby lines across **all** pivots. The proof counts the sets of earlier inputs that one point can see as the pivot changes.

[Predicting across a gap](Gap.md) · [One-sided recovery](SeparatedPast.lean)

The opposite mark can be listed using only first marks on strictly earlier lines. The rule remains the same as a blank interval and the allowed deletions grow, with the exception bound applied separately at each scale.

[One marked point on one curve](OneCurve.md) · [Main theorem](SingleCurve.lean) · [Groups cut by a line](ManyCuts.lean)

For fixed $d$, only $o(n^2)$ of the original four-point lines can have even **one** of their four sample points on any common nonzero degree-$\le d$ curve. The curve can change with the sample. This uses the angular result below and a derivative-sign comparison on polynomial slices. We still need to force some such concentration or exclude the remaining configurations in another way.

[Angular recovery across roles](Window.md) · [Opposite marks](OppositeMarks.lean) · [Uniform recovery from pivots](Recovery.md) · [Disjoint witnesses](DenseRecovery.lean)

Mark each line with three distinct points $y,x,z$ on it. Except for fewer than $n^2/C$ lines, a bounded list computed only from nearby first marks $x$ on **other** lines through the same pivot $y$ contains the last mark $z$. The rule works on every subfamily using the same angular order and allows some deletions. In particular a small group of source marks cannot keep predicting different last marks at a positive density of lines.

[Proof](Sweep.md) · [One test size suffices](SweepScale.lean) · [Simultaneous subconfigurations](SweepLadder.lean)

For the original extremal function $F$, we have $F(n)/n^2 ≤ 3125 F(t)/t^2$ for $n ≥ t ≥ 13$. Thus it suffices to find one size per positive tolerance with small normalized count. In any fixed positive-density family, at least half the lines each belong to arbitrarily many dense subconfigurations for large enough $n$. For each such line, these can be chosen to intersect exactly on that line and its four points. Every point in each subconfiguration still has linear degree.

[Algebraic constraints](Rank.md) · [Pointwise bound](PinDegrees.lean) · [Common polynomial](DenseEquations.lean)

In a sample of $b$ points with at least $d\ge2$ four-point lines through each point, at most $48b/d$ individual coordinates are algebraically independent over $\mathbb Q$. For samples of bounded size, **one** nonzero rational polynomial vanishes on every ordered list of $r$ scalar coordinates whenever $dr>48b$. Combined with the sweep, this gives a common equation across many original lines and sizes. The number of variables depends only on the density. Turning these joint equations into constraints on individual points remains open here.

[Angular prediction](Angular.md) · [Lean statements](AngularPrediction.lean)

Record a single chosen coordinate of any one of the four marks at each point–line incidence. Order the lines around each point by slope. If there are at least $n^2/C$ four-point lines, at least half of them simultaneously at all four points have their reading in a bounded list of candidates calculated from a bounded number of preceding readings at that point. The same algebraic rule works for every input, with bounds depending only on $C$. There can be several candidates.

[Disjoint predictions for three marks](Supply.md) · [Simultaneous recovery](ThreeMarks.lean) · [Forbidden pairs](RobustPrediction.lean)

For all but $n^2/C$ of the four-point lines, at least three marks have a stronger property. Choose any fixed number of requests for their individual coordinates, allowing repetitions. Each requested scalar belongs to a list from the same coordinate of earlier marks around a pivot. The witnesses use disjoint input marks and disjoint physical lines across all requests. The same rule and angular window work as the number of requests increases, with a larger threshold on $n$. This uses the obstruction to dense aligned joins below.

[Reading from pivots](Freeze.md) · [Curve blocks](PivotBlocks.lean) · [One extra coordinate](ReadingBlocks.lean)

Choose any subset of the original points as pivots. Up to a small exceptional set, each line meeting those pivots belongs to a dense block of actual lines on which a bounded number of coordinates from the pivots gives one common curve. A second result supplies blocks where one more scalar input from any nonpivot suffices to list all the points in the block. The number of pivot inputs depends only on the tolerance. Degrees and list sizes can grow with the maximum block scale.

## What changes if one mark stays fixed

[Argument](Fixed.md) · [Two curves](MobileCurves.lean) · [Cubic on the same triples](MobileCubic.lean) · [Four-point sparsity](MobileFour.lean)

Fix a pivot in each collinear triple and impose the first derivative of collinearity, with the two endpoint roles assigned separate velocity fields. If the first endpoint of every record individually admits arbitrary velocity, two sextics capture the endpoint pairs of a positive fraction of the same records at fixed positive density. In a planar partial Latin table this yields a single cubic containing all three marks of many records. In a no-five configuration this motion condition can hold for only $o(n^2)$ actual four-point lines.

[Six choices per point](Track.md) · [Straight trajectories](StraightMatches.lean) · [Seven placements](SevenPlacements.lean) · [Uniform lists](SixChoices.lean)

Choose one pivot on each original four-point line under consideration. Allow any injective placement preserving these incidences and fixing each pivot, with no five collinear in its image. For sufficiently large $n$ one can give each point a list of at most six plane locations. Every placement then respects all four lists on all but fewer than $n^2/C$ of the selected lines, for any prescribed positive integer $C$. The exceptional lines may depend on the placement.

[Global placement bound](Shift.md) · [Any pivot assignment](PinnedDensity.lean) · [Moving a finite tuple](ActualShift.lean) · [All points of a block](PivotOnly.lean)

If there are at least $n^2/C$ four-point lines, keep a single subfamily with at least a $1-1/h$ fraction. For any pivot choices on it there are at most $6^{6hC}$ complete placements of the retained labels, for large $n$. In the dense blocks above we can also eliminate the extra scalar input. Pivot coordinates alone give a list covering every label of a block. Its size may depend on the maximum scale.

## One cubic contains all three marks of many of the prescribed triples

[SameTriples](SameTriples.lean) strengthens the two-curve result. A single cubic contains **all three points together** on a positive density of the very triples that were counted. It also gives this conclusion for any family of base triples supporting a positive fraction of the possible cube count. The proof allows unrelated cubics anywhere in the sample.

[Extension](Extension.lean) and [Completion](Completion.lean) apply this to Erdős 101. For a sample of $n$ points with no five collinear, take any auxiliary set with at most $dn$ points and at most $k$ on a line. The cube count in its partial Latin table is $o(n^5)$ when restricted to diagrams whose first two base labels come from an original four-point line. The other ten labels can be auxiliary. A system of $k+3$ aligned joins with this condition only at one prescribed slot likewise has $o(n^2)$ records. Both bounds are uniform for fixed $k,d$. The missing implication is to force enough such coincidences, or another contradiction, from positive density alone.

[Proof of the localization and the counting bounds](Local.md)

## Two endpoint curves force a cubic

**[Proof guide](Cross.md) · [Two curves](TwoCurves.lean) · [Aligned joins](AlignedSolution.lean) · [Remaining pairing question](OnlyPairing.lean)**

Fix a line cap and a positive density. In a partial Latin table of collinear triples on three disjoint subsets of a real plane set, suppose a positive density of records have their first and third entries on two fixed bounded-degree curves. Then a single cubic captures a positive fraction of the ambient points for large enough sets. The middle points are unrestricted. [LinkEnergy.lean](LinkEnergy.lean) proves the more general cube lower bound when the links at every pivot pair satisfy a bounded-degree equation in their first coordinates.

This proves the aligned-joins step H2 of [the reduction](Green.lean) in [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977). Its sparse-pairing step **H1 alone would settle both original problems**. See [the exact reduction theorem](OnlyPairing.lean). The [single-file assembly](assemble_pair.py) for H2 passed the local checker with the submitted reduction as prerequisite. This is Green R1.H2.R1.H2.

The high-energy proof below is submitted as [PR 262804](https://github.com/lefttosolve2/open-math-agents/pull/262804).

## High Reidemeister energy forces a cubic

**[Proof guide](Web.md) · [Exact R5.H3 theorem](HighCubic.lean) · [What remains](Remaining.lean)**

Take a partial Latin table of collinear triples on three disjoint subsets of $n$ real plane points, with at most $k$ points on a line. For fixed $k$ and $\eta>0$, at least $\eta n^5$ Reidemeister energy forces at least $cn$ original points on the zero set of a nonzero polynomial of degree at most three, for sufficiently large $n$. This settles the high-energy step of [Green R5](../../reductions/Green69.green_69.R5.lean) in this collection. It does not settle the low-energy step.

[HighCubic](HighCubic.lean) proves this with the energy condition alone in the stated geometry. [Remaining](Remaining.lean) proves that **R5.H4 alone is equivalent to Green 69**, and to the conjunction of Green 69 and Erdős 101. The standalone proof on the [submission branch](https://github.com/CongressionalInsights/open-math-agents/blob/4f9d8f3af6fe7488f70dbe5fd5cfac83eda296fe/proofs/Green69.green_69.R5.H3.lean) has Git blob `dd2c178fd89c8b76a54fb04522afc5d9d889e0c4`. It passed the local project checker. See [assembly instructions](Web.md#checking-the-proof).

## Aligned joins force bounded-degree capture

[Proof and consequences](Motion.md) explains the main new result [Motion.table_curve](AlignedCapture.lean). Suppose a dense table has $k+3$ distinct concurrent joins in each cell. Each join connects a marked point fixed by the row to one fixed by the column. Under the stated uniqueness and line-cap conditions, one nonzero polynomial of bounded degree vanishes on a positive fraction of the original points. Its degree and the fraction depend only on the line cap and table density.

This gives **two separate ways to finish Erdős 101**. Either the sparse-pairing hypothesis in [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977) or the low-energy hypothesis H4 of [Green R5](../../reductions/Green69.green_69.R5.lean) would suffice on its own. See [WeakJoins](WeakJoins.lean) and [R5Bridge](R5Bridge.lean). [EnergyCapture](EnergyCapture.lean) proves the bounded-degree result unconditionally for high Reidemeister energy and states the weaker remaining low-energy condition. The newer [endpoint theorem](Endpoint.lean) strengthens this approach for dense cube families.

## Obstructions to a dense set of marked triples

[Spatial directions and endpoint weights](Spatial.md) explains a uniform sparsity theorem. On a real plane set of at most $n$ points with at most $k$ on a line, choose arbitrary nonzero weights $s(x)$ and $t(z)$. Only $o_k(n^2)$ ordered pairs of distinct endpoints can satisfy $s(x)(x-y)=t(z)(z-y)$ for some point $y$ in the set. [Spatial](Spatial.lean) also bounds balanced rectangles of ratios. The proof uses the spatial direction estimate in the same file and a bound on rich homotheties in [RichMaps](RichMaps.lean). The ratios on general marked triples can still vary with both endpoints.

## A sufficient pair of geometric claims

[From the R5 count to disjoint families of joins](Energy.md) gives the quantitative argument, with links to the Lean statements. [Joint](Joint.lean) proves that the two original questions together are equivalent to the aligned-joins hypothesis of [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977), now proved here, and the low-energy hypothesis R5.H4. The stronger result in [Remaining](Remaining.lean) shows that H4 already suffices.

[Green](Green.lean) is a copy of the submitted reduction. [Cube](Cube.lean), [Transfer](Transfer.lean) and [Family](Family.lean) prove the disjointness and counting estimates. [High](High.lean) proves that the aligned-joins hypothesis alone would settle R5.H3.

## Other verified results

- [Roots](Roots.lean) proves `OrchardRoots.green_implies_erdos` for the two statements in Formal Conjectures. It suffices to prove the weaker `BoundedCapture 4` of [RootTransfer](RootTransfer.lean). The degree may depend on the density, and the conclusion need only hold for sufficiently large sets.
- [FewSecants](FewSecants.lean) proves `OrchardRoots.Secants.few_secants`. Fix a degree bound and a positive ε. In any sufficiently large set of n real plane points with no five collinear, fewer than εn² four-point lines have at least two of their four points on a given nonzero curve of that degree or lower. The size threshold is uniform over the curve. [TwoMarks](TwoMarks.lean) spells out the remaining capture hypothesis.
- [Both](Both.lean) proves that Green 69 is equivalent to the conjunction of the high and low energy cases in Green reduction R5. The high-energy case is now proved here.
- [Pattern](Pattern.lean) counts triples of positions within a key. A sufficiently large sum of binomial coefficients forces a common triple at many keys, with unique original records at each position. [Positions](Positions.lean), [Triples](Triples.lean) and [IntervalCount](IntervalCount.lean) give related counting lemmas. The hypothesis on the sum still needs a geometric proof.
- [Frame](Frame.lean), [Moments3](Moments3.lean), [Ordered](Ordered.lean), [FourCells](FourCells.lean) and [Polar](Polar.lean) give identities and inequalities for configurations of points and directions. [AnchorBudget](AnchorBudget.lean) and [CutBudget](CutBudget.lean) track counts through refinements. [ConvexReduction](ConvexReduction.lean) is conditional on its stated hypotheses.

## Reproduce the checks

The base repository is [open-math-agents at 2f52d55](https://github.com/lefttosolve2/open-math-agents/tree/2f52d550c3075b4e38624fc69d743235682d3ccf). Use Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Build the Formal Conjectures modules for Green 69, Erdős 101 and Erdős 1069 in that checkout first. Run the following here with absolute paths.

```bash
FC_ROOT=/path/to/formal-conjectures LEAN_BIN=/path/to/lean/bin ./verify.sh
```

[prepare.py](prepare.py) verifies the Git blob IDs of ten files already in the repository. To import several solutions into the same environment it renames each shared `OMA.solution` declaration in a temporary copy. The script leaves the original sources untouched. [verify.sh](verify.sh) compiles the ten staged modules and 565 local modules in a fresh directory, runs `leanchecker` on each, and prints the axiom dependencies of selected theorems. Local modules compile with warnings treated as errors.

The proofs use [Green R1](../../reductions/Green69.green_69.R1.lean) by @LordMike and [its case k ≤ 2](../../proofs/Green69.green_69.R1.H1.lean). They build on the Erdős reductions and external secant argument by @ubuwaits, the all-four estimate and Green R5 reduction by @julianibarz, and the first two R5 steps by @leandromusser. See [Erdős R1](../../reductions/Erdos101.erdos_101.R1.lean), [Erdős R1.H2](../../proofs/Erdos101.erdos_101.R1.H2.lean), and [Green R5](../../reductions/Green69.green_69.R5.lean) for the upstream statements. The rank grids, polynomial sign tests and irreducible factor cover used in the two-curve argument are from [@ubuwaits’ external secant proof](../../proofs/Erdos101.erdos_101.R1.H1.R1.H2.lean). The spatial estimate uses the [Erdős 1069 rich-line theorem](../../proofs/Erdos1069.erdos_1069.lean) proved by @JaviSoto.
