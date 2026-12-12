# Rigidity after one choice on each four-point line

Work in the real plane. Let $S$ have $n$ points and take any family $T$ of lines containing exactly four points of $S$. Give each line $l$ a pivot $q_l\in S\cap l$. A [placement](Placements.lean) sends the labels in $S$ injectively to a set with no five collinear, fixes the chosen pivots, and keeps the four marks on each selected line collinear. Count placements by their restrictions to $S$. Images for different placements can lie in unrelated sets.

## The global bound

[Track.pinned_density](PinnedDensity.lean) proves the following for integers $C>0$ and $h\ge 2$. Assume $n$ is sufficiently large in terms of $C,h$ and $|T|\ge n^2/C$. There is a subfamily $U\subseteq T$ retaining at least a $1-1/h$ fraction of the lines, with their original labels $B\subseteq S$. **Choose $U$ before choosing pivots.** Every choice of pivots on $U$ then allows at most

$$6^{6hC}$$

placements on $B$. Each point has at most six possible images for that choice. Neither bound depends on $n$.

### Why there are no exceptional locations at high minimum degree

Suppose each point is on at least $n/C$ selected lines. If seven placements give seven distinct images of $p$, the pencil of $p$ has at most 49 lines where two image lines coincide. For a fixed pair of placements such a common line is determined by the two distinct images of $p$. The image lines of distinct original records are distinct within a placement.

On each other line all the nonpivot labels have seven distinct images. Indeed, the seven image lines already share the fixed pivot. Take one nonpivot other than $p$ on each such line. These are distinct across the pencil, so there are at least $n/C-49$ labels with seven images. Each label has at least $n/C$ incident records. This contradicts the [seven-flag estimate](SevenFlags.lean) for these very seven placements. See [propagation](PropagateImages.lean) and [Track.exact_lists](ExactLists.lean).

### Why the six choices cannot multiply across the whole sample

Start with the fixed pivots and some extra labels called anchors. A line is determined once a nonpivot is known. In each round add every label where at least two determined lines meet. Two placements agreeing on the anchors agree at every recovered label by uniqueness of intersection.

[Track.few_seeds](FewSeeds.lean) proves that $6C$ anchors and $6C+1$ rounds suffice for $n\ge2C$. Give a known label weight three and an unknown one the number of determined lines through it, capped at two. If the next round would leave some $p$ unknown, place $p$ among the starting anchors and advance one round. At most one line through $p$ was determined. On each other line through $p$ take a second nonpivot. It was unknown. Either it already had two determined lines and becomes known in this round, or it gains at least one determined line. The chosen labels are distinct, giving a gain of at least $n/C-1\ge n/(2C)$. The total weight is at most $3n$.

[Track.whole_placements](WholePlacements.lean) now counts assignments on the anchors. For the density version, maximize $hC|U|-n|B|$ over subfamilies with their incident labels. Deleting the records of one label shows its degree is at least $n/(hC)$. Comparison with $T$ gives the claimed loss.

## A finite list from just the pivots

[Shift.pivot_only](PivotOnly.lean) strengthens the [earlier result with one additional input](Freeze.md). Suppose $S$ has no five collinear. Choose any $Y\subseteq S$ and look at the lines of $T$ meeting $Y$. Fix $C>0$. For all $m_0(C)\le m\le\min(M,n)$, fewer than $n^2/C$ of those lines fail the following property.

The original line lies in a block of at least $m^2/(140C)$ lines of $T$ meeting $Y$ with at most $13m$ points $B$, retaining all four original labels per line. A single tuple of $624\cdot140C$ scalar readings from $Y\cap B$ suffices to list **all** the points of $B$. The algebraic tests are uniform for $C,M$ and applied to this one tuple. The actual tuple and the block may vary with the requested line and scale.

Here are the two main steps.

1. [Shift.actual_shift](ActualShift.lean) works in an ordered field $E$ with the polynomial sign-change property and over a base field $K$. For any finite labeled configuration, keep all coordinates algebraic over $K$ fixed and simultaneously move each transcendental coordinate outside its own prescribed finite set. The resulting configuration in $E$ preserves and reflects point equality and collinearity.

   Enlarge the base to its relative algebraic closure. Move a transcendence basis to infinitesimally close values algebraically independent over $E$ in an ultrapower. For each finite batch of nonzero polynomials one can avoid their zeros along a single line arbitrarily close to the starting tuple. The induced map on the rational function field stays close on every element. The remaining finitely many coordinates generate a finite separable extension. A primitive element has a simple real-field root, so the minimal polynomial takes opposite signs at two fixed inputs. The signs persist after mapping coefficients. The intermediate value property supplies a root and hence the extension of the field embedding. A transcendental coordinate cannot map to an old constant, since that constant and the new basis would be algebraically independent over the base. Finally transfer the finite conditions back. See [FreshBasis](FreshBasis.lean), [CloseBasis](CloseBasis.lean), [ContinueRoot](ContinueRoot.lean), and [FiniteImages](FiniteImages.lean).

2. [Shift.escape_placement](EscapePlacement.lean) turns this into uniform tests for bounded sample size. Take an ultralimit over finite test sets, using the field generated by the input readings as base. A transcendental coordinate admits a first-order motion over the inputs by differentiation. An algebraic coordinate eventually appears in the tests by [LimitStatus](LimitStatus.lean). The shift in the limit therefore fixes coordinates forced stationary by the motion constraints and moves every unlisted coordinate outside its six prescribed values and its original value. Transfer simultaneously over the bounded set of labels.

   In a sufficiently large dense block the [motion bound](Freeze.md) selects the stated number of pivot inputs forcing all pivot velocities to vanish. Give the escape construction the exact six candidate locations at each label. It supplies an admissible placement, so it has to respect every list. Consequently every original label is detected. See [Shift.complete_list](CompleteList.lean). The [sweep](Sweep.md) applied to a hypothetical dense set of failing lines gives the claimed exceptional bound.

The global placement count fixes all selected pivots. The algebraic list uses a bounded number of scalar readings, but its size can depend on $M$. Neither result gives a common low-degree curve on a fixed positive fraction of the original sample. That step remains open.
