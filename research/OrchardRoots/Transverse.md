# Keeping every mixed join close

Let $T$ be any collection of four-point lines on $n$ real points $S$ with no five collinear. Use [the fixed shear and strict sign codes](Bands.md). For $l,k\in T$ with disjoint sample marks, the 16 mixed joins are the lines $pq$ for $p\in S\cap l$ and $q\in S\cap k$.

**[Flow.transverse_rows](TransverseRows.lean).** For each positive integer $C$ there are positive integers $J,H$ such that for $J\le d$ and $Hd\le n$, all but fewer than $n^2/C$ lines $l\in T$ have at least $d^2/H$ partners $k\in T$ with the following properties.

* The two sets of marks are disjoint.
* The distance between $l$ and $k$ is at most $d$.
* Each of the 16 mixed joins is at distance at most $Hd$ from $l$, measured on the original $S$.

The mixed joins need only two points. All partner lines are drawn from $T$. The theorem gives many partners per retained center. It makes no assertion about the fraction of all close pairs satisfying the conclusion.

## Extracting a region with fixed outside signs

If the exceptional family had size at least $n^2/C$, use that family alone. Take $D=Ld$ for a sufficiently large constant $L$. Discard centers requiring too many points in the [distance-$D$ neighborhood](Pairs.md). The lower bound on near pairs in what remains produces a group of $\Omega_C(D^2)$ events with all marks and all varying signs on a set $B$ of $O_C(D)$ points. See [PatchScale](PatchScale.lean).

Outside $B$, each wire is strictly above all the events or strictly below them. Inside $B$ we can measure distances between the events exactly. The challenge is that the intersection of a wire of one event and a wire of another may lie outside this region. [SignCell](SignCell.lean) and [CellLines](CellLines.lean) show it suffices to keep every such intersection on the prescribed side of the outside wires.

## A finite list of separators

Work first with the outside wires above all events. Add two steep auxiliary wires above all events, with slopes bracketing all relevant slopes. The lower envelope of the resulting upper bounds is a concave graph. Each active wire lies strictly below it on a bounded open interval and has both endpoints on the graph. See [RoofBounds](RoofBounds.lean) and [RoofContacts](RoofContacts.lean).

Divide the distinct endpoint times into consecutive groups of $m$ and take a cut at the end of each full group. Exclude a directed pair of wires if any endpoint groups coincide across the pair. At any one time at most four wires meet the graph. This costs at most $16m$ partners per wire on this side.

For pairs left over, the order of the four endpoints controls the geometry.

* Alternating endpoints give a crossing strictly under the graph.
* Disjoint intervals admit a separating cut. Since the event set is finite, a sufficiently steep affine graph separates the events on the two sides.
* For nested intervals take two cuts in the gaps between the inner and outer endpoints. The secant of the envelope at the cuts separates the two events. Concavity puts the inner chord above the secant. The outer chord is below it between the cuts and stays below the extended secant outside them.

The [one-sided theorem](RoofSeparation.lean) uses one test per cut and one per ordered cut pair. Negating heights handles lower bounds. Distinct slopes ensure a unique crossing, so the two conclusions hold at the same location.

## Budget and return to the original set

Take $m=\lfloor |B|/(32J')\rfloor$, where $J'$ is the required sparsity threshold in [FlowSelection](FlowSelection.lean) for the local density. The forbidden relation now has size at most $|B|^2/J'$ and the number of tests depends only on $J'$.

A test separating a close pair passes through the segment joining the events. Its code at that point differs from either endpoint only on coordinates where the endpoints differ. [RoofChart](RoofChart.lean) turns this into a pencil estimate. Removing all events within $d$ of the test pencils costs $O_{J'}(|B|d)$ events. Choose $L$ large enough that the remaining family is still dense.

[PatchStrip](PatchStrip.lean) and [PatchCost](PatchCost.lean) now select close pairs avoiding the forbidden relation. Every mixed intersection obeys the fixed signs outside $B$, so each mixed join can differ from the center on at most $|B|$ points of $S$. Averaging over centers yields the required number of partners on some line of the exceptional family itself. This contradicts its definition.
