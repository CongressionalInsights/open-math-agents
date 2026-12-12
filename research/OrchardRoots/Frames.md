# Ninety joins on sixteen marks

Take a finite sample $S$ of $n$ real plane points with no five on a line. Let $T$ be **any** family of its four-point lines. On each line $t$ assign the points bijectively to slots $0,1,2,3$ by $f(t,i)$. Fix a shear giving distinct wire slopes as in [Spacing](Spacing.md). All distances count differences of signs on the full original $S$.

## What a pair of lines supplies

Use a center $l$ and partner $k$ to read four points

$$
a=f(l,0),\quad b=f(l,1),\quad c=f(k,2),\quad e=f(k,3).
$$

[Frame.diagrams](ManyDiagrams.lean) finds many pairs with the following properties.

* The four vertices are distinct. All six joins are distinct lines in $T$. On each join the two vertices occupy their prescribed slots. In particular the four connectors $ac,ae,bc,be$ are original records.
* There are [sixteen marks](SixteenMarks.lean), including the other two sample points on each of the six lines. Every collinear triple of these marks is on one of the six. Therefore the sixteen marks span [exactly ninety lines](NinetyJoins.lean). Six contain four of the marks, and 84 contain two. The last count concerns only the sixteen marks. More points of $S$ may lie on these 84 lines.
* For any two opposite edges, their eight marks give 18 joins whose codes are pairwise more than $r$ apart. This applies separately to each of the three choices of opposite edges. There is no assertion of a common separation bound for all ninety.
* Every ordered pair of different marks avoids the specified relation $P$. All pairs satisfy the [visibility estimate](Regions.md) at both widths $2d$ and $w$, with constant $R$. In particular every one of the ninety joins is within $2Rd$ signs of the center.
* In **any ordering** of the four vertices, the fourth is outside a prescribed list $\Lambda$ made from the first three. The list can be different for every ordered triple.

## Quantifiers and common support

For each positive integer $C$ there are positive integers $H,L,Q,R,I$. For every positive integer $J$ there are a threshold $N$ and one finite list rule such that the conclusion holds whenever

$$
 N\le d,\quad Hd\le n,\quad w\ge1,\quad 1\le r,\quad Qr\le d,
 \quad Q|P|\le n^2,\quad I|\Lambda(x,y,z)|\le d\quad\text{for every }x,y,z.
$$

All widths are integers. Fewer than $n^2/C$ centers in $T$ fail to have at least $d^2/L$ partners with all these properties. Thus for a family of size at least $\delta n^2$, choosing $C>2/\delta$ gives the conclusion on more than half of that family.

Each such center has **one common** $G\subseteq T$ and $W\subseteq S$ supporting all its listed partners. Every one of their six lines belongs to $G$, the code diameter of $G$ is at most $2d$, and $|W|\le Hd$. All sample points on $G$ belong to $W$. Any subset of $W$ of size at least $|W|/J$ lists all of $W$ via the same bounded number of rounds of the [recovery rule](Broad.md). A rule may list other points as well. See [RecordedLines](RecordedLines.lean) and [FullDiagram](FullDiagram.lean) for the definitions.

## Finding the four connectors

Build a graph on four copies of the point set, using the slots as parts. Each row supplies all six edges of a complete graph on four vertices. An edge remembers its row because two different points determine the physical line. Hence the row copies are edge-disjoint.

[FourRemoval](FourRemoval.lean) proves the required four-clique removal bound. Use Szemerédi regularity with $1/(8K^2)$ for the tolerance. Remove pairs internal to parts, irregular pairs and pairs with density below $2/K$. For sufficiently large $K$ in terms of the packing density, the removed pairs cannot meet all the original cliques. The parts of a surviving clique satisfy lower density bounds on every sufficiently large subpair. Choosing the vertices successively and retaining common neighborhoods counts a positive proportion of all four-tuples. See [DenseCorners](DenseCorners.lean), [CountFrames](CountFrames.lean) and [LargeParts](LargeParts.lean).

Read the edges in slots 01 and 23 of each clique to obtain $l,k$. The other four edges certify the required connectors. This gives [quadratically many pairs of records](FiniteSquares.lean) in any dense set of rows. The argument applies equally to a small dense patch. For opposite supporting edges, the two records determine the entire four-tuple. Adjacent edges leave one vertex to choose. Thus forbidden relations $E,F$ on opposite and adjacent edges cost at most $256(|E|+|W||F|)$ candidates in a patch supported on $W$. The factor counts all maps on the four slots. See [FrameCharges](FrameCharges.lean).

[RichFrames](RichFrames.lean) first discards centers whose exclusion lists are too large. If many unsuccessful centers remain, apply [AngularSample](AngularSample.lean) just to them to find a dense patch with small support and the recovery property. The clique count with exclusions produces a successful center in that patch, a contradiction.

## Moving from lines to marks

Opposite edges are treated by [OppositeTax](OppositeTax.lean), using separation and the [pair estimate](Pairs.md). For adjacent edges, their common point is a pivot. Their two events are within $4d+3$ places in its pencil, by [AdjacentOrders](AdjacentOrders.lean). The [uniform pencil estimate](Uniform.md) controls exclusions on all nine pairs of nonpivot marks. A forbidden pair on a single physical line charges only that line. [AllCrossMarks](AllCrossMarks.lean) checks that these cases cover every ordered pair of distinct marks.

Prune to a dense support and add to $P$ the pairs failing the [all-pairs estimate](LiftedPairs.lean) at the two widths. [FullSelection](FullSelection.lean) budgets all these losses together. The signs are measured on $S$ even after pruning.

## Excluding extra collinearities

[Menelaus.transversal_sparse](SparseTransversals.lean) also works on its own for any fixed line cap. Fix an arbitrary apex $a$, even outside the sample. Only $o(n^2)$ ordered pairs $b,c$ give a nondegenerate triangle with additional sample points $p,q,z$ on the three respective lines $ab,ac,bc$, collinear with one another and different from the ends of their own sides. The bound is uniform in $a$.

Write $p=a+s(b-a)$ and $q=a+t(c-a)$. Collinearity gives

$$
 \frac{s}{1-s}(b-z)=\frac{t}{1-t}(c-z).
$$

[TriangleRatios](TriangleRatios.lean) checks the identity by taking determinants. Each of the first two sides has a bounded number of possible weights. Enumerate these choices at each endpoint independently and apply the [spatial agreement bound](Spatial.md) to each pair of lists.

The needed version inside patches follows from [ExceptionalCenters](ExceptionalCenters.lean). A test that increases when the pool of available points grows and rejects $o(d^4)$ ordered pairs of records on every pool of $O(d)$ points rejects only $o(d^2)$ partners at almost every center. Indeed a dense family of exceptional centers has order $d^2$ of its members with their entire radius-$2d$ pools contained in one radius-$3d$ pool of size $O(d)$. Summing the rejections there contradicts the bound. [SelectFrames](SelectFrames.lean) applies this to all triangle tests and to the lists for the fourth slot.

Finally start with three vertices. In one round add every point of $S$ on a line through two current points. From $m$ points this gives at most $m+4m^2$ points. Include three such rounds in the forbidden list for the fourth vertex. The extra list has bounded size.

If a new line contains three marks, it meets each supporting line in at most one. If one of the three is a vertex, the other two come from edges avoiding that vertex. Two rounds from the other vertices would recover the missing one. Otherwise all three are additional marks. If a vertex occurs on only one of their three supporting edges, recover the other two marks, then the third mark, then the missing vertex. This takes at most three rounds. The remaining case is a triangle of supporting edges, already excluded by the transversal test. See [OutsideTriple](OutsideTriple.lean), [TriangleEdges](TriangleEdges.lean) and [NoOtherTriples](NoOtherTriples.lean).

Counting ordered pairs now gives $16\cdot15=6\cdot12+84\cdot2$. This proves the stated local structure. It leaves open whether a positive density of four-point lines can exist for arbitrarily large samples.
