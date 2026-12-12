# A cubic through the same triples

Let $L$ be a partial Latin table of collinear triples with disjoint roles in a set of $n$ real points, at most $k$ on any line. Fix positive density and $k$. A triple is **covered** by $G$ when all three points lie in $G=0$. A cubic here can have degree less than three or be reducible, and must be a nonzero polynomial.

* Consider any family of diagrams as defined in [Diagrams](Diagrams.lean), with all eight entries in $L$. If it has at least $\delta n^5$ members, one cubic covers at least $c n^2$ distinct base triples of its members. See `few_selected` in [SameTriples](SameTriples.lean), used contrapositively.
* Suppose $T\subseteq L$ has at least $\delta n^2$ entries whose first marks lie on a nonzero curve $F$ and third marks on another $H$, with both degrees bounded by $d$. A single cubic covers at least $c' n^2$ triples of $T$. The points in the middle are unrestricted in advance. This is `same_triples`, using [the two-curve cube count](TwoCurves.lean) in the restricted table.
* For a dense table of $k+3$ [aligned joins](Motion.md), select a slot in advance. A single cubic covers at least $c'' n^2$ distinct triples in that slot. This is `covers_slot` in [Completion](Completion.lean).

Thresholds and positive constants depend only on the fixed parameters. The arguments use two changes to the [high-energy proof](Web.md).

## 1. Forcing a curve on a specified endpoint

The intermediate [endpoint alternative](Payload.lean) and its use in [Endpoint](Endpoint.lean) allow a competing curve of degree at most six on the pivots. Discarding all such pivots could lose the desired records. Instead, if a pivot guide $G$ occurs, keep the records with regular pivots on $G$. Choose $2k+13$ common columns by [averaging](DistinctFrame.lean) and retain many rows meeting these columns at distinct pivots.

Fix one such row and its specified position $i$. If $G(x_i)=0$ it is already covered. Otherwise test two independent motions of $x_i$ lifted to motions of the row with the columns fixed and the pivots constrained to $G$. For each other slot a [ray quadratic](RayQuadrics.lean) vanishes at $x_i$ and at the chosen pivots. If nonzero, this quadratic must be irreducible because two lines contain at most $2k$ pivots. Having more than $2\cdot6$ common zeros with $G$ then forces it to divide $G$, contradicting $G(x_i)\ne0$. See [LocalConic](LocalConic.lean).

Thus all those quadratics vanish identically. The resulting two motions freeze the other slots, and two of their distinct joins fix the pivot. The specified endpoint cannot move independently in both directions. [LocalMotion](LocalMotion.lean) turns this obstruction into one uniform bounded-degree equation off $G$ by the characteristic-zero derivation argument. [Specified](Specified.lean) multiplies that equation by $G$ and regularizes on a positive fraction of the same records.

## 2. Charging only covered base triples

Repeat the endpoint theorem in each of the eight roles of the near face, using the cube symmetries and retaining the same diagrams at each step. [LocalFace](LocalFace.lean) makes the eight curve constraints simultaneous. In the balanced-face calculation, the polynomial on the moving line has all three abscissae as roots. The translation and descent to constants preserve the three vanishings together. See [SharedCubic](SharedCubic.lean), [ThreeRoots](ThreeRoots.lean), [ThreeSamples](ThreeSamples.lean) and [AllCorners](AllCorners.lean).

Assume every cubic covers at most $n^2/K$ members of a prescribed family $B$ containing the base triples. In the counting proof the charge for each cubic is now bounded using just those covered triples in $B$. This works because the rest of the diagram is determined by the base and an auxiliary key of three points. The [cost estimate](CostActual.lean) and [face count](RareFace.lean) make the bound uniform even if other families in the same configuration lie wholly on cubics.

## 3. A four-point line with ten auxiliary labels

Fix an original set $V$ of $n$ points with no five collinear. Consider any auxiliary set $A$ of at most $dn$ points, with a fixed line cap $k$. A diagram is counted when its base $(p,q,r)$ has $p,q\in V$ and the line $pq$ contains exactly four members of $V$. All twelve labels belong to $A$. We impose no membership in $V$ on the ten labels other than $p,q$.

By [FewSecants](FewSecants.lean), uniformly over cubics, only $o(n^2)$ original four-point lines have two original points on one such cubic. Each line costs at most sixteen ordered choices for $(p,q)$, which determine $r$ by the Latin property. This verifies the required rarity in [FourRoot](FourRoot.lean). Enlarge the ambient set to $A\cup V$, with line cap at most $k+4$ and size between $n$ and $(d+1)n$. The first result above gives $o(n^5)$ diagrams in [Extension](Extension.lean).

For aligned joins, [Completion](Completion.lean) first extracts many cubes entirely on the selected slot by the two endpoint estimates, thinning and coloring as in [Cross](Cross.md). The four-point obstruction therefore applies when only the first endpoint and pivot in that one slot come from an original four-point line. No other slot has to come from the original sample.

These results rule out particular structures in a potential counterexample. They leave open the existence of a dense four-point family without such structure and the general low-energy case of Green 69.
