# Recovering the third and fourth marks from the occupied cells

Let $P$ consist of $N$ distinct real plane points, with at most four on any line. Suppose $E$ consists of at least $\delta N^2$ distinct four-point lines, for fixed $\delta>0$ and large $N$. Color the points into roles $A,B,C,D$ and retain a rainbow subfamily $F$ of size at least $(4!/4^4)|E|$ by averaging. All joins called *rich* below belong to a stated family of original four-point lines. We can start with the simultaneous scarcity subfamily of the preceding note. [Carrier scarcity](CarrierWitness.md)

**Conclusion.** There are two fixed marks $p\in C,q\in D$. Let $W$ consist of the $A,B$ marks off $pq$ whose joins to both $p$ and $q$ are rich in $F$. Think of each such mark as an occupied cell indexed by its $p$-ray and $q$-ray. There are three more fixed marks $u\in A$ and $v_C,v_D\in B$ in $W$, distinct and noncollinear. On $\Omega_\delta(N^2)$ of the *same* original lines $e=(a,b,c,d)$, we have $a,b\in W$ and, for each $z=c,d$, there are $a_z\in A\cap W$, $b_z\in B\cap W$ with
$$
 z=(u b_z)\cap(v_Z a_z),\qquad a_z b_z\text{ is rich},\qquad
 Z=C\text{ for }z=c,\ Z=D\text{ for }z=d .
$$
The three joins in each reconstruction are distinct. Each companion $a_z,b_z$ has $\Omega_\delta(N)$ distinct opposite-role partners in $W$ on rich lines. For either fixed role $Z$, each companion determines $z$ uniquely among marks of that role. The two reconstructions share their first pivot. The second pivots are allowed to differ.

## Pinning two rays and keeping their mates

For any family $H$ of at least $\eta N^2$ rainbow four-lines, form the tripartite graph of the rich joins on any three roles. The lines give $|H|$ edge-disjoint triangles, so removing all triangles requires at least that many edge deletions. The triangle removal lemma gives $\Omega_\eta(N^3)$ triangles. At most $O(N^2)$ are collinear, since a role pair determines a unique rich line with just one mark of the third role. In a noncollinear triangle each of the three joins belongs to $H$. [Graph removal lemma](https://arxiv.org/abs/1211.3487)

Apply this first to $A,B,D$ in $F$. Pin an apex $q\in D$ with quadratically many noncollinear triangles. Each opposite $A,B$ pair determines a different original line. Call the resulting dense family $F_1$. Both the $A,B$ marks of each such line are visible from $q$ in $F$. Repeat inside $F_1$ on $A,B,C$ to pin $p\in C$ and obtain a dense $F_2$. Delete targets with an $A,B$ mark on $pq$. There are at most four marks there and at most $N$ original lines per mark. Every $A,B$ endpoint of $F_2$ now belongs to $W$. Moreover, its $p$-ray belongs to $F_1$, so the opposite $A,B$ mark on that ray belongs to $W$ too. Each row and each column has at most two occupied cells because every active ray has just one mark of each role. A projective coordinate change sending $p,q$ to infinity realizes this as an ordinary array of horizontal and vertical lines.

Thin $F_2$ by repeatedly removing a positive-degree $A$ or $B$ mark of degree less than $|F_2|/(2N)$, using the initial size for this threshold, and delete its incident lines. At most $N$ such deletions occur, so at least half the lines remain. Write $H$ for the result. Every $A,B$ endpoint used in $H$ has linearly many opposite-role partners in $W$ on lines of $H$.

## Two lists of possible second pivots

In any subfamily $G\subset H$, the rich lines through a mark $z$ of role $C$ or $D$ give a partial bijection $M_z$ from $A$ to $B$. For a rich leg $uz$ with $u\in A$, let $V_z^G(u)$ consist of those $v\in B$ in the range of $M_z$ for which $v\ne M_z(u)$ and the join of $M_z^{-1}(v)$ to $M_z(u)$ belongs to $G$.

For dense $G$, the triangle lemma on $A,B,Z$ gives $\Omega(N^3)$ noncollinear triangles $(a',b',z)$. Each gives a leg with $u=M_z^{-1}(b')$ and a choice $v=M_z(a')$ in $V_z^G(u)$. Conversely $(u,z,v)$ recovers the triangle. There are at most $N^2$ legs and at most $N$ choices per leg. Consequently $\Omega(N^2)$ legs have at least $\alpha N$ choices, for some fixed $\alpha>0$ depending on the input density. Each leg identifies its original carrier.

Use this operation on $H$ with $Z=C$ to retain a dense $H_C$. Apply it on $H_C$ with $Z=D$ to retain a dense $H_{CD}$. Every line of $H_{CD}$ has a good $A,C$ leg measured in $H$ and a good $A,D$ leg measured in $H_C$. Now use the triangle lemma on $A,C,D$ **inside** $H_{CD}$. It gives $\Omega(N^3)$ noncollinear triples $(u,c,d)$. The join $cd$ is a target $e$, and the distinct legs $uc,ud$ have their two large lists
$$
 V_c(u)=V_c^H(u),\qquad V_d(u)=V_d^{H_C}(u).
$$
Choose $v_C$ from the first and $v_D$ from the second. Excluding $e$'s own $B$ mark from both lists and excluding $v_D$ on the line $uv_C$ costs at most a constant number of choices at either stage by the cap. There are $\Omega(N^5)$ choices of $(e,u,v_C,v_D)$. Each tuple of fixed pivots and a target determines $c,d$ by their roles. Averaging over at most $N^3$ pivot triples proves the conclusion, with $b_z=M_z(u)$ and $a_z=M_z^{-1}(v_Z)$ from the family defining the relevant list. These are marks on lines of $H$, so the degree estimate applies. For a fixed role, the lines through $u$ and those through $v_Z$ each have just one mark of that role, proving the asserted injectivity.

For explicit coordinates take $uv_C$ as the line at infinity, with $u$ horizontal, $v_C$ vertical and $v_D=(s,t)$. Discard incidences where a required target or companion lies on the line at infinity. Its at most four marks exclude $O(N)$ targets, using the two injective companion maps for each role. Then $c=(x(a_c),y(b_c))$, while $y_d=y(b_d)$ and
$$
 (y(a_d)-t)(x_d-s)=(x(a_d)-s)(y(b_d)-t).
$$
Both reconstructed points satisfy
$$
 (x_b-x_a)(y_z-y_a)=(y_b-y_a)(x_z-x_a).
$$
The occupied marks in these formulas still refer to the original $p,q$ array. This second coordinate change makes the incidence identity explicit and requires no division.

## Can the two reconstructions use the same second pivot?

For fixed $(e,u)$ above the exact test is membership in $V_c(u)\cap V_d(u)$. If desired remove $e$'s own $B$ mark from both lists. A lower bound $\Omega(N^4)$ for the sum of the intersection sizes over good $(e,u)$ would give one fixed pair $(u,v)$ working for $\Omega(N^2)$ targets. Double counting counts each common pivot and target once. Separate lower bounds on the two sizes supply no such overlap estimate. The Lean declarations prove the exact counting identity and its pigeonhole consequence for arbitrary finite pools. [Lean proof](OccupiedCells.lean) · [Kernel receipt](cell-verification.json)

There is an obstruction in the real plane even when a fixed second pivot already sees every target's $c$ and $d$. Start with a finite real cap-four configuration with rainbow target lines and fix $k\ge1$. Choose distinct external pivots $p,q,u,v_0$ of roles $C,D,A,B$ and two disjoint groups of $k$ external $B$ pivots, one per remaining role. Choose them successively off all previously determined lines. For each original mark $z$ of role $C$ or $D$ carry out these steps.

1. Fill $uz$ with a new $B$ mark $b_z$ and a new mark of the missing role. Fill each $vz$, for $v=v_0$ and for each pivot of $z$'s group, with a new $A$ mark $a_{v,z}$ and a mark of the missing role.
2. For the $k$ group pivots, fill each $a_{v,z}b_z$ with a new $C$ and $D$. Leave the $v_0$ return join ordinary.
3. Seed the array with every original $A,B$ mark, all named $A,B$ companions and all the $A,B$ pivots. For each seed $h$, fill $ph$ with an opposite $A,B$ mate $h'$ and a $D$. Fill both $qh$ and $qh'$ with the missing roles. Finally fill $pq$ and $uv_0$ with their missing roles.

Here the array operations in step 3 are done once after steps 1 and 2 for all $z$. Each prescribed join starts with just its two named marks. Inductively the only new collinear triples are on previously filled joins. The next pair shares no such join, by its labels: each return uses two different spokes, each $p$-row uses one seed, and each $q$-column uses one distinct seed or row mate. To fill a join, choose each new point away from its intersections with every other pair-determined line, updating after the first addition. Only finitely many positions are forbidden. This gives a direct planar construction preserving the old incidences and introducing exactly the prescribed new rich lines.

The $A,B$ cells off $pq$ visible from both anchors are precisely the seeds and their row mates. Each active row has two and each active column has one. At the prescribed $u$, the $B$ companion on $uz$ must be $b_z$. Any rich return through $b_z$ is either its $u$-spoke, one of its $k$ prescribed returns, or an array ray through $p$ or $q$. The $A$ mate from an array ray lies on no rich line through $z$, and the $u$-spoke is degenerate. Thus the admissible second pivots for $z$, even searching the entire rainbow family, are precisely its $k$ group pivots. The mark $v_0$ sees every $z$ with a mate in $W$, but none of its required return joins is rich. The two lists have empty intersection on every original target for this $u$.

The construction adds $O_k(N)$ marks. Applying it to the preceding real examples preserves their $N^{2-o(1)}$ original carriers and their proper grids. This demonstrates failure of synchronization at a prescribed pivot for arbitrarily large fixed lists. The private companions can have bounded degree. The example leaves open what happens for linear-sized lists at high-degree companions, or with a different first pivot. The finite test enumerates every pair-determined line in two planar instances, recovers $W$ from incidence alone, and computes every admissible second pivot. [Base examples](CarrierWitness.md) · [Exact checks](check_occupied_cells.py)

## A single common value for projectivities of two fixed cubic pencils

This is a separate conditional statement for Green 69. Fix two skew proper grid pencils of cubics and the resulting signature map of marks to two projective lines. Suppose at least $\delta N^2$ distinct original carriers have each been assigned to a projectivity graph containing the signatures of **all three** of its designated marks, and every graph takes one common specified input to one common specified output. A cubic captures linearly many original marks if there are $T=o(N^2)$ such graphs. The same conclusion holds with unrestricted $T$ if a quadratic subfamily is assigned to graphs whose numbers of distinct signatures tend uniformly to infinity after the exceptional deletions below.

Indeed, work along a sequence with maximum cubic occupancy $o(N)$. Discard the at most eighteen base marks and the marks on contracted components, a bounded list of lines and conics for these fixed proper pencils. Off them each signature has at most nine preimages by Bézout. Moving the common input and output to infinity by independent changes of coordinates turns every graph into an affine line. Delete the marks on the two cubic fibers at infinity. Altogether these deletions touch $o(N^2)$ carriers since each removed mark belongs to at most $N$ carriers. [Fiber and exception bounds](LocusCompression.md)

Write $s$ for the number of remaining distinct signatures on a graph and $e_g$ for its assigned carrier count after deletion. Pair uniqueness gives $e_g\le(9s)^2$. By the real Szemerédi–Trotter theorem there are $O(N^2/r^3+N/r)$ affine lines with at least $r\ge 2$ signatures. Dyadic summation for $L\le s\le 6\sqrt N$ costs $O(N^2/L+N^{3/2})$ carriers for $L\ge2$. For $s>6\sqrt N$ the sum of the occupancies is at most $2N$: distinct affine lines meet in at most one signature, so Cauchy–Schwarz on the excess multiplicities bounds the sum for $h$ lines by $N+h\sqrt N$. If $T=o(N^2)$, choose $L$ tending to infinity slowly enough that $TL^2=o(N^2)$. The small graphs then cost $o(N^2)$ as well. Under the alternate occupancy hypothesis take $L$ tending to infinity below the minimum occupancy in that subfamily.

The large graphs must consequently carry $\Omega(N^2)$ assigned original lines. Since $\sum_{\rm large}\sqrt{e_g}\le9\sum_{\rm large}s\le18N$, some individual $e_g$ is $\Omega(N^2)$. Its graph pulls back to a nonzero sextic. The single-sextic orchard argument now yields cubic capture, a contradiction. The projectivities here act on the values of two proper **cubic** pencils. The marked rays used to reconstruct $c,d$ above are ordinary pencils of lines. There is still no implication from that reconstruction to a common cubic-pencil correspondence or a solution of either root problem. [Single-sextic argument](SkewRuling.md) · [Szemerédi–Trotter theorem](https://doi.org/10.1007/BF02579272)
