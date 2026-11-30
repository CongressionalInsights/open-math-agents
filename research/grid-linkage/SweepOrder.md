# A forbidden crossing order for two pencils of straight lines

A generic sweep of an arrangement of real lines lists its vertices from left to right. At a vertex of multiplicity \(k\), a consecutive block of \(k\) wires reverses. Every pair of wires crosses once in an affine chart chosen to avoid parallel lines. Here is an order restriction beyond those two rules. All the events it compares can themselves be fourfold crossings of original wires. In the same six-crossing configuration, three original joining wires give a stronger incidence test: straightness can force a fifth wire at an already occupied fourfold vertex.

**Six-crossing test.** Take two vertices \(P,Q\) with no common wire. Select three wires \(A_1,A_2,A_3\) through \(P\) and three \(B_1,B_2,B_3\) through \(Q\). Write \(T_{ij}=A_i\cap B_j\), using \(<\) for their chronological sweep order. Suppose the six off-diagonal vertices occur before both pencil centers. Then
\[
             T_{12}<T_{21},\quad T_{23}<T_{32}
                    \quad\Longrightarrow\quad T_{13}<T_{31}.
\]
The same rule holds when all six occur between the centers or all six occur after both. A signed version below applies to arbitrary interleaving. The test uses three matched pairs of spokes because that is the smallest number on which three reciprocal comparisons can form a cycle. Extra wires through any of the mixed vertices are allowed.

## Derivation from the shared slope gaps

For straight wires \(y=s_ix+c_i\) with \(s_i<s_j<s_k\), the crossing abscissas satisfy
\[
 (s_k-s_i)t_{ik}=(s_j-s_i)t_{ij}+(s_k-s_j)t_{jk}.
\]
The coefficients are positive and the same slope differences recur across triangles. Betweenness alone loses information. With four slopes, prescribe \(t_{12}=0,t_{23}=3,t_{34}=9,t_{13}=3/2,t_{24}=6\). These data force all three successive slope gaps equal, hence \(t_{14}=4\). Replacing 4 by 5 preserves the entire crossing order and every triple's betweenness. This first calculation constrains metric times. The six-crossing test constrains the order itself.

Label the earlier center \(P\) and normalize its coordinates to \((0,0)\) and the later center \(Q\) to \((1,0)\). This uses a positive affine change of sweep parameter and subtraction of the baseline from the height. Interchanging the pencils if necessary transposes all three comparisons and preserves the prohibition of a cycle. The wires have equations \(y=a_it\) and \(y=b_j(t-1)\), with nonzero slopes since no chosen wire contains both centers. At their mixed crossing,
\[
      r_{ij}=\frac{t_{ij}}{1-t_{ij}}=-\frac{b_j}{a_i}.
\]
In particular \(|r_{ij}|<|r_{ji}|\) exactly when \(|a_j b_j|<|a_i b_i|\). In each one of the three open intervals cut by 0 and 1, the absolute value of the odds is strictly monotone. The same direction of monotonicity applies to all six times when they lie in one interval. Their three comparisons therefore compare three real numbers and cannot cycle. This uses the actual slopes of the original wires at both centers.

More generally put \(k_i=a_i b_i\). The crossing equations give
\[
 (k_i-k_j)(1-t_{ij})(1-t_{ji})=a_i a_j(t_{ij}-t_{ji}).
\]
Thus the sign of \(k_i-k_j\) can always be read from the sweep: compare the two mixed events, locate each relative to \(Q\), and check whether the two first-pencil wires lie on the same side of \(Q\) on its vertical sweep line. Indeed \(a_i\) is the signed height there relative to \(Q\). Every matching of the spokes at these two actual centers must yield a transitive ordering after these sign corrections, even when some of its mixed crossings are ordinary. Distinct mixed vertices of disjoint pencils have distinct abscissas in a generic sweep. [Lean identities](SweepOrder.lean)

## The same sixteen wires and incidences, with an impossible event order

Start with four rows \(y=i\) and four columns \(x=j\) at the levels \(-1,0,1,2\). Add the four lines \(x+2y=k\) and the four lines \(2x+y=k\) for \(k=-2,-1,1,2\). In the projective plane each family of four has a genuine fourfold vertex at infinity. Every finite vertex has multiplicity at most four. The row and column centers will be \(P,Q\); choose the first three levels in their given order. All six off-diagonal mixed vertices have multiplicity four, since their two other levels belong to the displayed set.

Use the affine chart with coordinates \(t=(x+y)/(L+x+y)\), \(v=y/(L+x+y)\), for sufficiently large positive \(L\). The old four infinity points are distinct finite points on \(t=1\). Every old finite vertex is on \(t<1\). No wire has constant \(t\), so different vertices at the same level use disjoint wires and their block reversals commute. The straight sweep by \(t+\epsilon v\), for small positive \(\epsilon\), puts the smaller row first in each of the three comparisons. This realizes the two premises and the required conclusion.

Now keep the first two comparisons and put \(T_{31}\) before \(T_{13}\) within their common nominal level. Their level is different from those of the first two pairs. Since all moves at a fixed level have disjoint consecutive blocks, any order within that level gives a valid allowable sequence. All six mixed events are still before both centers. The entire incidence list is unchanged, and every wire pair still crosses once. The six-crossing test forbids realization by straight lines in that sweep order, even if all coordinates are changed. This distinction concerns ordered sweeps; the unordered incidence data here have an explicit straight realization.

The exact check validates contiguity, every pair crossing once, the final reversed permutation and the multiplicities. Both orders on 16 wires have 48 ordinary, four triple and ten fourfold crossings. [Exact checker](check_sweep_order.py)

## An allowable sequence with positive fourfold density

Use all integer levels in \([-h,h]\) for the same four directions, giving \(N=4(2h+1)\) wires. Every lattice point with \(|x|,|y|\le\lfloor h/3\rfloor\) is a genuine four-wire block in the finite part of the sweep. In the chart above, break each of the four oversized vertices at \(t=1\) into allowable moves. The wires of its family arrive in level order or its reverse, as is also seen from their slopes in this chart. First reverse each disjoint consecutive group at levels \(4s-1,4s,4s+1,4s+2\) wholly inside the level range. Complete the full reversal by adjacent swaps of pairs still in their initial relative order. One implementation sorts the list into its reversed initial order, swapping only inversions relative to that target. This preserves every finite event, uses each wire pair exactly once, and has maximum multiplicity four. Thus a positive fraction of \(N^2\) fourfold reversals is compatible with the unrestricted allowable sequence rules.

For any row and column block centers \(a,b\) divisible by four with \(|a|,|b|\le h/8\) (and \(h\) sufficiently large), use row levels \(a-1,a,a+1\) and column levels \(b-1,b,b+1\). Their six off-diagonal mixed events are finite fourfold vertices. Their two pencil centers are the designated four-wire block reversals. The same three ties occur at the levels of \(x+y=a+b-1,a+b+1,a+b\). Require the first two comparisons forward and the third backward. The mixed vertices in different block pairs are disjoint as *events*, and distinct vertices tied at any one level use disjoint wires. Hence all these order choices can be imposed simultaneously. This gives \(\Omega(h^2)\) explicitly incompatible templates in the constructed sequence. The small exact check with \(h=10\) verifies 167 fourfold moves on 84 wires and three such templates. This positive-density construction uses abstract allowable moves at its resolved vertices.

## The same six crossings can force a fifth wire

There is also an incidence obstruction that survives arbitrary changes of sweep order. For the same two pencils, suppose each reciprocal pair \(T_{ij},T_{ji}\) is joined by an **original** wire \(D_{ij}\). If these three joining wires are distinct, they are concurrent in any real projective straight-line arrangement. This is the dual Pappus theorem. If \(D_{12}\) and \(D_{23}\) already meet in a fourfold vertex with two original wires other than \(D_{13}\), a straight realization forces a fifth wire at that vertex.

Here are its hypotheses and a direct calculation. The two chosen centers are distinct with no shared spoke. Send their joining line to infinity by a projectivity and use the two centers as the horizontal and vertical directions. The six off-diagonal mixed vertices stay finite and distinct. Their coordinates are \(T_{ij}=(u_j,v_i)\), with the three values in each coordinate distinct. Put \(H_i=(v_i,u_i,-u_iv_i)\). The nonzero difference \(H_i-H_j\) is a line equation through both reciprocal points, as direct substitution shows. Hence it gives exactly the specified original joining wire. The identity
\[
           (H_1-H_2)+(H_2-H_3)=H_1-H_3
\]
puts the intersection of the first two joining wires on the third, including at infinity. In the finite sweep arrangement that intersection is precisely the observed fourfold vertex. The argument needs no parallel-family hypothesis or metric information about the initial arrangement. [Lean axis and concurrence declarations](SweepOrder.lean)

**Dense incidence-only control.** Use the four bundle equations \(y=i,x=j,x+y=k,x+2y=l\) for integer levels in \([-h,h]\). Again \(|x|,|y|\le\lfloor h/3\rfloor\) gives quadratically many finite fourfold vertices. Now send the old infinity line to \(t=1\) using \(t=(x+3y)/(L+x+3y)\) and \(v=y/(L+x+3y)\). None of the four original directions has constant \(x+3y\). Resolve the four oversized vertices as above, except that the \(x+y\) family uses blocks of levels \(4s,4s+1,4s+2,4s+3\). All pairs still cross once with multiplicity at most four.

Take row and column centers indexed by \(a,b\) as in the preceding construction, and the three spokes at offsets \(-1,0,1\) in each. Write \(m=a+b\). The six mixed vertices remain fourfold. Their three reciprocal joining wires are actual wires with sums \(m-1,m,m+1\). The wires at \(m,m+1\) cross in the fourfold block \(m,m+1,m+2,m+3\); the wire at \(m-1\) is absent. Dual Pappus forces precisely that missing wire. The abstract sequence therefore has no straight realization even if the order of **every** event can be changed while its incident wire set is retained. There are \(\Omega(h^2)\) distinct row/column center pairs witnessing this in the constructed sequence; their forced vertices may repeat. At \(h=10\) the exact checker finds 240 fourfold moves and verifies the forced-fifth contradiction for three selected pairs. [Exact incidence and pair checks](check_sweep_order.py)

## What positive density supplies in a straight arrangement

Suppose \(N\) original wires have no fivefold vertex and at least \(\delta N^2\) fourfold vertices. The graph joining two wires when their crossing is fourfold has exactly six edges per such vertex. It contains \(\Omega_\delta(N^4)\) ordered four-cycles. For example the trace of the fourth power of its adjacency matrix is at least the fourth power of its average degree, and repeated-vertex closed walks contribute only \(O(N^3)\).

Read a cycle as \(A_1,A_2,B_1,B_2,A_1\). Then \(P=A_1\cap A_2\), \(Q=B_1\cap B_2\), and **both** reciprocal mixed vertices \(T_{12},T_{21}\) are actual fourfold crossings. Cycles with equal centers contribute \(O(N^2)\). Pairs of different centers sharing any wire contribute \(O(N^3)\) choices since each wire contains at most \((N-1)/3\) fourfold vertices and each pair gives only boundedly many labelings. Consequently \(\Omega_\delta(N^4)\) distinct disjoint-pencil pairs realize at least one reciprocal comparison on *actual fourfold crossings*. For every completion by a third original spoke at each center the signed order rule applies. The four-cycle count does not establish that the other four mixed vertices are all fourfold, that the three reciprocal joining wires belong to the original family, or that density forces incompatible chronological orders. No bound on the number of ordinary vertices enters this reasoning.

For Green 69 the same signed test uses only three spokes at each center. With a fixed cap \(k\), the graph of pairs on lines with a third mark has positive density by hypothesis. The same four-cycle count gives \(\Omega_{k,\delta}(N^4)\) pairs of disjoint pencils with a reciprocal comparison on actual multiplicity-at-least-three crossings. Each center has at most \(k\) choices per spoke and the discarded cases still cost \(O_k(N^3)\). This gives an unconditional restriction on the order of the original incidences. The argument gives neither the subquadratic bound in Erdős 101 nor a cubic containing linearly many marks in Green 69.
