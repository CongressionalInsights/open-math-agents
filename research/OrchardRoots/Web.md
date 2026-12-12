# A cubic from many cubes

**Theorem.** Let $k$ be fixed. Let $A$ consist of $n$ real plane points with at most $k$ on any line. Form a table $T$ of collinear triples from three disjoint subsets of $A$. Any two entries of a triple determine its third entry in $T$. Fix $\eta>0$.

If $T$ contains at least $\eta n^5$ of the diagrams below, there is a nonzero polynomial of total degree at most three vanishing on at least $cn$ points of $A$, for $n\ge N$. Both $c>0$ and $N$ depend only on $k,\eta$. The same holds if the Reidemeister energy in [Green reduction R5](../../reductions/Green69.green_69.R5.lean) is at least $\eta n^5$.

[HighCubic.lean](HighCubic.lean) proves the energy version as **OrchardRoots.Web.high_cubic** and the exact registered step as **OrchardRoots.Web.r5_high**. The energy estimate alone suffices under the incidence and line-cap assumptions. In particular, we do not need separate lower bounds on the other moments. [Remaining.lean](Remaining.lean) proves that the other branch, R5.H4, is now equivalent to the two original statements together.

The proof does **not** establish R5.H4. A dense table of triples gives many individual faces. It remains to handle the case where very few pairs of those faces agree on all four pivots.

## 1. The eight entries of a diagram

Every parenthesized triple in the array must be a record of $T$.

$$
\begin{array}{c|cccc}
 & q & d & b & h\\ \hline
\text{near} & (p,q,r) & (p,d,w) & (z,b,r) & (z,h,w)\\
\text{far}  & (x,q,u) & (x,d,v) & (t,b,u) & (t,h,v)
\end{array}
$$

All twelve letters denote actual points. A repeated letter must be the same point. The two faces share their four middle entries. We count the full labeled diagrams and allow coincidences compatible with the table. The off-diagonal restrictions in R5 only decrease this count. See [Diagrams](Diagrams.lean), [Cube](Cube.lean) and [energy_le_cubes](HighCubic.lean).

The scale $n^5$ is natural. The first triple is determined by $p,q$, and given this triple and the anchor $(z,t,h)$ all other labels are forced. In the reverse direction, a dense subfamily makes many anchors available at many base records.

## 2. One endpoint at a time

Fix **any** dense subfamily of diagrams. Keep a dense set of bases with many original continuations per base. Choose $k+2$ common anchors such that the translated triples $(x,q,u)$ and the base triple occupy $k+3$ distinct lines through $q$ at every retained base. For each anchor the new first coordinates preserve and reflect equality of the old first coordinates, and likewise the third coordinates. The cap bounds collisions with a specified line by $kn^2$ anchors per base.

[RichBases](RichBases.lean) works with just the anchored pairs from the chosen subfamily. [AnchorTable](AnchorTable.lean) puts the original base in position zero. The vertices of the bipartite graph are now lists of left and right endpoints. A record is a collection of joins from the corresponding slots through a shared pivot $y$. Write $x_i,z_i$ for the two endpoints and $y=s_i x_i+(1-s_i)z_i$.

The [earlier motion theorem](Motion.md) gives bounded-degree capture somewhere in the point set. The new [endpoint theorem](Endpoint.lean) forces it **at a prescribed left slot on a positive proportion of the actual records**, unless a cubic has already captured a positive fraction of $A$. Here is the additional argument.

* Prune low-frequency values of the designated slot and of the pivot. The motion proof only needs avoidance of its exceptional curves at that slot and avoidance of sextics at the pivot. If both hold, the proof of sparsity applies. Otherwise one gets a curve through enough heavy labels to account for a positive fraction of the records. On this fraction a nonzero gradient can be arranged by iterating partial derivatives and keeping a large part at each step. See [LocalRatio](LocalRatio.lean), [Payload](Payload.lean) and [Regularize](Regularize.lean).
* The remaining case has regular pivots on one curve of degree at most six. Select common neighboring columns one by one. In each row, choose a nonzero quadratic vanishing on all the pivots already selected for that row, as long as one exists. The cubic avoidance assumption and pivot uniqueness in a row bound losses on that quadratic. A squared-degree count chooses a further actual column on a dense subfamily. Each addition lowers the dimension of the space of remaining quadratics, until it is zero. See [ConicTests](ConicTests.lean) and [ChoosePivots](ChoosePivots.lean).
* Outside one bounded-degree exceptional curve at the designated endpoint we can prescribe two independent infinitesimal velocities there, fixing the selected columns. A pivot constrained to a regular curve can only move along its tangent. For each selected column the two velocities of that pivot are therefore dependent. Write $u_i,v_i$ for the two velocities of slot $i$, and write $[a,b]$ for the determinant of two vectors. Differentiation shows that for all $i,j$ the quadratic

$$
[x_i-Y,u_i][x_j-Y,v_j]-[x_i-Y,v_i][x_j-Y,u_j]
$$

vanishes at the selected pivots $Y$. Thus it vanishes identically. With the two standard velocities at slot $i$, this forces **both** velocities at each other endpoint to vanish. Take two such endpoints. Their distinct joins fix the pivot to first order, contradicting the arbitrary motion at $i$. The fully algebraic argument uses derivations over a field of samples in characteristic zero. See [RayQuadrics](RayQuadrics.lean), [PivotResponse](PivotResponse.lean) and [FramedRows](FramedRows.lean).

Lift the surviving bases back to their original continuations. This retains a positive proportion on the $n^5$ scale. [Rotations](Rotations.lean) puts each of $p,q,r,d,b,h,w,z$ in the designated position by an injective relabeling. Apply the argument successively to the current subset. [CollectFace](CollectFace.lean) keeps the previous regularity conclusions at every step. We now have a single dense set of diagrams and eight bounded-degree curves, one per near-face role.

## 3. The two counts that make a cubic possible

For a regular point $P$ on its assigned curve, let $N_P$ be the gradient and write $[P;Q,R]=N_P\cdot(R-Q)$. Remove vertical joins and joins tangent at any marked point. A point determines its vertical and its tangent. The cap and the two-entry uniqueness rule give at most $24kn^4$ removed diagrams. See [Oblique](Oblique.lean) and [RegularFace](RegularFace.lean).

**First count.** Fix $(x,u,v,t)$. These four far-face points determine $q,d,b,h$. On the near face, a tangent velocity at $p$ propagates around the cycle $p,r,z,w,p$, keeping the four pivots fixed. Across $(p,q,r)$ the signed tangent speeds $s_p,s_r$ obey

$$
[p;q,r]s_p=[r;q,p]s_r .
$$

A balanced face is one for which propagation around the four joins returns the original speed. Only boundedly many first coordinates of $p$ can fail this test. Otherwise a generic first coordinate over the coefficient field can be moved with speed one, and differentiating the four incidences gives the very compatibility equation that was supposed to fail. At fixed outer labels the point $p$ determines the rest. By the vertical cap this costs $O_{k,D}(n^4)$ diagrams. See [FaceMotion](FaceMotion.lean), [SquareCover](SquareCover.lean) and [CubicFaces](CubicFaces.lean).

**Second count.** Now fix only $(w,z,x)$. These determine $h$, so we can normalize the speed of $z$ to one and fix the speed of $w$. The remaining two reference joins through $d$ and $b$ attach a speed to $p$ and to $r$, respectively. Each speed is constant under derivations fixing its endpoint. The ordered pair $(p,r)$ determines the whole diagram at this fixed key.

[CornerCover](CornerCover.lean) gives a uniform integer $m=m(D)$. The remaining pairs satisfy either one nonzero polynomial of degree at most $m$ in their **two first coordinates**, or one of at most $m$ nonzero cubic equations in the **two coordinates of $p$**. The next section explains the cubic. The exceptional equation costs at most $mnk^2$ pairs by a grid root count. If each cubic contains at most $n/K$ points then the other part costs at most $mn^2/K$ pairs. Summing over at most $n^3$ keys gives

$$
\#\text{balanced diagrams} \le mk^2 n^4 + (m/K)n^5.
$$

Choosing $K$ and then $n$ large contradicts the dense family that survived all the selections. The finite inequality appears in [SparseDrawn](SparseDrawn.lean). The curves and exceptional equations may vary with the key.

## 4. Why the degree is three

Consider the generic remaining join on the line $Y=uX+v$. Write $r_1,r_2,r_3$ for the abscissae of $p,q,r$ and $d_i$ for the corresponding gradient dotted with $(1,u)$. The transverse joins make the $d_i$ nonzero. Assign weights

$$
t_1=(d_1s_p)^{-1},\qquad t_3=-(d_3s_r)^{-1},\qquad t_2=-t_1-t_3.
$$

The speed equation gives $\sum r_i t_i=0$. With $S_j=\sum r_i^j t_i$, we have $S_0=S_1=0$, while $S_2=t_1(r_1-r_2)(r_1-r_3)\ne0$.

The algebra takes place in a characteristic-zero field over the coefficients. Write $E$ for a derivation with $Eu=0$, $Ev=1$. For every coefficient-field derivation $H$, the points and their weights satisfy

$$
Hr_i=(r_i Hu+Hv)Er_i,\qquad
Ht_i=(Hu)E(r_i t_i)+(Hv)Et_i .
$$

The first equation follows by differentiating each curve. The second follows at the two endpoints from attached speeds and at the middle point from the two cancellations. The same weight rule holds after multiplying a weight by $r_i$. Using the first two moments and $S_3=(r_1+r_2+r_3)S_2$ gives $ES_2=0$ and the required normalization. See [LineChart](LineChart.lean), [TangentWeb](TangentWeb.lean) and [Abel](Abel.lean).

Set $G(X)=\prod_i(X-r_i)/S_2$. Its coefficient derivatives obey $HG=(X Hu+Hv)EG$. The rule persists under $E$ by using the commutator of derivations. Comparing coefficients, each application of $E$ lowers the degree bound by one. The finite expression

$$
F(X,Y)=\sum_{j=0}^3\frac{E^jG(X)}{j!}(Y-uX-v)^j
$$

has total degree at most three, has coefficients killed by all $H$, and restricts on the line to $G$. It is nonzero and vanishes at the point in question. The proof in [TranslateCubic](TranslateCubic.lean) explicitly expands the ten coefficients.

For the finite-set conclusion, the field of samples allows parameters to vary with the size bound in a hypothetical sequence of counterexamples. An element algebraic over the coefficient field already belongs to it, by choosing a real root in each sample where possible and using the minimal polynomial. [Constants](Constants.lean) and [CubicWitness](CubicWitness.lean) descend the cubic. [EscapePair](EscapePair.lean) explains why failure of every finite cover would give independent endpoint coordinates escaping all the permitted cubic tests. This closes the uniformity argument without any smoothness or irreducibility assumption on the original finite point set.

## Checking the proof

Use the [repository replay instructions](README.md#reproduce-the-checks). For a single-file proof, run the following from this directory with the pinned Formal Conjectures checkout.

~~~bash
python3 assemble.py /path/to/formal-conjectures > Green69.green_69.R5.H3.lean
~~~

The output has the sole prerequisite import of the R5 reduction, followed by Mathlib. In a clean checkout of the project, put that file in its proofs directory and use the standard checker. The assembly includes the rich-line proof of Erdős 1069 by @JaviSoto, the relevant Formal Conjectures API, and the derivative degree estimate from @julianibarz's Erdős 101 R1.H2. The other dependencies and their original authors are listed in the [proof inventory](README.md).
