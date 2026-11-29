# Counting both extra marks on a four-point line

Consider a family of distinct four-point carriers among $n$ real projective points with at most four on a line. Assign the points on each selected carrier the roles $a,b,c,d$ in four disjoint classes. For an uncolored family a random four-coloring retains a fraction $4!/4^4$ in expectation. All claims about fixed roles below use one coloring throughout.

## The two intersections and their diagonal

Fix two carriers with common mark $c$ and distinct anchors $a,a'$. Use any homogeneous representatives $C,A,A'$. These vectors are independent. The other two marks on $ac$ have representatives $C-xA,C-yA$, respectively, for distinct nonzero numbers $x,y$. The marks on $a'c$ have representatives $C-XA',C-YA'$. This normalization works because neither extra mark is the anchor. The coordinate $x$ on the first projective line gives value zero to $c$ and infinity to $a$. Its only freedom is scaling. In the affine normalization used by the registered gain step, $x=1-t$ when $c=(1-t)a+tb$.

In basis $(A,A')$ on $aa'$, the intersections with $bb',dd',bd',db'$ have coordinates, respectively,
$$
[x:-X],\qquad [y:-Y],\qquad [x:-Y],\qquad[y:-X].
$$
For instance $(C-XA')-(C-xA)=xA-XA'$. This computation includes intersections at affine infinity. If $A,A'$ have last coordinate one, the first intersection is at infinity exactly when $x=X$. The product of the matched ratios $(x/X)(y/Y)$ equals the product of the crossed ratios $(x/Y)(y/X)$.

Write $z_B=aa'\cap bb'$ and $z_D=aa'\cap dd'$. Their equality is equivalent to
$$
xY=yX
\quad\Longleftrightarrow\quad
\kappa(ac)=\kappa(a'c),\qquad
\kappa(ac)=y/x,\quad \kappa(a'c)=Y/X.
$$
Thus the diagonal counts equality of the ordered cross-ratios of the four points. Geometrically this means $aa',bb',dd'$ concur. Interchanging the anchors' two carriers reverses the comparison. Interchanging $b,d$ on one carrier inverts its cross-ratio. Interchanging them on both preserves equality. For arbitrary role orderings the cross-ratio takes the six values $r,1/r,1-r,1/(1-r),r/(r-1),(r-1)/r$, with possible coincidences. Applying the same permutation to both quadruples preserves equality. If $c$ must stay in the shared slot, permutations of the remaining three roles already realize all six transforms. Hence the two unordered quadruples can be matched by a perspectivity fixing $c$ precisely when their six-value orbits agree. A center for such a matching is the intersection of the connectors of the first two matched marks. It is off both carriers, fixes $c$ under projection, and the determinant criterion puts the remaining connector through it. These criteria hold in every projective chart. [Coordinate checks](DoublePole.lean)

## Two different counts

For the original fixed ordering, let $d_{c,r}$ count selected carriers through $c$ with ordered cross-ratio $r$. Summing the diagonal indicator over all ordered anchor pairs and common neighbors gives exactly
$$
\sum_{c,r}d_{c,r}(d_{c,r}-1).
$$
Each two distinct carriers through $c$ have different anchors. For a fixed pair $a,a'$, instead let $m_{a,a'}(z,w)$ count common neighbors producing the ordered intersection pair $(z,w)$. Repetitions across **different neighbors** number $\sum_{a\ne a',z,w}m_{a,a'}(z,w)(m_{a,a'}(z,w)-1)$. Such a repetition at $c,e$ requires
$$
\kappa(ac)\kappa(a'e)=\kappa(a'c)\kappa(ae),
$$
since $(y/Y)/(x/X)=\kappa(ac)/\kappa(a'c)$. This condition alone fixes only the ratio of the two intersection coordinates.

The two counts can behave independently in actual four-point pencils. Put the two anchors at horizontal and vertical infinity. For each common neighbor $c_i=(X_i,Y_i)$ put the two horizontal extra marks at offsets $1,p_i$ and the two vertical extra marks at offsets $-u_i,-p_i v_i$. For **any prescribed nonzero** $u_i,v_i$, choose $p_i\notin\{0,1,u_i/v_i\}$. Then the two matched connectors have slopes precisely $u_i,v_i$. The two crossed connectors have slopes $p_i v_i,u_i/p_i$. Choose the translations $(X_i,Y_i)$ generically. A triple of finite marks using more than one block is generically noncollinear, since one block occurring once in that triple can be translated freely. Different blocks can also avoid shared horizontal or vertical coordinates. Each block consists of three marks on each of two axes meeting at $c_i$. Thus the cap is four after adjoining the anchors. A return to a finite affine chart preserves the construction.

Setting $u_i=v_i$ to distinct values puts every neighbor on the diagonal with no joint repetition. Taking fixed $u_i=u,\ v_i=v\ne u$ makes every neighbor give exactly the same off-diagonal pair. Both constructions have $2m$ selected carriers on $5m+2$ marks. The [earlier cyclic construction](GainCycles.md) has full reuse of all finite marks in both pencils and all $4m$ intersection directions distinct. The cubic example in that same note has only three marks on its carriers. A second extra mark, and hence a diagonal count, is undefined there. [Exact four-point fixtures](check_double_pole.py)

## A density dichotomy for cross-ratio classes

For every $\delta>0$ and fixed integers $s,t\ge2$, there exist $\gamma,\beta>0$ and $N$ depending only on these parameters with the following property. Given $n\ge N$ and at least $\delta n^2$ selected four-role carriers, at least one of the following holds.

1. At least $\gamma n^2$ carriers have the same ordered cross-ratio.
2. One can choose two of the four roles and find at least $\beta n^{s+t}$ labeled copies of $K_{s,t}$ between them. All $st$ carriers in each copy have pairwise different **unordered cross-ratio orbits**. The $2st$ extra marks on these carriers are also pairwise distinct.

In the second case all comparisons of two carriers at a shared vertex of such a copy are off the diagonal, even allowing the three remaining roles to be rematched. This permits a global change of roles. The theorem does not prescribe which two roles work in the registered weighted statement.

**Proof.** Label each edge of the four-uniform linear hypergraph by its cross-ratio orbit. Fix an integer $L$. At each mark list its $L$ most frequent incident labels, or all of them if fewer occur. For a label $r$ let $e_r$ be its number of edges and $h_r$ the number of marks listing it. There are at most $\min(e_r,\binom{h_r}2)$ edges of label $r$ with two or more listing endpoints, since no marked pair is used twice. Consequently their total over all labels is at most
$$
\sum_r h_r\sqrt{e_r}\ \le\ L n\sqrt{\max_r e_r}.
$$
The first inequality uses $\min(e,h^2)\le h\sqrt e$. This estimate applies to lists chosen separately at each mark. [Lean integer form](DoublePole.lean)

Assume $\max_r e_r<\alpha n^2$ for a constant $\alpha$ to be chosen. If $L\sqrt{\alpha}\le\delta/2$, discarding all twice-listed edges leaves at least $\delta n^2/2$. Assign every survivor one exceptional role containing its listing endpoint if present, and choose any role if none is present. One class retains at least $\rho n^2$ edges, where $\rho=\delta/8$. In the three other roles each retained edge has a label of original multiplicity at most $n/(L+1)$ at that endpoint, since its label was outside the top $L$ and the total degree is at most $n$. Choose any two of these three roles. Their shadow is a simple bipartite graph whose edges determine their carriers.

Pad its two classes to size $n$. The number of homomorphisms of $K_{s,t}$ into this graph is at least $\rho^{st}n^{s+t}$. Indeed, summing the $t$-th powers of the common-neighbor counts of ordered $s$-tuples and using Jensen twice gives this bound. Noninjective tuples cost $O_{s,t}(n^{s+t-1})$.

For a specified two adjacent grid edges, equal labels cost at most $n^{s+t}/(L+1)$ tuples. Choose the first edge in at most $n^2$ ways, the next endpoint at the shared vertex in at most $n/(L+1)$ ways, then the other $s+t-3$ vertices freely. For a specified two disjoint grid edges, equal labels cost at most $\alpha n^{s+t}$, by choosing the second edge anywhere in the first label class. Disjoint edges sharing an extra mark cost $O(n^{s+t-1})$, since the first edge has two extra marks and each lies on at most $n$ carriers. Adjacent edges already share their marked graph endpoint, so linearity prohibits a shared extra mark.

Put $M=\binom{st}2$. Choose $L$ so that $M/(L+1)\le\rho^{st}/8$, then $\alpha>0$ so that $M\alpha\le\rho^{st}/8$ and $L\sqrt{\alpha}\le\delta/2$. For sufficiently large $n$ at least $(\rho^{st}/2)n^{s+t}$ valid copies remain. In the other case some orbit contains at least $\alpha n^2$ carriers and one of its at most six ordered values occurs at least $(\alpha/6)n^2$ times. This proves the stated uniform quantifiers.

The first alternative gives cubically many diagonal comparisons by Cauchy–Schwarz applied at the common-mark role. It does not control repetition of a particular intersection point across distinct neighbors. In the second alternative every fixed-size grid is individually realizable under the line cap: choose its two vertex classes generically, then choose two new points generically on each joining line. At each choice there are finitely many unintended secants and forbidden cross-ratio values to avoid. This finite realization uses two private extra marks per carrier. The unresolved density question concerns reuse of only $O(n)$ extra marks across the entire quadratic family of carriers. The bounded-degree cover branch is [registered separately](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H2) and its [existing paper bound](../fixed-density-cover/README.md) already covers four prescribed bounded-degree components by taking their union.
