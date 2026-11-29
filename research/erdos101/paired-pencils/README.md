# Two ordered fourth-mark pencils cannot be closed on the same set

Let $W_1,W_2,W_3,W_4$ be disjoint point classes in separated strips for a fixed linear functional. The first three classes are in left-to-right order, and $W_4$ lies in one of the four gaps, including either end. A selected carrier contains exactly four marked points, one from each class. Through any $p\in W_4$ its selected carriers give disjoint triples of other marks, called its pencil triples.

**Proposition.** For two distinct $p,q\in W_4$, no nonempty finite set of their shared marks is a union of whole pencil triples for both centers. Equivalently the bipartite graph of their selected pencil lines, with a shared mark as an edge, has empty 3-core. It has maximum degree three, and every nonempty subgraph has a vertex of degree at most two.

Thus two colors with nonempty pencils cannot have identical sets of covered marks. If the first three classes each have $m$ marks and there are $h$ fourth colors, at most one color has $m$ carriers. In particular the total number of selected carriers is at most $h(m-1)+1$. This excludes exact saturation but gives only a linear deficit from the pair budget.

## Which point is in the middle

Send the joining line $pq$ to infinity, with $p$ the horizontal direction and $q$ the vertical direction. No selected carrier through one center passes through the other. Each already contains its three other marks and exactly one fourth color. Therefore all the relevant triples stay finite in the new chart.

On one original carrier use the strip functional as an affine parameter $t$. It is nonconstant since the points lie in different strips. On any transformed horizontal or vertical carrier the new affine coordinate is a fractional linear function of $t$ with its pole at the fourth mark, so it has the form $A+B/(t-t_0)$, $B\ne0$. Adding $A$ and multiplying by $B$ preserve the identity of the middle point. For three parameters $a<b<c$, the middle point after taking $1/(t-t_0)$ is:

| Position of the fourth mark $t_0$ | Middle mark in the new chart |
| --- | --- |
| Before $a$ or after $c$ | $b$ |
| Between $a$ and $b$ | $c$ |
| Between $b$ and $c$ | $a$ |

This is the same middle **color** for both pencils, since $p,q$ lie in the same fourth strip. The four reciprocal orders are checked over an ordered field in [Lean](PencilOrder.lean).

Now suppose a set $U\ne\varnothing$ were closed under both pencils. Its top occupied row contains all three marks of its horizontal triple, including the middle color. That mark's vertical triple must also be present and must have a mark above it. This contradicts the choice of the top row. Any subgraph of minimum degree three would be such a closed set, because degree three at a pencil line means retaining its entire triple. This proves the proposition.

For equal outer class sizes, a pencil with $m$ carriers covers every mark in all three classes. Hence two colors cannot both attain $m$. The claimed carrier inequality follows.

## Sharp loss for equal-size pencils

Suppose two distinct fourth colors each have the same positive number of selected carriers. Let $P_0,Q_0$ be their covered supports of other marks. Then $|P_0\setminus Q_0|=|Q_0\setminus P_0|\ge2$. Identical supports are already excluded. If each has one carrier, the supports share at most one point because the carriers are distinct.

For two or more carriers, assume there is exactly one extra mark on each side. The two extras have the same color, since both supports have the same counts in each color. Use the normalized chart and the common middle color. If the extras have a nonmiddle color, the middle marks of the top and bottom $P_0$-rows are both shared. Their $Q_0$-columns require one additional mark above the whole of $P_0$ and another below it, contradicting a single extra mark in $Q_0$. If the extras have the middle color, a shared middle mark on either extreme $P_0$-row would require a nonmiddle mark of $Q_0$ outside $P_0$. Hence both extreme rows have an unshared middle mark, contradicting a single extra mark in $P_0$. The bound is attained below.

## A real example with bounded loss

The top-row obstruction alone does not give a linear deficit even for a pair of fourth colors. For $m\ge4$, in the chart with $p,q$ at infinity take generic real $x_j,y_i$ within $1/100$ of the integers $j,i$ for $1\le i,j\le m$. Mark the cells
$$
 (x_j,y_i) \qquad (|j-i|\le1)
$$
and give them the first, second or third color according to $j-i=-1,0,1$. There are $3m-2$ cells. All rows and columns except the two boundary rows and the two boundary columns have complete triples. The common support of both complete-pencil families contains all but six cells of the full ladder. Each individual pencil covers $3m-6$ cells and their intersection has size $3m-8$, attaining the loss of two on each side. There is no other non-axis collinear triple for a generic choice: if two points share a row or column, a third off it cannot be collinear, and with all rows and columns distinct the collinearity determinant is a nonzero polynomial in independent variables. Adding the two anchors at infinity gives maximum line occupancy four.

To put this configuration into the required strips in a finite chart, let the new first coordinate be
$$
 \frac{x-y}{1+\epsilon x-2\epsilon y},\qquad
 \epsilon=\frac1{100(m+1)}.
$$
Use $x+y$ for the other homogeneous numerator. The projective coordinate change is invertible. The first coordinates of the cells cluster in three disjoint intervals about $-1,0,1$, while the two anchors have first coordinates $1/\epsilon,1/(2\epsilon)$, in a common rightmost strip. Thus even with an ambient no-five cap and the original separation, the pair can come within a bounded number of marks of mutual closure. The example has two fourth colors and linearly many selected carriers.

## Fixed-density abstract obstruction

The conclusion about the 3-core, even supplemented by compatible linear orders for the rays, does not imply a vanishing density for abstract carrier families. Let $P$ be an odd prime and $I=\{0,\ldots,\lfloor P/2\rfloor-1\}\subset\mathbb F_P$. In four separate color classes use the marked carriers
$$
 (x,\ x+d,\ x+2d,\ d),\qquad x\in I,\ d\in\mathbb F_P.
$$
Any pair of entries in distinct roles determines $x,d$. At each fourth color the triples are vertex-disjoint. After deleting the isolated marks of the first color, all point degrees are at least $|I|$, and $|I|P$ carriers give fixed positive density on $3P+|I|$ vertices.

For distinct fourth colors $d,e$, write $r=d-e$. Before restricting their ray indices to $I$, the common-mark graph joins ray $x$ on the first side to rays $x,x+r,x+2r$ on the second. It is 3-regular and connected, already by the edges of offsets $0,r$. A 3-core in the restricted graph would have to contain the whole connected graph, because every vertex of such a core retains all of its original neighbors. Restriction to $I$ makes this impossible.

Moreover give the rays of **every** fourth color the integer order on $I$. When a full row survives, its three neighbor ray indices are consecutive terms of a progression of step $r$ modulo $P$, all in $I$. Consecutive integer differences of members of $I$ belong to an interval of length strictly less than $P$. The two differences congruent to $r$ must therefore be equal as integers, so the second color is in the middle. The same holds for full columns with step $-r$. This realizes all of these order constraints simultaneously in the abstract model. It cannot be realized with all four strips in the real plane. Indeed every two distinct first-color marks have identical complete support in the other three colors. Taking the first color as the fourth role contradicts the same geometric proposition. This shows why checking the chosen fourth color alone misses a constraint.

There is a real ordered obstruction if one checks the selected carriers and omits the ambient cap. On four vertical lines at abscissas $0,1,2,3$ place all integer heights from $1$ to $4m$. The carriers $y=u+v x$ with $1\le u,v\le m$ are distinct and each has exactly one mark per strip. This gives $m^2$ selected carriers on $16m$ marks and satisfies the pencil order in every role. The four supporting vertical lines have $4m$ marks. Any argument based solely on the selected lines must still use the cap on lines outside that family.

Consequently the still-missing restriction involves more than the two-pencil closure, the median ordering or an upper bound on the size of a pairwise intersection. For example ray coordinates across different partners are projectively related and must obey the ambient line cap. At a fixed center $p$, send $p$ to horizontal infinity once and let $Y$ be the height of one of its rays. For any other possible center $q$ of height $v$, cutting the pencil at $pq$ gives ray coordinate $1/(Y-v)$ up to affine rescaling. In particular the cross-ratio of any four rays is the same in all paired charts. The abstract linear order records no such metric information. No bound on fixed positive carrier density follows here.

The reciprocal order calculation is kernel checked. The incidence arguments, the ladder and the finite-field construction are paper proofs. [Prior ordered-shadow reduction](../ordered-shadows/README.md)
