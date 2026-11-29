# A many-center bound for ordered pencils

Suppose four classes, each of size $m$, occupy four disjoint ordered strips in the real plane. A family of selected carriers consists of lines containing exactly one marked point of each class. Then, for $m\ge32$, the number of selected carriers is **strictly less than $(31/32)m^2$**. The bound uses only the no-duplicate-carrier condition and the one-mark-per-class condition on selected lines. In particular it applies with no five collinear.

The elementary pair budget is $m^2$. The earlier [two-pencil bound](../paired-pencils/README.md) excludes equality and gives only a linear deficit. The proof here uses the common realization across many partners to obtain a deficit proportional to $m^2$. It does not rule out smaller fixed positive densities.

## One circular order for a fixed pencil

Designate one class as the fourth centers. Among the three other classes choose two on the same side of the fourth strip. Call them $A,B$, ordered with $A$ before $B$. Both fourth centers on any pair under consideration are therefore outside the projection interval between an $A$-mark and a $B$-mark.

Fix a fourth center $p$ with $r>0$ selected carriers. Write the $A$- and $B$-marks on its $i$-th ray as $A_i,B_i$. The rays have one circular order, coming from the real projective line of directions of lines through $p$. For a distinct fourth center $q$, put a directed edge $i\to j$ if a selected carrier through $q$ contains $B_i,A_j$.

There is no loop, since otherwise the $p$-carrier and the $q$-carrier would coincide and contain two fourth centers. Each vertex has outdegree and indegree at most one, because distinct selected carriers through $q$ share no outer mark. An ordered ray pair $i,j$ is used by at most one $q$: the two marks $B_i,A_j$ determine the carrier and the carrier has just one fourth center.

## Path monotonicity from the actual coordinates

Send $pq$ to infinity with $p$ horizontal and $q$ vertical. All $A_i,B_i$ used here are finite in this chart, since each selected $p$-carrier meets $pq$ only at $p$. In the new coordinates the original strip functional is
$$
 L(x,y)=\frac{a x+b y+c}{H(x,y)},\qquad H(x,y)=d x+e y+f.
$$
In particular $e\ne0$ and $L(q)=b/e$, since $q$ was finite in the original chart. On any selected $p$- or $q$-carrier the two marks of roles $A,B$ have the same sign of $H$. To see this, parametrize the old affine line by the old strip functional. The chart's affine denominator has its only zero at the fourth center, outside the interval between $A$ and $B$. On that interval its sign is constant, so the inverse chart denominator $H$ at the two images also has constant sign. The same sign therefore persists along each alternating path of $p$- and $q$-links.

For a vertical step from $B_i=(x,y_1)$ to $A_j=(x,y_2)$, the coordinate identity is
$$
 L(x,y_2)-L(x,y_1)
  =(y_2-y_1)\frac{e\bigl(L(q)-L(x,y_1)\bigr)}{H(x,y_2)}.
$$
The left side is negative. The sign of $L(q)-L(x,y_1)$ is fixed by the position of the fourth strip, and the sign of $H$ is constant along the path. It follows that all vertical steps of that directed path move in the same strict direction in height. The horizontal $p$-steps do not change height. Thus the directed graph on the $r$ rays is a union of directed paths, including isolated vertices, and every path is strictly monotone in the height order of the $p$-rays for this chart. In particular directed cycles are impossible. [Lean check of the coordinate identity](GapBudget.lean)

The height order is the fixed circular order of the $p$-pencil cut at the ray $pq$, up to reversal. Switching $q$ changes the cut but keeps the circular order. For a directed step define its length as the smaller of the two cyclic distances between its endpoints in that fixed order. This length is at most the corresponding height-rank gap in every paired chart. Along a monotone path, the sum of height-rank gaps telescopes to at most $r-1$, no matter what cut was used.

## Spending the same short steps across many partners

Let $h$ be the total number of fourth centers. For the fixed $p$, let $e_q$ count transitions for $q\ne p$, $E=\sum_{q\ne p}e_q$, and $D=r(h-1)-E$. The latter is the total number of paths, counting isolated vertices, over all the partners. Total cyclic length of all transitions is at most $rD$.

They are distinct ordered ray pairs. At most $2r\ell$ pairs have cyclic length at most $\ell$. With $\ell=\lfloor E/(4r)\rfloor$, at least $E/2$ transitions have length greater than $E/(4r)$. The total length is therefore at least $E^2/(8r)$, including when $E=0$. We get the many-center inequality
$$
 E^2\le 8r^2\bigl(r(h-1)-E\bigr).
$$

For four balanced classes let $L$ be their number of selected carriers and suppose $L\ge(31/32)m^2$. Choose a fourth center $p$ with $r\ge(31/32)m$, by averaging. For another center $q$, at most $2(m-r)$ of its carriers lack an $A$- or $B$-mark in the support of $p$: within each color its used marks are distinct. Every other carrier gives a transition. Consequently
$$
 E\ge L-r-2(m-1)(m-r)
 \ge (29/32)m^2-m,\qquad
 D\le (3/32)m^2.
$$
When $m\ge32$, these imply $8E\ge7m^2$. Yet the many-center bound gives $64E^2\le48m^4$, whereas $8E\ge7m^2$ gives $64E^2\ge49m^4$. This is a contradiction. [Lean check of the scaled numerical step](GapBudget.lean)

## A test of the joint ordering requirement

Use the four-partite abstract model with carriers $(x,x+d,x+2d,d)$ over a prime field of order $m>3$. Delete the carriers with $x=0$, keeping the class sizes equal by allowing the isolated first-color vertex. For fixed fourth colors $p,q$, the $p$-ray indices are the nonzero residues. The transitions using the first two colors take $x$ to $x+p-q$ when both are nonzero. These transitions form just one directed path, because they come from deleting one vertex of the cycle of step $p-q$. For this pair, ordering the ray indices cyclically in that step and cutting at zero also makes the second outer color the middle index of every full three-edge row or column. Thus each pair separately can have the required path and middle conditions.

For fixed $p$ and all other $q$, this gives $r=m-1$, $E=(m-1)(m-2)$ and $D=m-1$. The common circular length bound would require $(m-2)^2\le8(m-1)$, false for $m\ge11$. Hence these pair-specific orders cannot come from one circular pencil order in the relevant way. This shows why separate realizability of individual ordered path systems is weaker than sharing one real pencil.

The rank-gap argument is a paper proof. Lean 4.33.1 checks the vertical-coordinate identity and numerical cutoff with the standard axioms. The argument leaves sparse positive densities open.
