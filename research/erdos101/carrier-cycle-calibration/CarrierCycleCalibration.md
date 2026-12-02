# Short cycles and reversal in a marked pencil

Fix a root row $a$, a starting column $u$ and a marked end $d$ on a root record. Write $o=au$ and $z=ad$ for two distinct lines in the root pencil. For each eligible partner $s$, its carrier at $u$ supplies an actual marked output on a root line $F_s$. Its carrier at $d$ supplies an actual column on a root line $G_s$. The fixed-frame graph has one directed edge $G_s\to F_s$ per partner. Both endpoint lists are injective. A forward path using $(b,c)$ has $F_b=G_c$. A reversal at the same end requires $F_c=G_b$ too. A component of the graph is a directed path or a directed cycle. [Definitions and eligibility theorem](https://github.com/CongressionalInsights/open-math-agents/blob/b6aeb875e1240c143c9f2b5b5cc130098ab91c81/research/erdos101/marked-carrier-reversal/MarkedCarrierReversal.md)

Three facts distinguish the remaining exchange question. A root can have the maximum possible number of actual forward paths with every one lying on a three-cycle and no reversal. This occurs in a fixed-density family of real four-mark carriers with six exceptional lines. A test using **both** short cycles and projective cross-ratios gives a lower bound for actual reciprocal edges on any real marked pencil. Finally, the frame supplies two observations of each individual row map. A third observation gives an explicit parameter for checking which further transfers have the same formula.

## A real fixed-density family with zero reversals at a rich root

Let $m$ be a positive integer, $N=1000m$ and $0\le q\le m/8$. In affine coordinates mark the pivot corresponding to $(\lambda,\tau)$ at
$$
 \left(\frac1{1-3\lambda},\frac{3\tau}{1-3\lambda}\right).
$$
Use the following four classes.

| Class | $\lambda$ | Possible $\tau$ |
|---|---:|---|
| 0, containing the roots | $1$ | $0,2,\ldots,2q$ |
| 1 | $1/2$ | $-3N/2-i$, $1\le i\le m$ |
| 2 | $2$ | $4N+2i$, $1\le i\le m$ |
| 3 | $-1$ | $5N+2i$, $1\le i\le m$ |

Place columns on $x=0$ at all heights in $\tfrac1{10}\mathbb Z$ within $12m$ of a point $Nw$ for
$$
 w\in\{0,1,5,-3/2,4,-9/5,24/5,6\}.
$$
On $x=1,2$, mark exactly the intersections of these pivot–column carriers with the two stations. On a carrier through input $x$ the output heights at stations one and two are respectively $3(\lambda x+\tau)$ and $(6\lambda-1)x+6\tau$. These equations follow from the actual pivot coordinates.

Every selected line has exactly four original marks. Indeed the possible input intercepts of lines through pivots of different classes lie within $8m$ of one of $-4N,-11N/3,-3N,N/3,5N/2,13N/3$. These six centers are mutually separated by at least $N/3$, and also at least $N/3$ from every column center. Each pair of classes gives a different center. Thus no nonvertical line contains three pivots, and no nonvertical line containing two pivots has a marked column. Every nonvertical line in the full configuration has at most four marks. For large $m$, only the three nonroot pivot supports and the three column/output supports exceed four when $q=0$. The root support is a seventh exception if it contains at least five pivots.

The number of marks is $O(m)$. There are only finitely many column intervals, and all output heights lie in intervals of length $O(N)$ on grids of mesh $1/20$ or $1/10$. Meanwhile $(3m+q+1)|U|=\Theta(m^2)$ distinct selected carriers have four marks. Every pivot has the same linear degree and has a genuine carrier at every column in the table.

**Cycles on actual marked lines.** Choose root $(1,r)$, even $u,t\in[0,2q]$, and the station-one terminal at root column $z=N+t$. In column coordinates on the root pencil the true station-one row transport is the single affine map $T_s(x)=\lambda_s x+\tau_s-r$. At this end the directed graph has
$$
 F_s=T_s(u),\qquad G_s=T_s^{-1}(z).
$$
Using the other physical first-return station gives $F_s^{(2)}=((6\lambda_s-1)u+6\tau_s-6r)/5$. All these quantities are original columns. They are on the stated grid and within $8m$ of the appropriate center. The only potential joins $F_s=G_{s'}$ go from class 1 to 2, from 2 to 3 or from 3 to 1. The three nonroot classes of $F_s^{(2)}$ have centers $-9N/5,24N/5,6N$ and cannot meet a $G$ direction. Class 0 first returns near zero cannot meet one either. The fourth mark on a terminal carrier at station two is distinct from the specified station-one end.

A class 1 pivot of index $i$, a class 2 pivot of index $j$ and a class 3 pivot of index $k$ form a directed three-cycle when
$$
 j=i+(t+3r-u)/2,\qquad k=j+u+t/2 .
$$
Substitution gives all three joins, including the last one back to $G_i$. For $q+1\le i\le m-6q$ these indices are integral and present. Different $i$ give disjoint cycles. The source of the identity is that $x\mapsto z+\lambda(u-x)$ composed for $\lambda=1/2,2,-1$, in that order, fixes every $x$. The three pivot classes use different maps, and each individual pivot has one station-one transport on its entire overlap with the root. [Checked identities](CarrierCycleCalibration.lean)

For $q=0,u=t=0$, **all $3m$ eligible partners are on three-cycles**, giving the maximum $3m$ forward ordered routes at the frame and zero reversed pairs. For fixed $0<\epsilon\le1$ take $q=\lfloor\epsilon m/32\rfloor$. Each of $q+1=\Omega_\epsilon(n)$ roots then has $(q+1)^2=\Omega_\epsilon(n^2)$ frames with every partner eligible, at least a $1-\epsilon$ fraction of their edges on actual three-cycles, and zero reciprocal edges. The fraction follows from $3(m-7q)/(3m+q)\ge1-\epsilon$ for this choice of $q$. Both intermediate columns of a potential square and both physical outputs on their carriers are available in the full table.

**Every input and both fourth choices.** There is a stronger exclusion for these roots. Pin any partner outside class 0. At every column of the entire table and with every other distinct partner, both row orders have disjoint sets of endpoints whenever their returns are marked. This statement allows both first-return stations independently and both possible terminal stations. In particular for $q=0$ the rich root has no reversed pair anywhere.

Here is the finite arithmetic certificate. On station $k$ write the normalized transport as $A_{k,i}x+B_k(\tau_i-r)$, with $(A_{1,i},B_1)=(\lambda_i,1)$ and $(A_{2,i},B_2)=((6\lambda_i-1)/5,6/5)$. For row classes $i,j$, first stations $k,l$ and common terminal station $h$ the difference of the composed endpoint coordinates is
$$
 Lx+P(\tau_i-r)+R(\tau_j-r),
$$
where $L=A_{h,j}A_{k,i}-A_{h,i}A_{l,j}$, $P=A_{h,j}B_k-B_h$, $R=B_h-A_{h,i}B_l$. Put $t_i=(0,-3/2,4,5)_i$. For the 15 ordered class pairs other than $(0,0)$, eight station choices and eight input intervals, the exact rational calculation gives the following.

| Cases | Reason the branch cannot reverse |
|---:|---|
| 670 | $D=Lw+Pt_i+Rt_j\ne0$ and $(12\lvert L\rvert+3\lvert P\rvert+3\lvert R\rvert)/\lvert D\rvert\le225$. The perturbation is too small to cancel $ND$. |
| 96 | The expression is a nonzero multiple of the difference of two distinct heights in one nonroot class. |
| 192 | The expression is a nonzero multiple of the offset of a class 0 partner from the chosen root. |
| 2 | At $w=1$, class 1 first uses station one and class 2 first uses station two, or the roles are interchanged. The class 1 return is within $9m$ of $-N$, at least $N/2$ from the nearest input center. The required column is absent. |

The exceptional inputs explain why a zero of the unconstrained branch equation would give a wrong count. The proof checks all intervals independent of $m$. [Exact certificate and direct incidence samples](check_carrier_cycles.py)

## What a single frame can realize under the global cap

Any permutation $\pi$ of $h$ distinct nonzero finite rational directions is realizable as the **entire** eligible graph at one frame in a rational plane configuration with no five collinear. For the fixed-point-free permutations below the construction has $6h+7$ marks and exactly $3h+2$ four-point lines.

In an affine chart put $a$ at the origin and $u,d$ at horizontal and vertical infinity. On the root ray of slope $t_i$ choose a column $V_i=(x_i,t_i x_i)$. On the ray of slope $t_{\pi(i)}$ choose the output $P_{\pi(i)}=(y_i/t_{\pi(i)},y_i)$. The pivot $s_i=(x_i,y_i)$ is the actual intersection of $dV_i$ and $uP_{\pi(i)}$. Its graph edge is exactly $i\to\pi(i)$. All prescribed coordinates can be rational and chosen away from unintended triples. Each $s_i$ has both coordinates free. In a triple containing $s_i$ but neither of its associated $V_i,P_{\pi(i)}$, vary $s_i$ to miss the other pair-line. With one of the associated marks its join is the variable vertical or horizontal line, whose only forced third mark is the appropriate point at infinity. With both those marks noncollinearity follows by their two distinct joins. For triples without pivots all nonfixed marks independently vary on their root rays. This leaves only the prescribed triples. These are finitely many polynomial exclusions, and a nonempty open set of choices has rational points.

Complete each of the $3h$ designated triples with one private fourth. Complete the two shared carriers $au,ad$ with two marks apiece, giving the root its initial output and a column for the terminal. Choose each new mark away from all other current pair-lines. The new fourths on start carriers never supply a second root return. A projective change puts all marks in the real affine plane. This realizes the whole graph with every eligible pivot, with only linearly many four-point lines in the set.

Two specializations test order and cross-ratio directly.

- Take disjoint rational orbits of $T(x)=-1/(x+1)$. This is one orientation-preserving real projectivity of order three. The graph preserves every cross-ratio, has identical domain and range, and all its edges are on actual three-cycles. Its reciprocal count is zero.
- On $h=4m$ ordered directions, let $J$ reverse their order and precede $J$ by the disjoint swaps of the $m$ adjacent pairs in the first half. Every vertex is on a four-cycle. Exactly $m(h-2)$ unordered triples preserve cyclic orientation. These are precisely the triples that contain both elements of one swapped pair. The fraction of triples reversing orientation tends to one while the reciprocal count stays zero.

## A quantitative test that does force marked exchanges

Take any invariant union of cycles in the actual frame graph, with $h\ge4$ distinct directions, and write $\pi$ for its permutation. Calibrate a real projectivity $M$ on three actual graph edges whose input and output triples have opposite cyclic orientation. Distinct triples determine a unique $M$. For each remaining direction, equality of its cross-ratio with the calibration triple before and after applying $\pi$ is exactly the test $M(x)=\pi(x)$. Let $b$ be the number of failed tests. For $L\ge2$, let $p_L$ count vertices on actual cycles of lengths from 2 through $L$.

**If $p_L>Lb$, then at least $h-2b-2$ edges have their reverse in the same physical frame.** Each failed edge spoils at most one short cycle, of size at most $L$, so some nontrivial short cycle is entirely realized by $M$. An orientation-reversing map permuting a finite cyclically ordered orbit acts there by a reflection. A transitive orbit of such a reflection has size at most two. The intact cycle therefore has length two. A projectivity exchanging two distinct directions is an involution, as is immediate in coordinates making them zero and infinity. Of the $h$ directions, at least $h-2b$ have both successive edges fitted. They satisfy $\pi^2(x)=x$, and at most two can be fixed by $M$. Each remaining one gives a distinct ordered reciprocal pair of original pivots. With exact cross-ratio preservation and opposite orientation, a finite invariant set of size at least three already forces this involution and at least $h-2$ reversals.

An averaged form avoids selecting the triple in advance. If a fraction $\beta>0$ of triples reverse cyclic orientation and a fraction $\eta$ of unordered quadruples **fail** exact cross-ratio preservation, some reversing triple has $b\le (h-3)\eta/\beta$. Indeed each bad quadruple contributes four failures across its four triples. The validity of cross-ratio equality for four distinct points is independent of their chosen ordering. A linear lower bound in the displayed test on quadratically many frames at one root implies a quadratic pinned reversal count. Sum the ordered reciprocal edges and pin the first pivot by averaging. Once the first pivot, other pivot and start are specified, the frozen marked route determines at most one end.

In an exact 79-point rational configuration with the global four-point cap, twelve directions give two failed tests and eight directions on two-cycles. The bound with $L=2$ guarantees at least six reciprocal edges. [Rational realization](check_carrier_cycles.py)

The short-cycle condition matters even for a nearly exact projective fit. Take $h\ge4$ directions from an orbit of $x\mapsto-2x$ starting at 1. Use its consecutive edges and close the last edge back to the first. A single orientation-reversing projectivity fits $h-1$ inputs and every cross-ratio avoiding the last input is preserved. The permutation is one long cycle with zero reciprocal edges. The rational cap-four construction above realizes this example too.

For order alone there is a stricter estimate. Let $V$ count the triples for which orientation is preserved. At some anchor direction at most $3V/h$ such triples contain the anchor. Cut the circle there and order the image directions in reverse starting from its image. The inversion count relative to the unique reflection $J$ taking the anchor to its image is precisely the number of these positive triples. One adjacent swap changes at most two positions, so $\pi$ and $J$ disagree on at most $6V/h$ directions. Removing both the mismatches and their reflected partners leaves at least $h-12V/h-2$ genuine reciprocal edges after removing possible fixed directions. The four-cycle example above shows why even a vanishing fraction of all triples can still be too large for this argument.

## Whether both orders used the same row formulas

The graph permutation in the cross-ratio test exchanges directions across *different* pivots. To audit the two individual **row transports**, normalize $o=0,z=\infty$ on the root pencil. A given pivot $s$ has the two observed transfers $0\mapsto F_s$ and $G_s\mapsto\infty$. With $F_s,G_s$ finite and nonzero, every projectivity fitting these observations has the form
$$
 T_s(x)=\frac{(F_s+k_s)x-F_sG_s}{x-G_s},\qquad k_s\ne0 .
$$
For any additional observed transfer $x\mapsto y$ away from the two prescribed inputs and infinity, its parameter is $k_s=(y-F_s)(x-G_s)/x$. If $x=\infty$ the value is $k_s=y-F_s$. Distinct root carriers can be checked independently in this way. A common nonzero parameter certifies one formula on exactly the retained actual transfers. The fixed-frame graph by itself leaves one free parameter per row. One extra transfer determines a candidate, and every further transfer used in a same-map argument must fit it. In a known two-component model one may instead restrict both occurrences of each row to the same source component with its independently certified formula.

For a reciprocal pair write $F_b=G_c=P$, $F_c=G_b=Q$, with $P\ne Q$. Call the two independently calibrated row parameters $k,l$. The two compositions have representatives
$$
 \begin{pmatrix}A&-kPQ\\l&0\end{pmatrix},
 \qquad
 \begin{pmatrix}A&-lPQ\\k&0\end{pmatrix},
 \qquad A=(P+k)(Q+l)-PQ.
$$
They define the same projectivity precisely if $k=l$ or $(k,l)=(Q-P,P-Q)$. In the second case the two row maps are involutions and the products are negatives of one another. Their normalized row determinants sum to $-(P-Q)^2$, so this second case is excluded for two orientation-preserving row maps. For the ordinary case, counting within a joint class of $F_sG_s=H$ and $k_s=k$ now gives same-formula commuting pairs from $D\cap(H/D)$, after discarding fixed directions, where $D$ is the set of realized $G_s$ in that class. [Lean matrix and calibration lemmas](CarrierCycleCalibration.lean)

The calculation can be tested without changing the marked two-cycle. Use $P=2,Q=3$ in the rational construction above and give each of the two pivots two additional real transfers on fresh root directions. Take column directions $20,21$ in row $b$ and $22,23$ in row $c$. For each chosen input direction, put a marked column there, then intersect its pivot line with the desired output ray to place the actual output. Complete the two root lines and the pivot line with private marks. The checker verifies three 47-point configurations with the global cap and twenty four-point lines each. The first has $k=l=-2$ and commuting row maps. The second has $k=-2,l=-4$ and two genuine orientation-preserving row maps that fail to commute. The third gives parameters $-2,-4$ on the two additional transfers of row $c$, so no single projectivity fits its full marked row. All three have the very same original two-cycle. [Physical transfer and incidence check](check_carrier_cycles.py)

There is a precise bound for Green's two-component warning. Suppose each row acts by fixed projectivities on the two known source components in one injective coordinate, and its component shift in $\mathbb Z/2$ is fixed. If one row sees different formulas on the first and second occurrence because the other row switches components, the two formulas can agree on at most two distinct intermediate inputs in each starting component. The first move into those inputs is injective. Thus at most four distinct starts for this pivot pair can still be certified using the two *initial* formulas on all four legs in that switching case. The bound is at most $4n$ starts and partner choices for a fixed pin when restricted to such pairs. Unfiltered physical coincidences can be plentiful. This argument gives a way to check the same-map requirement from the actual marked transfers once their coordinates or component labels are supplied.

The real fixed-density example has long support lines. The globally capped examples have linear total line count. Whether arbitrary real four-point density with the global cap yields sufficiently many calibrated cycles or another source of quadratic reversal mass is open. The geometric constructions and the quantitative order and cross-ratio arguments are written proofs. Lean checks the single-row calibration, the two commutation cases, the three-cycle and branch identities, and the finite short-cycle extraction and the bound on reciprocal edges after calibration. [Exact checks](check_carrier_cycles.py) · [Kernel receipt](carrier-cycle-calibration-verification.json)

Run the focused checks with `python3 -B check_carrier_cycles.py` using the Python standard library. The file `audit_support.py` can replay this Lean module alone against the pinned Formal Conjectures checkout and checker inputs listed in the receipt.
