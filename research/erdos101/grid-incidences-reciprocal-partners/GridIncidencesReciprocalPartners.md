# A cubic from an observed third point, and reciprocal witnesses on four-point lines

**Green #69.** Fix two oriented pairs in a family of proper nine-point grids. For each grid and each new mark, one cubic in its pencil goes through the new mark. If these cubics often hit *any* third original mark on the line from one fixed pivot to the new mark, a single cubic contains a linear number of original points. Two anchor grids already give an explicit cubic carrying their common successful targets, even when their pencils are skew. The original triple density has yet to force these hits. [Original problem](https://lefttosolve.com/p/Green69.green_69/agent.txt) · [Preceding fixed-pair result](../pinned-grids-carrier-spectra/PinnedGridsCarrierSpectra.md)

**Erdős #101.** Suppose a fixed positive fraction of all pairs supports genuine four-point lines. For any assignment of short forbidden lists to individual carriers, a positive fraction of pairs of genuine carriers can use each other as witnesses. The two resulting chords use the two remaining marks of the same connecting four-point line. Moreover, many carriers share the very same partners, with different measured points on each base. This is a necessary consequence of positive density. Whether such density is possible remains open. [Original problem](https://www.erdosproblems.com/101) · [Preceding single-base result](../pinned-grids-carrier-spectra/PinnedGridsCarrierSpectra.md#5-the-twelve-tests-as-intersections-on-an-actual-carrier)

## 1. A cubic determined by two observed incidences

Work in the real projective plane with $n$ distinct marked points and at most $K$ marks on any line. Use the coordinates of the fixed-pair construction. The common marks are $A=[1:0:0]$, $B=[0:1:0]$, $O=[0:0:1]$, $A'=[0:1:1]$, $B'=[1:0:1]$. A grid $g$ adds $Z_g,Z'_g,U_g=BZ'_g\cap B'Z_g,V_g=AZ'_g\cap A'Z_g$. All nine marks are distinct. Write $a_g,b_g,c_g,d_g$ for the coefficients of its four lines $AZ'_g,B'Z_g,BZ'_g,A'Z_g$. Suppressing the subscript, the pencil is spanned by
$$
 F=x(z-ay)(x-z+by),\qquad G=y(z-cx)(y-z+dx).
$$
Here $a,b,c$ are nonzero. For example $b=0$ puts $Z_g$ on $BB'$, so $BZ'_g\cap B'Z_g$ either equals $B$ or its defining lines coincide. The ray $z=c_gx$ contains the distinct original mark $Z'_g$. Thus at most $K$ of the $m$ anchor grids have any one $c_g$. These hypotheses follow from a link in the three oriented matchings. A bounded convex cover is one known way to extract linearly large links at fixed triple density. [Grid extraction and the eight-point pencil](../ordered-grids-gains/OrderedGridsGains.md#2-from-corners-to-points-on-an-actual-cubic)

For any original $P=[x:y:z]$ outside the nine base points of $g$, let $C_{g,P}$ be the unique member through $P$. The row and column products have just the nine base points in common. Call $(g,P)$ a hit if $C_{g,P}$ contains some original $W\in A'P$ different from $P,A'$. For counting, discard $P$ on the three fixed lines $x=0$, $y=z$, $D=x+y-z=0$. This removes at most $3K$ potential targets per anchor. In a target grid one available choice is its actual alternative $V$. The test also applies to points outside every target grid.

Put
$$
 H_g(P)=c_gx(x-z)+a_g b_g y(z-y)
           +(-a_g b_g c_g+a_g c_g-a_g+b_g c_g)xy.
$$
For two anchors with $c_g\ne c_h$, form the homogeneous cubic
$$
 E_{gh}(P)=(c_h x-z)H_g(P)-(c_g x-z)H_h(P).                     \tag{1}
$$
**If both hits use the same observed $W$, then $E_{gh}(P)=0$**, apart from targets on $A'Z_g$ or $A'Z_h$. Each of those lines costs at most $K$ targets. Expression (1) vanishes at the five fixed marks. It is nonzero. At $x=1,z=c_g$ its coefficient of $y^2$ is $-(c_h-c_g)a_g b_g$.

To prove the implication, write $[s:t]=[W_y:W_z]$. The excluded line $y=z$ ensures $A\notin A'P$, so this direction is defined. The point $W$ has representative $((t-s)x,s(z-y),t(z-y))$. Substitution gives
$$
 F(W)G(P)-G(W)F(P)
 =x(t-s)(y-z)(ty-sz)(d_gx+y-z)
        \big[t(c_gx-z)D-sH_g(P)\big].                           \tag{2}
$$
Here $t=s$ would give $W=A'$ and $ty=sz$ would give $W=P$. The factor $d_gx+y-z$ cuts out $A'Z_g$. Off that line a hit gives $sH_g(P)=t(c_gx-z)D$. If $s=0$, two hits force $c_gx=z=c_hx$ because $tD\ne0$, contrary to $c_g\ne c_h$ and $x\ne0$. Eliminating $t/s$ gives (1). This argument allows reducible selected cubics, tangent lines and points at infinity in the chosen coordinates.

Let $e$ count the successful ordered pairs $(g,P)$ and let $M$ be the maximum number of original marks on any nonzero real cubic. Choose one witnessing $W$ for each success. The bins $(P,W)$ number at most $(K-2)n$. Cauchy–Schwarz counts ordered pairs of anchors in a common bin and gives
$$
             \frac{e^2}{(K-2)n} \le Kmn + m(m-1)(M+2K).         \tag{3}
$$
Indeed at most $Km$ ordered pairs of anchors, including equal anchors, share their $c$ and each contributes at most $n$ bins. For the others each target contributes at most one shared bin, and (1) bounds the number of targets. In particular $e\ge\alpha mn$ gives $M\ge \alpha^2 n/(K-2)-Kn/m-2K$. The projective cubic pulls back to a nonzero affine polynomial of degree at most three in the original chart.

For full agreement with a target grid, $C_{g,Z}$ passing through both $U$ and $V$ gives eight of its nine marks, hence the entire grid. Equation (3) needs only one more mark anywhere on the observed line. The remaining Green question is whether rich original lines force this third-mark incidence often enough, or force a rich cubic by another argument. Extracting the pinned grids in the unrestricted case is also open.

## 2. A pair of genuine carriers that witness each other

Let $\mathcal H$ be a family of at least $\eta n^2$ four-point lines, each with one mark in each of four disjoint roles. An independent four-coloring preserves a fixed fraction of any positive-density family of complete lines in the original cap-four problem. Each observed pair in distinct roles identifies its unique carrier in $\mathcal H$. Write a carrier $E$ as $(p_i,p_j,p_k,p_l)$ with $i,j,k,l$ distinct. An outside mark $q_k$ can be tested on $E$ if $p_iq_k,p_jq_k$ are carriers. Its measured point on $E$ is the intersection with the chord from the role-$j$ mate on $p_iq_k$ to the role-$i$ mate on $p_jq_k$.

For each carrier and each of its twelve choices of base pair and middle role, assign a forbidden list of at most $L(n)=\lfloor\exp(a(\log n)^{1/5})\rfloor$ points on that carrier. Take $a>0$ small enough for the preceding base-specific bound with room for $2L(n)$ entries. The lists can be chosen from the data. A test succeeds when its measured point avoids the list for that test.

Fix an ordered choice $i,j,k,l$. There are $\Omega_\eta(n^4)$ ordered pairs of disjoint **actual** carriers $E,F$ satisfying both conditions below. Write $q_h$ for the role-$h$ mark of $F$.

* $q_k$ passes the test on $E$ with base $p_i,p_j$.
* $p_i$ passes the test on $F$ with base $q_k,q_l$.

Here disjoint means that the carriers share no original mark. The five genuine lines used are $E,F,D=p_iq_k,p_jq_k,p_iq_l$. They are distinct. On $D$ the first chord uses its role-$j$ mark, and the second uses its role-$l$ mark. Both of these original mates are determined by the same carrier. The sixth line $p_jq_l$ can be ordinary.

The input is the base-specific triangle bound. In any subfamily with $\gamma n^2$ tagged lines, a fixed three-role projection gives at least $b_\gamma n^3$ outside successful triangles, for all sufficiently large $n$. A shadow triangle uses three observed pairs, and its base pair carries its own list. The identification of its gain with a mate chord works for arbitrary carrier cross-ratios. Restricting to a subfamily retains the actual mate and list of each surviving pair. [Base-specific estimate and projective identity](../pinned-grids-carrier-spectra/PinnedGridsCarrierSpectra.md#4-lists-assigned-to-individual-base-pairs) · [Upstream two-anchor reduction by ubuwaits and yves-pires](https://github.com/CongressionalInsights/open-math-agents/blob/c8d93a62bf017efb3d752f525203db51697daf10/proofs/Erdos101.erdos_101.R2.H2.lean)

Root the count at the pair $(p_i,q_k)$ on $D$. Its first extension set consists of all $p_j$ making the first test succeed. For every $\epsilon>0$, fewer than $\epsilon n^2$ roots have fewer than $c_\epsilon n$ such extensions. Otherwise retain only the carriers $D$ of those deficient roots and apply the input to that subfamily. Every successful triangle uses a retained root, and its success persists in the original family. The subfamily would have at most $c_\epsilon n^3$ successes. Choosing $c_\epsilon<b_\epsilon$ gives a contradiction. This works although the list is attached to $p_i p_j$ and the root is $p_i q_k$.

Apply the same argument on roles $k,i,l$ to the second extension set of marks $q_l$. Take $\epsilon<\eta/4$. At $\Omega_\eta(n^2)$ roots both sets have size $\Omega_\eta(n)$. Each of their Cartesian products gives genuine $E=p_i p_j$ and $F=q_k q_l$. The ordered pair recovers all four marked choices and $D$. At most $O(n^3)$ ordered pairs of genuine carriers meet at an original mark since at most $n$ carriers pass through each mark. This proves the claim. It also gives a statement at individual bases. For each $\epsilon>0$, all but $\epsilon n^2$ carriers have at least $c_{\epsilon,\eta}n^2$ reciprocal partners for **each** ordered role choice. Otherwise fix one of the 24 deficient choices on at least $\epsilon n^2/24$ carriers and reapply the pair count within that subfamily. All surviving partners are partners in the original family.

## 3. Many bases can share the same partners

For every fixed $r,s\ge1$ and fixed role order there are $\Omega_{\eta,r,s}(n^{2r+2s})$ ordered arrays of $r$ genuine bases and $s$ genuine partners with all of the following properties. All $r+s$ carriers have disjoint sets of original marks. Each of the $rs$ pairings succeeds in both directions. On each base the $s$ measured points are distinct, and on each partner the $r$ measured points are distinct. The $rs$ connecting lines $D$ are distinct because their ordered pairs of root marks are distinct. This assertion makes both role choices explicit for each pairing.

Enlarge each initial list by its $L(n)$ most frequently hit additional points, counted by different outside middle marks in the full family. After these deletions every remaining value at a base is achieved by at most $n/(L(n)+1)$ middle marks. If fewer values existed, they were all removed. Each middle mark lies on at most $n$ candidate partner lines. Hence at a fixed carrier a surviving measured point can recur for at most $n^2/(L(n)+1)$ partners, in either direction.

Use the reciprocal pairs from Section 2 for these enlarged lists as the edges of a bipartite graph on two copies of the genuine carriers. There are $\Omega_\eta(n^4)$ edges. Write $N=|\mathcal H|=\Theta_\eta(n^2)$. Counting ordered $s$-tuples of neighbors shows that a positive proportion of the $N^s$ tuples have $\Omega(N)$ common neighbors. Indeed the sum of the $s$th powers of the left degrees is $\Omega(N^{s+1})$ by convexity. Choosing $r$ common neighbors gives $\Omega(N^{r+s})$ arrays before exclusions. Repeated carriers or carriers sharing an original mark cost $O_{r,s}(n^{2r+2s-1})$ arrays by the point-degree bound. For a collision of two measured points, fix the base, the first partner and all other carrier choices except the repeat partner. That partner has $O(n^2/L(n))$ possibilities. The same count applies with the banks exchanged. The combined loss is $o(n^{2r+2s})$.

In particular, for a positive proportion of the ordered $s$-tuples of actual partners there are $\Omega(n^2)$ common genuine bases, each seeing $s$ different escaping points. On each one of these partners the reciprocal measurements from those common bases take $\Omega(L(n))$ different values by the same multiplicity bound. Section 2 permits a different partner family for each role order. Forcing more tests on the *same* pair, or excluding even these reciprocal arrays at fixed density, remains open.

## 4. Exact checks

* On 66 rational marks of line cap three, all 45 pairs of ten pinned grid pencils are skew. Two specified anchors both hit the actual alternatives of eight target grids. Their eight target points and the five fixed marks impose nine independent linear conditions on cubics and recover the cubic in (1). The checker forms the curve first, generates rational points by taking third intersections of secants, constructs each target mate on the predicted ray, and checks the full cubic evaluation ranks independently. It also completes all three underlying coarse records for each target. A separate cuspidal link has 37 original marks on one cubic, recovered by (1) for all 28 anchor pairs.
* On 100 rational marks, exhaustive secant enumeration finds exactly 43 four-point lines and 4,692 ordinary lines. Three base carriers and four common partner carriers give all twelve possible reciprocal pairings for one role order. Each base sees four distinct measured points and each partner sees three. Each of the twelve unused sixth edges is ordinary. This finite example checks the projective signs, shared mates and limits of the two-test configuration. The asymptotic conclusions use the density argument.

The Lean kernel checks (2), elimination including the direction at infinity, the nonzero cubic witness, and the finite counting lemmas for deficient roots and independent extensions. The geometric and asymptotic arguments are written above. The exact rational checks and the replay receipt accompany them. [Lean source](GridIncidencesReciprocalPartners.lean) · [Rational checker](check_grid_incidences_reciprocal_partners.py) · [Verification receipt](grid-incidences-reciprocal-partners-verification.json)
