# Local curves and complete four-point lines

Erdős #101 asks whether $n$ real points with no five collinear determine $o(n^2)$ four-point lines. The following sufficient condition allows a different curve at every point. If it could be derived at fixed positive line density, it would settle the problem. The implication from density to this condition remains open. [Problem statement](https://lefttosolve.com/p/Erdos101.erdos_101/agent.txt)

## Four local curves suffice

Let $S$ be a set of $n>0$ real points. For each $p\in S$, choose a nonzero real polynomial $F_p$ of degree at most $D$. On an original four-point line draw $p\to q$ when $p,q$ are two distinct marks on that line and $F_p(q)=0$. Call a line witnessed if each of its four marks receives at least one arrow. A directed cycle or two disjoint mutual pairs both suffice. Each pin may use its own coefficients and its own curve can miss the pin.

**Finite theorem.** For any family of $m$ witnessed lines, four of the chosen polynomials, with repetition allowed, have a product $G$ whose zero set contains all four marks on at least
$$
\frac{m^5}{32n^8}
$$
members of the family. The product is nonzero and has degree at most $4D$. In particular, $m\ge\gamma n^2$ yields at least $\gamma^5 n^2/32$ complete lines on a single bounded-degree curve. The Lean theorem uses the original project's real affine lines and counts only members of the input family. [Lean proof of four-curve capture](LocalCurveCapture.lean) · [Kernel and axiom checks](local-curve-capture-verification.json)

The precise open implication is this. For every fixed $\delta>0$, do there exist $D(\delta)$ and $\gamma(\delta)>0$ such that every sufficiently large cap-four configuration with at least $\delta n^2$ four-point lines admits local polynomials witnessing at least $\gamma(\delta)n^2$ lines? An affirmative answer and the bounded-degree theorem below would give the desired little-$o$ estimate.

**Proof.** Write $d(q)=|\{p\in S:F_p(q)=0\}|$ and put $k=\lfloor m/(2n)\rfloor$. At most $nk$ input lines touch a mark $q$ with $d(q)\le k$. Charge each such line to a pair $(q,p)$ with $p\to q$ on that line. Every $q$ offers at most $k$ choices, and a pair of distinct marks determines exactly one line. At least $m-nk\ge m/2$ lines survive.

Order the four original marks separately on each surviving line. Draw four pins independently and uniformly from $S$, assigning one to each position. At each position at least $k+1$ pins cover its mark. Hence some choice of four pins covers all four positions on at least $(m-nk)((k+1)/n)^4$ lines. Since $k+1>m/(2n)$, this proves the bound. The ordering only indexes the four independent draws. The witnessing hypothesis and the final count use the original unordered lines.

## A power saving for arbitrary choices of local curves

Elekes and Szabó's Theorem 4.3 implies the following uniform estimate. On a nonzero real curve of degree at most $4D$, any $u$ marks with no five collinear determine at most $C_D u^{2-\eta}$ four-point lines, for some $0<\eta\le 1/2$. Apply their theorem with $c=1$ in each of the finitely many degrees. Above its threshold it would otherwise force four line components each holding more than four marks. A larger $C_D$ handles small $u$. The finite theorem already gives $m=O_D(n^{2-\eta/5})$. [Elekes and Szabó, Theorem 4.3](https://doi.org/10.1007/s00454-023-00556-3)

One can strengthen the exponent to
$$
m=O_D(n^{2-\kappa}),\qquad \kappa=\frac{\eta}{3+\eta}.
$$
This estimate also gives a near-cover test across cuts. Its proof below uses Bézout and the published incidence theorem on paper.

Factor all the $F_p$ over $\mathbb R$ and identify proportional irreducible factors. Two distinct factors have at most $D^2$ common real marks by Bézout. Indeed, a common complex factor and its conjugate orbit would give a common real factor. For a threshold $s$ with $s^2\ge 2D^2 n$, let $Z$ be the union of the components with at least $s$ marks. Write $J$ for their number and $I$ for the sum of their mark counts. Counting pairs of components through a mark and applying Cauchy–Schwarz gives
$$
Js\le I,\qquad I^2\le n\bigl(I+D^2 J(J-1)\bigr).
$$
Consequently $I\le 2n$, $J\le 2n/s$, and $Z$ is the zero set of a nonzero real product of degree at most $2Dn/s$. If $J=0$, take the product to be $1$. Each pin covers fewer than $Ds$ marks outside $Z$ for $D\ge 1$, since every one of its factors containing such a mark has fewer than $s$ marks. There are at most $Dns$ ordered pairs entering the exterior. By the same distinct-pair charge, this bounds the number of witnessed lines with any mark outside $Z$.

Take $s$ to be an integer. Split each retained component's marks into groups of at most $s$, using $\lceil w/s\rceil\le 2w/s$ groups for a component with $w\ge s$ marks. There are at most $4n/s$ groups altogether. Four groups contain at most $4s$ marks on the union of their four supporting components, a curve of degree at most $4D$. The power saving from Theorem 4.3 applies to those marks. Every original line fully supported on $Z$ occurs among some ordered four groups. Thus the total number of such lines, including lines outside the witnessed family, is at most
$$
C'_D(n/s)^4 s^{\,2-\eta}.
$$
Taking $s=\lceil n^{1-\kappa}\rceil$ balances this with $Dns$. The threshold holds for all sufficiently large $n$. Applying Theorem 4.3 to four groups at a time keeps the degree fixed as $n$ grows.

## An inward cut that suffices for a near-cover

For a block $B$, let $b=|B|$ and let $e(B)$ count the original lines with all four marks in $B$. Suppose $e(S_0)\ge\delta n^2$ for an initial $n$-point set $S_0$. Maximize $\sum_B(e(B)-\delta |B|^2/2)$ over partitions of $S_0$. Splitting one block at $A\,|\,B\setminus A$ shows that at least $\delta |A|(b-|A|)$ distinct original lines cross each cut. Comparison with the one-block partition gives $\sum_B e(B)\ge\delta n^2/2$. Some block satisfies $e(B)/b\ge\delta n/2$. Since $6e(B)\le\binom b2$, it has $b\ge 6\delta n+1$ and $e(B)\ge\delta b^2/2$. [Related complete-line partition argument](ExpandingBlocks.md)

For $A\subset B$ count a crossing line as **entering** if it has an arrow from $B\setminus A$ to $A$. Fix $1\le r<b$ and a fraction $\theta>0$. Suppose every $r$-point subset $A$ has at least a $\theta$ fraction of its crossing lines entering. Carry out the preceding component construction on $B$. If
$$
s^2\ge 2D^2 b,\qquad Dbs<\theta\delta r(b-r),
$$
then fewer than $r$ marks of $B$ lie outside $Z$. Indeed, $r$ exterior marks would make a cut for which every entering line spends a distinct exterior pair. There are at most $Dbs$ such pairs. The argument applies also when the tested subsets and the near-cover conclusion concern a designated $U\subseteq B$. [Finite cut lemma](LocalCurveCapture.lean)

At fixed $\delta,\theta$, set $r=\lceil\delta b\rceil$ and take $s$ a sufficiently small fixed positive fraction of $b$. The resulting curve has bounded degree. Removing fewer than $r$ points discards fewer than $\delta b(b-1)/3$ complete lines, since the other three marks of the lines through a point are disjoint. At least $\delta b^2/6$ original lines therefore have all four marks on $Z$. This is a second sufficient condition. Different curves and different lines can supply the arrows for different cuts.

Conversely, the power estimate exhibits a cut that any fixed-degree choice of curves misses. Use $s=\lceil b^{1-\kappa}\rceil$. The number of complete lines on $Z$ is $O_D(b^{2-\kappa})$. When this is at most $\delta b^2/6$, at least $\delta b^2/3$ lines meet the exterior. The pencil bound gives more than $\delta b$ exterior marks. Take $r=\lceil\delta b\rceil$ of them. For large $b$ with $\delta b\ge1$, the fraction of crossing lines entering this cut is
$$
O_D\!\left(\frac{b^{-\kappa}}{\delta^2}\right).
$$
Here $\delta\le 1/12$ follows from the pair bound. The estimate still tends to zero when $\delta=b^{-o(1)}$.

The designated-set quantifier in R1.H1 can be kept through the partition. Suppose $T\subseteq S_0$, $|T|\ge\tau n$, and each member of $T$ lies on at least $\tau n$ original four-point lines. Give each line weight $|T\cap e|$ and use the same partition proof with $\delta=\tau^2$. The total initial weight is at least $\tau^2 n^2$. Some block has internal weight $W(B)\ge \tau^2 nb/2$, and every cut in it crosses at least $\tau^2|A|(b-|A|)/4$ distinct lines because a line has weight at most four. Each designated point accounts for at most $(b-1)/3$ internal flags. Thus $|T\cap B| \ge 3\tau^2 nb/(2(b-1))$. The inward test restricted to half-sized subsets of $T\cap B$ would put a linear number of the actual designated marks on a bounded-degree curve. Deriving these inward arrows remains the geometric question. [Pinned R1.H1 and R1.H2](https://github.com/lefttosolve2/open-math-agents/blob/10221aac758ebc931c819f429de284ede9102d59/reductions/Erdos101.erdos_101.R1.lean#L29)

## Geometric tests and limits

One concrete source of local curves would be a radial equation of bounded degree. Choose affine coordinates avoiding vertical joins. At $p$, put $u=x-p_x$, $t=(y-p_y)/u$. An equation $\sum_{j=0}^h a_{p,j}(t)u^j=0$ on predicted neighbors, with at least one nonzero coefficient and $\deg a_{p,j}\le a$, gives a local curve of degree at most $a+h$ after multiplication by $u^a$. The substitution is invertible for $u\ne0$, so the resulting polynomial is nonzero. The coefficients can depend on $p$. The missing statement would have to supply enough original marks satisfying such laws, or another source of incoming arrows.

Solymosi and Stojaković construct real sets with no five collinear and at least $n^{2-C/\sqrt{\log n}}$ four-point lines. Many tagged lines are projections of $2p-q,p,q,2q-p$ from two high-dimensional spheres. They retain their four-term arithmetic progressions. Our bound implies that for **every** assignment of fixed-degree planar curves to the projected points, the witnessed fraction of those tagged lines tends to zero. In the partition above, their lower bound also gives $b=n^{1-o(1)}$, with an inward fraction at most $b^{-\kappa+o(1)}$ on some cut. The construction supplies a near-quadratic lower bound. Whether a fixed positive density forces the extra predictions is the open step. [Solymosi and Stojaković, Theorem 1 and the even case](https://arxiv.org/abs/1107.0327)

In particular, there is a degree-six symmetric radial identity that holds at **every pin of every tagged progression** in this control. If $u_1,u_2,u_3$ are the signed offsets of its other marks, then $\prod_{i\ne j}(u_i-2u_j)=0$. From either endpoint the offsets include $v,2v$ for an appropriate signed step $v$. From either middle mark the offsets toward the farther endpoint also include such a pair. Thus even an exact, permutation-invariant low-degree law on triples of neighbors can coexist with the power bound on lines witnessed by single-neighbor laws.

Three exact checks illustrate the distinctions. On the ten nodes of five rational lines, each point chooses the straight line through its successors in the two incident four-cycles. All five original four-point lines are witnessed, and all 1,022 directed nontrivial cuts receive an arrow on every crossing line. Each pin lies outside its own curve. The earlier interpolation calculation on these same ten nodes gives full cubic evaluation rank. On eight rational rays from the origin, three concentric circles hit three marks of each ray and miss its fourth mark every time. A five-dimensional two-shell example projects to 70 points with exactly 30 four-point lines, each an arithmetic progression. [Exact calculations](check_local_curve_capture.py) · [Prior rank obstruction](DesignatedDegreeTransfer.md)

For Green #69 the cut proof works with complete triples and the pencil divisor $2$. To see how a bounded-degree near-cover interacts with Theorem 4.1, suppose one such curve misses $o(b)$ marks in a fixed-density, cut-dense block. Its line components hold $O_D(1)$ marks under cap three, and its nonreal components meet their conjugates in $O_D(1)$ real marks by Bézout. Pigeonhole the remaining complete triples by their three component choices. A tuple with quadratic mass must form a cubic by Theorem 4.1. The nonlinear components in such a tuple therefore coincide with one irreducible cubic, which has $\Omega(b)$ marks. A triple crossing from that cubic to another nonlinear component belongs to a tuple whose union has degree at least five. Each such tuple yields $o(b^2)$ lines by the same theorem. The exterior $o(b)$ marks also cost $o(b^2)$ lines. Expansion across the cubic's cut now puts all but $o(b)$ marks on it. For Erdős #101 the four-point obstruction is Theorem 4.3. Obtaining the local information from the real incidence geometry at fixed density remains open in both tracks. [Elekes and Szabó, Theorems 4.1 and 4.3](https://doi.org/10.1007/s00454-023-00556-3)
