# Generating a quadratic subfamily from fewer original points

Let $P$ be a set of $N$ real plane points, with at most $k$ on a line. Suppose $E$ consists of at least $\delta N^2$ distinct original lines, each containing at least three points of $P$. Fix an integer $r\ge1$. There is a subset of original marks of size
$$
 O_{k,\delta,r}(N^{\beta_r}),\qquad
 \beta_r=\tfrac13+\tfrac23 4^{-r},
$$
from which **all the marks on at least $\delta N^2/4$ different lines of $E$** can be recovered in $r$ simultaneous rounds. A round adjoins intersections of two distinct lines in $E$, each determined by two previously known marks. The witnesses use only original marks. Equivalently, one can retain only the original marked intersections in each round. Allowing the other intersections does not affect recovery of the specified marks.

The first three exponents are $1/2,3/8,11/32$. For each fixed $\varepsilon>0$ a constant number of rounds suffices with $O_{k,\delta,\varepsilon}(N^{1/3+\varepsilon})$ original seeds. Alternatively, at a multiplicative cost $O(\log N)$ in seeds one recovers *every point* of a fixed positive-minimum-degree core. This statement starts from the full four-line assumption in Erdős 101. It also applies to Green 69 because each line contributes at most $k(k-1)$ ordered pairs. The proof below uses only bounded line size and the uniqueness of a line through two points.

## Counting intersections with shared leaves

First repeatedly remove any positive-degree mark of degree less than $\delta N/2$ and delete its incident lines. At most $N$ deletions leave a core of at least $\delta N^2/2$ lines. All original marks on each remaining line are still present.

For a fixed core mark $p$, grow a rooted tree with $r$ levels below $p$. At each internal vertex choose two ordered, distinct core lines through it, and on each line select an ordered pair of different other marks as children. Exclude lines containing any already used mark other than the parent, so all named vertices are distinct. For fixed $r$ this costs only $O_r(1)$ choices at each step, by pair uniqueness. The tree has $a=4^r$ leaves and $l=2(4^r-1)/3$ line choices. Thus the number of ordered witnesses for $p$ lies between $c_{\delta,r}N^l$ and $C_{k,r}N^l$ for large $N$. Its leaves determine the root by joins and intersections in exactly the prescribed order. In particular the formula for the point from the coordinates of its leaves uses no unmarked auxiliary points.

Fix one witness. Consider a second witness for the same root with exactly $t>0$ shared leaves. Specify the positions and identities of the shared leaves, costing a constant depending on $r$. Mark these leaf positions as forced. Propagate upwards: if both children of one pair are forced, their parent is forced. Here *forced* means it belongs to a list of bounded size. For any two allowable distinct child marks, their line has at most $k$ possible parent marks. Inducting upward gives a finite bound depending only on $k,r$, including when a pair of candidate lists overlaps. Equal child choices are inadmissible.

Now count downward from the fixed root. A child pair having a forced child costs only $O_{k,r}(1)$ choices, since the distinct child and the known parent determine its line and the sibling has at most $k$ possibilities. Every other pair costs $O_k(N)$. Thus $g$ child pairs with at least one forced child save $g$ powers of $N$.

For a level containing $f$ forced children let $h$ count its pairs with a forced child and $f'$ its forced parents. Then $f\le2h$ and $f\le h+2f'$, since each parent has only two pairs. If the levels above charge at least $A f'$ with $0\le A\le2$, the total charge is at least
$$
 h+A f'\ \ge\ (1-A/2)h+Af/2\ \ge\ (1/2+A/4)f .
$$
Starting with zero charge for zero levels gives $g\ge\alpha_r t$ where $\alpha_r=\tfrac23(1-4^{-r})=l/a$. Equality holds with all leaves forced. Therefore at most $O_{k,r}(N^{l-\alpha_r t})$ second witnesses share exactly $t$ leaves with the first. Internal coincidences between witnesses require no independence assumption and can be ignored in this upper bound. [Lean proof of the arbitrary-depth charge](WitnessTrees.lean) · [Pinned kernel record](tree-verification.json)

## Sampling the actual input marks

Include each core mark independently with probability $q=K N^{-\alpha_r}$. Choose fixed $K$ below by taking it sufficiently large and then take $N$ large enough that $q\le1$. For the number $X_p$ of fully sampled leaf sets, counting ordered witnesses, $\mathbb E X_p\ge c_{\delta,r}N^l q^a$. Two witness indicators with disjoint leaves are independent, even if the trees share internal nodes. For $t$ common leaves the joint selection probability is $q^{2a-t}$. The preceding count therefore gives
$$
 \frac{\mathrm{Var}(X_p)}{(\mathbb E X_p)^2}
 \le C_{k,\delta,r}\sum_{t=1}^a(N^{-\alpha_r}/q)^t
 =C_{k,\delta,r}\sum_{t=1}^a K^{-t}.
$$
This includes identical witnesses and distinct witnesses with the same leaf set. Choose $K$ to make the failure probability $\Pr(X_p=0)\le1/(16k)$ by Chebyshev. The expected fraction of core lines having any unrecovered mark is at most $1/16$. With positive probability at least half the core lines are fully recovered and the number of sampled marks is at most $4Nq$, by Markov's inequality on the two counts. This proves the claimed estimate. Repeating the sampling independently $O(\log N)$ times and taking the union proves the version covering all core marks by a union bound.

These estimates are uniform in all incidences at fixed $k,\delta,r$. At fixed $r$ the dependence in the second moment bound on $1/\delta$ is at most polynomial, from the lower witness count. Thus for a family with $N^{2-o(1)}$ lines the same argument gives $N^{\beta_r+o(1)}$ seeds for a fixed fraction of its lines. None of the conclusions require the generic-position assumption sometimes used for seed secants.

## What this gives for the original questions

The root's small-seed reduction already has a solved first step producing a square-root-sized one-round seed set. Its remaining geometric step asks for a subquadratic count when *every* nonseed mark is the intersection of two secants of the seed set and $|B|^2\le C|P|$. The smaller seed set above requires additional rounds. Substituting it for $B$ in that step would lose its one-round hypothesis. A different exact sufficient statement for Erdős 101 is now available: for one fixed $r$ and every fixed $C$, bound by $o(N^2)$ the number of complete original four-point lines recoverable in $r$ rounds from any $C N^{\beta_r}$ original seeds in a cap-four set. The theorem proves sufficiency directly by contradiction. Necessity follows from the root bound itself. [Upstream small-seed reduction](https://github.com/lefttosolve2/open-math-agents/pull/34206) · [Open geometric step](https://lefttosolve.com/p/Erdos101.erdos_101.R3.H2)

All recovered coordinates are rational functions of the seed coordinates in a fixed affine chart, by the cross-product formulas for joins and intersections. The field they generate consequently has transcendence degree over the rationals at most twice the seed count. Turning this into a common bounded-degree plane equation is a separate problem. The real families in the companion note can have $N^{2-o(1)}$ original four-lines with a vanishing fraction touched by *any* one curve of fixed degree. They too obey the near-quadratic seed bound. [Real construction and scope](SplitPivotTest.md)

For a real check on the round count, the exact four-by-four lattice example in the script starts with six marked points, reaches thirteen in one round and all sixteen in two using only four-point lines. For Green's setting take the actual points $(t,t^3)$ for integral $|t|\le m$. Three distinct parameters are collinear exactly when they sum to zero. Starting with $|t|\le h$ for $h\ge4$, every new $t$ with $|t|\le\min(m,2h-3)$ has two different unordered representations of $-t$ as a sum of distinct known labels. The two original triple lines intersect at the required point. With $m=67$ the nine initial marks recover all 135 in six rounds. This illustrates compatibility with cubic capture. It supplies no upper bound for general configurations. [Exact geometry and leaf-mask checks](check_witness_trees.py)
