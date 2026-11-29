# What two-mark cross-ratio list capture requires

**Exact target.** Use the input quantifiers and geometric assumptions of H2 in upstream PR #68260. In particular $n=|U|$, $W\subseteq U$, the no-five cap is on $U$, and the prescribed family $E=L_{\rm ob}$ is dense in $|W|^2$. The four frame projections have many triple fibers, every mark of $W$ lies on many four-point lines, and all four projections separate the marks on each member of $E$. The conclusions below must hold for **every** such $E$. Constants may depend on the input density $\delta$ alone. [Exact declaration](https://github.com/lefttosolve2/open-math-agents/blob/f8839a2c3f564de4c1c33bb1316e26d7f9131e42/reductions/Erdos101.erdos_101.R7.H2.R2.H2.R2.lean)

For a carrier $e$, let $S(e)$ be its set of realized ordered real cross-ratios in the registered convention $r=(d-c)(b-a)/((d-a)(b-c))$. Its four projected coordinates are distinct. The at most six values are one orbit under reordering. A mark $p$ receives a finite list $L(p)$. The exact conclusion, with the **same** $K$ as in H2, is
$$
 \sum_{p\in W}|L(p)|\le Kn,\qquad
 \sum_{e\in E}\#\{r\in S(e):\#\{p\in e\cap W:r\in L(p)\}\ge2\}\ \ge n^2/K .
$$
Transpose the incidence matrix by setting $P(r)=\{p:r\in L(p)\}$. For each $r$ take every eligible carrier as $F(r)$. Conversely read the lists from the given $P(r)$, so each registered pair $(r,e)$ is counted. The realizing order and the two listing marks need no prescribed correspondence.

## Heavy colors and a stronger equivalent conclusion

Write $d_r(p)=\#\{e\in E:p\in e,\ r\in S(e)\}$. H2 is equivalent to the existence, for each $\delta$, of $\tau,c>0$ such that at least $c n^2$ pairs $(e,r)$ have $r$ realized and $d_r(p)\ge\tau n$ at two distinct marks of $e$, for all sufficiently large eligible inputs.

Indeed, replace any successful lists by the universal lists of colors with $d_r(p)\ge\tau n$. Each deleted entry from the old lists loses at most $\tau n$ pairs. Taking $\tau=1/(2K^2)$ retains at least $n^2/(2K)$ pairs. Conversely the heavy lists have total length at most $2n/\tau$. To see this, $\sum_{p,r}d_r(p)\le24|E|$, and $12|E|\le n(n-1)$ since every carrier consumes six different unordered pairs. Choose an integer $K\ge\max(2/\tau,1/c)$. One can equivalently count distinct covered carriers after a factor of six. [Lean trimming and budget inequalities](ListFrequency.lean)

In fact **one common ratio can be frequent at all four marks** of quadratically many carriers. More precisely, for some $M=M(\delta)$ there are $r$, a family $A\subseteq E$ realizing $r$, and $F\subseteq A$ such that $M|F|\ge n^2$. Every $p\in W$ on every $e\in F$ lies on at least $n/M$ members of $A$. The degree here is measured in $A$. This entire statement, with precisely the registered input quantifiers, is Lean-proved equivalent to H2.

For the forward direction use the registered pair-count lemma to obtain a single color class of size greater than $n^2/C$, where $C=(K^2+1)^2$. Put $M=2C$. Delete the lines incident to any mark of degree less than $n/M$ in this class. The loss is at most $|W|n/M$. Conversely, listing the single ratio at every mark immediately gives H2. [Kernel-checked equivalence](CaptureEquivalence.lean)

## A geometric count when capture fails

Give each carrier its canonical color, the minimum of its real six-value orbit. Let $d_o(p)$ be the frequency of orbit $o$ at $p$. Define
$$
 T=\sum_{e\in E}\sum_{p\ne q\in e\cap W}
 (d_{o(e)}(p)-1)(d_{o(e)}(q)-1).
$$
The inner sum runs over ordered pairs. It counts two other carriers of the same orbit, one meeting $e$ at $p$ and the other at $q$. Those carriers are distinct because two marks determine their line. Geometrically each outer carrier can be matched to the central one by a perspectivity fixing their shared mark and matching all four marks. This uses both extra marks. In coordinates with the shared mark $C$ and two anchors $A,A'$, write the two extras as $C-xA,C-yA$ and $C-XA',C-YA'$. The two matched connectors meet $AA'$ at $[x:-X]$ and $[y:-Y]$. They coincide exactly when $y/x=Y/X$. Reordering the other three slots realizes the full six-value orbit. At the two shared marks of a chain the matchings can be chosen independently. [Projective calculation](../pencil-multiscale/TwoExtraMarks.md)

H2 is equivalent to a lower bound $T\ge\gamma n^4$ for some $\gamma(\delta)>0$. Let $H_\tau$ count distinct carriers with two marks heavy for their orbit at threshold $\tau n$. When $n\ge2/\tau$,
$$
 2H_\tau(\tau n/2)^2\le T
 \le 12 n^2 H_\tau+12\tau n^2 |E|.
$$
For the lower bound choose both orders of two heavy marks. For the upper bound every term on an uncovered carrier has a factor less than $\tau n$, and every other factor is at most $n$. Each ordered value in one orbit has the same local frequency, so $H_\tau$ counts heavy ordered pairs up to a factor of six. For example $T\ge\gamma n^4$ and $\tau=\gamma/24$ imply $H_\tau\ge\gamma n^2/24$, using $|E|\le n^2$. Thus failure yields, for a fixed $\delta$, an unbounded sequence of eligible dense families with $T=o(n^4)$ and $H_\tau=o(n^2)$ for every fixed $\tau>0$. Conversely such a sequence refutes capture. It has not been constructed.

The following projective grid results address what a rainbow obstruction can actually look like. A rainbow biclique, however large, is compatible with an efficient *single* extra role. Over a fully reused third role a full transversal forces a repeated shape. If the three size-$m$ classes lie on an irreducible real cubic, each fourth mark covers at most $\lfloor(6m+6)/7\rfloor$ of the $m^2$ carriers. A 20-point rational example has a rainbow $K_{4,4}$ and reuses every mark in **both** extra roles. [Proof and construction](Grids.md) · [Cubic bound](Cubic.md) · [Lean certificate](RainbowFixture.lean)

Upstream #62765 extracts common neighbors by a moment bound, and R20/H1 bounds the rank of a quadratic interpolation system. The earlier fork note already extracts rainbow bicliques and realizes them with private extras. The statements here concern local frequencies in the exact H2 and the projective restrictions imposed by reusing the extra marks within a grid. Fixed-shape sparsity, the required lower bound on $T$, and Erdős 101 remain open. [#62765](https://github.com/lefttosolve2/open-math-agents/pull/62765) · [R20](https://github.com/lefttosolve2/open-math-agents/pull/64756) · [R20/H1](https://github.com/lefttosolve2/open-math-agents/pull/64762) · [Previous rainbow result](../pencil-multiscale/TwoExtraMarks.md)

## Verification

Use Lean 4.33.1 in the Left to Solve formal-conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build the parent reductions including the exact head of #68260. From that checkout run `lake env lean` on each of the three Lean files in this directory by absolute path. Each file prints its axiom dependencies. The grid realization also has an independent standard-library Python check, run with `python check_grid.py`. The geometric grid theorems below have paper proofs, with their local algebra and the explicit rational example checked in Lean.
