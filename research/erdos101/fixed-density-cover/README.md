# The fixed-density curve-cover step

Let $S$ be a real $n$-point set with no five collinear. Let $X$ be the zero set of a nonzero polynomial of degree at most $d$ and put $u=|S\setminus X|$. The following uniform bound counts all four-point lines:
$$
 L_4(S)\le \frac{1}{3}\binom{u}{2}+O_d(n^{2-\varepsilon_d})
$$
for some $\varepsilon_d>0$. In particular a sequence with $L_4(S)\ge\delta n^2$ has at least $(\sqrt{6\delta}-o_d(1))n$ points outside every degree-at-most-$d$ curve. A union of at most $k$ curves of degree at most $D$ is covered by taking their defining product with $d\le kD$.

The part of the proof beyond pair counting is a uniform estimate for lines with one mark off the zero set and two marks on it, including when the two marks are on **different** components. This removes the cross-component issue in the finite-cover approach. [Proof of the secant bound](CrossPairs.md)

## Retaining a core and accounting for every type of edge

Start with a selected family of at least $\delta n^2$ four-point lines. Its hypergraph is 4-uniform and two distinct edges share at most one point. Repeatedly delete any vertex of current degree less than $\delta n/2$, along with its incident selected lines. Every discarded line is charged once to the first of its vertices deleted. The process loses at most $\delta n^2/2$ lines. All four original vertices remain on every retained line. If the core has $m$ vertices and $L$ lines, then
$$
 L\ge\delta n^2/2\ge\delta m^2/2,\qquad
 m\ge\sqrt{6\delta}\,n,\qquad
 \deg(v)\ge \delta n/2\quad(v\text{ in the core}).
$$
The lower bound on $m$ uses $6L\le\binom{m}{2}$.

For the core, or any such marked family, write $L_j$ for the number of lines with exactly $j$ covered points. Each edge counted by $L_0$ uses six pairs of uncovered points and each counted by $L_1$ uses three. No pair is used twice. Thus $6L_0+3L_1\le\binom{u}{2}$. The secant bound gives $L_2+L_3=O_d(m^{2-\varepsilon_d})$ on the core. For $L_4$, remove the $O_d(1)$ covered marks lying on linear components, whose incident lines cost $O_d(m)$. The remaining quadruples on the union are $O_d(m^{11/6})$ by the bound of Raz, Sharir and de Zeeuw. Shrink $\varepsilon_d$ if necessary to combine both estimates. This proves the displayed total bound. [Raz, Sharir and de Zeeuw, Corollary 6.3](https://arxiv.org/abs/1504.05012)

For example, a cover leaving at most $\tfrac12\sqrt{6\delta}\,n$ core points outside would make the outside-pair term at most $\delta n^2/4$, contradicting the retained count for sufficiently large $n$. At density at least $\delta/2$ measured relative to $m$, the corresponding necessary uncovered proportion is $\sqrt{3\delta}-o_d(1)$. The [Lean file](PairBudget.lean) checks the per-edge pair budgets and the elementary quadratic consequence. The charging and incidence arguments are paper proofs.

## A targeted extraction suffices in place of a near-complete cover

Here is the precise role of a single linear-size cluster. Suppose a uniform extraction theorem applied to **any specified** linear-size subset of marks with linear point degree in the input configuration, producing a fixed-degree curve through a linear-size part of that subset. A large cluster found anywhere in the core could then be used as follows.

Use the extraction once on the minimum-degree core. Write $B$ for the resulting cluster, of size $\alpha m$ for some fixed $\alpha>0$, and write the minimum degree in the core as at least $\kappa m$. The lines with at least two marks on the first curve already number $o(m^2)$ by the secant and all-covered bounds. At least $\alpha\kappa m^2-o(m^2)$ retained lines therefore meet the first curve exactly once. Their three uncovered vertices give at least $3\alpha\kappa m^2-o(m^2)$ incidences. Since the incidence degree of any vertex is at most $m$, a fixed positive fraction of the vertices outside the first curve have linear degree in this subfamily. Apply the targeted extraction to that specified set. Each of the linearly many marks captured by the second curve retains linear degree in the subfamily, so the two curves together meet at least two vertices of quadratically many retained lines. This contradicts the bound for the union of the two curves. The degree of the second curve may depend on the parameters from the first extraction, all of which are fixed before $m$ grows.

In particular this gives a proof conditional on the targeted capture assertion in the project's open R1.H1. Its assumption on line degree in the whole configuration suffices because degree in the chosen subfamily is a lower bound. An untargeted cluster could fail to meet any of the high-degree outside vertices, so an untargeted density result cannot be substituted in this argument without a further incidence statement. The parallel-pencil padding and spherical restatement supply neither form of extraction. [Exact project statement R1.H1](https://lefttosolve.com/p/Erdos101.erdos_101.R1.H1/agent.txt)
