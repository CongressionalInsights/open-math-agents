# Green 69 with a partial bounded-degree cover

Write $P(S)$ for the number of ordered distinct pairs of an $n$-point real planar set $S$ whose line contains at least a third mark. Green's Problem 69 asks whether $P(S)\ge\delta n^2$ and maximum line occupancy $k$ force a cubic through at least $c(k,\delta)n$ marks. The near-extremal case cited by Green uses Green–Tao's theorem on $O(n)$ ordinary lines. The fixed-degree case uses the collinear-triple theorem of Elekes–Szabó or its quantitative version by Raz, Sharir and de Zeeuw. Neither theorem supplies a bounded-degree curve for an arbitrary configuration at fixed positive density. [Green, Problem 69](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33) · [Green and Tao](https://arxiv.org/abs/1208.4714) · [Elekes and Szabó](https://doi.org/10.1007/s00454-023-00556-3)

## A quantitative retained-pair bound

Let $F$ be a nonzero real polynomial of fixed degree at most $d$, put $X=Z(F)$, and write $u=|S\setminus X|$. For the absolutely irreducible real cubic components $C_i$ of $X$, put $a_i=|S\cap C_i|$. There is an exponent $\varepsilon_d>0$ for which
$$
 P(S)\ \le\ 3u(u-1)+\sum_i a_i(a_i-1)
           +O_{d,k}(n^{2-\varepsilon_d}).
$$
All constants are uniform in the coefficients. In particular, if $P(S)\ge\delta n^2$ and $3(u/n)^2\le\delta-\gamma$ for fixed $\gamma>0$, some cubic component of $F$ contains at least $(\gamma-o_{d,k}(1))n$ marks. This follows since distinct cubic components intersect in $O(1)$ points by Bézout, so $\sum_i a_i\le n+O_d(1)$. Taking $u=0$ recovers the known extraction for a configuration already on a bounded-degree curve. The new estimate also handles large partial covers and lines with marked points on different factors.

### Counting lines by their covered points

A line counted by $P(S)$ with $s\ge3$ marked points contributes $s(s-1)$ ordered pairs. If it has at most one covered point, at least $(s-1)(s-2)$ of these pairs have both endpoints outside. The ratio $s/(s-2)$ is at most three. Distinct lines cannot use the same outside pair. Thus these lines contribute at most $3u(u-1)$. [Lean certificate for the per-line inequality](PairWeights.lean)

The lines with at least two covered points and at least one outside point contribute $O_{d,k}(n^{2-\varepsilon_d})$ pairs by the [cross-component estimate](../fixed-density-cover/CrossPairs.md). That proof works for each fixed occupancy $k$: the excluded lines and linear factors contain at most $k$ marked points each instead of four. The comparison between incidences and ordered pairs costs at most $k(k-1)$. Normalization, monodromy and the composition count have the same degree bounds.

For lines with all marks in $X$, first discard lines through the $O_{d,k}(1)$ marked points on linear components or on complex components different from their conjugates. Each one costs at most $n-1$ carriers. For the remaining lines, attach three distinct marks to their respective irreducible components. By Theorem 6.1 of Raz, Sharir and de Zeeuw, any fixed choice of three components gives $O_d(n^{11/6})$ ordered collinear triples, unless their union is a line or a cubic. With linear components excluded, the exceptional choices have all three entries on a single irreducible cubic. At most $d^3$ choices are possible.

Charge every line admitting a nonexceptional choice of three marks and components to such a triple. A distinct triple determines only one line. On any uncharged line the marked points all lie on the same cubic. Indeed every choice of three marks must lie on a single cubic, and any two marks with different assigned components could be extended to a triple. Such a line has exactly three marked points by Bézout. Each cubic therefore pays only with ordered pairs of its own marks, at most $a_i(a_i-1)$. This proves the bound after taking $\varepsilon_d\le1/6$. [Raz, Sharir and de Zeeuw, Theorem 6.1](https://arxiv.org/abs/1504.05012)

## The incidence that a weaker extraction would need to preserve

A fixed-degree zero set meeting at least two marks on $\beta n^2$ distinct triple-rich lines is enough for the cubic conclusion, for fixed $\beta>0$. By the same counting argument all but $o(n^2)$ of those lines are on the pure cubic part of the count. Since there are $O_d(1)$ cubic components, one contains linearly many marks.

A large bounded-degree cluster alone provides no such promise. For example, take $2m+1$ points $(i,i^3)$, $-m\le i\le m$, and add $2m+1$ generic marks from $y=x^4$. Each pair of distinct positive integers $a,b\le\lfloor m/2\rfloor$ completes to a cubic triple with $-a-b$ and gives a distinct line. The quartic is strictly convex. Its new marks can be chosen one at a time avoiding every line through two previous marks, with finitely many excluded points on the quartic at every step. Exclude its finitely many intersections with the cubic as well. Thus all triple lines are supplied by the cubic set, while the quartic contains half the points. This example has maximum line occupancy three and fixed positive $P(S)/n^2$. It satisfies Green's conclusion via the cubic and shows exactly why a supplied quartic cluster of linear size need not help retain triple lines.

If the input consists of four-point lines, deleting one covered point per retained line still leaves a triple. The [earlier iteration](../closed-pencils/GreenIteration.md) uses this to derive Erdős #101 from bounded-degree extraction for occupancy four. For general triple-rich lines, a single deletion may leave only a pair. There is no corresponding iterative deduction here without a retained-pair or near-cover theorem. The unrestricted extraction of a bounded-degree cluster at fixed positive density also remains open.

The [grid bound](GridTriples.md) tests the two-sphere escape construction using the exact ordered-pair statistic in Green 69.
