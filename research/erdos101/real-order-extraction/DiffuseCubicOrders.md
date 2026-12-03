# An evenly sampled real cubic defeats line-order prediction

The distribution of marks along a cubic changes what their line orders can reveal. For certain clusters on $y=x^3$, one can predict the height order of every selected triple line from its slope order to within $O(\sqrt M)$ places. Here the same curve, sampled at evenly spaced abscissae, gives a different outcome for **every** choice of projective frame and every positive-density selection of split triples. The obstruction applies even when the frame, selected lines and prediction curve all depend on the data. [Clustered cubic and four-point bound](RealOrderExtraction.md#5-a-rank-spread-bound-and-its-failure-in-one-direction-on-a-cubic)

## Statement

For each positive integer $m$, mark the $n=2m+1$ points $P(i/m)=(i/m,(i/m)^3)$, with $-m\le i\le m$. Fix $\eta>0$. Choose any projective affine chart with horizon $H_m$ and any straight separator $T_m$ in that chart, both avoiding the marks. Select $M\ge\eta n^2$ distinct triple lines having at least one mark on each side of $T_m$. Write $r_L,s_L$ for the slope rank and the height rank at the separator of a selected line $L$, using coordinates in which the separator is vertical. Ties can be ordered arbitrarily.

Every subsequential weak limit of the empirical probability measures on
$$
            (r_L/M,\ s_L/M)\in [0,1]^2
$$
is absolutely continuous with respect to area. In particular a uniformly bounded-length path, chosen separately for each $m$, can pass within $o(1)$ of only $o(M)$ normalized rank pairs. This includes every monotone predictor at any integer rank tolerance $w_m=o(M)$.

There are $\lceil m^2/2\rceil$ genuine triple lines in the sample and all split at $x=1/(2m)$. Thus these conclusions apply to a quadratic family on a single irreducible real cubic with at most three marks per line.

## A density for the lines

The line through $P(s),P(t)$, extended to the tangent when $s=t$, has slope and intercept
$$
       D(s,t)=(s^2+st+t^2,\ -st(s+t)).
$$
Its third parameter is $-s-t$. To count triples, $3m^2+3m+1$ ordered index pairs satisfy $|i+j|\le m$, by summing $2m+1-|i|$ over $i$. Each of the three possible equalities among $i,j,-i-j$ occurs $2\lfloor m/2\rfloor+1$ times and any two coincide only at $(0,0)$. Inclusion and exclusion, followed by division by six, gives the claimed count. Every distinct triple contains a strictly negative and a strictly positive index. A vertical line has at most one mark, and any other line meets this graph at at most three distinct real parameters.

Give each ordered grid pair, including equal pairs, mass $1/n^2$ at the dual point $D(s,t)$. These measures $\nu_m$ converge to the image $\nu$ of normalized area on $[-1,1]^2$ under $D$, by Riemann sums. The Jacobian determinant
$$
             (2s+t)(s+2t)(t-s)
$$
vanishes on three lines of area zero. Elsewhere the inverse function theorem gives a countable cover by neighborhoods on which $D$ is a smooth change of coordinates. Hence $\nu$ is absolutely continuous with respect to area in the dual plane. The uniform probability $\mu_m$ on the chosen lines satisfies $\mu_m\le (6\eta)^{-1}\nu_m$, since every one of its lines receives six ordered pairs. On passing to a subsequence, compactness and testing against continuous nonnegative functions give a limit $\mu\le(6\eta)^{-1}\nu$.

## Balanced frames cannot collapse

Pass to limits $H,T$ of the horizon and separator in the compact dual projective plane. Suppose they coincide in a line with unit covector $h$. Choose unit representatives of both sequences converging to $h$. For a unit homogeneous representative $p$, the sign of the product $H_m(p)T_m(p)$ selects its side of the separator in that chart. On the compact set $|h(p)|\ge\epsilon$ the product is positive for large $m$. Each selected line therefore uses a mark in the closed strip $|h(p)|\le\epsilon$. There are at most $n$ selected lines through any mark, each determined there by a second mark. The fraction of marks in the strip is consequently at least $\eta$ in the limit superior.

The mark measures converge to the image of uniform length on $[-1,1]$ under $P$. Applying the closed-set bound for weak convergence to each strip, then taking $\epsilon$ to zero, would put mass at least $\eta$ on the limiting line. Every line meets the parameterized arc in a finite set. This proves $H\ne T$.

## From secant coordinates to ranks

Let $V=H\cap T$. Away from the pencil of lines through $V$, the map $L\mapsto(L\cap H,L\cap T)$ is a smooth change of coordinates onto $(H\setminus\{V\})\times(T\setminus\{V\})$. Its inverse joins two points. Each factor is an affine real line with pole $V$. Intersection with the horizon gives slope order, and intersection with the separator gives height order. The pencil excluded from this coordinate map is a line in the dual plane and has zero $\mu$-mass.

Choose affine coordinates on the two moving transversals continuously near $H,T$, passing to a subsequence to fix each order orientation. For example use bases of each line consisting of a unit representative of its pole $V_m=H_m\cap T_m$ and a continuously chosen second vector. On compact sets of dual lines away from the limiting pencil the coordinate maps converge uniformly. The mass of a sufficiently small closed neighborhood of that pencil has arbitrarily small limit superior. Testing bounded continuous functions now gives convergence of the joint slope and height coordinate laws to a probability $\rho$ with a two-dimensional density. The same reasoning works after a fixed increasing compression such as $\arctan$ on either coordinate.

Write $F,G$ for the marginal distribution functions of $\rho$. Both are continuous. Weak convergence gives uniform convergence of the two empirical distribution functions. A tie in either coordinate is a pencil of selected lines with a common point, of size at most $n$ since the transversal misses the marks. Thus arbitrary tie-breaking changes normalized ranks from the empirical distribution function values by at most $n/M$. The limiting rank law is $(F,G)_\#\rho$, where the map applies the two functions to their respective coordinates.

To see it has a density, write $f,g$ for the marginal densities. The joint law gives full mass to $\{f>0\}\times\{g>0\}$, where the product marginal density $f(x)g(y)$ is positive almost everywhere. It follows that $\rho$ is absolutely continuous with respect to the product of its own marginals. Each continuous marginal distribution function sends its law to the uniform law on $[0,1]$. Pushing forward the absolute continuity therefore proves the assertion about area for every subsequential rank limit.

For the prediction claim, take any sequence of paths in the unit square with bounded length and parameterize them on $[0,1]$ with a common Lipschitz bound. A subsequence converges uniformly to a Lipschitz path, whose image has area zero. A positive fraction of rank pairs within a vanishing distance of these paths would give the limiting rank law positive mass in every closed neighborhood of that image. This contradicts absolute continuity. A monotone predictor on the ordered ranks defines a polygonal path of length at most two after normalization.

The argument also gives a criterion for arbitrary sequences of real point sets. Suppose their empirical mark laws converge to a probability giving zero mass to every line, and the line joining two independent marks from that limit law has an area density in the dual plane. Any quadratic family of distinct split lines through at least two marks then has the same absolute continuity conclusion in every balanced frame. Indeed, the product mark laws converge, and the map joining two points is continuous off the diagonal, which has limiting mass zero. The resulting empirical secant laws dominate the selected line laws with constant $1/(2\eta)$ because each selected line receives at least two ordered pairs. The frame and rank arguments apply verbatim. A sequence with positive-density near-monotone agreement must fail at least one of these two measure conditions along any limiting subsequence exhibiting that agreement.

## Exact controls and the remaining question

For 93 marks the sample has 1,058 triple lines. In the ordinary frame all cross the separator. With the checker's fixed order for ties, at tolerance 15 the optimal increasing predictor matches 262 lines and the optimal decreasing predictor matches 252. On the clustered 93-mark sample, the reverse-order predictor matches all 496 lines at the same tolerance. To test collapse directly, take the horizon and separator at $x=-1/(2m)$ and $x=1/(2m)$ in the original plane. Their narrow bank contains only $P(0)$. Exactly $m$ triples survive, and a monotone predictor fits all of them exactly. The checker enumerates the actual lines by pairs and optimizes over all monotone integer predictors in the stated finite frames. [Exact checker](check_diffuse_cubic_orders.py) · [Replay receipt](diffuse-cubic-orders-verification.json)

For Green #69, even perfect concentration on a cubic permits an area-distributed plot of line orders in every balanced frame at positive density. Angular methods seeking the cubic must also accommodate this behavior. For Erdős #101, the diffuse example has three points per counted line. A proof via a monotone prediction on four-point lines must derive it from an additional consequence of the fourth mark and the global cap. The example supplies no four-point counterexample. The compactness and measure arguments above are written proofs. Four supporting Lean declarations verify the secant factorization, its Jacobian and nonvanishing, and the absolute continuity step for separate marginal maps. [Lean lemmas](DiffuseCubicOrders.lean)

From this directory, the exact examples and the independent Lean replay can be run with the pinned inputs recorded in the receipt.

```sh
python3 -B check_diffuse_cubic_orders.py
python3 -B audit_support.py --replay-only /path/to/formal-conjectures /path/to/checker /tmp/diffuse-cubic-replay.json DiffuseCubicOrders
```
