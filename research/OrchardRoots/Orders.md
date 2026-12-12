# Two orders and a test at each pivot

Use the [dual signs](Locality.md) of a sample $S$ of $n$ points with no five collinear. Choose any family $T$ of its four-point lines. On each line $l$ select a pivot $y(l)$, a first mark $x(l)$ and a third distinct mark. Write $v_l$ for the time of the event in the dual arrangement and $u_p$ for the slope of the wire of $p$. The slopes are all distinct.

## Almost monotone orders

Fix nonzero real $b,c$. Suppose for every $l\in T$, at most $d$ lines $j\in T$ have

$$y(j)=y(l),\qquad b v_l<b v_j,\qquad c u_{x(j)}< c u_{x(l)}.$$

Then for any positive integer $C$ there is $N=N(C)$ such that $N(d+1)\le n$ implies $C|T|<n^2$. See [Vista.few_ordered](FewOrdered.lean).

Choose $J$ from [the uniform window estimate](UniformWindows.lean) with multiplier $192 C^2$. Put $k=\lfloor n/(96CJ)\rfloor$ and $g=96Ck$. The size hypothesis gives $k\ge\max(J,d)$ and $Jg\le n<2Jg$.

* Divide ranks of times at a pivot, and ranks of point slopes among all $S$, into bins of size $g$. Time ranks include all lines of $T$ through the pivot, regardless of the pivot chosen on them. Reverse the bin labels as prescribed by the two signs. There are at most $2J+1$ labels in either order. See [SignedBins](SignedBins.lean).
* At each pivot discard records whose point bin is smaller than that of some record in an earlier time bin. For a fixed pivot and point bin the earliest such offending predecessor witnesses the loss of at most $d$ records. The surviving bin pairs are monotone in the two labels. Across all pivots there are at most $2n(2J+1)$ triples of pivot and two bin labels. See [TrimOrder](TrimOrder.lean).
* In each triple charge the first $k$ records in ordinary time order directly. Every later record has at least $k$ earlier ones at distance less than $g$ in that pencil, with the same point bin. The total number of these ordered pairs is bounded by the count of conflicts for the relation of lying in the same point bin. Its size is at most $ng\le n^2/J$. See [LightKeys](LightKeys.lean) and [BinCollisions](BinCollisions.lean).

The result is
$$
 k|T|\le k n(2J+1)(d+2k)+\#\mathrm{conflicts}.
$$
The last term is strictly below $n^2g/(192 C^2)$ by [Uniform](Uniform.md). The chosen sizes give the claim by [BalanceVista](BalanceVista.lean).

## A different observation for every pivot

Give every pivot $a$ its own sample $W_a\subseteq S$ and its own code $X_a$. Suppose for every $l$ the wire of $x(l)$ reaches a code on $W_{y(l)}$ at distance at most $d$ from $X_{y(l)}$. The same conclusion holds, with a new $N(C)$. In particular $d=o(n)$ implies $|T|=o(n^2)$ uniformly. See [Vista.few_views](PrivateViews.lean).

Choose one such contact time $s_l$ on every wire. Separate the lines into eight classes by three signs. They record membership of $x(l)$ in the pivot's code, whether $u_{x(l)}>u_{y(l)}$, and whether $v_l\le s_l$. Use $+1$ for true. Fix a class with signs $\sigma,\tau,\gamma$. Use $b=\sigma\tau$ and $c=\sigma\gamma$.

For another record $j$ at the same pivot write $p=x(l)$ and $q=x(j)$. At time $s_l$ all but at most $d+4$ possible $q$ have correct strict signs, allowing for ties. Denote the wire values by $f_p,f_q$. A correct sign gives $\sigma(f_q(s_l)-f_p(s_l))>0$. On the other hand,
$$
 f_q(s_l)-f_p(s_l)=(u_q-u_{y(l)})(v_l-v_j)+(u_q-u_p)(s_l-v_l).
$$
An inversion in the two signed orders makes the first term strictly negative after multiplication by $\sigma$ and the second nonpositive. The pivot and $q$ determine $j$. Thus there are at most $d+4$ such records per $l$. Apply the previous estimate to the largest class. See [ContactOrder](ContactOrder.lean) and [OwnContact](OwnContact.lean).

## A consequence for the whole set

Taking one common test, even one mark visible within $d=o(n)$ of it restricts us to $o(n^2)$ lines. If each point of $S$ lies on at least $n/R$ lines of $T$ for fixed $R$, double counting incidences gives $|V(X,d)|=o(n)$ uniformly in $X$. See [UniformView](UniformView.lean). This estimate alone gives no linear bound in $d$. [Regions](Regions.md) uses it at the top end of a count over scales.
