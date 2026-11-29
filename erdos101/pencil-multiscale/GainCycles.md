# The projective intersection behind the gain rectangle

Let $A,B,C$ be disjoint sets of marks among $n$ real planar points with no five collinear. Select triples $(a,b,c)$ on distinct four-point lines, with one point in each indicated role. Write $c=(1-t)a+tb$. The real number $t$ is unique and differs from $0,1$. A selected pair $(a,c)$ determines its triple. Set $g_{ac}=1-t$ on these edges.

The two requested weights satisfy $(1-t)h_c=u_a$ and $t h_c=s_a h_b$, where $u_a=(1-s_a)h_a$. Thus they factor $1-t$ on the $A,C$ graph and $t/(1-t)$ on the $A,B$ graph. Conversely, suppose on the same subfamily that $1-t=U_a V_c$ and $t/(1-t)=W_a Z_b$ with all factors nonzero. Take $h_c=1/V_c$, $h_b=\lambda Z_b$, $s_a=U_a W_a/\lambda$, $h_a=U_a/(1-s_a)$. Any nonzero $\lambda$ outside the finite set of values $U_aW_a$ works. On unused marks extend the functions with any allowed values. This proves simultaneity suffices. Each factorization separately forces multiplicative balance around every four-cycle in its graph. [Registered selection step](https://lefttosolve.com/p/Erdos101.erdos_101.R2.H1.R1.H1.R2.H2) · [Registered rectangle step](https://lefttosolve.com/p/Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1.H1)

## An exact geometric test

Fix distinct anchors $a,a'\in A$. For a common neighbor $c$, let $b,b'$ be the chosen middle-role marks on $ac,a'c$. Define the projective point
$$
z_{aa'}(c)= aa'\cap bb'.
$$
The lines $ac,a'c$ are distinct by the carrier hypothesis. The points $a,a',c$ are noncollinear, $b\ne b'$, and $bb'$ differs from $aa'$. Parallel affine lines pose no exception to the projective definition.

Use affine-normalized homogeneous representatives with a hat. For the second edge let $g'=1-t'$, for the first let $g=1-t$. Then
$$
t'\widehat b'-t\widehat b=g\widehat a-g'\widehat a'.
$$
This nonzero vector lies in both line spans. Its coordinates in the basis $(\widehat a,\widehat a')$ are $(g,-g')$. Hence two distinct common neighbors $c,e$ give precisely the equivalence
$$
g_{ac}g_{a'e}=g_{ae}g_{a'c}
\quad\Longleftrightarrow\quad
z_{aa'}(c)=z_{aa'}(e).
$$
For the $A,B$ graph interchange $B,C$. The coefficient of $\widehat a$ in the expression for $\widehat b$ with splitter $c$ becomes $-(1-t)/t$. Inverting all gains and multiplying by $-1$ preserves the four-cycle equality. Thus the same intersection test covers both registered choices. [Lean coordinate identities](CycleIdentities.lean)

## What quartically many balanced rectangles would require

Let $m_{aa'}(z)$ count common neighbors giving $z$. The number of ordered nondegenerate balanced rectangles is exactly $\sum_{a\ne a',z} m_{aa'}(z)(m_{aa'}(z)-1)$. Degenerate rectangles in the registered sum contribute $O(n^3)$, since a repeated row or column leaves at most three free marks. There are at most $n^3$ terms when each common neighbor is counted once and $m_{aa'}(z)\le n$.

Suppose the rectangle count is at least $\delta n^4$ for a fixed $\delta>0$. Terms with $m_{aa'}(z)<\delta n/2$ contribute at most $\delta n^4/2$. The remaining terms therefore contain $\Omega_\delta(n^3)$ ordered triples $(a,a',c)$. For each such $(a,a',z)$ there are $\Omega_\delta(n)$ distinct $B$-secants through $z$. In fact a single secant contains at most four $B$-marks and hence at most twelve ordered choices $(b,b')$. Once these are chosen, $c=ab\cap a'b'$ is determined.

There are $O(n^2)$ global $B$-secants. The rich-point form of Szemerédi–Trotter bounds the number of points incident to at least $r$ of $M$ lines by $O(M^2/r^3+M/r)$ for $r\ge2$. It applies in a projective chart chosen to keep all relevant intersections finite. With $r\gg_\delta n$ this gives a single list of $O_\delta(n)$ possible points $z$ for all the retained triples. One $z$ contributes at most $3n^2$ triples, because each $a\ne z$ has at most three other anchors on $az$, and each anchor pair has at most $n$ neighbors. The intersection formula excludes $z=a,a'$. A second threshold on the number of triples per $z$ now yields $\Omega_\delta(n)$ points each contributing $\Omega_\delta(n^2)$ triples. These points may be unmarked. [Szemerédi and Trotter, *Extremal problems in discrete geometry*](https://doi.org/10.1007/BF02579194)

**Only $o(n^3)$ triples can give $z$ on any one prescribed projective line $L$.** The bound is uniform in $L$. Discard triples involving an original mark on $L$. There are at most four such marks. A fixed mark in any of the five roles $a,a',c,b,b'$ occurs in $O(n^2)$ triples, since a selected carrier containing it has at most $n$ possibilities and the other carrier through $c$ has at most $n$. Move $L$ to infinity. Now $aa'$ and $bb'$ are parallel. In these affine coordinates write
$$
b=c+\lambda(a-c),\qquad b'=c+\lambda'(a'-c).
$$
Linear independence of $a-c,a'-c$ gives $\lambda=\lambda'$ exactly when $aa'$ and $bb'$ are parallel. If $k_{c,\lambda}$ counts the choices of $a$ at $c$ with this scale, then $\sum_\lambda k_{c,\lambda}\le n$. A lower bound $\eta n^3$ on the ordered triples implies $\sum_c\max_\lambda k_{c,\lambda}\ge\eta n^2$, up to the discarded $O(n^2)$ terms. Choose one maximizing scale per nonempty $c$. The resulting maps $x\mapsto c+\lambda(x-c)$ have nonzero scales different from $1$ and distinct centers, hence are distinct. They match quadratically many members of $A$ with members of $B$, contradicting the [sparsity bound for homotheties](README.md). In particular any one line contains only $o_\delta(n)$ of the high-contribution points above.

The same last conclusion holds for any bounded-degree curve. For each nonlinear absolutely irreducible component use the fixed-opposite-vertex estimate in the [cone argument](../transversal-cones/README.md). Here the four lines are $ac,a'c,aa',bb'$, and $c,z$ are opposite vertices. With $c$ fixed, the row endpoints $a,b,a',b'$ and $c$ belong to the original capped set. The proof for a nonlinear component bounds the number of ordered pairs of row lifts whose difference direction is on it by $O_{d,\epsilon}(n^{3/2+\epsilon})$. It uses no membership of $z$ in the original marked set. Sum over $c$ and take $\epsilon<1/2$. Nonreal conjugate components contribute only $O_d(1)$ real intersection points by Bézout, each contributing $O(n^2)$ triples. Line components were handled above.

This gives a necessary condition for weighted rectangle extraction directly in terms of secants of the marked configuration. The unproved direction is a lower bound on repeated $z_{aa'}(c)$ from the fourth marks and fixed positive carrier density.

## Testing the fourth mark and the density hypothesis

**Two full pencils with a fourth mark on every carrier.** For $m\ge5$ take algebraically independent real coordinates $x_i,y_i$ indexed cyclically modulo $m$. Use horizontal and vertical anchors at infinity. The common neighbors are $c_i=(x_i,y_i)$. In row $i$ the two other marks occupy columns $i+1,i+2$. In column $i$ the two other marks occupy rows $i-1,i-2$. Thus each of the $3m$ finite marks lies on a selected four-point carrier of each pencil, and the role classes can be assigned by column minus row modulo $m$. A non-axis line has at most two finite marks, since the determinant for any triple in distinct rows and columns is a nonzero polynomial in independent variables. The line at infinity contains only the two anchors.

Even allowing either of the two other marks to act as $b$ on each carrier, the intersection points at infinity are the directions with slopes
$$
\frac{y_i-y_{i-l}}{x_{i+k}-x_i},\qquad k,l\in\{1,2\}.
$$
All $4m$ slopes are distinct. Equality of two rational functions in independent $x$'s and $y$'s would require proportional numerator forms and proportional denominator forms. Each unordered pair of indices at cyclic forward distance one or two has a unique such forward orientation for $m\ge5$. The denominator pair fixes $i,k$ and the numerator pair then fixes $l$. A projective return to a finite chart preserves every incidence and equality of intersection points. A generic choice of affine axes also gives the required distinct first coordinates on selected lines. This is a real complete $K_{2,m}$ anchor–neighbor graph with zero nondegenerate balanced rectangles for these anchors, including all choices of the fourth mark. Its $2m$ carriers fall short of the quadratic hypothesis.

**A quadratic triple family with zero balanced rectangles.** On the cubic $P(v)=(v,v^3)$ use anchor parameters $m+1,\ldots,2m$ and neighbor parameters $3m+1,\ldots,4m$. Every pair $a,x$ has splitter parameter $-a-x$ on its line. These at most $2m-1$ splitters form a third disjoint class. Indeed the three roots of the cubic minus this secant line sum to zero. All $m^2$ edges give distinct carriers. The first gain is $(a+2x)/(2a+x)$. The ratio for anchors $a,b$ is
$$
R(x)=\frac{(a+2x)(2b+x)}{(2a+x)(b+2x)}.
$$
After clearing denominators in $R(x)-R(y)$ the numerator is $6(a-b)(x-y)(xy-ab)$. Distinct anchors and neighbors make it nonzero since $xy>ab$. Thus the complete $m$-by-$m$ graph has zero balanced rectangles. Any compatible subfamily is a graph without a four-cycle. The inequality $\sum_x\binom{\deg(x)}2\le\binom m2$ and Cauchy–Schwarz bound its size by $m^{3/2}+m$. Here every carrier has three marked points. The example identifies exactly where omitting the fourth mark loses the uniform selection claim. [Exact rational checks of both families](check_gain_cycles.py)
