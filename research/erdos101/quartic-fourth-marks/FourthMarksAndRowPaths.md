# What fourth marks imply for two row changes

Three fixed anchors can have arbitrarily many common neighbors on genuine real four-point lines while the two actual orders of row changes reach different marked endpoints at linearly many starts. This persists on a smooth real projective quartic and under every injective change of coordinate on the endpoint marks. There are also configurations with the same three-anchor incidence requirement and linearly many exactly commuting starts. Both examples have no five collinear. Their selected spoke families have linear size in the number of marks. The fixed positive density in Erdős #101 is a further assumption. [Original statement](https://lefttosolve.com/p/Erdos101.erdos_101) · [Exact checks](check_quartic_fourth_marks.py)

On an irreducible plane quartic, a clean six-line commuting configuration with fifteen distinct marks forces the three fourth marks in each direction onto a straight line. The two new lines meet on the quartic. For the graph and fixed anchors below, exactly twelve starting columns individually realize a clean commuting configuration with all nine anchor–column joins genuinely four-point. On a smooth quartic, more than **100** distinct clean starting columns for one anchor triple force the two orders to share an algebraic correspondence. A single starting column with disjoint sets of possible complex endpoints certifies the bound of 100. [Intrinsic proof and the fifteen-point test](SmoothQuarticEndpointBound.md)

## Which physical maps are being tested

Let $a$ be the root row, $b,c$ its partners, and $u$ a common column. Assign a physical output mark on each participating carrier. From the root output in column $u$, the changes $a\to b$ and $a\to c$ reach marks $p,q$. To apply the maps again, $p$ must actually be a root output in some column $v$, and $q$ a root output in some column $w$. The two candidate final marks are the output of $c$ in column $v$ and the output of $b$ in column $w$. The six required collinear triples are
$$
 (b,u,p),\ (a,p,v),\ (c,v,d),\qquad (c,u,q),\ (a,q,w),\ (b,w,e).
$$
A common endpoint means $d=e$ as points. Include the seventh carrier $(a,u)$ for the initial root output. All comparisons use original points and original lines. The fourth mark on each carrier belongs to the configuration. A *clean* equality has nine distinct points $a,b,c,u,v,w,p,q,d$ and six distinct carriers for the displayed triples. Bounds below count starting columns. For any fixed assignment of one record per carrier, different starting marks in the root row come from different columns.

## The quartic graph separates the two orders

Take $P(t)=(t,t^4-Lt^2)$. The determinant of the three affine points at $s,t,x$ factors, up to the order of differences, as
$$
 (t-s)(x-s)(x-t)\,Q_s(t,x),\qquad
 Q_s(t,x)=t^2+tx+x^2+s(t+x)+s^2-L.
$$
When the three distinct points are collinear the fourth intersection has parameter $-s-t-x$. The sum of the four abscissas is zero and the sum of their squares is $2L$. Given $s,t$, the two candidate companions are
$$
 f_s^\pm(t)=\frac{-s-t\pm\sqrt{4L-3s^2-2st-3t^2}}2 .
$$
Each selected line in the real examples below has four distinct real intersections. Every vertical line meets the graph once and every other line at most four times. [Lean chord and fourth-point identities](QuarticFourthMarks.lean)

For anchors $i,j,k$ define the endpoint polynomial
$$
 P_{ijk}(u,d)=\operatorname{Res}_v\!\left(
   \operatorname{Res}_x\big(Q_i(u,x),Q_j(x,v)\big),\,Q_k(v,d)\right).
$$
An actual three-line path in that order forces $P_{ijk}(u,d)=0$. Both possible companions at each step are included. The polynomial is monic of degree eight in $d$ and has total degree at most eight in $(u,d)$. One way to see this is to regard it as the product of $Q_k(v,d)$ over the four successive choices of $x,v$ with multiplicity. The first two monic quadratics give a monic quartic in $v$. Reducing that quartic modulo $v^2+(k+d)v+(k^2+kd+d^2-L)$ gives $hv+l$. Its norm is $l^2-(k+d)hl+(k^2+kd+d^2-L)h^2$. The reduction gives weights at most three for $h$ and four for $l$ when $u,d,i,j,k$ have weight one and $L$ weight two. This also bounds the degrees in the anchor parameters. The Lean module uses this norm computation and proves that the two-order resultant vanishes at each shared starting column. [Formal path elimination](QuarticFourthMarks.lean)

Set $L=100$ and $(a,b,c)=(1,2,3)$. At $u=4$ the two monic octics $P_{213}(4,d),P_{312}(4,d)$ are coprime. Their resultant is 11 modulo 101. Independently, a real polynomial Bézout combination of them is the nonzero integer $13248648208501213896000$. Lean verifies this identity, the failure of every branch choice at this base, and nonvanishing of the starting-column polynomial for the specified triple. Reduction modulo 101 here certifies an integer determinant in a real-plane example. [Kernel-checked certificate](QuarticFourthMarks.lean) · [Independent exact resultants](check_quartic_fourth_marks.py)

For arbitrary fixed anchors on this graph one can test the same two octics at one column $u_0$. If their resultant there is nonzero, the two bivariate endpoint equations are relatively prime over the complex numbers. A common component would have an equation monic in $d$ up to a nonzero scalar, since both full equations are monic over $\mathbb C[u]$. Its degree in $d$ would stay positive at $u_0$. Bézout now bounds the total number of distinct common pairs $(u,d)$ by 64. In particular all but $O(n^2)$ of the ordered anchor triples from any set of $n$ parameters pass the test at 4. Indeed the determinant in $(a,b,c)$ at 4 is a polynomial of degree at most 128, by the 16-row Sylvester determinant and the weight bound. Its value at $(1,2,3)$ is nonzero. The ordinary Cartesian-product root bound gives at most $128n^2$ exceptional triples. Scaling the abscissa and ordinate covers the monic depressed quartic graph with any fixed $L>0$.

The bound for the specified triple sharpens to **16** clean starting columns. Write $P=P_{213}$ and $P'=P_{312}$. Exact elimination gives $P'(u,d)=P(d,u)$, so for $d\ne u$ a common endpoint forces $H=(P-P')/(d-u)$ to vanish. The checker verifies over the rationals that
$$
 \operatorname{Res}_d(P,H)=K(u-1)^8(u^2+5u-81)^4 S_{16}(u)
$$
with $K\ne0$ and $S_{16}$ irreducible of degree 16. The first factor repeats the root anchor. The quadratic factor is $Q_2(3,u)$ and puts the two partner anchors on the same carrier with $u$. Clean paths exclude both.

**Exactly sixteen** starting columns on the full real graph realize clean six-line equalities. The degree-sixteen factor has sixteen simple real roots. Work in the number field $\mathbb Q[u]/(S_{16})$. The degree-one subresultant of $P,H$ gives the unique endpoint $d$ in this field. Dividing each path's two-step quartic by the last chord's quadratic gives a nonconstant linear remainder and recovers $v,w$. Subtracting the first two chord quadratics recovers $p,q$. Direct substitution verifies all six chord equations. The nine core parameters and their six genuine fourths are pairwise distinct. These identities and inequalities of field elements hold in every real embedding. Ordering the fourths by the two triples of carriers gives two collinear triples. Both residual lines meet the graph again at the same new parameter
$$
                        a+b+c+u+v+w+p+q+d .
$$
Each of the sixteen six-line configurations therefore extends to a real four-by-four grid on the curve. [Checked completion identity](QuarticFourthMarks.lean) · [Exact field and root certificates](check_quartic_fourth_marks.py)

Requiring the actual root input gives **thirteen** admissible starts. Requiring all three columns $u,v,w$ to be common four-point neighbors of all three anchors gives **twelve**. The three extra joins are $(a,u),(b,v),(c,w)$. The checker isolates all sixteen roots with rational endpoints and evaluates the signs of the three companion discriminants in each interval. At the three smallest roots the signs are $(-,+,+)$, at the next twelve they are $(+,+,+)$, and at the largest they are $(+,+,-)$. At positive discriminant the quadratic has two real roots distinct from the prescribed two marks. The checker also verifies that these new roots avoid the other core and fourth marks and that different extra joins have disjoint residual roots. These counts allow an independent choice of designated outputs at each start. [Exact sign and distinctness tests](check_quartic_fourth_marks.py)

## Both paths really exist

Use $u=4$, $p=f_2^+(u)$, $q=f_3^+(u)$, $v=f_1^+(p)$ and $w=f_1^+(q)$. Mark the three anchors, columns $u,v,w$, and both companion points for each of their nine joins. Positivity and the negative sign of the other companion show exactly that $f_1^+(v)=p$ and $f_1^+(w)=q$. Rational directed square-root enclosures separate the 22 distinct abscissas. The true endpoints satisfy
$$
 4.370548620070<f_3^+(v)<4.370548620072,\qquad
 4.370536337765<f_2^+(w)<4.370536337768.
$$
An injective chart preserves the inequality of these two marks. Consequently no chart can make the two specified partial maps commute on this witnessed pair of paths. [Exact real-root enclosures](check_quartic_fourth_marks.py)

All inequalities are strict, so the same construction works in an open interval of starting columns. The nonzero two-order resultant stays nonzero there. The designated functions and their compositions have finite fibers because each chord equation is monic quadratic in each moving argument. Choose any $m$ initial columns there, avoiding the finitely many earlier values at each stage. This gives $3m$ distinct common columns, at least $9m$ distinct full carriers, $O(m)$ marks, and $m$ fully witnessed failures at distinct marked starts. The sixteenth-degree bound is uniform in this selection.

## A split-nodal control with actual fourth marks

In the affine chart $[1:t:1/t-t^2]$ of the split-nodal cubic, a chord through the smooth parameters $s,u$ has third parameter $1/(su)$. For $(a,b,c)=(2,3,5)$ and $u=7$ the next columns are $v=bu/a$ and $w=cu/a$. Both routes end at the actual point of parameter $a/(bcu)=2/105$. The identity persists after any pruning for which all the required carriers and marks survive, including cuts in this intrinsic real parameter. [Lean identity](QuarticFourthMarks.lean)

Complete each of these nine triple lines with a distinct rational fourth mark. Choose it on its original line, off every other line already determined by two marks. Only finitely many positions are forbidden at each choice. The exact fixture ends with 21 rational marks, exactly nine four-point lines, and no five collinear. To obtain $m$ groups choose $u=7\cdot101^j$ for $1\le j\le m$. The three roles remain disjoint and the different selected carriers each have exactly one anchor and one column before completion. The same construction adds one fourth per selected line, keeping $m$ genuinely commuting starts among $O(m)$ marks. Thus a linear common neighborhood at three high-degree anchors with authentic fourth marks allows either local behavior. Quadratic density of carriers with extensive reuse of marks remains the missing global input. [Exact cubic and fourth-mark census](check_quartic_fourth_marks.py)

## How quadratic coverage on a cubic would finish the argument

Let $S$ be the original $n$-point set with no five collinear. Suppose that one irreducible plane cubic contains three distinct designated marks on each of $m$ distinct four-point lines of $S$. On every such original line the fourth mark belongs to $S\setminus C$, because the nonzero restriction of the cubic has degree at most three. A line with three distinct cubic marks also avoids any singular point of the cubic, since that point alone would use at least two intersection multiplicities. If the cubic was produced over $\mathbb C$, ten of its distinct real marks already make its complex conjugate coincide with it by Bézout, so it has a real equation. [Lean fourth-point exclusion](QuarticFourthMarks.lean)

The existing written estimate for three marked points on a cubic with another marked point outside it gives $m\le K n^{77/39}$ for an absolute $K$. It permits every one of the at most $n$ outsiders to recur on different original lines. If a construction supplies $m\ge\eta n^2$ for fixed $\eta>0$, this forces $n\le(K/\eta)^{39}$. Counting actual original lines, or bounding the multiplicity of records per line before applying this inequality, is essential. One tagged triple per original line gives multiplicity one. The estimate with two cubic points also suffices, with the weaker exponent $2-1/2306$. [Three-on-cubic estimate](https://github.com/CongressionalInsights/open-math-agents/blob/3dc54e4f9a5ae683ed5a18fbcd92d988af1ecb33/research/erdos101/fourth-point/README.md) · [Extension to singular and smooth irreducible cubics](https://github.com/CongressionalInsights/open-math-agents/blob/3dc54e4f9a5ae683ed5a18fbcd92d988af1ecb33/research/erdos101/fourth-point/CubicCorrespondence.md) · [Two-on-cubic estimate](https://github.com/CongressionalInsights/open-math-agents/blob/3dc54e4f9a5ae683ed5a18fbcd92d988af1ecb33/research/erdos101/two-curve-points/Cubic.md)
