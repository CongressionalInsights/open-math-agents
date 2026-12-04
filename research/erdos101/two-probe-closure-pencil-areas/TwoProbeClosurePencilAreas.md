# When two Green probes force the third, and what an Erdős witness can read from triangle areas

## Green 69. Two fixed probes on a linearly reused row

Let $n$ be the number of original real projective marks and $K$ the line cap. A row, column and output are ordered pairs $(P,P'),(Z,Z'),(b,b')$ from three disjoint matchings. A record has six distinct marks and the collinearities $P'Zb,PZ'b,PZb'$, with the first two lines distinct. Any two matched pairs determine at most one record. Fix a designated row and a set $B$ of at least $\beta n$ of its output pairs, each of global degree at least $\beta n$. Retain the records into $B$ on columns of degree at least $\kappa n$ **into $B$**, with $\kappa=\beta^2/2$. These are genuine records and at least $\kappa n^2$ survive.

At a pivot $(b,b')\in B$, send $bb'$ to infinity, $b$ to horizontal infinity and $b'$ to vertical infinity. A surviving record has $P=(x,y)$, $Z=(x,z)$, $P'=(u,z)$, $Z'=(v,y)$ with $y\ne z$. At most $K$ records use any one $x$. Set
$$
       W_t=(t-y)(t-z),\qquad V_t=(1,x,x^2,W_t,xW_t).
$$
On five distinct verticals the determinant of the five vectors has degree at most two in $t$, by subtracting $t^2$ times the first two columns from the last two. Choose any two distinct fixed probe heights. An affine change of height makes them $0,1$. A five-tuple is **regular at these probes** if every four of its five vectors are independent at each of $0,1$. [Previous five-ray criterion and linear-reuse hypothesis](../five-ray-probes-pinned-spectra/FiveRayProbesPinnedSpectra.md#green-69-a-five-ray-criterion-at-one-output-of-a-specified-row)

**Two conclusions.** Fix $\beta,K$ and let $n$ grow.

1. If at least $\alpha n^5$ ordered five-tuples at a pivot have zero determinants at both probes, then at least $c_{\alpha,\beta,K}n^5$ of those tuples have determinant identically zero. One irreducible cubic through $b,b'$ contains both measured marks on linearly many of the pivot's verticals and linearly many outputs of the designated row. Consequently the open abundance test for the dense mixed table can use just two fixed evaluations on the same tuple.
2. At any pivot, only $o_{\beta,K}(n^5)$ **regular** ordered tuples can pass both evaluations and fail a third. This estimate is uniform in the arrangement, the pivot, the two distinct probes and the third height. It concerns the very same five records. Without regularity the exceptional count can be $\Omega(n^5)$ in tables where every pair in every role has linear degree.

### Extracting a quartic from the same two probe fits

Any three vectors at distinct $x$ are independent by their first three coordinates. A dependent five-tuple therefore has a minimal dependent subset of size at least four. Removing any index of this subset leaves the same span as before removal. At the two probes together at least three indices are removable at both. For each choice of the four other records, fix a hyperplane containing their span at each probe. If $M$ is the greatest number of records satisfying one such pair of hyperplane equations at the pivot, and $m\le n$ is its retained degree, this gives $3N\le5Mm^4$ for the number $N$ of ordered five-tuples passing both probes. A positive quintic count supplies a single set of linearly many joint fits. For the second conclusion we will use the two hyperplanes determined by four specified records instead.

Suppose one pair of hyperplanes fits at least $\lambda n$ records. Their equations read $D_i(x)W_i=A_i(x)$ for $i=0,1$, with $\deg D_i\le1$ and $\deg A_i\le2$. Each $D_i$ is nonzero, since a nonzero quadratic cannot vanish on the linearly many distinct abscissas. Clearing denominators gives
$$
 \Psi(x,Y)=D_0D_1Y^2-(D_0D_1+A_0D_1-A_1D_0)Y+A_0D_1.
$$
This is a nonzero polynomial of total degree at most four. At every fitted record it equals $D_0D_1(Y-y)(Y-z)$ as a polynomial in $Y$ at that $x$. This includes any abscissa at which a fitted denominator vanishes.

The fitted columns are distinct at this pivot. Each carries at least $\kappa n$ records into the designated row's outputs. Apply the preceding output-curve theorem to their column primaries on $\Psi$, permuting the column role to output. It gives an irreducible cubic $C$ carrying all six endpoints of $\gg_{\lambda,\kappa,K} n^2$ records. At least a positive fraction of $n$ different fitted column primaries are on $C$, since one column costs at most $n$ records. Bézout forces $C$ to divide $\Psi$. There is at most one residual line. At this pivot it costs at most $2K$ fitted records to remove every one with a measured endpoint on that line, since both endpoint lists are injective. Thus both measured endpoints of all the other fitted records lie on $C$. The positive quadratic record count also puts linearly many different outputs in $B$ on $C$. [Output-curve theorem](../output-curves-middle-transfers/OutputCurvesMiddleTransfers.md#green-69-a-test-on-the-observed-points-in-each-row)

### Forcing the two infinity points onto this cubic

The degree of $C$ in $Y$ is at most two. It is exactly two, since linearly many distinct vertical fibres have two distinct roots and the irreducible cubic has no vertical component. Thus $C$ contains $b'$. Write
$$
 C(x,Y)=D(x)Y^2-S(x)Y+A(x),\qquad
 \deg D\le1,\quad\deg S\le2,\quad\deg A\le3.
$$
For each $i=0,1$ we have the polynomial identity $D_i(x)C(x,i)=D(x)A_i(x)$. It holds at linearly many different abscissas by the two finite roots and the probe fit, and the two sides have degree at most four.

If $\deg A=3$, both $C(x,0)$ and $C(x,1)$ have degree three. The identities then force both $D_i$ to be nonzero constants and $D$ to have degree one. At its root $x_0$ we obtain $C(x_0,0)=C(x_0,1)=0$. Since $C(x_0,Y)$ is at most linear in $Y$, it vanishes identically. This gives the forbidden vertical component. It follows that $\deg A\le2$, so $C$ also contains $b$. On each retained fibre with both measured marks on $C$, the two distinct roots give $D(x)W_t=C(x,t)$ for every $t$. This proves the first conclusion by taking five such distinct fibres. The implication in the other direction follows directly from the preceding five-ray criterion.

### Closing the same five records

In the preceding joint support put $R_i=C(x,i)/D(x)$. If $R_i$ is an affine polynomial, the polynomial identities give $A_i=D_iR_i$. Outside at most one abscissa every fitted record has $W_i=R_i(x)$. For affine $R_i$, both $W_i$ and $xW_i$ are linear combinations of $1,x,x^2$. In every fitted five-tuple on distinct verticals at least four vectors then have rank at most three at this probe. A joint support containing a regular five-tuple must have **both $R_i$ non-affine**.

A non-affine rational function of numerator degree at most two and denominator degree at most one is either an exact quadratic polynomial or has a genuine simple pole. In the first case its fitted denominator $D_i$ has to be constant. In the second it is a scalar multiple of the reduced denominator, and the fitted numerator is nonzero at its root. Thus at both probes every fitted record has exactly $W_i=R_i(x)$ and avoids any genuine pole. If $D(x)=0$ at a fitted record, both $C(x,0)$ and $C(x,1)$ would have to vanish there for both $R_i$ to be finite. That would give a vertical component again. Hence all fitted abscissas have $D(x)\ne0$. Both $W_t$ and $C(x,t)/D(x)$ are monic quadratics in $t$. Agreement at zero and one makes them identical on **every** fitted record in this support.

Now fix $\epsilon>0$ and four ordered distinct records that are independent at both probes. They determine the two hyperplanes uniquely. If at least $\epsilon n$ records complete them to a regular five-tuple passing both probes, the joint-support argument applies with $\lambda=\epsilon$ for all sufficiently large $n$. Every one of these completions then passes at every height. Otherwise fewer than $\epsilon n$ such completions are available. Summing over at most $n^4$ choices of the four gives the uniform little-$o$ bound. The remaining Green incidence problem is to obtain the positive quintic **two-probe** count from the original density assumption. [Original conjecture](https://lefttosolve.com/p/Green69.green_69/agent.txt)

### A positive density of false positives after linear trimming

Use the real split nodal cubic $Q(t)=[t:t^2:1-t^3]$, whose chord rule is $t_1t_2t_3=1$ on distinct smooth parameters. Write $[t]=(Q(t),Q(-t))$. For indices $-m\le i,j,k\le m$ take rows $[2\cdot5^i]$, outputs $[3\cdot5^j]$ and columns $[-5^{-k}/6]$. Select the records $k=i+j$. The three defining collinearities follow from the chord rule. The three roles are disjoint by their prime factors, and each pair has degree at least $m+1$. The designated row $i=0$ sees every output.

Use the pivot $[3]$. For any central-pivot record, $-pzb=1$ also implies $(-p)(-z)(-b)=1$. Thus the two primed marks share a second vertical and the four finite endpoints form a rectangle. In the central record $i=j=k=0$, let $c$ be the average of its two heights. Reflect the whole cubic across $Y=c$ by $R(x,Y)=(x,2c-Y)$, and exchange row and column roles in the reflected table. The reflection exchanges the two matched input pairs of the central rectangle. After exchanging roles, the designated row, the central column and the pivot coincide in the two blocks. The reflected designated row sees all its own outputs because the original $k=0$ column sees every $j$.

Here are the two probes used in this construction. The line at infinity in the pivot chart meets $C$ in the three distinct points $Q(3),Q(-3),Q(-1/9)$. In its equation $DY^2-SY+A$, the cubic leading form is $XY(aX+bY)$ with $ab\ne0$. Thus $D$ is genuinely linear and $S$ genuinely quadratic. The vertical tangent at $b'$ has finite residual point $Q(1/9)$ by the chord rule with multiplicity. Take $t_0$ equal to its height. At the root of $D$ the linear fibre has this unique root, since $b'$ is not a flex. The function $C(x,t_0)/D(x)$ is affine. At every $t\ne t_0$ it has a genuine simple pole. For example use the chart
$$
 Q\longmapsto [\det(Q,b',o):\det(b,Q,o):\det(b,b',Q)],\qquad o=[0:1:0],
$$
with the displayed representatives of the three points. This gives $t_0=-55/1008$ and $c=-167/3230$, which are distinct. Set the three probe heights to $t_0,c,2c-t_0$. A simultaneous affine change sends them to $0,1,2$.

On four distinct regular fibres of $C$ at a nonexceptional height, the functions $1,x,x^2,W_t$ have rank four. Multiplying by the pole denominator identifies their span with all polynomials of degree at most three, since the numerator of $W_t$ is nonzero at the pole. At $t_0$ all five vector coordinates span at most three dimensions on the whole original block. At $t=c$ both blocks give the same rational function, because reflection preserves $(c-y)(c-z)$. At $t=2c-t_0$ the two readings disagree whenever $y+z\ne2c$. That sum is $S(x)/D(x)$, so at most two abscissas are exceptional. In particular $C$ and $R(C)$ are distinct.

The two cubics have at most nine common points. Keep the six intended central endpoints and delete every other conflicting matched pair in the two blocks. This deletes only $O(1)$ pairs. Each deletion costs at most one incidence per remaining pair per block, by pair uniqueness. The designated row still sees all but $O(1)$ outputs of each block. Taking just its surviving outputs and the records into them leaves linear minimum degree in every role and $\Theta(m^2)$ records on $\Theta(m)$ marks. The union has line cap at most six. The prescribed sample rays come from these two dense retained blocks. Four distinct core rays of $C$ and a fifth core ray of $R(C)$ with a different abscissa and $y+z\ne2c$ give $\Omega(m^5)$ false positives. They pass at $t_0$ by the deficient four-vector rank and at $c$ by the common fit. The four original records determine a unique hyperplane at $2c-t_0$, and the reflected reading misses it.

For $m=5$ exact enumeration found 126 marks, line cap five, 181 genuine records and 21 designated outputs. Every role retained minimum degree six. At the central pivot 3,024 of the 11,424 five-ray sets passed probes zero and one after the affine change. Exactly 924 passed all three and 2,100 failed the third. All 462 two-probe successes that met the four-vector independence condition passed all three. The construction exhibits the necessity of the regularity hypothesis for the same-tuple estimate.

## Erdős 101. A cross-ratio in the pencil at the common column

Use a tagged family of genuine four-point lines on $n$ real points of line cap four. A partner $F$ contains $q_i,q_j,q_k,q_l$. For a shared column $v$ of role $j$, the genuine base $D=vq_k$ carries the role-$i$ mark $a$ outside $F$. The distinct genuine connector $q_la$ carries a role-$k$ mark $e$. The transferred reading $J_F(v)$ on $D$ is the coordinate of $D\cap q_i e$ with $a,q_k,v$ normalized to $0,\infty,1$. A comparison uses partners $F,G$ and the same $z=(v,u,u',E_k,E_l)$, with the successful mate triple and one common actual base from each of the two families as defined previously. In particular the center $v$ is known on both sides before choosing a normalization. [Change-of-base identity and the collection of weighted comparisons](../five-ray-probes-pinned-spectra/FiveRayProbesPinnedSpectra.md#a-prediction-bound-with-quadratic-reuse-of-actual-bases)

For original projective lifts put $[p,q]_v=\det(v,p,q)$. Abbreviate $I=q_i$, $K=q_k$, $L=q_l$ and $E=e$. The signed opposite products of four actual pencil directions are
$$
 A=[I,L]_v[E,K]_v,\qquad B=[I,K]_v[E,L]_v,\qquad C=[I,E]_v[L,K]_v .
$$
Then
$$
                   J_F(v)=A/B,\qquad A-B=C.
$$
Thus the comparison measures the cross-ratio of the four physical rays $vI,vE,vL,vK$ in the **same pencil at $v$**. In particular $J_F(v)=1$ precisely when $v,I,E$ are collinear. Here $A,B\ne0$ because the switch has three distinct genuine sides, with distinct assigned marks.

To verify the formula, take $v$ as horizontal infinity and affine coordinates $L=(0,0)$, $a=(0,1)$, $K=(1,1)$. Such a chart exists since $v$ is on $aK$, distinct from both, and $L$ is outside it. The other two marks have $I=(s,s)$, $E=(0,t)$ with $s,t\ne0,1$. The site $aK\cap IE$ is $[s(1-t):s-t:s-t]$ and the normalized coordinate on $aK$ is $X/(X-H)$ in homogeneous coordinates $[X:Y:H]$. Its value is $s(t-1)/((s-1)t)$, also when $s=t$ and the site is $v$. The pencil through $v$ reads off the heights $s,t,0,1$, giving exactly $A/B$. The second identity is the two-dimensional Plücker relation on four vectors in the quotient by $v$. Each of the three products changes by the same scalar under arbitrary rescalings of the five original representatives.

### A six-entry prediction from dyadic triangle areas

Here is a real geometric restriction under which the shared witness gives a short reference-specific list. For any fixed reference $(G,z)$ choose $\lambda>1$. Form the three positive numbers $(|A_G|,|B_G|,|C_G|)$ on the reference, first assuming $C_G\ne0$. Consider all test partners $F$ such that, **up to one common positive scale**, the three test products are the three corresponding reference products times independently chosen integer powers of $\lambda$. The exponents have no size bound. This condition uses the six triangles with apex $v$ and pairs of the four original marks as bases. For instance, it holds if each absolute triangle area changes by a power of $\lambda$ times a common factor and one positive factor per endpoint. The endpoint factors cancel when taking ratios of opposite products. The criterion also makes sense projectively and for marks at infinity, using the determinants above.

The list of possible signed values $J_F(v)$ has size at most
$$
                          6\lceil\log_\lambda 2\rceil .
$$
In particular, relative dyadic triangle areas ($\lambda=2$) permit at most **six readings**. To compute the list, take each possible largest absolute product on the test partner. It equals the sum of the other two, by the real Plücker relation. Normalize it to one. At least one of the remaining two ratios lies in $[1/2,1)$. For each of the two choices its admissible values belong to the reference ratio times $\lambda^{\mathbb Z}$, which has at most $\lceil\log_\lambda 2\rceil$ members in this interval. Subtract the selected value from one to recover the last ratio, checking it against its own prescribed progression. All three absolute products are now known up to scale. The sign of $J$ is fixed by the largest product. The ranges when $B,A,C$ is largest are respectively $0<J<1$, $J>1$ and $J<0$. A zero $C_G$ with the same zero pattern on the test gives the singleton $\{1\}$.

There is also an exact invariant over any subfield $k\subset\mathbb R$. If the two triples of absolute products differ up to common scale by factors in $k^\times$, and $J_G(v)\notin k$, then $J_F(v)=J_G(v)$. Indeed both $x=J_F/J_G$ and $y=(1-J_F)/(1-J_G)$ belong to $k^\times$, including their signs. The identity $J_G(x-y)=1-y$ implies $x=y=1$. For an irrational reference and rational relative area changes the reading is therefore fixed.

Apply the previous reference-list estimate with the identity calibration. In its positive-density collection of $\gg_\eta n^{11}$ shared-witness comparisons, at most $6H n^{11}/(L_n+1)$ satisfy the geometric restriction, where $H$ bounds $\lceil\log_\lambda 2\rceil$ for the choices made per reference and $L_n=\lfloor\exp(c_\eta(\log n)^{1/5})\rfloor$. A union of $b$ such classes per reference costs a factor $b$. This excludes a hypothetical dense family in which these area classes cover a positive fraction of that collection with $bH=o(L_n)$. It also quantifies what the four-point conjecture would still require. Arbitrary real area ratios at the shared witness can escape all these lists. [Earlier prediction estimate](../five-ray-probes-pinned-spectra/FiveRayProbesPinnedSpectra.md#a-prediction-bound-with-quadratic-reuse-of-actual-bases) · [Original Erdős conjecture](https://www.erdosproblems.com/101)

### Testing the same marked witnesses

Use the preceding rational three-partner construction with no payload and two magnitudes $3,4$. For each of 64 columns choose the same one mate in each bank and the same two independently chosen original bases across all three partners. The checker reconstructs every required four-point line. Both shared base families have 256 distinct lines. Among 1,588 marks the maximum line size is four, and exactly 923 lines have four marks.

All 192 switches gave the same value by the original two-connector product, the site on $D$ and the four-ray cross-ratio at $v$. Of the 384 ordered comparisons on these shared witnesses, 120 satisfied the dyadic triangle-area condition. In 24 of those 120 the test reading differed from the reference. At reference value $3$ the exact allowable signed list was $\{-3,3/4,3/2,3\}$. Thus even with the very same witness and dyadic area changes a rational reference need not determine a unique reading. [Underlying projected construction](../trimmed-rows-shared-spectra/TrimmedRowsSharedSpectra.md#the-role-marks-and-their-transfers)

The incidence arguments and asymptotic deductions above are written proofs. Eighteen Lean declarations cover the cleared quartic, extension of polynomial fits, forced cancellation, the pencil identities and the irrational-reference invariant. The six-entry dyadic bound is kernel-checked for every finite set of nondegenerate real readings with the specified area ratios. The exact checker also enumerates the genuine records and the five-ray determinants in the finite Green example. [Lean declarations](TwoProbeClosurePencilAreas.lean) · [Exact checker](check_two_probe_closure_pencil_areas.py) · [Kernel and example receipt](two-probe-closure-pencil-areas-verification.json)
