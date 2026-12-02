# When do two marked row changes reverse?

Erdős #101 asks whether an $n$-point set in the real plane with at most four points on each line determines $o(n^2)$ four-point lines. Assume for this note that it determines at least $\delta n^2$ such lines, for fixed $\delta>0$. We prove that many choices of the root, the start and the end have linearly many pivots with **all four carriers needed to test either ordering**. Both orders reach the marked end exactly when two pivots exchange the same two lines through the root. A real example shows that even when every partner is eligible, the number of two-cycles can be zero. [Original statement](https://www.erdosproblems.com/101)

## Many pivots with both endpoint carriers

Color the marks independently into four disjoint roles $A,U,X,Y$. Keep lines with one of each. Some coloring retains at least $24\delta n^2/4^4$ original lines. Use the actual $X$-mark on every retained line. Any two of its marks determine the whole record. For a row $a\in A$, write $U_a,X_a$ for its columns and outputs. The root records give a bijection between these sets.

For a second row $s\ne a$, retain its records $(s,i,x)$ with both $i\in U_a$ and $x\in X_a$. Write $D_s,R_s$ for their sets of columns and outputs, and $h_{as}=|D_s|=|R_s|$. At a frame consisting of $a,u,d$, call $s$ eligible if $u\in D_s$ and $d\in R_s$. Its two carriers supply the actual output $p_s$ at $u$ and the actual column $v_s$ at $d$. The two root carriers at $p_s,v_s$ also exist.

**Density theorem.** For sufficiently large $n$, there are $\Omega_\delta(n)$ roots $a$, each with $\Omega_\delta(n)$ pinned partners $b$, such that $b$ is eligible at $\Omega_\delta(n^2)$ distinct frames $(u,d)$. Every counted frame is noncollinear with $a$ and has $\Omega_\delta(n)$ other eligible partners. The four lines needed for each candidate are original four-point lines.

To prove this, put the three projections of the records into the tripartite graph on $A,U,X$. Its designated triangles are edge-disjoint. Destroying all triangles would require deleting at least $24\delta n^2/4^4$ edges, so graph triangle removal supplies $\Omega_\delta(n^3)$ triangles. A triangle $(a,i,x)$ has a unique supplier $s$ of the pair $(i,x)$. The triangles with $s=a$ contribute at most $n^2$. The others count $\sum_{a,s\ne a} h_{as}$ exactly. Since $h_{as}\le n$, averaging gives $\Omega_\delta(n)$ roots with $\sum_s h_{as}\ge c n^2$ for a constant $c=c(\delta)>0$. [Graph removal lemma](https://doi.org/10.4007/annals.2011.174.1.17)

Fix such a root. A row contributes the full rectangle $D_s\times R_s$ of endpoint choices. If $S_{u,d}$ is the set of eligible rows, double counting and Cauchy–Schwarz give
$$
 \sum_{u,d}|S_{u,d}|=\sum_s h_{as}^2\ \ge\ c^2 n^3 .
$$
At most $n$ frames have $d$ on $au$, since the root record there has a unique $X$-mark. Discard them. In any other frame discard the at most one supplier of $(u,d)$ itself. All other candidates have $p_s\ne d$ and $v_s\ne u$. Together these exclusions cost at most $2n^2$ row occurrences. Dropping frames with fewer than $c^2n/4$ remaining rows costs at most $c^2n^3/4$ more. For large $n$, at least $c^2n^3/2$ row occurrences survive. A row occurs in at most $n^2$ frames. Another averaging gives the claimed linear number of pins, each present in quadratically many of the surviving frames. [Finite counting identities](MarkedCarrierReversal.lean)

## Exact test on the root pencil

Write $[a,i,j]$ for the projective determinant of three point representatives. On the lines through the root use the coordinate
$$
 f(t)=\frac{[a,u,t]}{[a,d,t]},\qquad F_s=f(p_s),\quad G_s=f(v_s).
$$
For the surviving candidates these are finite and nonzero. For example, the only root output in the direction of $ad$ is $d$, and the only root column in the direction of $au$ is $u$. The start pair $(u,x_{au})$ and the terminal pair consisting of $d$ and its own root column already belong to $a$, so no other row supplies either. The root carriers convert equality of directions into equality of the designated input and output on one actual record.

The order $(b,c)$ reaches $d$ exactly when $F_b=G_c$. The order $(c,b)$ reaches the same $d$ exactly when $F_c=G_b$. Each list $(F_s)$ and $(G_s)$ is injective by pair uniqueness. The two orders work precisely when $(G_b,F_b)$ and $(G_c,F_c)$ form a two-cycle. These two joins use the seven marked carriers including the initial root carrier. If three common columns on all three rows are needed, the two cross joins $(b,v_c)$ and $(c,v_b)$ require their own records.

Set $H_s=F_sG_s$. It specifies the unique projective involution $x\mapsto H_s/x$ that exchanges the two frame directions and sends $G_s$ to $F_s$. Rescaling the pencil coordinate by $k$ rescales every $H_s$ by $k^2$, so equality of these parameters is intrinsic. Given a forward join $F_b=G_c$, its reversal is equivalent to $H_b=H_c$. Equivalently, the invariant ratios $\rho_s=F_s/G_s$ satisfy $\rho_b\rho_c=1$. The cleared bracket identity is also valid prior to division. [Pencil identities](MarkedCarrierReversal.lean)

For an exact count within the eligible set let $B_H=\{G_s:H_s=H\}$, and write $I_H(x)=H/x$. The number of ordered reversed pairs with distinct pivots is
$$
 \sum_H \bigl|B_H\cap I_H(B_H)\bigr|
       - \#\{s:F_s=G_s\}.
$$
Indeed each member of the intersection selects a unique row and its reverse. A single class has at most two fixed directions over the reals. If a class occupies more than half the available root directions by $\epsilon n$, it supplies at least $2\epsilon n-2$ ordered reversed pairs at that frame. Across quadratically many such frames, averaging pins a partner with quadratically many true reversals. At fixed root, pin and input, the second pivot determines at most one end. This is a sufficient density condition. The preceding theorem supplies many eligible rows and leaves their intersection with their images to estimate. It uses $d\in X_a$. Paths to terminal marks outside that set can give further reversals.

## Two lines and the four-point cap

When the three columns are on one line and all compared outputs on another, choose projective coordinates with the supports $x=0,1$. The support intersection can be put at infinity while all participating marks stay finite. A clean grid has no marked pivot on either support or marked input or output at their intersection. Otherwise a designated carrier would coincide with a support or identify a column with an output. For pivot $(x_s,y_s)$ the projection is $g_s(v)=m_sv+t_s$, with $m_s=1-1/x_s$, $t_s=y_s/x_s$. For the two returns $g_a(v)=g_b(u)$, $g_a(w)=g_c(u)$, direct subtraction gives
$$
 m_a\bigl(g_c(v)-g_b(w)\bigr)
  =(m_c-m_a)(t_b-t_a)-(m_b-m_a)(t_c-t_a)
  =-\frac{[a,b,c]}{x_ax_bx_c}.
$$
The paths have the same endpoint exactly when the three pivots are collinear. In a fixed frame let $z=g_a^{-1}(d)$ and normalize with $f(j)=(j-u)/(j-z)$ on the input line. Then $H_s=f(h_s)$, where $h_s$ is the intersection of $as$ with the input support. Indeed the affine row map $g_a^{-1}g_s$ fixes $h_s$. If its slope is one the row map is a translation, $h_s=\infty$, and $H_s=1$. Thus equality of the involutions in this model can be checked directly on the pivot lines. [Lean algebra](MarkedCarrierReversal.lean)

This also gives a restriction on arbitrary clean grids under the original global cap. Their six lines form a three-by-three grid. The three disjoint triples $(a,b,c),(u,v,w),(p_b,p_c,d)$ are one partition into transversals, with $v,w$ the two return columns. The complementary partition is $(a,u,d),(b,v,p_c),(c,w,p_b)$. By Pappus, in either partition if two triples are collinear then the third is collinear. To see the incidence directly, take the first two triples as points on two supports. Each point of the third triple is an intersection of opposite joins. The displayed determinant is the coordinate proof of the same incidence.

For fixed $a,b$, collinearity of $a,b,c$ allows at most two further original pivots, giving at most $2n$ pairs $(u,c)$. If $a,u,d$ are collinear, at each $u$ there are at most two terminal marks $d$ on the root carrier. For a fixed forward first-return role, $b,u,d$ then determine $c$ by the root return and the terminal carrier. Allowing both first roles gives at most $4n$ pairs. Consequently **at most $6n$ pinned pairs can have a clean witness with two collinear transversals of the same partition**, even allowing both actual output choices. Any quadratic family would have to come predominantly from grids outside these two Pappus cases. This application is a written incidence argument.

## A positive-density real control with two pivot supports

Use $m\ge5$ pivots at heights $180,360,\ldots,N=180m$ on each of $x=-1,-3$. Take every integer input height in $[8N,80N]$ on $x=0$. On $x=1,2$ mark exactly the points reached from those pivots and inputs. Each chosen carrier has exactly four marks. A nonvertical line through pivot heights $A,B$ on the two different supports has input intercept $(3A-B)/2$, outside the input interval. Thus precisely the five support lines can have more than four marks. Each output ordinate is a multiple of $1/3$, positive and at most $240N$ on station two or $160N$ on station one. The total point count satisfies $n\le (1300\cdot180+3)m$, while the number of selected four-point lines is $2m(72N+1)$. Their density relative to $n^2$ has a fixed positive lower bound.

At station $k\in\{1,2\}$ the projection through pivot $(t,A)$ sends $u$ to
$$
 g_{k,t,A}(u)=(1-k/t)u+(k/t)A.
$$
For first stations $k,l$, set $v=g_{k,a}^{-1}g_{k,b}(u)$, $w=g_{l,a}^{-1}g_{l,c}(u)$. For terminal station $r$ compare $g_{r,c}(v)$ with $g_{r,b}(w)$. When the pivots occupy both supports, each of the six support assignments has eight station assignments. For four of the eight the coefficient of $u$ is zero and the constant is a nonzero multiple of the height difference of the two distinct pivots on the same support. For the other four write the difference as $L u+L_A A+L_B B+L_C C$. The maximum of $(|L_A|+|L_B|+|L_C|)/|L|$ over all these choices is six. Thus no equality is possible at any marked input. Both the coefficient enumeration and the real inequality for every branch can be replayed. [Exact computation](check_marked_carrier_reversal.py) · [Lean theorem](MarkedCarrierReversal.lean)

Every input divisible by 180 in $[24N,32N]$ has both returns in the table for every pivot and either first station. The coefficients in the returns have denominators dividing 180, the ratio of slopes lies in $[5/9,9/5]$, and the two height terms together have absolute value at most $3N$. There are $8m+1$ such starts. All nine anchor–column joins are available there. With all three pivots on one support, using station one throughout gives translations and the two orders agree at each start. Thus a pinned pair on opposite supports has **zero** reciprocal pairs even allowing all fourth choices, while any pair on the same support has at least $(m-2)(8m+1)$ reciprocal partner–start pairs for a single global choice. Requiring a terminal distinct from the starting root output costs at most one partner per same-support pin. Asymptotically half the ordered distinct pins are on opposite supports, and every row has the same linear degree.

Even the fixed frames in the density theorem can be tested. Use multiples of 180 with $24N\le u\le26N$ and $29N\le z\le31N$, with terminal $d=g_{1,a}(z)$. For every row, the start return and the inverse terminal column at station one are integers in the input table by the same bounds. For rows other than the root, their first output differs from $d$. Same-support first returns differ from $u$ by at most $N/2$, while opposite-support first returns have slope $2/3$ or $3/2$, placing them below $29N$ or above $31N$ even after the height correction. Every partner is therefore eligible. Split-support triples never reverse. On the same support, even a change of first station gives a terminal root coordinate differing from $u$ by at most $(2/3+1/2)N$. It cannot equal $z$. Every root has quadratically many fully eligible frames with zero reversals. For opposite-support pivots the line $as$ has a different input intercept at each height. The involution formula gives $m$ different parameters in this single chart. The same-support rows have one common involution and disjoint realized domain and image at these frames. These statements concern the intrinsic endpoint chart. They place no restriction on an independently chosen global metric.

## An unbounded spectrum with no five collinear

A second family keeps the global cap and fixes $a=(-1,0),u=(0,0),d=(1,2)$. For any rational $0<s<1$, take pivots of heights $s,-2-s$ on $x=-1$, columns of heights $-s/2,1+s/2$ on $x=0$ and intermediate outputs of heights $-s,2+s$ on $x=1$. The two paths reach $d$. In the one frame their ratios are $(s/(s+2))^2$ and its inverse. Distinct positive values of $s$ give distinct ratios, and all first ratios are less than one.

Take $m$ such gadgets with distinct parameters. A generic rational projectivity fixing the triangle $a,u,d$ separates each new gadget from the earlier ones. In the triangle's homogeneous coordinates the group acts by diagonal matrices. Every other core point is off all three sides and can move over the open set of points off those sides. For each new point avoid the finitely many old pair-lines. For each old point off the sides use the inverse action to avoid every new pair-line. This excludes all unintended mixed triples. Diagonal scaling can also avoid each previously used involution parameter, because it can rescale the pencil coordinate arbitrarily and its product by any nonzero rational square. These are finitely many proper algebraic exclusions in two nonzero rational parameters. The ratios themselves are projective invariants.

Each gadget then has six true three-mark carriers. Give each a private fourth, and complete the two cross joins with two private marks each. Complete the shared $au$ and $ad$ lines with two additional marks each, taking a genuine root output on the first and a genuine root column for $d$ on the second. Each added point can avoid all other current pair-lines. All nine joins required by each reversal are now original four-point lines. The resulting $16m+7$ marks have $8m+2$ selected lines, at least $2m$ distinct ratios and at least $m$ different involutions in one frame. Its selected line density tends to zero. This proves that even many exact reversals with the global cap do not by themselves bound the spectrum at the endpoint pair. [Rational incidence test](check_marked_carrier_reversal.py)

## Quartic and verification

On $P(t)=(t,t^4-100t^2)$, for root 1 and pivots 2 and 3 at input 4, the two degree-eight endpoint polynomials have resultant 11 modulo 101. Their endpoint sets are disjoint even over the complex numbers. The degree-16 branch of clean reversals gives a positive comparison. Exact gcd computations in its number field recover both complete paths. At all sixteen real embeddings the two computed ratios multiply to one, and none of the six grid transversals in either partition is collinear. The earlier fourth-mark check finds twelve of those embeddings with all nine real four-point anchor–column joins. [Exact checks](check_marked_carrier_reversal.py) · [Quartic reconstruction](https://github.com/CongressionalInsights/open-math-agents/blob/research/erdos101-marked-row-transitions/research/erdos101/quartic-fourth-marks/FourthMarksAndRowPaths.md)

The density theorem, the projective interpretation, both asymptotic constructions and the $6n$ application are written proofs. The Lean module covers the finite double count, moment and threshold bounds, the per-pivot reversal test and overlap bound, the bracket and involution identities, the two-support determinant, the spectral identity and the mixed-support exclusion for every real height in the specified interval. The unresolved implication is that arbitrary real four-point density forces quadratic pinned reversal mass or an alternative route to cubic concentration. [Lean file](MarkedCarrierReversal.lean) · [Kernel and axiom receipt](marked-carrier-reversal-verification.json)

The computation runs with `python3 -B check_marked_carrier_reversal.py` and SymPy. To replay the declarations, provide the pinned Formal Conjectures checkout with its Mathlib cache and an Open Math Agents checkout containing the audited inputs named in the receipt. Run the following from this directory with the pinned Lean toolchain on the path.

```sh
python3 -B audit_support.py --replay-only /path/to/formal-conjectures /path/to/open-math-agents /tmp/reversal-kernel.json MarkedCarrierReversal
```
