# What survives from quadratic interpolation at degree three and above?

Let \(n=|S|\). The pinned R1.H1 target requires a polynomial of degree bounded in terms of \(\tau\) that vanishes on at least \(c(\tau)n\) points of the designated \(T\). Every point of \(T\) is incident to at least \(\tau n\) original four-point lines, and \(|T|\ge\tau n\). The previous rank argument gives a particular \(U\subseteq T\), \(|U|\ge3\tau^2n/4\), for which the restriction to \(U\) of the carrier matrix kernel has dimension \(q_U\le48/\tau^2\). Here we identify exactly the additional matrix that enters when transferring that ceiling to polynomial evaluations of degree \(d\). [Upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/10221aac758ebc931c819f429de284ede9102d59/reductions/Erdos101.erdos_101.R1.lean#L29) · [Quadratic rank bound](DesignatedQuadraticRank.md)

## Transfer on the designated coordinates

Write \(M\) for the four-point divided-difference matrix and \(A=M_{S\setminus U}\) for its exterior columns. Write \(E_d(X)\) for evaluation of all \(b_d=\binom{d+2}{2}\) monomials of degree at most \(d\) on \(X\), \(P_d(U)=\operatorname{im} E_d(U)\), and \(K_U=(\ker M)|_U\). Two computable ranks suffice for the following test:
\[
 q_U=|U|-\operatorname{rank}M+\operatorname{rank}A,\qquad
 s_d(U)=\operatorname{rank}[A\mid M E_d(S)]-\operatorname{rank}A .
\]
On \(\mathbb R^U\), define \(R(v)=M_Uv\bmod\operatorname{im}A\). A function lies in \(\ker R\) exactly when it can be extended to a function in \(\ker M\), so \(\ker R=K_U\). On a polynomial the exterior evaluation contributes only a vector in \(\operatorname{im}A\). Consequently \(\dim R(P_d(U))=s_d(U)\). Rank-nullity gives
\[
 \dim P_d(U)=s_d(U)+\dim(P_d(U)\cap K_U)\ \le\ s_d(U)+q_U.
\]
In particular, **if \(s_d(U)+q_U<b_d\), some nonzero polynomial of degree at most \(d\) vanishes on all of \(U\)**. This is usable for R1.H1 if for every \(\tau\) one can choose \(d=d(\tau)\) and establish the strict inequality on a linear-size subset of the designated marks for all sufficiently large inputs. Density gives the ceiling on \(q_U\). A bound on \(s_d(U)\) with the required saving is additional.

There is an equivalent line-combination calculation. Coefficients \(a\) give relations supported on \(U\) precisely when \(a^\top A=0\). Requiring these same relations to annihilate degree \(d\) adds \(a^\top M E_d(S)=0\). This costs exactly \(s_d(U)\) dimensions of the space of supported **row vectors**, since the combinations already giving the zero row satisfy both equations. Discarding the exterior columns before performing this cancellation would give a different test.

## Cubics measure directions

Parametrize each carrier as \(p+t v\), with \(v\ne0\), using the same \(t\) in its divided-difference row. If \(F\) has degree at most three, that row applied to \(F|_S\) gives the coefficient of \(t^3\) in \(F(p+tv)\) by Lagrange interpolation. This is \(F_3(v)\), where \(F_3\) is its homogeneous cubic part. Thus \(ME_3(S)=[0\mid D]\) when the cubic monomials are ordered last, with row
\[
 D_\ell=(v_x^3,\ v_x^2v_y,\ v_xv_y^2,\ v_y^3).
\]
This formula includes vertical lines. Rescaling a parameter scales its rows in \(M\) and \(D\) together. Four distinct projective directions suffice for rank four because a nonzero binary cubic cannot vanish on four projective points. Under R1.H1 there are at least \(\tau^2 n^2/4\) carriers meeting \(T\), and at most \(n/4\) per direction. Hence the **global** direction matrix has full rank for \(n\) sufficiently large in terms of \(\tau\).

For those inputs set \(e_U=\dim(\operatorname{im}D\cap\operatorname{im}A)\). Then \(s_3(U)=4-e_U\). The sufficient cubic test becomes \(e_U>q_U-6\). It asks whether independent cubic direction profiles across the original lines can be reproduced by assigning values only at marks outside \(U\). In the favorable case \(q_U=6\) with \(\operatorname{rank}E_2(U)=6\), the test is exact: \(K_U=P_2(U)\subseteq P_3(U)\), so \(\operatorname{rank}E_3(U)=10-e_U\). One nonzero exterior match is then necessary and sufficient for cubic capture of all of \(U\).

## Two rational interpolation tests

**The cubic loss of four is sharp.** Take the ten intersections of the five lines \(y=i x+i^2\), \(i=1,\ldots,5\), as \(U=T\), and add \((0,-1)\) to \(S\). Distinct pair intersections are \((-(i+j),-ij)\). Each original line has four nodes. A different line can contain at most two nodes, since their index pairs must be disjoint. Adding the exterior mark creates no new four-point line. Each designated node has degree two, and at this finite size the density hypotheses hold at \(\tau=2/11\).

The quadratic evaluation rank on \(U\) is six. A quadratic vanishing at all nodes would contain all five lines by restriction. The carrier matrix has rank four. Its ten node columns satisfy \(ME_2(S)=0\), which bounds its rank by four, and \(ME_3(S)\) has rank four by the distinct directions. Thus \(K_U=P_2(U)\) and \(q_U=6\). Yet every function on these ten nodes is represented by a cubic. For node \(ij\), multiply the equations of the three lines other than \(i,j\). The product vanishes at every other node and is nonzero at \(ij\). In particular there is no cubic through all ten. The five directional rows do admit a cancelling combination, but the resulting **mark row itself is zero**. On designating only nine of the ten nodes, the remaining node supplies one exterior direction profile. Now \(q_U=6,\ e_U=1\), and the cubic evaluation rank is nine. This explicitly tests the role of the designated subset.

**A multi-line identity can reach degree four.** On a three-by-four Cartesian patch \(U=\{0,1,2,3\}\times\{0,1,2\}\), the three complete rows share their \(x\)-parameters and direction. Write \(m_j\) for the four-point row at \(y=j\). Then \(m_0-2m_1+m_2\) is a nonzero relation on all twelve marks that annihilates every polynomial of degree at most four. Terms of \(x\)-degree below three are killed row by row. The remaining terms have \(y\)-degree at most one, so their second difference vanishes. At degree five the monomial \(x^3y^2\) gives value two. With \(S=U\cup\{(7,23)\}\), the exact check finds two independent supported cubic relations and one supported quartic relation among the three rows. The patch yields a relation among point evaluations. To conclude that a polynomial vanishes on many designated points still requires enough independent relations there, as quantified by the rank test. Nothing in R1.H1 supplies these patches inside the designated set.

## Why taking products alone cannot supply the saving

Even with \(K_U=P_2(U)\), the span of products of \(k\) elements is exactly \(P_{2k}(U)\): every monomial of degree at most \(2k\) factors into \(k\) monomials of degree at most two, allowing constant factors. Its dimension need not grow more slowly than the full polynomial space. In the five-line example the products of two quadratics already have rank ten on ten nodes.

There is also an arbitrary-size obstruction to an argument using only this function-space dimension and multiplication. For any prescribed \(d\ge2\), take distinct positive rational \(t\) on \(y=t^{d+1},\,x=t\), and take the function space \(W=P_2(U)\). Substitution sends the \(b_d\) monomials to distinct powers \(t^{a+(d+1)b}\). By Descartes' rule of signs every nonzero polynomial using these powers has at most \(b_d-1\) positive roots. Thus for \(|U|\ge b_d\), \(W\) has dimension six and no degree-\(d\) polynomial contains even \(b_d\) points of \(U\). This example has no three collinear points by strict convexity. Its \(W\) is a model of the abstract restriction algebra, not a carrier kernel from a dense R1.H1 input. The five-line example tests the genuine carrier kernel at one size. Neither construction refutes the asymptotic target.

What remains is to save rank **after exterior elimination** for some bounded degree on a linear-size designated subset, or to obtain a curve by other means. The degree-three directional formula, the grid identity and the obstruction arguments above are paper proofs. One Lean lemma checks the general dimension inequality for a map applied to an evaluation subspace. The finite script checks the carrier lists and ranks with exact arithmetic. [Lean lemma](DesignatedDegreeTransfer.lean) · [Kernel audit](designated-degree-transfer-verification.json) · [Exact finite tests](check_designated_degree_transfer.py)
