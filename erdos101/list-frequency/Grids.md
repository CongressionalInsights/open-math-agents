# Cross-ratios in a four-mark projective grid

Let $m\ge2$. Use disjoint sets of real projective marks $A,B,C,D$ with $|A|=|B|=m$. Assume the $m^2$ joining lines $A_iB_j$ are distinct, and each contains exactly one mark of $C$ and one mark of $D$, with all four slots distinct. Ignore unused marks. The no-five condition from Erdős 101 guarantees uniqueness of the two extra marks once the four classes and existence are given. Both extra sets have size at least $m$, since the $m$ different lines of any row meet that row's anchor. Write $|C|=m+s$, $|D|=m+t$.

**Global restriction.** For a fixed ordering of the four classes, either all grid lines have the same cross-ratio, or each ordered value occurs on at most $m(s+t)$ grid lines. For an unordered shape orbit the latter bound is $6m(s+t)$. This bound is informative when both extra sets are close to their minimum sizes.

**Fourth-mark restriction.** Suppose $s=0$. Let $Q$ be a fourth mark on $k$ of the grid lines.
* If $k=m$, all $m$ of those lines have the same ordered shape.
* If $0<k<m$, the ordered values on those $k$ lines are evaluations of a nonconstant rational function of degree $m-k$, up to a fixed fractional linear change of the value. Each ordered value occurs at most $m-k$ times.

In particular a rainbow square with $|C|=m$ requires $|D|\ge m+2$. If $|D|\le m+1$ and every fourth mark occurred at most $m-1$ times, there would be at most $(m+1)(m-1)<m^2$ incidences. A full fourth mark forces a repeated shape.

The constant-shape full-transversal case is Proposition 2.3 of Bogya, Korchmáros and Nagy. The rational-map estimate treats incomplete transversals. When the three minimum-size classes lie on an irreducible real cubic, it gives the stronger bound $7k\le 6m+6$ for each fourth mark. [Prior constant-shape theorem](https://arxiv.org/abs/1601.08009) · [Cubic interpolation proof](Cubic.md)

## Proof in the dual plane

Write $a_i,b_j,c_k,d_l$ for linear forms defining the lines dual to the four mark classes. The grid points are $Z_{ij}=\{a_i=b_j=0\}$. Put $F=\prod a_i$ and $G=\prod b_j$. Their $m^2$ intersections are simple. Any homogeneous polynomial $H$ of degree $m+u$, $u\ge0$, vanishing at the grid can be written
$$H=P F+Q G$$
with forms $P,Q$ of degree $u$ (the zero form is allowed). Here is a direct division argument. Restrict $H$ to the first row line. The binary form $G$ has $m$ distinct simple roots there, so its restriction divides that of $H$. Lift the quotient back to the plane, subtract the multiple of $G$, and divide by the row line. The residual polynomial vanishes at all grid points on the other rows. Repeat, using a zero quotient when the residual restriction has degree less than $m$. After all rows have been processed, collecting the multiples of $G$ gives the stated identity.

Apply this to $H=\prod c_k=P F+Q G$ and $J=\prod d_l=U F+V G$. At a grid point choose an affine chart. The independent differentials $dF,dG$ give a basis of its cotangent space. Each extra product has exactly one vanishing linear factor, so its differential gives the actual additional dual line direction. The four directions, represented by normal covectors, have coordinates
$$
 [1:0],\ [0:1],\ [P:Q],\ [U:V].
$$
All four cofactor evaluations are nonzero because the directions are distinct. Duality identifies the projectivity class of the primal four marks on their carrier with these four points of the dual pencil. One ordered bracket convention gives $QU/(VP)$. Every other consistent ordering differs by a fixed fractional linear transformation. Consequently a fixed shape value $v$ in this convention cuts out the grid points on $QU-vVP=0$. This is a form of degree $s+t$. If it is identically zero the shape is constant. Otherwise factor out the $a$ distinct row lines which divide it, once each. They contain $am$ grid points. Each other row contains at most $s+t-a$ more points, giving
$$am+(m-a)(s+t-a)\le m(s+t).$$
This proves the global statement, including grids on which the ratio is constant despite a nonzero form. [Lean bracket identity](ListFrequency.lean)

For the fourth-mark restriction, $P,Q$ for the third class are nonzero constants. Restrict $F,G$ to the dual line of the particular fourth mark. They are nonzero degree-$m$ binary forms. Their common roots are exactly the $k$ grid points on it, simple in each restriction there. Indeed a second row or column through the same point would repeat the joining line in the original grid. Remove the common factor $h$, writing $F|=hf$, $G|=hg$. The residual forms are coprime of degree $m-k$. Pick a parameter on this line with all relevant points finite. At a common root $z$, differentiation along the line gives $F'/G'=f(z)/g(z)$, with both values nonzero. In the basis $dF,dG$, the fourth-line normal has coefficient ratio $-F'/G'$ (second coefficient divided by first). Comparing it with the third-line normal $[P:Q]$ expresses the shape as a fixed fractional linear transformation of $f(z)/g(z)$. Coprime binary forms of positive equal degree give a nonconstant map of that degree. Each fiber is the zero set of a nonzero binary form of degree $m-k$, hence has at most that many points. When $k=m$ both residual forms are constants. [Lean derivative and fiber lemmas](ListFrequency.lean)

## Arbitrarily large rainbow squares with a fully reused third role

For each $m$ there is a real example with $|C|=m$ and all $m^2$ shape orbits distinct. Take points
$$P(w)=(1+w^2,\ w(1+w^2))$$
on $y^2=x^2(x-1)$. For three distinct finite parameters the points are collinear exactly when $w_1w_2+w_1w_3+w_2w_3=1$. This follows by substituting in a nonvertical line equation and comparing the quadratic pair-sum coefficient of the resulting monic cubic. A vertical line has at most two such parameters.

Take the first two parameter sets as the tangents of $\alpha+i\pi/m$ and $\beta+j\pi/m$. Take the third set as the tangents of $\pi/2-\alpha-\beta+k\pi/m$. Choose $\alpha,\beta$ outside the finite union of exceptional congruences modulo $\pi$ that cause a pole or coincidence. In slots $i,j,-i-j$ the angles sum to $\pi/2$ modulo $\pi$, so the three marks are collinear. No line has four of the base marks, by the cubic substitution. Every third mark is used exactly $m$ times, and all $m^2$ carriers are distinct.

Choose a fourth point on each grid line in turn. Exclude the intersections with all other lines spanned by the marks already placed. This also excludes every other grid line, since their first two anchors are already present. Exclude existing marks and all positions giving an earlier shape orbit. For three fixed distinct marks each specified ordered ratio excludes at most one position, and there are at most six values per orbit. Infinitely many real choices remain. The resulting cap is four. A generic change of affine coordinates makes every grid line oblique to the four designated frame directions if desired. This makes no claim about the rich-frame or density assumptions of H2. There are $m^2+3m$ marks in the example.

## A rational example reusing both extra roles

There is a rainbow $K_{4,4}$ on only **20 rational points**. Each of the four third marks lies on four selected lines, and each of the eight fourth marks lies on two. Every selected carrier has a distinct six-value orbit. No five of the 20 points are collinear.

Use $m=4$, $\tan\alpha=2$, $\tan\beta=5$ in the construction above. Number the 16 lines from 0 to 15 in row-major order. Use as fourth points the intersections of these pairs:
$$
 (0,5),\ (1,6),\ (2,7),\ (3,4),\ (8,13),\ (9,14),\ (10,15),\ (11,12).
$$
The integer homogeneous coordinates and all grid incidences are given in the Lean certificate. The kernel checks that every spanned line has at most four marks, all first coordinates in the chosen affine chart are distinct, the ratio orbits are pairwise distinct, and the two extra roles have the stated reuse. The Python check independently constructs the points and searches for a matching yielding the example. [Lean certificate](RainbowFixture.lean) · [Python construction](check_grid.py)

These examples exclude a prohibition on rainbow bicliques based solely on their size, even when one extra class is as small as possible. The fourth-mark restriction excludes rainbow grids at the tightest two pool sizes. Neither result establishes the density of two-mark capture across an arbitrary ambient family.
