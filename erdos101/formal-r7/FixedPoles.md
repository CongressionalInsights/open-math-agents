# Two cases of fixed-cross-ratio sparsity

Let $W$ consist of $n$ distinct real planar points with at most four on any line. We use the projective completion of the plane. On each selected four-point line choose an ordering $(a,b,c,d)$ of the marks. Its marking involution is the projectivity interchanging $a,d$ and interchanging $b,c$. It exists because the simultaneous swap preserves the ordered cross-ratio, and a projectivity of a line is determined by three distinct images. Its square fixes all four marks and so is the identity. Call its fixed points the poles of this marking. These live on the carrier itself.

**One pole on a prescribed line.** Fix a projective line $J$ and a common ordered cross-ratio $r\notin\{0,1\}$. The number of selected carriers with a pole on $J$ is $o(n^2)$, uniformly in $J,r,W$. The conclusion also holds for a bounded number of choices of $J$. The exponent cannot be improved to $2-\varepsilon$ for any fixed $\varepsilon>0$, even for one choice of $J$ and one prescribed $r$ with a real-pole marking. [Lower-bound construction](PrescribedShapes.md)

At most four marks lie on $J$. Each is on at most $n-1$ carriers, as every carrier through it contains another mark and two points determine a line. Discard those carriers and marks. A projective change of coordinates sends $J$ to the line at infinity and sends all remaining marks to a finite set $X$ with the same line cap. On a selected carrier the marking involution fixes infinity, hence is affine. A nonidentity affine involution of a real line has the form $x\mapsto c_0-x$. In the affine coordinate putting the inner pair $b,c$ at $0,1$, the other marks are $s,1-s$. The cross-ratio equation in our convention becomes
$$s^2-2rs+r=0.$$
There are at most two choices of $s$, both different from $0,1$. For each such choice it suffices to bound the number of ordered pairs $(b,c)\in X^2$ for which $(1-s)b+sc\in X$.

Write $E(X)$ for the number of quadruples in $X^4$ with equal pair sums. For the two dilates $A=(1-s)X$ and $B=sX$, the number $T$ of pairs in question satisfies
$$
 T^2\le |X| E(A,B)\le |X|\sqrt{E(A)E(B)}=|X|E(X).
$$
The first inequality is Cauchy–Schwarz applied to $1_A*1_B$ on $X$. The second follows by applying it to the two difference multiplicities in $E(A,B)$. Both scalar maps are injective, so both preserve energy.

For completeness, the cap gives $E(X)=o(|X|^3)$ uniformly. Otherwise the Balog–Szemerédi–Gowers theorem yields, along an unbounded sequence, $Y\subseteq X$ with $|Y|\gg |X|$ and $|Y+Y|\le K|Y|$ for fixed $K$. The torsion-free Freiman theorem puts $Y$ in a proper generalized arithmetic progression of bounded rank and size at most $C|Y|$, with $C$ fixed. If the longest side has length $L$, there are $|P|/L$ fibers in that direction. Each is contained in an ordinary straight line, so each contains at most four members of $Y$. Thus $L\le 4C$, bounding $|P|$ and contradicting $|Y|\to\infty$. This proves the asserted uniform bound on $T$. [Tao and Vu, *Additive Combinatorics*](https://doi.org/10.1017/CBO9780511755149)

**Both poles on a prescribed nonsingular conic.** Fix a real nonsingular projective conic $C$. At most $n$ carriers have two distinct real poles on $C$ for their chosen marking, even if their cross-ratios vary.

Write $B$ for the symmetric bilinear form defining the conic in homogeneous coordinates. On a counted carrier let $u,v$ represent the two poles. Then $B(u,u)=B(v,v)=0$. The involution is diagonal in this basis. After rescaling its matrix its eigenvalues are $1,-1$, since its square is a scalar and it is nontrivial. Consequently a marked point $p=su+tv$ is paired with a point represented by $q=z(su-tv)$ for some $z\ne0$, with $s,t\ne0$. Expansion gives $B(p,q)=0$. For each $p$ the possible paired marks lie on the single polar line $B(p,\cdot)=0$, containing at most four marks. Each partner determines the carrier through $p$. There are at most $4n$ incidences of marks with counted carriers, and every carrier contributes four. This proves the bound. The Lean theorem verifies this argument for homogeneous vector representatives with the four-point hyperplane cap. [Lean proof](PolarCarriers.lean)

These two results leave the unrestricted fixed-cross-ratio case open. A positive-density counterexample would have to escape every bounded collection of pole lines. A fixed nonsingular conic can account for only linearly many carriers by containing both poles.
