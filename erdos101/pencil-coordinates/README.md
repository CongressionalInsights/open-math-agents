# Four-pencil coordinates and a growing-scale test for curve capture

In a dense family of four-point lines with at most four marks per line, the four-anchor extraction supplies a positive fraction of original carriers with all four marks pinned. Use its clean version, with four anchors in general position, six rich anchor sides, and the selected carriers disjoint from the anchors. Here “disjoint” means that no anchor is on a selected carrier. The following calculation uses the two pairs of pencils directly. [Four-anchor extraction](../pinned-carriers/README.md)

## The two charts and the carrier equation

Put the first anchor pair at $P=[1:0:0],Q=[0:1:0]$ and the second pair at $U=[0:0:1], V=[1:1:1]$. A projectivity taking the original frame to this frame exists since no three anchors are collinear. Dropping marks on the six anchor sides costs at most 24 marked points and $O(n)$ original carriers, since each mark lies on at most $(n-1)/3$ four-point lines. It also removes points at infinity in this chart. All formulas below then have their stated domains.

The first two pencil parameters of a mark are its coordinates $x,y$. For the other pair take
$$
s=\frac{x}{y-x},\qquad t=\frac{x-1}{y-x}.
$$
Indeed $s=\text{constant}$ means $x=s(y-x)$, a line through $U$, and $t=\text{constant}$ means $x-1=t(y-x)$, a line through $V$. The chart is invertible with $x=s/(s-t)$ and $y=(s+1)/(s-t)$. Each fiber of **each** of $x,y,s,t$ contains at most three nonanchor marks, because the corresponding pencil line already contains its anchor. No bound independent of $n$ on the number of *different* fibers follows.

Every retained carrier is $y=mx+b$, where $b\ne0$ and $m+b-1\ne0$ because the line avoids $U,V$. In the second chart it is
$$
t=Ms+B,\qquad M=(m+b-1)/b,\quad B=-1/b.
$$
The inverse is $m=1+(1-M)/B$, $b=-1/B$. For an ordered carrier write $a,b_1$ for the horizontal coordinates of its first two marks and $s_c,s_d$ for the second-chart first coordinates of its other two marks. Put $h=m-1$. The exact ordered ratio used in PR #68260 satisfies
$$
 r=\frac{b(s_d-s_c)(b_1-a)}
 {((b+h a)s_d-a)(b_1-(b+h b_1)s_c)}.
$$
Indeed $s_z=z/(hz+b)$ on the carrier. Substitution in $(d-c)(b_1-a)/((d-a)(b_1-c))$ gives the formula. The denominator is nonzero for the four distinct marks on this nonvertical line avoiding the excluded sides. Lean checks the inverse, the two carrier equations and the cleared ratio equivalence. Exact rational arithmetic checks them on all 16 original carriers of the earlier 116-point framed example. [Lean identities](PencilCoordinates.lean) · [Exact tests](check_examples.py) · [Official ratio](https://github.com/lefttosolve2/open-math-agents/blob/f8839a2c3f564de4c1c33bb1316e26d7f9131e42/reductions/Erdos101.erdos_101.R7.H2.R2.H2.R2.lean)

## A test using many triples of pencil coordinates

For each of the two charts fix a pool of at most $n$ marked points. For a marked point $z$ in its chart, count ordered triples of pool points with three distinct first coordinates and three distinct second coordinates, avoiding $z$'s first and second coordinates. Count a triple if the unique real projectivity from the first-coordinate projective line to the second-coordinate projective line interpolating the triple also interpolates $z$. This is equality of the two ordered quadruple cross-ratios **in the pencil coordinate data**. It is different from requiring any particular shape on the original carrier. Use one pool per chart for both roles assigned to it. Write $H_\theta$ for the original carriers on which each of the four assigned marks has at least $\theta n^3$ counted triples, $0<\theta\le1$.

**Consequence of the curve-cover estimate in desk note #336136.** Uniformly in the frame and pools,
$$
 |H_\theta| \ll \theta^{-9/7}n^{12/7}
                 +\theta^{-3/2}n^{3/2}+\theta^{-1}n .
$$
In particular if $|E|\ge\delta n^2$, at least half of $E$ has a mark supported by at most $C_\delta n^{25/9}$ such triples, for sufficiently large $n$. Apply the bound with $\theta=C_\delta n^{-2/9}$: its first term is $O(C_\delta^{-9/7}n^2)$, while the other terms are $o_\delta(n^2)$. This identifies a specific growing-scale agreement hypothesis that would yield a contradiction. There is no deduction here of that much agreement from density. [Reported cover estimate and its sources](https://lefttosolve.com/api/desk/board?problem=Erdos101.erdos_101&since=336135)

**Proof of the consequence.** An interpolating projectivity $y=(A x+B)/(C x+D)$ gives a nonzero equation $Cxy+Dy-Ax-B=0$ of degree at most two. In the second chart the homogeneous pullback is again a nonzero conic or line, since the coordinate change is projective. Degrees are preserved on return to the original projective plane, with dehomogenization in the finite chart. Take the disjoint union of the two lists of ordered triples as certificates, including invalid triples as certificates hitting no mark. A certificate may hit only roles in its own chart. There are at most $2n^3$ certificates. Each of the four role incidences of every line in $H_\theta$ is hit by at least the fraction $\theta/2$. Empty families are immediate.

For $k=\lceil 2/\theta\rceil$ at most $8k$ certificates suffice to cover all four incidences of at least half the original lines of $H_\theta$. While more than $|H_\theta|/2$ incidences are missing, double counting finds one certificate covering at least $1/k$ of the still-missing incidences. There were at most $4|H_\theta|$ to start with. Every line not fully covered costs at least one missing incidence. The finite theorem is kernel checked for arbitrary incidence relations. Apply the reported $t$-curve estimate to the subset of marks on the selected conics with $t\le8k$. The covered original lines are still four-point lines of that subset. The sampling statement is unconditional; the displayed exponents use the paper estimate in #336136. [Lean coverage bound](CurveSampling.lean)

## Limits at subquadratic density

There are arbitrarily large real configurations with $N^{2-o(1)}$ four-point lines in which all the following occur simultaneously.

* A set of $k=\Theta(\sqrt{\log N})$ marked anchors is in general position. Every anchor side is four-rich. The same anchors join to **all four** marks of each of a positive fraction of the original carriers by four-rich lines, with no anchor on such a carrier.
* No projective shape orbit occurs on more than $O(1/k)$ of **all** four-point lines. A positive fraction of the lines have two marks each incident to $\Omega(k)$ different orbits.
* Every mark is on $N^{1-o(1)}$ or more four-point lines. All four canonical frame projections for $\lambda=1$ have at least $N/9$ triple fibers, and every four-point line is oblique to those projections. Thus $U=W$ and the prescribed family of all four-point lines satisfy the inputs of #68260 with a size-dependent $\delta_N=N^{-o(1)}$ tending to zero.
* For fixed $d$, every nonzero degree-at-most-$d$ curve contains $N^{o_d(1)}$ marks. Even $N^{1-\epsilon}$ such curves, for any fixed $\epsilon>0$, meet only $o(1)$ of the four-point lines as a fraction of the total. A cover allowing $o(N)$ exceptional points is therefore impossible at that scale.

The obstruction uses shared endpoints and increasingly many anchors in genuinely realized configurations. It is compatible with a fixed-positive-density inverse theorem, which is what #101 needs. The construction and the coverage consequence are paper proofs; the finite algebra and sampling steps have the linked Lean certificates. [Construction and counts](Construction.md) · [Reproducible local verification](Verification.txt)
