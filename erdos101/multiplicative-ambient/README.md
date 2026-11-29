# Four-point lines of a fixed cross-ratio with three multiplicatively restricted marks

Let $X$ consist of $n$ real planar points, with no five collinear. A carrier is a line containing four marks of $X$. Fix a real ordered cross-ratio $r$ other than $0,1$, an affine coordinate $x$, and a subgroup $G$ of the nonzero reals of finite multiplicative rank $h$. The rank is the dimension after tensoring the abelian group with the rationals.

**Theorem.** At most $n\exp(C(h+1))$ carriers of shape $r$ have at least three marks whose $x$-coordinates belong to $G$. The constant $C$ is absolute. The other coordinate of every mark and both coordinates of the fourth mark are unrestricted. The bound is linear for fixed $h$ and is $n^{1+o(1)}$ if $h=o(\log n)$.

**Combined with curve capture.** Let $D$ be a reduced complex projective plane curve of degree at most $d$. If all but $b$ marks lie in $D\cup\{p:x(p)\in G\}$, the total number of shape-$r$ carriers is at most
$$
 O_d(n^{4/3})+n\exp(C(h+1))+bn.
$$
Indeed, a carrier meeting an exceptional mark is one of at most $bn$ lines through such a mark and another mark. A carrier among the rest either has two marks on $D$ or has three with abscissas in $G$. Apply the two-mark theorem and the result below. This gives a subquadratic bound for fixed $d$, $h=o(\log n)$ and $b=o(n)$. The hypotheses of unrestricted Erdős 101 do not currently supply this covering. [Two-mark theorem](../formal-r7/TwoCurveMarks.md) · [Audit of its special cases](CurveAudit.md)

## The six-term equation

Use the R7 convention for $r$. On a nonvertical carrier, let the four marks have ordered abscissas $(a,b,c,d)$. Clearing the denominator gives
$$
 (d-c)(b-a)-r(d-a)(b-c)
 = A(ab+cd)+B(ac+bd)+C(ad+bc),\qquad (A,B,C)=(r,1-r,-1).
$$
All three coefficients are nonzero and $A+B+C=0$. Reordering the four slots permutes the three complementary edge pairings and their coefficients. A vertical carrier can be counted directly, since different vertical lines are disjoint. At most $n$ occur.

Each abscissa occurs at most four times in $X$. The carriers meeting $x=0$ number at most $4n$. A pair of marks with opposite nonzero abscissas determines a unique line. Each mark has at most four possible opposite partners, giving at most $2n$ such lines. On a remaining nonvertical carrier, the four abscissas are nonzero and have pairwise distinct absolute values.

Choose an anchor mark so the other three abscissas belong to $G$, ordering the quadruple with the anchor last. There are at most 24 choices of order to consider when translating the original equation. Fix the anchor point, its nonzero abscissa $d$, and an order of the original coefficients. All four abscissas now lie in $H=\langle G,d\rangle$, of rank at most $h+1$.

## Uniformly many patterns at one anchor

Partition the six nonzero terms of the equation into inclusion-minimal vanishing blocks by removing one such block at a time. Each block contains at least two terms. In each, select a representative edge and divide by its unweighted edge product. Write $v_i$ for the edge products, $c_i$ for their coefficients and $j$ for the representative. The other $m$ ratios $z_i=v_i/v_j$ belong to $H$, satisfy
$$
 \sum_{i\ne j}(-c_i/c_j)z_i=1,
$$
and no nonempty subsum vanishes. Here $1\le m\le5$. For $m=1$ the solution is unique. Otherwise apply the Evertse–Schlickewei–Schmidt theorem over the complex numbers to $H^m$, of rank at most $m(h+1)$. It bounds the number of possible normalized tuples by $\exp((6m)^{3m}(m(h+1)+1))$, independently of $r$, $d$ and the generators. This theorem also covers groups of finite rank that are not finitely generated. [Evertse, Schlickewei and Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

Record the blocks, their normalized edge products and the three coefficients. There are finitely many partitions and representatives of six indices. Recording this data for all 24 permutations still gives at most $K=\exp(C_0(h+1))$ signatures for the fixed anchor, with absolute $C_0$. The sign vector of the four abscissas adds a factor of at most 16.

## One signature and sign vector determine the four abscissas

Suppose $p,q$ have the same anchor, signature and signs. Write $w_i=q_i/p_i>0$. Within each block the products $w_iw_j$ for its edges are equal, since the two sets of edge products have the same normalized ratios. For every real function $f$, multiplying each term for edge $ij$ by $f(w_iw_j)$ therefore preserves the zero sum of each block.

Reorder the four slots so the multipliers are $u\le v\le w\le z$. Write the reordered abscissas of $p$ as $a,b,c,d$, and retain $A,B,C$ for the reordered coefficients. The anchor may now be in any slot. Use indicator functions of single product values.

* If $v<w$, the product $uv$ is strictly smaller than all the other edge products. Its equation is $Aab=0$, impossible. Hence $v=w$.
* If $u=v=w<z$, the low and high product equations give $S=Aab+Bac+Cbc=0$ and $T=Ca+Bb+Ac=0$, after dividing the high equation by $d$. Using $A+B+C=0$ gives $S+aT=C(a-b)(a-c)$. This contradicts distinctness. Reversal deals with $u<v=w=z$.
* If $u<v=w<z$, the low and high equations give $Ab+Bc=0$ and $Bb+Ac=0$. Addition yields $-C(b+c)=0$. The opposite pair has already been counted.

All four multipliers are equal. The common anchor makes one multiplier 1, so $p=q$. The opposite-pair exception is genuine. In the displayed R7 convention, $(a,b,-b,b^2/a)$ has ratio $1/2$ whenever the entries are distinct and nonzero. Fixing $b$ still allows $a$ to vary.

For a given anchor, a fixed signature and signs now determine the abscissa of a second mark. There are at most four choices of a point of $X$ at that abscissa. The anchor and that point determine the carrier. The regular carriers thus number at most $4\cdot16Kn$. Adding the vertical, zero and opposite-pair cases proves the theorem.

## A small-product-set corollary

The group hypothesis can be checked from a finite set of abscissas. Let $A$ be a nonempty finite set of nonzero real numbers with $|AA|\le L|A|$. The theorem applies to three abscissas in $A$ with a bound $n\exp(O(L))$.

To see the rank bound, let $B=\{|a|:a\in A\}$. Then $|BB|\le 2L|B|$. Choose $b_0\in B$ and put the logarithms of $B/b_0$ in rational vector coordinates with respect to a basis of their rational span. The resulting finite set $P$ contains zero, has affine dimension $s$ over the reals in these coordinates, and satisfies $|P+P|=|BB|$. The affine dimension equals the rational dimension because the coordinates are rational. Freiman's dimension bound is
$$
 |P+P|\ge(s+1)|P|-s(s+1)/2\ge(1+s/2)|P|.
$$
For the first inequality, triangulate the convex hull with all $|P|$ points as vertices. Starting with one $s$-simplex, traverse the connected dual graph of maximal simplices. Each newly encountered vertex is joined to at least $s$ previous vertices in the shared facet. This gives at least $s|P|-s(s+1)/2$ edges. Their midpoints and the original vertices are all distinct. Doubling these points gives the claimed sums. The singleton case is immediate. Hence $s\le4L-2$. Adjoining $b_0$ raises rank by at most one and adjoining signs adds only torsion.

## Verification and upstream scope

Lean checked the cleared equation, uniqueness for a fixed anchor and signature, and the bound $m\cdot16K|X|$ on actual regular R7 carriers from a signature cover of size $K$ per anchor and vertical fibers of size at most $m$. Lean also derives the vertical fiber bound from the no-five hypothesis and bounds the zero and opposite-pair carriers by $8|X|$ in total. All five declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The finite signature bound uses the published unit-equation theorem in the paper proof above. The combined estimate also uses the geometric two-mark paper proof. [Lean source](MultiplicativeAmbient.lean) · [Exact regression cases](check_cases.py)

The Lean file imports the R7 reduction in the Left to Solve environment, pinned to formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1). With the imported R7 modules built, run `lake env lean /absolute/path/to/MultiplicativeAmbient.lean` from that checkout. Run `python check_cases.py` with SymPy installed for the finite tests.

The unrestricted fixed-shape sparsity hypothesis and the extraction of a shape listed at two marks remain open. Upstream #66196 studies incidences on algebraic curve supports. The interpolation and design-matrix route in #64756 and #64762 and the common-neighbor counting in #62765 have different hypotheses. The multiplicative theorem here uses a restriction on three projected coordinates and allows their marks to lie anywhere in the plane. [#66196](https://github.com/lefttosolve2/open-math-agents/pull/66196) · [#64756](https://github.com/lefttosolve2/open-math-agents/pull/64756) · [#64762](https://github.com/lefttosolve2/open-math-agents/pull/64762) · [#62765](https://github.com/lefttosolve2/open-math-agents/pull/62765)
