# How many original four-point lines can survive relocation?

Let $R(m,q)$ be the largest number of designated four-point lines from the three-cycle construction that can survive an injective relocation with at most four marks on any real line. A surviving line keeps all four of its original point names. Uniformly in $0\le q\le m/8$ we have, for some absolute constant $C$ and all sufficiently large $m$,
$$
 m^2\exp(-C\sqrt{\log m})\ \le\ R(m,q)\ =\ o(m^2).
$$
Indeed the upper bound is also $o(n^2)$ when $n$ counts only the retained marks, uniformly over the original table sizes. The lower construction already works in just the $\lambda=2$ class. Thus no fixed power saving $R(m,q)=O(m^{2-\varepsilon})$ is possible. Solymosi and Stojaković established this near-quadratic lower-bound scale for general cap-four configurations. Here the digit encoding makes the lines keep the names of the specific original table. [Solymosi–Stojaković](https://arxiv.org/abs/1107.0327) · [The original family and the two-strip obstruction](RailCapAndRebase.md)

## Uniform upper bound in the retained number of marks

Suppose a configuration with $n$ retained marks preserves at least $\delta n^2$ records. Some pivot class $\lambda$ accounts for at least $\delta n^2/4$. On this class write $t=\tau$, $s=\lambda u$, and $\theta=(6\lambda-1)/(6\lambda)$. The two station labels are
$$
                X/3=t+s,\qquad Y/6=t+\theta s .
$$
Row labels, column labels and the values of each station separately are injective on their respective named points. The input sets have size at most $n$, and the restricted first sum has at most $n$ values.

For completeness these conditions force an occupied arithmetic square of any fixed side in the $(t,s)$ index table. Write $A,B$ for the row and column labels and $E$ for the retained edge set, with $|E|\ge\eta n^2$ and $\eta=\delta/4$. Keep rows of degree at least $\eta n/2$ to retain at least $\eta n^2/2$ edges. If $A_0$ is this row set, Cauchy–Schwarz on at most $n$ restricted sums gives $E_+(A_0,B)\gg_\eta n^3$ for the usual additive energy. Cauchy–Schwarz on the difference counts and $E_+(B,B)\le n^3$ give $E_+(A_0,A_0)\gg_\eta n^3$. Balog–Szemerédi–Gowers gives a subset $A'\subset A_0$ of size $\gg_\eta n$ and bounded doubling. Each of its rows still has its original degree. Keep columns with at least $\eta |A'|/4$ neighbors in $A'$. At least $\eta |A'|n/4$ edges remain. One sum $z$ occurs at $\gg_\eta n$ different such columns, since there are at most $n$ values and one possible row per column for a fixed sum. Each of those columns lies in $z-A'$ and has degree $\gg_\eta n$ into $A'$. Thus $\gg_\eta n^2$ edges lie in $A'\times(z-A')$. [Earlier restricted-sum extraction](https://github.com/CongressionalInsights/open-math-agents/blob/29b9c42443e5c326910f8a18850fd457fa07642d/research/erdos101/marked-row-transitions/CubicConsequence.md)

Freiman's theorem puts $A'$ in a proper generalized progression of bounded rank and size $O_\eta(n)$, since the ambient additive group is torsion free. Its longest side $L$ tends to infinity with $n$. Partition that progression and its reflection about $z/2$ into length-$L$ progressions along that side, oriented with the same step. The products contain $\gg_\eta n^2$ edges in $O_\eta(n^2)$ index cells. Tile each product by squares of a fixed side $H$. Boundary strips cost $O_\eta(Hn^2/L)$ cells. For $n$ sufficiently large some tile has density bounded below in terms of $\eta$. Choose $H=H(\eta)$ large enough for multidimensional Szemerédi to supply a fully occupied arithmetic square of side 89 in such a tile. The row and column score steps in that square are the same nonzero real number $d$. [Green–Ruzsa on Freiman's theorem](https://doi.org/10.1112/jlms/jdl021) · [Furstenberg–Katznelson](https://doi.org/10.1007/BF02790016)

In the four classes, $\theta=a/b$ in lowest positive terms is $5/6,2/3,11/12,7/6$. Starting at the lower-index corner of the square, use nine rows at step $ad$. In the first strip use five columns at step $ad$, and in the second use five at step $bd$. All indices are between 0 and 88. The first output in the first strip and the second output in the other each depend only on the sum of the local indices. These are precisely the two nine-by-five strips whose ten common marks force an impossible four-mark secant of an irreducible cubic. The bound is independent of $m$ and $q$. The same argument applies to any fixed positive rational $\theta$ with disjoint physical roles and these two score equations, on taking a square of side $1+\max(8a,4a,4b)$. [Finite obstruction](RailCapAndRebase.md)

## A cap-four realization keeping many of the original names

Fix $d,L\ge2$, put $K=24L$ and suppose $K^d\le m$. For digit vectors $R,U\in\{0,\dots,L-1\}^d$ let $r,u$ be their nonnegative base-$K$ encodings. Take the actual pivot of class $\lambda=2$ at $\tau=\tau_0+2r$, where $\tau_0=4(1000m)+2$. Its class index is $r+1\le m$. The integer input $u<m$ belongs to the original interval about zero. Subtracting the common station constants, the original output names have integer values $6r+6u$ and $12r+11u$. All their digit sums are below $K$. In particular two records share a station name exactly when the corresponding output digit vectors agree.

There are at most $(d(L-1)^2+1)^3$ possible integer triples
$$
          \bigl(\lVert R\rVert^2,\ \lVert U\rVert^2,\ R\cdot U\bigr).
$$
Keep all pairs in a largest class. It contains at least $L^{2d}/(d(L-1)^2+1)^3$ distinct original records. The three numbers fix the squared norm of every vector $aR+bU$ for fixed $a,b$.

Assign the following integer coordinates in $\mathbb R^{d+1}$ to the retained point names, with the horizontal coordinate first.

| Role | Lifted point |
|---|---|
| Original pivot | $(-1,-6R)$ |
| Input | $(0,5U)$ |
| First output | $(5,30R+30U)$ |
| Second output | $(10,60R+55U)$ |

The horizontal coordinate distinguishes roles. The base-$K$ identity makes the assignment well defined and injective within each role. The four vector heights of any record are values of $5U+x(6R+5U)$ at its four horizontal coordinates, so the line is preserved. In each of the four supporting hyperplanes all retained heights lie on a single Euclidean sphere. A line contained in one such hyperplane meets its sphere in at most two points. Every other line carrying two marks at different horizontal coordinates meets each of the four hyperplanes at most once. This proves the cap in the lifted space.

A generic linear projection to $\mathbb R^2$ preserves all pair distinctions and all noncollinear triples of this finite set. One may also use the following explicit integer projection. Put $T=2(121L)^2+2$ and send $v=(v_0,\ldots,v_d)$ to
$$
     \left(\sum_i v_i T^i,\ \sum_i v_i T^{(d+1)i}\right).
$$
Coordinate differences between lifted points have absolute value at most $121L$. For two independent differences $v,w$ the projected area is a polynomial in $T$ with coefficient $v_iw_j-w_iv_j$ at exponent $i+(d+1)j$. These exponents are distinct for all ordered pairs of indices. Some coefficient is nonzero, and their absolute values are at most $2(121L)^2$. At the chosen $T$, the leading nonzero term dominates all lower terms by the geometric-series bound. The same argument on the first projection coordinate separates distinct points. Hence no new collinear triple appears. The four marks of each original record remain on their own line. Any unused names can be placed successively outside all lines through pairs of existing marks if a relocation of the entire name set is desired.

Finally take $d=\lfloor\sqrt{\log m}\rfloor$, $L=\lfloor m^{1/d}/24\rfloor$. For large $m$ we have $L\ge m^{1/d}/48$ and $K^d\le m$. Thus $L^{2d}\ge m^2/48^{2d}$ and the logarithm of the Gram-class denominator is $O(\sqrt{\log m})$. This proves the stated lower bound. It uses actual four-point records and all identifications between their named endpoints. The survival fraction still tends to zero.

With $d=4,L=3$, the exact checker takes the Gram class $(5,5,2)$. It verifies 48 distinct original four-point lines on 96 relocated marks and takes the maximum over every line through two of the resulting rational points. The maximum is four. Three additional kernel-replayed lemmas verify the Gram identity, the four heights and the sphere-line bound. The additive extraction, projection and asymptotic estimates are written proofs. [Fixture](check_digit_relocation.py) · [Lean](DigitRelocation.lean) · [Verification receipt](digit-relocation-verification.json)
