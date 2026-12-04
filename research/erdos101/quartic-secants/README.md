# Secants of a quartic graph with small additive doubling

Let $X\subset\mathbb R$ have $n\ge2$ elements and $|X+X|\le K n$. Let $G=\{(a,f(a)):a\in X\}$, where $f$ is a real polynomial of degree four. For every $\varepsilon>0$ and every real **affine** point $q$, at most $C_{K,\varepsilon}n^\varepsilon$ distinct lines through $q$ contain two distinct points of $G$ different from $q$. The constant is uniform in the coefficients of $f$, the point $q$, and the values and spacings of $X$.

Consequently, in any real affine $N$-point set containing $G$, the number of four-point lines with **at least two** marks in $G$ is $O_{K,\varepsilon}(N n^\varepsilon)$. Each such line supplies a third mark $q$ distinct from two chosen graph marks. Sum the pinned bound over the $N$ possible marks. The same argument counts lines with three or more total marks and at least two in $G$. Additional marks may be anywhere. This gives $O_{K,\varepsilon}(n^{1+\varepsilon})$ for all triple secants of $G$ itself. An invertible affine image of the configuration inherits the bounds.

The integer-grid result of connoranderson uses a divisor bound depending on the coordinate diameter and pins one of four sampled quartic points. Here the hypothesis is on the sumset, the sampled coordinates can be incommensurable, and the estimate permits an arbitrary affine pin and only two sampled endpoints. Consecutive integers have doubling less than two. The integer-grid lower examples with more than a constant times $n$ lines show why a uniform linear global bound would fail even there. [Integer-grid theorem and lower examples](https://github.com/connoranderson/open-math-agents/tree/601448ae536bea7313c4b916ca7ff155811cc4f4/research/erdos-101/quartic-grid)

## Arithmetic input

The Freiman theorem of Green and Ruzsa puts $X$ in a proper generalized arithmetic progression of rank $r=O_K(1)$ and size $O_K(n)$. The additive group of the reals has trivial finite subgroups. Write the progression as $c_0+\sum_{i=1}^r h_i c_i$ with integer $0\le h_i<J_i$. Each side length is $O_K(n)$. [Green and Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198)

Any fixed finite list of polynomial expressions of bounded degree in a bounded number of inputs from this progression has all its values in **one** complex progression of bounded rank and maximum side length $O(n^{O(1)})$. The bounds depend on $K$, the number of expressions and their degrees. To see this, substitute the above formula for each input. Each monomial in the integer coordinates produces an integer between zero and a fixed power of $\max J_i$. Give each resulting coefficient its own generator. Include the constant terms as generators with coefficients zero or one and concatenate the lists. The progression can depend on all the polynomial coefficients, including $q$.

Chang's Proposition 3 and Remark 1 bound the number of ordered factorizations of a fixed nonzero complex number into two elements of a complex progression of rank $r$ and maximum side length $J$ by $O_{r,\eta}(\max(2,J)^\eta)$ for every $\eta>0$. This counts factor values and allows a nonproper progression. Its uniformity in the generators and target permits both to vary with the pin. Taking $\eta$ small enough in terms of the power of $n$ in the side-length bound gives $O_{K,d,\varepsilon}(n^\varepsilon)$ factorizations for the expressions below. [Chang, Proposition 3 and Remark 1](https://math.ucr.edu/~mcc/paper/110%20Factor.pdf#page=4)

## Pins off the graph, for any fixed polynomial degree

Write $q=(u,v)$ and assume $f(u)\ne v$. Let $a,b\in X$ be two distinct endpoints of a secant through $q$. Write $\ell(t)$ for its affine linear function. A vertical line cannot contain two different sampled abscissae. Polynomial interpolation gives
$$
 f(u)-v=(u-a)(u-b)H_f(a,b,u),\qquad
 H_f(a,b,u)=\sum_{j=2}^{d} f_j\!\!\sum_{i+k+l=j-2}a^i b^k u^l ,
$$
where $f_j$ is the coefficient of $t^j$ in $f$. Indeed $g_a(t)=(f(t)-f(a))/(t-a)$ is a polynomial, $g_a(b)$ is the secant slope, and $(g_a(u)-g_a(b))/(u-b)=H_f(a,b,u)$ as a polynomial identity. This also proves the formula when a coordinate is repeated by polynomial evaluation.

The two factor values $u-a$ and $(u-b)H_f(a,b,u)$ belong to a common progression of the kind above. Their product is the fixed nonzero number $f(u)-v$. The first factor recovers $a$, and $q$ and $(a,f(a))$ determine the physical line. Selecting one ordered pair of endpoints per line therefore injects these lines into Chang's factorization set. This proves the exterior estimate for every fixed degree $d\ge2$.

## Pins on the quartic

Scale the vertical coordinate to make $f(t)=t^4+A t^3+B t^2+C t+D$ monic. Let $q=(u,f(u))$ and choose distinct sampled $a,b$, both different from $u$, on a secant through $q$. The interpolation formula now gives
$$
 0=H_f(a,b,u)=a^2+ab+b^2+(A+u)(a+b)+u^2+Au+B.
$$
Write $x=3a+A+u$ and $y=3b+A+u$. Completing the square gives
$$
 x^2+xy+y^2 = T(u),\qquad
 T(u)=3(A+u)^2-9(u^2+Au+B).
$$
Since $a\ne b$, the left side is positive by $4(x^2+xy+y^2)=3(x+y)^2+(x-y)^2$. For a primitive complex cube root $\omega$, it factors as $(x-\omega y)(x-\omega^2 y)$. These are affine expressions in the two original sampled abscissae. Their ordered values determine $x,y$ since $\omega\ne\omega^2$, and hence determine the secant. Chang's bound at $T(u)\ne0$ proves the assertion. The point $q$ may have any real abscissa $u$, including one outside $X$.

## Examples and scope

* The set of $i+j\sqrt2$ for $0\le i,j<m$ has $n=m^2$ and $|X+X|=(2m-1)^2<4n$. For $m\ge2$ it lies in no affine copy of the integer lattice in $\mathbb R$.
* Without a doubling bound, a quartic can have linearly many triple or four-point secants through a single affine pin. On $f(x)=x^4-7x^2$, a line $y=t x$ for $0<t<1$ meets the graph at zero and one root of $x^3-7x-t$ in each of $(-3,-2),(-1,0),(2,3)$. Different $t$ have disjoint nonzero roots. Choosing $m$ such slopes gives $m$ four-point lines through the origin on $3m+1$ marks.
* Affineness of the pin is essential. On $y=x^4$ the pairs with abscissae $\{-j,j\}$ for $1\le j\le m$ give $m$ distinct horizontal secants, all incident to the same point at infinity, on a sample with bounded doubling.

In Erdős 101 an arbitrary configuration has no prescribed quartic or coordinate structure. To use this estimate against a hypothetical positive density of four-point lines, one would need to place two actual marks of a positive fraction of those lines in a sample of the stated kind, or control the remaining lines by another argument. [Exact problem statement](https://lefttosolve.com/p/Erdos101.erdos_101/agent.txt)

## Verification

The accompanying Lean module verifies polynomial interpolation for arbitrary degree, the exterior finite slope bound by a product fiber, the quartic norm, the interior finite slope bound by a norm fiber, and the injection of that fiber into a product fiber. The asymptotic estimate uses the two published theorems above in the written proof. The module imports Mathlib and can be checked with the project's pinned Lean 4.33.1 environment by running the following command from the formal-conjectures checkout. [Lean source](QuarticSecants.lean)

    lake env lean /absolute/path/to/QuarticSecants.lean

The independent kernel replay checked all ten theorems at formal-conjectures commit 9097e2f90e66. Their axiom dependencies are contained in propext, Classical.choice and Quot.sound. [Kernel receipt](kernel.json)
