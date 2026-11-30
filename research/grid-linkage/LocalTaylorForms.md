# The leading forms of the actual dual line product

Choose an affine chart in which all \(N\) marked points have different abscissas, so every marked carrier is nonvertical. For a set \(S\) of \(h\) original marks write
\[
 \ell_p(m,b)=b+mx_p-y_p,\quad F_S=\prod_{p\in S}\ell_p,\qquad
 J_s(m,b,u)=[z^s]F_S(m+z,b-uz).
\]
A dual node \((m,b)\) represents the original line \(y=mx+b\). If exactly \(s\) marks of \(S\) are on it, the first nonzero homogeneous Taylor form, evaluated at direction \((1,-u)\), is
\[
 J_s(m,b,u)=\prod_{q\in S\setminus e}\ell_q(m,b)\ \prod_{p\in S\cap e}(x_p-u).
\]
This follows by taking the linear term from every vanishing factor and the constant term from all the others. Each root is the position of an actual mark of that same line. Nodes with more than \(s\) selected marks have \(J_s\equiv0\) and give no such list. The normalized reciprocal sum at a pole \(T\) is \(\partial_u J_s(m,b,T)/J_s(m,b,T)\). [Lean coefficient identity](JetTrace.lean)

## Exact global degree, even after cancellation

For \(1\le s<h\), the dual degree of \(J_s\) is **exactly \(h-s\)**. The polynomial is squarefree, its coefficients in \(u\) have no common nonconstant dual factor, and none of its factors depends only on the physical point \((u,b+mu)\). Consequently the reduced denominator of the displayed reciprocal sum still has dual degree \(h-s\) at a generic pole. The equalities hold before imposing any finite set of rich nodes.

For the degree and content, take the leading binary form \(F_0=\prod_{p\in S}(b+mx_p)\). It is squarefree because the \(x_p\) differ. The order-\(s\) partial derivatives of \(F_0\), up to nonzero constants, are the top dual parts of the coefficients of \(J_s\), with zero derivatives allowed. They cannot all vanish, and have no common factor. Euler's homogeneous identity applied successively shows that a common factor would divide all first derivatives, which are relatively prime for a squarefree binary form in characteristic zero. Any common factor of the actual coefficients would give one of their top parts. This also proves the exact degree after substituting a generic \(u=T\).

In coordinates \(y=b+mu\) the jet is the \(s\)-th \(m\)-derivative, divided by \(s!\), of \(\prod_{p\in S}((x_p-u)m+y-y_p)\), with \(u,y\) held fixed. Its highest \(m\)-coefficient is a nonzero constant times \(\prod(x_p-u)\). An invariant factor depending only on \(u,y\) would therefore be divisible into this product, and would have a factor \(u-x_p\). But at \(u=x_p\) and generic \(y\ne y_p\) the original product has degree \(h-1\) in \(m\). Its \(s\)-th derivative is not zero. This rules out every such factor.

For generic real \(u,y\), all \(h\) roots of the original product in \(m\) are distinct and real: avoid the finitely many verticals and the lines through pairs of marks. Rolle's theorem repeatedly gives simple roots at each derivative order. Any repeated factor of the transported jet of positive \(m\)-degree would contradict this specialization; the preceding paragraph covers the remaining factors. Returning to \((m,b,u)\), squarefreeness and the content calculation give \(\gcd(J_s,\partial_u J_s)=1\). They remain relatively prime as dual polynomials over the rational function field in \(u\), also after extending its coefficient field (equivalently, the common zero set has no codimension-one component). Substituting a pole transcendental over the coordinate field makes this the generic specialization. This argument checks cancellation in the **ratio** as well as in the coefficient list.

## Budgets for choosing or factoring subproducts

An unrestricted Green input with fixed cap can be sampled at a fixed probability so that a positive fraction of its rich lines retain exactly three marks in \(S\). The analogous choice at probability \(1/2\) retains exactly two marks on a four-point line with probability \(3/8\). Both procedures produce a genuine bounded list of roots, but a sample of linear size has linear dual degree. Deterministically the number of distinct nodes containing at least \(s\ge2\) members of a sample is at most \(\binom h2/\binom s2\), since two marks determine their line. When \(h=o(N)\) and \(h\) tends to infinity this is \(o((h-s)N)\), already below the useful compression threshold. In particular each two-hit count here counts both marks on the same four-line.

Even choosing a factor retrospectively cannot isolate a curve hidden in the jet. Every divisor of a product of the nontrivial jets above has no physical-point factor. The carrier selector incidence bound gives at most \((2r+2)DN\) hits for a chosen divisor of position degree \(r\) and dual degree \(D\). For a bounded-arity menu the costs add. At \(h=s\) the jet is just the product of \(s\) constant position roots, and a zero-dual-degree lookup table with unboundedly many entries can list every pair. A budget for a menu must charge its size as well as its total dual degree. These statements concern subproducts and their factors; a different representative agreeing **only at the nodes** can have much smaller degree. [Selector incidence bound](CarrierSelectors.md)

The cusp gives just such a different representative. For three marked roots of \(u^3-mu-b=0\), the normalized reciprocal sum is \((3T^2-m)/(T^3-mT-b)\), of dual degree one, even when the unreduced arrangement has arbitrarily many dual lines. The cancellation does not take place by factoring the raw polynomial. In the 48-line four-point control, the exact jet has all four roots, while neither the four-root sum nor the sum for the two outer marks has an affine-over-affine fit at the tested exterior pole. The test uses one assigned pair per actual line. The next theorem treats all assignments at a generic pole. [Exact controls](check_jet_trace.py) · [Compression theorem](GenericPoleTrace.md)
