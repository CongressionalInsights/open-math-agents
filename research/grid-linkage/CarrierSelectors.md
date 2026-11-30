# How complicated must a rule selecting an original mark be?

Work in affine coordinates in which the finitely many counted carriers are nonvertical. Write an actual carrier as \(y=mx+b\). A proposed mark position on it is specified by its abscissa \(u\). This uses ordinary point–line duality; the original marks can be arbitrary and no parametrization of them is assumed.

Consider any nonzero real polynomial \(\Phi(m,b,u)\) of total degree at most \(D\) in \((m,b)\) and of degree at most \(r\) in \(u\). Degrees are bounds in the two blocks separately. A line is served when \(\Phi(m,b,u)=0\) at a specified original mark \((u,mu+b)\) on it. The rule and its coefficients may be chosen after the entire configuration is known. We even count hits where all its coefficients in \(u\) vanish at the carrier. A rationally single-valued selector is the case \(r=1\) after clearing denominators.

**Incidence bound.** There is a fixed real plane polynomial \(G(x,y)\ne0\), of degree at most \(r\), with the following property. In any set of \(N\) distinct marks, at most
\[
                         (2r+2)DN
\]
distinct served carriers with at least two marks have a served mark outside \(G=0\). One can take \(G=1\) if there is no factor of \(\Phi\) depending only on the physical point. This is uniform in \(D\), including degrees growing with \(N\).

## Factor the rule in the incidence coordinates

Take the distinct irreducible factors \(f\) over \(\mathbb R\). Write \(d,s\) for the respective block degrees of a factor. Follow a fixed primal mark \((x,y)\) along its dual line \((m,b)=(m,y-mx)\), with \(u=x\). The derivative along that line is
\[
                       Lf=\partial_m f-u\,\partial_b f .
\]
If \(Lf=0\) identically, make the polynomial change of variables \(y=b+mu\). The transported polynomial \(f(m,y-mu,u)\) has zero derivative in \(m\), hence in characteristic zero is a polynomial \(g(u,y)\) alone. Conversely \(g(u,b+mu)\) has zero derivative. The total degree of \(g\) is exactly the \(u\)-degree of \(g(u,b+mu)\), since its top homogeneous part evaluated at \((1,m)\) is a nonzero polynomial in \(m\). Take \(G\) to be the product of these \(g\)'s. Their degrees sum to at most \(r\). [Lean transport lemma](WitnessElimination.lean)

For a noninvariant irreducible factor with \(s>0\), \(Lf\ne0\) has dual degree at most \(d-1\) and position degree at most \(s+1\). Thus \(f\) does not divide \(Lf\). Since \(f\) is primitive in \(u\), Gauss's lemma gives coprimality over \(\mathbb R(m,b)[u]\). The resultant in \(u\) is a nonzero dual polynomial of degree at most
\[
             s(d-1)+(s+1)d\le(2s+1)d .
\]
If \(f(m,y-mx,x)\) vanishes identically on a particular original mark's dual line, so does \(Lf(m,y-mx,x)\). The resultant vanishes along that whole line. This includes the case where specialized leading coefficients vanish, by the Sylvester determinant identity. Thus at most \((2s+1)d\) distinct original marks can have this exceptional behavior for this factor; distinct marks give distinct line factors of the resultant. If \(s=0\), \(f\) itself contains at most \(d\) whole dual lines. There are at most \((2r+1)D\) exceptional marks in all because the dual degrees add under multiplication. Each accounts for at most \(N-1\) different carriers. At each other mark outside \(G\), the restriction of the product of noninvariant factors is a nonzero polynomial in \(m\) of degree at most \(D\). Each of its roots specifies only one line through that mark. Summing proves the bound.

For two rules of position degrees \(r_1,r_2\) and dual degrees \(D_1,D_2\), a common prediction at the **same original mark** has a further consequence. Apply the bound twice. Away from the two exceptional counts, the mark lies on both fixed curves \(G_1,G_2\). Removing their common factor leaves at most \(r_1r_2\) intersection points by Bézout, costing at most \(r_1r_2N\) carriers. Thus for bounded position degrees and \(D_1+D_2=o(N)\), quadratic agreement forces a shared primal curve component capturing linearly many original marks. Without shared factors over the dual function field, one can also eliminate \(u\) directly. For positive position degrees the nonzero resultant has dual degree at most \(r_1D_2+r_2D_1\). A degree-\(h\) dual curve contains only \(O(hN)\) rich carrier nodes: its line components include at most \(h\) marked dual lines, and every remaining marked dual line meets it at most \(h\) times. Neither test treats a match at two different marks as agreement.

## How the two calibrated witnesses give such a rule

On a line \(y=mx+b\) restrict each pencil's two conic generators to quadratics \(f(t),g(t)\) in the abscissa. The difference \(f(t)g(s)-f(s)g(t)\), divided by \(t-s\), has the form
\[
                       A ts+B(t+s)+C .
\]
Here \(A=f_2g_1-f_1g_2,\ B=f_2g_0-f_0g_2,\ C=f_1g_0-f_0g_1\). On a generic line missing the basepoints this is the involution exchanging the two marks in a fiber of the restricted pencil. For two calibrated pairs, a common companion to \(t\) must satisfy both bilinear equations. Eliminating \(s\) gives
\[
          (B_1t+C_1)(A_2t+B_2)-(B_2t+C_2)(A_1t+B_1)=0 .
\]
The position degree is at most two and the dual degree at most eight. This expression is not the zero polynomial for the two clean pencils of the witness note. If the involutions agreed on generic lines, take a generic point \(p\) and vary the line through it. The other intersections with the smooth conic of the first pencil through \(p\) sweep that conic. Every one would be on the conic of the second pencil through \(p\), forcing equal generic members and identical pencils. Their disjoint four-point bases exclude this. Individual lines of degeneracy remain allowed in the bound. This derivation explains how an equation initially using a particular observed \(A\) becomes a two-valued rule on carrier coordinates alone. The sharper direct two-pencil count identifies the possible shared conic. [Witness counting and residual roots](IndependentWitnesses.md)

## Sharpness and consequences for the open problems

**Single-valued recovery needs linear degree at fixed density.** At line cap \(k\), a degree-one \(G\) contains at most \(k\) original marks. A rational selector of dual degree \(D\) therefore serves at most \((4D+k)N\) distinct rich lines. This bound has the correct order in \(D\) for fixed density. To see the other direction without assuming any prior chart, select a uniform random set \(T\) of \(h\) original marks, \(1\le h\le N/(4k)\), for \(N\) sufficiently large at fixed \(k\). On a line of length \(j\in[3,k]\), the probability of selecting exactly one mark is at least \(jh/(2N)\): condition on including that particular mark and use the union bound \((j-1)(h-1)/(N-1)\le1/2\) on its peers. Hence some selection hits exactly once on \(\Omega(hM/N)\) of the \(M\) lines.

Form the product in the dual plane
\[
              H_T(m,b)=\prod_{(x,y)\in T}(b+mx-y).
\]
At each of these nodes the rational function \(\partial_m H_T/\partial_b H_T\) equals the abscissa of the unique selected original mark. Only the differentiated vanishing factor contributes and its intercept derivative is one. The dual degree is at most \(h-1\). Thus at \(M\ge\delta N^2\), degree \(D=h-1\) can serve \(\Omega_\delta((D+1)N)\) true carriers. This is a statement conditional on the input density and applies unconditionally to dense triple-line examples. [Lean simple-root identity](WitnessElimination.lean)

**Green 69 has an equivalent finite-valued formulation.** At fixed cap and fixed positive rich-line density, it suffices to produce a position-degree-at-most-three rule of dual degree \(o(N)\) hitting one original mark on \(\Omega(N^2)\) of the rich lines, uniformly along every such sequence (the positive constants can depend on the cap and density). The incidence bound forces \(\Omega(N^2)\) such carriers to hit the single degree-at-most-three curve \(G=0\), hence \(\Omega(N)\) original marks lie on it. Conversely if Green 69 holds, peel points of remaining carrier degree below \(M/(2N)\) and remove every incident carrier in full. At least \(M/2\) carriers survive, still dense in their linear-sized active mark set. Apply the cubic-capture assertion there. Each of its linearly many captured core marks touches \(\Omega(N)\) surviving lines and each line is counted at most \(k\) times. The captured cubic \(g\) itself gives \(\Phi(m,b,u)=g(u,b+mu)\) of both block degrees at most three. Thus the formulation permits sublinear degree in the carrier variables without assuming a curve for the input.

The threshold of three sheets is necessary. On the fixed-density interval cusp, any nonzero primal conic has at most six of its marks. A position-degree-two rule with dual degree \(o(N)\) therefore serves \(o(N^2)\) of its original triples. The three-valued rule \(u^3-mu-b=0\) serves every triple with dual degree one. The corresponding statement on the cap-four expanding controls is quantitative: for any fixed \(r\) each possible \(G\) has only \(N^{o(1)}\) original marks, uniformly. Thus serving a fixed fraction of their \(M=N^{2-o(1)}\) lines needs \(D=\Omega_r(M/N)\) for large \(N\). [Expanding control](ExpandingCharts.md)

For Erdős 101 a bounded-position-degree rule of dual degree \(o(N)\) that predicts **two different original marks on each of \(\Omega(N^2)\) four-lines** would force two marks on a fixed bounded-degree curve on quadratically many of those lines. The incidence bound controls hits at any mark off that curve. The earlier two-on-curve secant estimate together with the curve-supported four-line estimate would then give a contradiction. This implication uses the cited geometric arguments; existence of such a rule has not been established. The rational selector tradeoff shows why simply interpolating one mark at each dual node costs too much. [Two-mark secant argument and curve-supported bound](CarrierWitness.md)
