# How many off-conic marks can one curve capture?

Let \(P\) be \(n\) real projective points with at most four on any line. Fix a nonsingular real conic \(Q\). Select any family of lines containing one marked point of \(Q\) and three marked points outside \(Q\). For a real algebraic curve \(F\) of degree at most \(d\), let \(m\) be its number of marked points outside \(Q\), and let \(L_F\) be the number of selected lines containing at least one of those \(m\) points. For every fixed \(d\) and \(\epsilon>0\),
\[
             L_F=O_{d,\epsilon}\bigl( n+ m^{1/2} n^{11/8+\epsilon}\bigr).
\]

This is a written bound for the case where one specified mark is on a conic. It applies also when all three off-conic marks lie on \(F\). The proof below uses the two roots of a conic secant and the Sharir–Zahl incidence theorem. It gives an independent check in this setting of the power saving needed for a second marked point. [General fixed-degree secant argument](../erdos101/fixed-density-cover/CrossPairs.md) · [Sharir and Zahl, Theorem 1.3](https://arxiv.org/abs/1604.07877)

## Intersecting two pencils

Work over \(\mathbb C\) for the algebraic arguments. Split the reduced curve into its geometrically irreducible components. Ignore \(Q\) itself. Line components have at most four real marks each. Components not defined over the reals have only \(O_d(1)\) real points by intersection with their conjugates. Singular points of the remaining components also number \(O_d(1)\). Lines charged to all these exceptional marks cost \(O_d(n)\). We can now use a single real, geometrically irreducible \(F\) of degree \(e\ge2\).

Take \(x\) to be a smooth marked point on \(F\) outside \(Q\). A center \(p\) is another off-conic mark on a selected line through \(x\). When \(e=2\), use only centers outside \(F\): among the other two off-conic marks on that line at least one lies outside an irreducible conic. For \(e\ge3\) the centers may belong to \(F\).

For a center \(p\), consider the two-valued correspondence sending a variable \(x\in F\) to the conic roots of \(px\). On the normalization of \(F\) this gives a quadratic function-field extension, as follows. In coordinates \(A(s,t)=[s^2:st:t^2]\) on \(Q\), the equation for a root is the binary quadratic \([p,x,A(s,t)]=0\), where the bracket is the determinant. As a polynomial in the coordinates of \(x\), its discriminant is a quadratic. Its zero locus consists of the two distinct tangent lines from \(p\) to \(Q\): projecting a line through \(p\) onto its two roots gives a repeated root exactly at tangency. The discriminant is therefore a nonzero scalar times the product of the two line equations. Changing projective representatives changes the discriminant by a square.

Discard centers lying on any common tangent of \(Q,F\), or on a tangent of \(Q\) through a singularity of \(F\). There are \(O_d(1)\) such lines, by Bézout on the distinct dual curves, and at most \(O_d(1)\) marked centers on them. A nonreal line contains at most one real point. Also discard singular centers of \(F\). Each discarded center costs at most \(n\) selected lines. For every remaining center both tangents meet \(F\) transversely at smooth points. Choose one of those intersections \(x_p\ne p\), possible even if \(p\in F\) because \(e\ge2\). Exactly one tangent factor vanishes there and has order one. The discriminant restricted to \(F\) is not a square.

For each \(p\), discard the centers \(q\) lying on the at most two tangents of \(Q\) through \(x_p\), as well as \(q=p\). This costs \(O_d(n)\) ordered pairs in total. The discriminant for \(q\) has even valuation at \(x_p\) (zero in a regular local choice of coordinates), while the one for \(p\) has odd valuation there. Thus the two quadratic extensions are distinct and their compositum has degree four. Equivalently, over the generic point of \(F\) the choices of a root of \(px\) and a root of \(qx\) form one irreducible cover. Removing its finitely many exceptional fibers and taking the closure of its image in \(Q\times Q\) gives an irreducible curve \(H_{p,q}\). For any \(x\ne p,q\) on the normalization, all root choices at \(x\) are limits of choices over nearby generic inputs: locally the two binary quadratics have continuously varying unordered roots, and their choices can be taken independently. In particular all pairs used in the incidence count belong to this image closure. Both root coordinates vary, since \(F\) is nonlinear.

## Recovering the line of centers from the diagonal

Exclude pairs for which \(pq\) is tangent to \(Q\), passes through a point of \(Q\cap F\), or is tangent to \(F\) at \(p\) or \(q\) when that center belongs to \(F\). For each fixed center, the first two conditions specify \(O_d(1)\) lines through it. Counting tangent-at-center exclusions from the end at which tangency occurs gives another \(O(n)\) ordered pairs. The cap again bounds all the partners on each such line.

Recover the common input of two outputs \(a,b\in Q\) by intersecting \(pa\) with \(qb\) whenever those lines differ. If \((a,a)\in H_{p,q}\) and \(a\notin pq\), that intersection is \(a\) itself, which must belong to \(F\) by closure. In homogeneous coordinates the exact diagonal identity is
\[
 F\big((p\times a)\times(q\times a)\big)=[p,q,a]^e F(a).
\]
Conversely, both points \(a\in Q\cap pq\) give \((a,a)\in H_{p,q}\). Indeed \(pq\) meets \(F\) at some \(x\ne p,q\). When \(e=2\) neither center belongs to \(F\); when \(e\ge3\), any intersections at the centers are simple by the exclusion above. Other intersection points can be singular and can be treated on any branch of the normalization. Both secants at \(x\) are \(pq\), so choosing the root \(a\) twice gives the desired output. Its two possible values are distinct and outside \(F\).

Thus the diagonal points of \(H_{p,q}\) outside \(F\) recover **exactly the two endpoints of \(pq\) on the conic**. They determine the line, which contains at most four marked centers. A single image curve has at most 12 ordered center pairs. This argument uses the irreducible image from the cover, since the unreduced substitution equation can have extra coordinate fibers when a center lies on \(F\). [Lean checks of the determinant and discriminant identities](ConicDiagonal.lean) · [Kernel receipt](conic-diagonal-verification.json)

## The incidence count

Choose one real parameter chart on \(Q\) finite on the marked anchors. The image curves give distinct affine plane curves after duplicate labels are removed. Each is an irreducible component of
\[
               F\big((p\times A(u,1))\times(q\times A(v,1))\big)=0 .
\]
The substitution is nonzero, since a generic plane point is recovered by choosing its two pairs of secant roots over the complex numbers. It has total degree at most \(4e\). The components belong to algebraic families of dimension at most four and complexity bounded in terms of \(d\), uniformly in \(F,Q\). In fact the two centers have four projective parameters, and the substituted polynomial depends polynomially on them in affine charts. For each possible degree, factorization up to scalar is given by coefficient equations for a product of two polynomials of bounded degrees. Over each parameter with nonzero substitution there are only finitely many factor choices up to scalar. Stratify by degree, then take the closures of the projections to factor coefficients. The dimension is at most four by finite fibers before projection, and the degrees are bounded by elimination in bounded degree and dimension. This also covers images of lower-dimensional parameter strata.

At most \(n^2\) marked ordered anchor pairs and \(n^2\) distinct curves occur. The four-parameter Sharir–Zahl bound for \(M\) points and \(T\) curves is
\[
 O_{d,\epsilon}(M^{1/2}T^{7/8+\epsilon}+M^{2/3}T^{2/3}+M+T).
\]
There are no shared irreducible components among the distinct image curves. With both sizes at most \(n^2\) the bound is \(O_{d,\epsilon}(n^{11/4+2\epsilon})\). Families of smaller dimension obey the same balanced bound; one can also enlarge a lower-dimensional coefficient variety to dimension four by taking successive cones in the coefficient space of degree at most \(4e\). [Sharir and Zahl, Theorem 1.3 and Definition 3.1](https://arxiv.org/pdf/1604.07877)

For each \(x\), let \(r_x\) count distinct admissible centers on its selected lines after removing exceptional centers' lines. Each remaining selected line under consideration contributes at least one choice of \(x,p\). In \(\sum_x r_x^2\), diagonal and discarded center pairs cost \(O_d(n^2)\) because each has at most \(n\) inputs. For every other pair, discard inputs on \(pq\) at cost \(O_d(n^2)\) in total by Bézout. The marked anchors on \(px,qx\) now give a grid point on \(H_{p,q}\), and that output pair determines \(x\) for the fixed centers by intersecting the two lines. Allowing the 12 center labels per curve thus proves \(\sum_x r_x^2=O_{d,\epsilon}(n^{11/4+2\epsilon})\). Apply Cauchy–Schwarz over the at most \(m\) inputs and restore the discarded lines. Summing over at most \(d\) components proves the stated bound.

## A lower threshold for a capture proof

Suppose there are initially at least \(\delta n^2\) selected lines. Repeatedly remove any off-conic mark on fewer than \(\delta n/2\) remaining lines, and delete its incident lines. Fewer than \(\delta n^2/2\) lines are removed if any deletion occurs, since each line is charged only once. Every surviving off-conic mark is on at least \(\delta n/2\) surviving lines. If a curve of degree \(d\) contains \(m_*\) such marks, at least \(\delta n m_*/6\) lines meet one of them. In the incidence bound use just the surviving marks and anchors, so its input count is \(m_*\) and its size parameter is at most the original \(n\).

If the additive \(O_d(n)\) term dominates this lower bound, \(m_*=O_{d,\delta}(1)\). Otherwise divide by \(n\sqrt{m_*}\) and square. Since the incidence theorem allows any positive loss, for every \(\eta>0\) we obtain
\[
        m_* = O_{d,\delta,\eta}(n^{3/4+\eta}).
\]
Consequently a lower bound of \(n^{4/5}\) marks on one curve with degree depending only on \(\delta\) would suffice to rule out the dense arrangement. Take, for example, \(\eta=1/40\). This conclusion uses the degree condition on every surviving mark in the entire selected family.

## Why several rich pencils alone do not supply that many points

Fix any number \(h\ge2\) of distinct pivots in general position inside a circle, and an arbitrary positive integer \(D\). For arbitrarily large \(k\) there is a real set of \(n=h+k+2hk\) marks with no five collinear. Each pivot belongs to \(k\) selected lines. The same \(k\) off-conic marks are neighbors of **all** the pivots on those lines, yet no degree-\(D\) curve contains even \(\binom{D+2}{2}\) of those common marks.

Take \(k\) generic off-circle points \(x\). For each pivot \(p\) and each \(x\) use the line \(px\), choose one circle root as an anchor, and add one private off-circle point on the line. Here are simultaneous choices guaranteeing the cap. Add the common points in order. At each stage exclude the finitely many lines through two previous marks when choosing \(x\). On each ray from a pivot also avoid the finite set of circle points on old joins: this excludes finitely many further lines for \(x\). Take \(x\) off the circle, so the new rays are distinct and cannot share a chosen anchor. Both roots are real, since the pivot is inside the circle. Besides the intended pivot, each new ray contains no old mark. A line containing two old marks acquires no new marks in this step. Any other line has at most one old mark, the new \(x\), and at most two new circle points. Finally add the private points one at a time on the specified lines, avoiding all other joins already determined. Before its private point is added, each such line contains precisely its pivot, its anchor and \(x\).

For \(s=\binom{D+2}{2}\), choose the common points so every subset of size at most \(s\) gives linearly independent evaluation vectors of the monomials of degree at most \(D\). This is possible inductively: avoid the span of each previously chosen set of fewer than \(s\) vectors. Its preimage is contained in the zero set of a nonzero polynomial since the monomials are independent functions on the plane. These finitely many exclusions leave an open set available at every stage. In particular \(s\) common points cannot belong to one curve of degree at most \(D\).

This example supplies \(hk\) selected lines. For fixed \(h\), that is only linear in \(n\); each of the private points belongs to just one selected line. The construction rules out extracting a curve from a fixed collection of individually rich pivots and their common neighbors alone. The lower bound on curve occupancy using the full quadratic-density family is still missing.
