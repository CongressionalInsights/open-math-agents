# Four-point lines with two marks on a conic or cubic

Let $S$ be an $n$-point real planar set with no five collinear. Fix a real irreducible curve $C$.

- For a conic, at most $O(n^{19/10})$ four-point lines have at least two marked points on $C$.
- For a cubic, at most $O(n^{2-1/2306})$ four-point lines have at least two marked points on $C$.

The constants are absolute. In fact the bounds count all lines with two distinct marks on $C$ and at least one mark off $C$. The proof for a conic is below. For a cubic the [proof using composed secant correspondences](Cubic.md) uses ramification to bound how many center pairs give the same curve.

For a general degree $d$, the same method gives $O_d(n^{2-arepsilon_d})$ when the complex projective closure of $C$ is smooth and irreducible. In that setting $\varepsilon_d=1/(16d^2(d-1)^4+2)$ for $d\ge3$. [Proof for smooth curves](SmoothCurves.md)

Elekes and Szabó proved a qualitative bound for two marks on a conic and an arbitrary third point using the image-set theorem for projective mappings. The argument here counts incidences with all pairwise compositions directly. [Elekes and Szabó, Theorem 5.2](https://doi.org/10.1007/s00454-023-00556-3) · [Elekes and Király, Theorem 29](https://doi.org/10.1023/A:1012799318591)

## The conic involution

An irreducible singular real conic has at most one real point. For a nonsingular conic with real points, choose a real projective chart making it the parabola $(a,a^2)$, with every marked point still finite. This is possible by taking a real tangent line as the line at infinity and avoiding the finitely many tangents containing a marked point. Let $A$ be the set of marked abscissas and $Q$ the off-conic marks.

For $p=(u,v)\in Q$, define the projectivity of the parameter line
$$
 f_p(a)=\frac{ua-v}{a-u},\qquad
 M_p=\begin{pmatrix}u&-v\\1&-u\end{pmatrix}.
$$
The off-conic condition makes $M_p$ invertible. The identity $M_p^2=(u^2-v)I$ makes $f_p$ an involution. For distinct $a,b$, their conic secant passes through $p$ exactly when $b=f_p(a)$, by the equation $ab-u(a+b)+v=0$. The determinant identity and trace computation below are [checked in Lean](ConicInvolution.lean).

Put $I=\sum_{p\in Q}|\{a\in A:f_p(a)\in A\}|$, allowing fixed points. This bounds the number of counted lines from above, since each counted line supplies an ordered pair of distinct parameters and at least one center. For $a\in A$ write $d(a)=|\{p\in Q:f_p(a)\in A\}|$. Cauchy–Schwarz gives
$$
 I^2\le |A|\sum_{p,q\in Q}|\{a\in A:f_p(a),f_q(a)\in A\}|.
$$
For $p=q$ the terms sum to at most $n^2$. For $p\ne q$, each common input gives the pair $(f_q(a),f_p(a))$ in $A\times A$. The pairs for this ordered choice of centers are distinct by injectivity. They lie on the graph of $g=f_p f_q^{-1}$.

## At most four ordered pairs for each composition

Suppose $G=\left(\begin{smallmatrix}\alpha&\beta\\\gamma&\delta\end{smallmatrix}\right)$ represents $g$. Distinct centers give distinct involutions because the lower-left matrix entry is normalized to one, so $g$ differs from the identity. For every ordered pair $(p,q)$ giving $g$, the matrix $M_pG$ is proportional to $M_q$ and therefore has trace zero. Its trace is
$$
 (\alpha-\delta)u-\gamma v+\beta .
$$
This affine equation is nontrivial because $G$ differs from a scalar matrix. Its solution set is empty or a line, which contains at most four choices of $p$ by no-five collinear. For fixed $p$ and $g$, the projectivity $f_q$ and hence $q$ are determined. This bounds the multiplicity by four.

The distinct graphs $g$ are plane curves with three degrees of freedom. A projectivity is determined by its values at three distinct inputs. If any two of the three grid points have a common first coordinate, a graph cannot contain them. Two distinct graphs intersect in at most two points. Apply the Pach–Sharir theorem for three degrees of freedom to the at most $n^2$ grid points and at most $n^2$ graphs. It gives $O((n^2)^{3/5}(n^2)^{4/5}+n^2)=O(n^{14/5})$ incidences. Restore the multiplicity of at most four, add the diagonal terms and use Cauchy–Schwarz to obtain $I=O(n^{19/10})$. [Pach and Sharir](https://doi.org/10.1017/S0963548397003192)

## Scope for Erdős #101

These estimates rule out a fixed positive density of four-point lines with two points on a specified conic or cubic, uniformly over the curve. It would suffice for the full problem to show that any fixed positive density of four-point lines forces a fixed positive subdensity with two points on such a curve. The implication for arbitrary real planar sets remains open in this argument.
