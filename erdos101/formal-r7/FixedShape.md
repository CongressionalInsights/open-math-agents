# Fixed cross-ratio in the R7 frame

Write the four coordinates along an ordered carrier as $a,b,c,d$. Our convention is
$$r=\frac{(d-c)(b-a)}{(d-a)(b-c)}.$$
The four boundary heights $m_0,m_1,m_2,m_3$ are projective coordinates on R7's distinguished line. Substituting them for $a,b,c,d$ in this order, the explicit slope frame in R7.H2.R2 gives
$$
\lambda=\frac{(d-a)(c-b)}{(d-b)(a-c)}=\frac{1}{r-1}.
$$
The equality follows by clearing denominators. Distinct boundary heights make all denominators nonzero. On a different carrier through one boundary mark, take its first coordinate to be $a=0$. Along that nonvertical carrier the other first coordinates $b,c,d$ are nonzero and distinct. R7's projective involution takes them to $1/b,1/c,1/d$. The transformed affine division ratio is
$$
\frac{1/d-1/c}{1/b-1/c} = \frac{(d-c)b}{d(b-c)}=r.
$$
Permuting roles acts by the usual six cross-ratio transforms. Consequently the frame parameter and the affine spacings on the four boundary pencils admit a finite set of values once the ordered shape of all selected carriers is fixed. R7's open oblique-core statement allows a larger set of configurations. [Frame source](https://github.com/lefttosolve2/open-math-agents/blob/cc7228c032eebe798f755aa64fd132fbbe37cb6a/reductions/Erdos101.erdos_101.R7.H2.R2.lean) · [Algebra checks](FixedShape.lean)

## A common projection center is an additional condition

Even if the cross-ratio of four prescribed directions matches that of the marks on a line, the four parallel rays through the corresponding marks need not concur. In fact, fix three distinct prescribed directions $v_0,v_1,v_2$ and three distinct parameters $s_0,s_1,s_2$. Consider the marks $a_i=p+s_i w$ on an oblique carrier of direction $w$. There is at most one projective choice of $w$ for which the lines $a_i+\mathbf R v_i$ concur.

In the canonical horizontal, vertical and slope $-1$ frame the equation is $(s_1-s_2)w_x+(s_0-s_2)w_y=0$. The Lean file verifies both this identity and proportionality of any two solutions. After translation take $p=0$. The intersection of the first two lines is linear in $w$, by solving a nonsingular two-by-two linear system in the fixed basis $v_0,v_1$. Requiring that intersection to lie on the third line gives one homogeneous linear equation in $w$. It is nonzero: at $w=v_0$ the intersection is $a_1$, and the nonzero difference $a_1-a_2$ is parallel to $v_0$, which is distinct from $v_2$. Thus a generic rotation avoids concurrence for every carrier of a finite configuration and every assignment of roles. Translation preserves this exclusion.

This interacts with the existing parallel-pencil construction. For its four coordinate tags use $\{0,1,t_i\}$ with any prescribed $t_i\notin\{0,1\}$ in place of $\{0,1,2\}$. Its determinant argument uses only tag differences, the number of values in each coordinate, and generic independent scaling coefficients. It works with these tag sets verbatim. Rotate the base additionally to avoid the finitely many concurrence directions above. The oblique four-point lines in the resulting configuration are precisely the lines in its 81 translated layers, and retain their cross-ratios and degrees. Each prescribed pencil still gives three-point lines with the specified spacing through every mark. Thus if a dense fixed-shape base family existed, these pencil conditions could coexist with zero concurrent assignments on the oblique carriers, even with $\lambda$ and the four $t_i$ fixed by the shape. This tests a proposed extra incidence, and supplies no dense base family. [Parallel-pencil construction](../parallel-triples/README.md)

The remaining geometric inputs of the candidate reduction are uniform sparsity for one fixed cross-ratio, and a theorem extracting repeated cross-ratio labels at two marked endpoints of sufficiently many carriers in a dense R7 configuration. The finite counting argument shows why their combination suffices.
