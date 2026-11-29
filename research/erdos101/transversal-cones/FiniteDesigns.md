# Grid supersaturation alone cannot force seed growth

Fix $q=3$ for triple lines or $q=4$ for four-point lines. On $V=\mathbb F_q^m$, regard the affine lines as an abstract family of $q$-mark edges. Its size $n=q^m$ can grow while the edge density tends to $1/(q(q-1))$. Every pair is on exactly one edge, each vertex belongs to $(n-1)/(q-1)$ edges, and the arrangement is already a minimum-degree core.

There are $n(n-1)(n-q)$ choices of an origin $a$ and ordered independent directions $u,v$. The $q^2$ marks
$$
 a+i u+j v,\qquad i,j\in\mathbb F_q
$$
give a grid for each choice, with edge rows and columns. Each grid can occur with only $O_q(1)$ such choices, so there are $\Theta_q(n^3)$ copies. A fixed origin and first direction can be extended using $n-q$ second directions. Thus even this abundant local overlap is compatible with small seed closures.

Starting with $s$ marks, repeatedly allow the addition of a mark once two known marks on its edge determine that edge. All results stay in the affine span of the seed, which has at most $q^{s-1}$ marks. In particular a grid rule requiring all but one of the grid positions stays in the same bounded span, since the missing point lies on a row with two already known points. No fixed $s$, even one chosen as a function of the fixed edge density, gives a linear-size closure as $m$ grows.

This is an abstract obstruction. The line system cannot be realized as distinct real planar marks with the same cap for $m\ge2$. Such a realization would be noncollinear and every pair would have a third point on its line, contradicting Sylvester–Gallai. Pohoata's grid-free examples give the complementary obstacle that fixed density and linearity alone do not even guarantee a first grid. Both observations leave geometric supersaturation or propagation as separate inputs. [Pohoata, *Grid-free linear hypergraphs via Cayley–Bacharach*](https://arxiv.org/abs/2602.14716)
