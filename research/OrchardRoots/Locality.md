# One exceptional set works for every local observation

Let $S$ be $n$ points with no five collinear, using the [fixed shear and strict sign codes](Bands.md). For each $X\subseteq S$ put

$$
 V(X,d)=\{p\in S:\text{some line through }p\text{ has code within }d\text{ of }X\}.
$$

Use the finite slope chart as in [Bands](Bands.md). The lines tested for different $p$ can be different. $X$ need not be a realizable code. Write $J(p,q)$ for the actual code of the join of distinct $p,q\in S$. Call $X$ regular at width $d$ if $|V(X,9d)|\le Hd$.

## A bound independent of the number of rich lines

[Glass.strays_size](Straying.lean) holds for all positive integers $d,H$ and $j\ge4$. At most $4514080 n^2/j$ ordered pairs of distinct marks $p,q$ admit **any** regular $X$ with

$$
 p,q\in V(X,d),\qquad \mathrm{dist}(J(p,q),X)> j^3 H^2 d .
$$

Count a bad pair once even if there are many witnessing sets $X$. For each positive integer $C$ take $L=(4514080 C+4)^3H^2$. At most $n^2/C$ of the original four-point lines have even one pair of marks failing this conclusion with bound $Ld$. This is [original_joins](Containment.lean).

## Two consequences for pairs of original four-point lines

Take any subfamily $T$ and let $P_D$ be its ordered pairs at distance at most $D$.

* **Independent scales.** For each $C>0$ there is $N$, and for each $H>0$ there is $L=L(C,H)$, such that if $n,D\ge N$ and $d\ge1$, fewer than $n^2D^2/C$ pairs in $P_D$ fail the following test. Their sets of marks are disjoint. For each of their 16 mixed pairs $p,q$, every regular $X$ with $p,q\in V(X,d)$ satisfies $\mathrm{dist}(X,J(p,q))\le Ld$. The observation width $d$ need not be the original distance bound $D$. The exceptional pairs can depend on both widths. [AllObservations](AllObservations.lean) applies the [sparse relation estimate](Pairs.md) to the bad point pairs and the diagonal.
* **Almost all neighbors.** For any $C,K>0$ there are $N,H,L,B>0$. Let $n,d\ge N$ and $1\le r\le d/B$. Except for fewer than $n^2/C$ centers $l\in T$, the code of $l$ is regular, and fewer than $d^2/K$ neighbors $k$ at distance at most $d$ fail any part of the following combined test. The two lines pass the previous test at $D=d$. All 16 mixed joins have distance at most $Ld$ from $l$. The 18 lines have pairwise code distance greater than $r$. See [AlmostEveryNeighbor](AlmostEveryNeighbor.lean), which combines the estimate with [separation](Spacing.md) and the size bound on $V$.

The second result gives an absolute error per center. For a relative version on a dense family first use [TransverseRows](TransverseRows.lean) to lower bound the number of neighbors by a constant times $d^2$ outside another prescribed exception and in its range of scales. Choose $K$ large enough afterwards.

## How the count works

### A separating wire

Restrict to distances between $R/8$ and $R$, with $R\ge224d$. Choose a witnessing $X$ and a contact on each of $p,q$ within $d$ of $X$. In the dual chart the wires $p,q$ cross at their actual join. At least $R/8-2d-12$ wires $a$ put this crossing strictly on one side and both contacts strictly on the other. Indeed each contact can lose at most $d$ sign differences and at most four wires tie at each of the three locations. This leaves at least $R/16$ possible $a$. See [ManyGuards](ManyGuards.lean).

Fix one $a$ and subtract its height. Each relevant wire now has nonzero speed. Write it as $t=F_p+b_p w$, where $w$ is height relative to $a$, $F_p$ is the time it meets $a$, and $b_p$ is the reciprocal of its relative speed. Since $p,q$ meet on the other side of $a$ from both contacts, a test line $t=u+bw$ separates the contacts whenever $u$ lies between $F_p,F_q$ and $b$ lies between $b_p,b_q$. The test can be vertical. The segment between the contacts meets it at a code within $3d$ of $X$. See [FacingTests](FacingTests.lean) and [CrossTest](CrossTest.lean).

### Counting along the separator

The crossing of $p$ with $a$ lies between the join and the contact on $p$. Sign differences along a wire accumulate without cancellation, so the crossing code is within $3R$ of $X$. The same holds for $q$.

Cover the codes on $a$ by at most $2n/R+1$ representatives at radius $R$. Choose one $Y$ within $R$ of the crossing for $p$. Then $X$ is within $4R$ of $Y$ and the two crossing codes are within $7R$ of $Y$. At most $14R+8\le22R$ wires can supply these crossings, by counting strict sign changes and ties at the ends.

Write $R=jm$. In each coordinate $F,b$, group the distinct values of the candidate wires by rank in blocks of $m$. Each value occurs at most four times. Pairs in the same block for either coordinate cost at most $176Rm$ ordered pairs. For the others a grid of at most $(23j)^2$ test lines suffices, using cuts between blocks. See [PairNet](PairNet.lean).

### Cost of one test line

For a fixed test the contact segment gives a code on the test within $3d$ of $X$, hence within $13R$ of $Y$. [LocalPencil](LocalPencil.lean) covers this portion by at most $53R/d$ representatives at radius $d$. If $Z$ is such a representative, then

$$
 \{p,q\}\subseteq V(Z,5d)\subseteq V(X,9d).
$$

Consequently at most $(Hd)^2$ pairs need to be counted for $Z$, regardless of how many different $X$ led to it. This is where the size assumption enters. [WatchPairs](WatchPairs.lean) gives at most $53RdH^2$ pairs per test.

### Summing charges

If a layer is nonempty then $R\le8n$. There are at most $10n/R$ choices of $Y$ per $a$. Sum over $n$ choices of $a$ and divide by the $R/16$ charges per pair. The number $M_R$ of ordered pairs on this scale satisfies

$$
 M_R R^2\le 160 n^2 \big(176Rm+(23j)^2\,53RdH^2\big).
$$

See [ShortGuard](ShortGuard.lean), [GuardCharge](GuardCharge.lean) and [LayerFee](LayerFee.lean). Balancing the terms with $m=j^2dH^2$ gives $j M_R\le4514080 n^2$. Starting above $j^3dH^2$, double $j$ at each step. The corresponding values of $R$ grow by eight and the error bounds form a geometric series. The induction stops when the threshold reaches $n$.

This controls how far the true join can move from a common observation. It gives no global matching of marks across different pencils. The original sparsity and cubic questions remain open in these files.
