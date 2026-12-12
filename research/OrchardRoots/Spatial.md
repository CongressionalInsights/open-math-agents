# Why a single weight at each endpoint cannot explain a dense orchard

Fix a positive integer $k$. Let $A$ consist of at most $n$ real plane points, with at most $k$ points on any line. On two copies of $A$ assign arbitrary nonzero real weights $s(x)$ and $t(z)$. Then the number of ordered pairs $x\ne z$ for which **some** $y\in A$ satisfies

$$
s(x)(x-y)=t(z)(z-y)
$$

is $o_k(n^2)$, uniformly in the weights. The weights can be chosen after the points. For example, taking $s=1$ and $t=-1$ counts pairs with a marked midpoint.

The result is [agreement_sparse](Spatial.lean). For every positive integer $C$, the count is strictly below $n^2/C$ once $n$ exceeds a threshold depending only on $k,C$. The same file proves [rectangle_sparse](Spatial.lean). Give every ordered pair a nonzero label $r(x,z)$. There are $o_k(n^4)$ choices of $a,b,x,z$ satisfying

$$
r(x,z)r(a,b)=r(x,b)r(a,z),\qquad x\ne z,\qquad
x-y=r(x,z)(z-y)\ \text{for some }y\in A .
$$

Only one corner needs a marked completion. Fixing $a,b$ gives the first result's weights $s(x)=r(a,b)/r(x,b)$ and $t(z)=r(a,z)$.

These restrictions apply to the marked triples in **both** questions. A positive density of four-point lines gives many choices of marked triples. It remains open here whether the fourth point forces an obstruction of this sort or some other contradiction. A positive density of triples alone is possible, for example on a cubic.

## 1. From scaled endpoints to spatial directions

For $d\in\mathbb R^2$ write $\widehat d=(1,d)$. Put $P=\{s(x)\widehat x\}$, $R=\{t(z)\widehat z\}$ and $D=A$. Each lift is injective. A collinear subset of a lift projects back to collinear points in the original plane. A weighted agreement gives

$$
s(x)\widehat x - t(z)\widehat z = (s(x)-t(z))\widehat y
$$

with $s(x)\ne t(z)$, since otherwise $x=z$. [MarkedLifts](MarkedLifts.lean) checks these steps, including the injection on the original ordered pairs.

The more general theorem [direction_little_o](Spatial.lean) allows **arbitrary** sets $P,R\subset\mathbb R^3$ and $D\subset\mathbb R^2$, each of size at most $n$, each with at most $k$ points on any affine line. Only $o_k(n^2)$ pairs $(p,r)$ have $p-r$ a nonzero multiple of $\widehat d$ for some $d\in D$. We call such pairs edges. [mem_edges](Spatial.lean) relates this description to the actual count.

## 2. Count triangles by the directions of their sides

We can keep a single direction of largest edge count at each first coordinate of $D$. This loses at most a factor $k$ by the vertical line cap. Take a triangle with edges $(p,r),(q,r)$ having distinct directions $d,e$. The line through $d,e$ has an equation $Y=mX+b$. Set $z=(m,b)$ and let $Q$ consist of all such coefficients from ordered pairs in $D$. It has at most $n^2$ elements. For $p=(p_0,p_1,p_2)$ set

$$
F_p(z)=p_2-mp_1-bp_0.
$$

Both edge directions are on the given line, so $F_p(z)=F_r(z)=F_q(z)$. For fixed distinct $p,q$ this puts $z$ in the trace $L_{pq}=\{z\in Q:F_p(z)=F_q(z)\}$ of a line. Each $z$ accounts for at most $k^2$ possible $r$, by choosing the direction $d$ on its line and then choosing $r$ on the corresponding spatial line through $p$.

Fix a large constant $B$. Keep the triangles with $|L_{pq}|\ge n/B$. The [upstream Erdős 1069 proof](../../proofs/Erdos1069.erdos_1069.lean), which credits @JaviSoto, implies there are $O_B(n)$ such traces. [SecantBound](SecantBound.lean) pads the dual sample to $n^2$ points and uses the checked rich-line theorem at threshold $\lfloor n/B\rfloor$. Each trace gives at most $2kn$ ordered pairs of directions. Indeed for a trace with equation $am+cb=h$, the endpoint $d$ determines $m=(h-cd_2)/(a-cd_1)$ unless its denominator vanishes. At most one endpoint is exceptional. The other point lies on the recovered secant. Thus **only $O_{k,B}(n^2)$ labels $(L_{pq},d,e)$** occur. See [DualCuts](DualCuts.lean) and [SecantTypes](SecantTypes.lean).

## 3. A repeated label determines a homothety

For each base edge $(p,r)$ list the labels it sees as $q$ varies. A label occurs at most $k$ times in a list, by the line through $r$ of direction $e$. Two bases that share a label have the same first direction, so a unique map $g(v)=\lambda v+w$ with $\lambda\ne0$ takes the first base to the second in order.

It takes $q$ to the other triangle's corresponding point as well. Write $p-r=u\widehat d$ and $q-r=v\widehat e$. The common trace has at least two points. Choose $z'$ in it different from the secant coefficient of $d,e$. Then

$$
u F_{\widehat d}(z')=v F_{\widehat e}(z').
$$

Neither factor on the two directions can be zero, since both would be zero and $z'$ would describe the very same secant. Thus the label fixes $v/u$. This proves the claim in [ParallelCopies](ParallelCopies.lean).

For a fixed base at most $kn$ other bases have its direction, and different such bases give different maps. By the homothety theorem below, the total number of matches on $P$ from these maps is $o_k(n^2)$. That bounds the total overlap of one list with all lists. There are at most $n^2$ lists. Cauchy–Schwarz over the $O_{k,B}(n^2)$ labels gives $o_{k,B}(n^3)$ total list entries and therefore $o_{k,B}(n^3)$ retained triangles. [MapIncidences](MapIncidences.lean) and [TriangleLists](TriangleLists.lean) check the count.

If there were $n^2/C$ edges, summing squared degrees gives at least $n^3/C^2$ ordered triangles before exclusions. Diagonal pairs and collinear exceptions cost at most $(k+1)n^2$. Small traces cost at most $k^2n^3/B$. Choosing $B=4C^2 k^2$ gives a contradiction for large $n$. [SharedDirections](SharedDirections.lean) and [DirectionBound](DirectionBound.lean) verify all discarded counts.

## 4. Why there are few rich homotheties

[RichMaps](RichMaps.lean) proves the following in any real vector space. For any fixed $C>0$, only $o_{k,C}(n)$ distinct homotheties match at least $n/C$ inputs of one capped set into another. Translations and negative multipliers are included.

* Two distinct matches determine the map. For fixed ordered inputs and first image, the second image has at most $k$ choices by parallelism. Counting pairs gives an initial $O_{k,C}(n)$ bound.
* The parameters $(\lambda,w)$ of rich maps have a bounded line cap of their own. On a nonconstant line of parameters, the image of any fixed input varies injectively along a line, except possibly at one input.
* If there were a positive multiple of $n$ rich maps, [Overlap](Overlap.lean) would extract a set $A$ of comparable size with $|AA^{-1}|\le K|A|$ in the composition group. Choose one input, penalizing pairs of maps that have few common inputs. Remove maps with many such partners. Any two survivors $g,h$ then have linearly many intermediaries $i$ such that $gi^{-1}$ and $hi^{-1}$ are rich on the target set. These give linearly many representations of $gh^{-1}$ among pairs of rich maps, proving the bound.
* Put $D=\{d:|\{a\in A:ad\in A\}|\ge |A|/(2K)\}$. Cauchy–Schwarz gives $|D|\ge |A|/(2K)$. Inserting an intermediate factor $a^{-1}a$ with $a,ad\in A$ shows $|AD^m A^{-1}|\le K(2K^2)^m |A|$. The parameters in each fixed power $D^m$ still have bounded line cap. If $H\subset D^m$ lies on a line, each product $w=ah$ determines $a^{-1}=hw^{-1}$ on a line of inverse parameters. The inverses of $A$ are rich from the target back to the source. Hence $|A||H|\ll |AD^m|$. See [Products](Products.lean) and [Homothety](Homothety.lean).
* If two elements of $D$ fail to commute, their commutator is a nonzero translation. Conjugating it by $D$ gives translations along a single line in $D^6$, so only boundedly many multipliers occur. If all commute and one multiplier differs from 1, they have a common fixed point and their parameters are already collinear. The last case consists of translations.
* Consequently a large set of translations $Z$ occurs in $D^2$ by taking quotients with the same multiplier. Choose $L$ above the line cap for $D^4$. Send $(x,y_0,\ldots,y_{L-1})\in Z^{L+1}$ to $(ix+y_i)_{0\le i<L}$ in translation coordinates. All outputs belong to $(D^{2L})^L$. A collision would put the $L$ distinct translations $i(x-x')=y'_i-y_i$ on one line in $D^4$. Injectivity is impossible for large $n$ by the growth estimate. [AffineGrowth](AffineGrowth.lean) proves the explicit bound.

All the steps above are Lean theorems. [The replay script](verify.sh) checks the upstream proof and the local modules from source.
