# Cutting whole carriers and keeping point-edit repair

A carrier in this note is a line with all its original marks, between three and a fixed cap \(k\). For a bipartition of its current mark set, a line is internal on one side or is cut. A cut line is discarded in full. Its remaining marks are never used to manufacture a shorter carrier. Write \(e\) for the number of lines, \(n\) for the number of marks, and \(\operatorname{vol}(S)=\sum_{p\in S}\deg(p)\). All expansion estimates count distinct lines.

**Dense inputs.** If \(e\ge\delta n^2\), then for any fixed \(\epsilon>0\) one can partition into blocks losing at most \(\epsilon e\) inter-block lines. In each terminal block every cut \(S,T\) has at least \((2\epsilon e/n^2)|S||T|\) crossing lines. There is a further block carrying \(\Omega_{\delta,\epsilon}(n^2)\) original lines which simultaneously has expansion on the scale of its own average degree and the point-edit repair inequality. This last assertion concerns one block; it does not assert that a single block retains almost all the initial lines.

For the partition use \(0<\epsilon<1\), and split whenever the asserted cut bound fails. The products \(|S||T|\) over the splitting tree sum to at most \(\binom n2\), since each unordered pair is separated at most once. At least one terminal block has \(e_i/n_i\ge(1-\epsilon)e/n\). Since \(e_i\le n_i^2\), it has linear size and quadratic line count at fixed density. One may start with the almost-full subfamily of the [repair theorem](MotionRepair.md); the argument below re-establishes repair inside the final block.

## Extracting relative expansion

Inside the chosen block take a nonempty subset \(B\) maximizing \(m/b^{3/2}\), where \(b=|B|\) and \(m\) counts lines wholly contained in \(B\). For a cut with \(|S|=xb\le b/2\), the two internal counts are at most \(m x^{3/2}\) and \(m(1-x)^{3/2}\). Hence the crossing count \(F\) satisfies
\[
 F\ge m[1-x^{3/2}-(1-x)^{3/2}]\ge c_0 mx,\qquad c_0=1-1/\sqrt 2.
\]
Moreover \(\operatorname{vol}(S)\le k m x^{3/2}+kF\), so \(F\ge c_k\min(\operatorname{vol}(S),\operatorname{vol}(T))\) as well. This proof also applies to ordinary graphs with \(k=2\). Since \(m\le b^2\), comparison with the whole block gives \(b\ge(e_i/n_i^{3/2})^2\) and \(m\ge(e_i/n_i^{3/2})b^{3/2}\). At fixed density the retained scale is still quadratic. With \(e=n^{2-o(1)}\), it gives \(b=n^{1-o(1)}\), \(m=n^{2-o(1)}\).

## Preserving expansion during the repair argument

More generally suppose every cut of a family on \(b\) marks crosses at least \(a\min(|S|,|T|)\) lines. Its minimum degree is at least \(a\) for \(b\ge2\). Fix \(d=\eta a\) with \(0<\eta\le1/4\). Start the kernel-increase procedure of MotionRepair directly on this block, without initial pruning. Use \(H=O_k(b/d)\) bounding nullity at minimum degree \(d/2\), \(\tau=d/[4(H+1)]\) and \(T_0=\tau^2/k\). In up to \(H+1\) rounds at most \(d/4\) marks are removed. A surviving mark loses at most \((H+1)\tau\) directly erased bad lines and at most one further line per removed mark. Hence it loses at most \(d/2\) incident lines in total. The minimum degree and the injective kernel restriction needed for the original proof follow. At most \(db/4+(H+1)T_0=O(db)\) lines are erased.

For a final cut take its smaller side \(S\) by cardinality and compare the original cut \(S,B\setminus S\). At most \((d/2)|S|\) crossing lines disappear. Thus the surviving block has expansion at least \((a-d/2)\min(|S|,|T|)\). If the old lower bound also included a positive multiple of the smaller old incidence volume, a positive multiple of the smaller *new* volume survives too, by using half of each old lower bound. On this same family \(E_*\), the proof gives
\[
 f_{E_*}(v)\ \ge\ \min(\tau/k,T_0/b)\, d(v,\ker J_{E_*}).
\]
Here \(f\) counts failed original lines and \(d(v,\ker J)\) counts the fewest point velocities to edit. With \(a=\Omega(b)\) the coefficient is \(\Omega(b)\). With \(a=b^{1-o(1)}\) it is \(b^{1-o(1)}\). [Original kernel-increase proof](MotionRepair.md)

## Keeping most lines of a connected example

The construction below uses the following stronger pruning fact. Suppose a whole-line family of \(M\) lines on \(N\) marks has \(F\ge h\min(\operatorname{vol}(S),\operatorname{vol}(T))\) for every cut, for fixed \(h>0\). For any \(\epsilon>0\) it has a subfamily retaining at least \((1-\epsilon)M\) lines in which every cut has both volume expansion bounded below and at least \(\beta(M/N)\min(|S|,|T|)\) crossing lines. Here \(\beta>0\) depends only on \(k,h,\epsilon\).

Whenever a cut of the remaining vertices fails the bound
\[
 F\ \ge\ \beta\big[\min(\operatorname{vol}_{\rm current}(S),\operatorname{vol}_{\rm current}(T))+(M/N)\min(|S|,|T|)\big],
\]
erase its side of smaller **original** incidence volume and every line touching that side. For the union \(A\) erased to date its original boundary is at most \(\beta(k+1)M\). Charge each crossing line to the first split at which it touches an erased side. At each step the cost is bounded by \(\beta\) times the original volume of that side plus \(\beta M/N\) times its size. Consequently the smaller original volume of \(A,A^c\) is at most \(u=\beta(k+1)M/h\). Choose \(\beta\) so \(u<\min(\epsilon M,k_{\min}M/4)\), where \(k_{\min}=3\). Starting from an empty erased set, its volume cannot jump from at most \(u\) to all but \(u\) of the total volume \(V\). The erased side has at most half the remaining original volume, so the new total is at most \((V+u)/2<V-u\). Thus the erased original volume stays at most \(u\), and at most \(u\) original lines are lost. Isolated marks can be dropped. The terminal family has the asserted bounds. Applying the preceding repair procedure with \(a=\beta M/N\) and suitably small \(\eta\) costs an arbitrarily small additional fraction of \(M\) and keeps both kinds of expansion.

The incidence construction gives an obstruction even on such a block, after both pruning operations. [Varying spacings and uniform algebraic nonconcentration](ExpandingCharts.md)
