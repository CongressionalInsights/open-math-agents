# How often does even one reciprocal join belong to the arrangement?

Let \(N\) be the number of original real projective wires. Select \(M\) distinct crossing points of multiplicity between three and a fixed cap \(k\). In the fourfold problem take just the fourfold points. Choose a chart making these points finite. Consider ordered four-cycles of distinct wires with distinct selected vertices
\[
 P=A_1\cap A_2,\quad Q=B_1\cap B_2,\quad
 U=A_1\cap B_2,\quad V=A_2\cap B_1.
\]
Require the two pencils at \(P,Q\) to have no common original wire. The line \(J=UV\) exists for every such cycle. Call the join original when it is one of the \(N\) wires, and external otherwise. Let \(C\) count these cycles.

**At positive density only an \(O_{k,\delta}(1/N)\) fraction of the cycles can have an original join.** In contrast, a positive fraction of all cycles have external joins carrying only a bounded number of selected points. They determine \(\Omega_{k,\delta}(N^4)\) distinct such lines. Here positive density means \(M\ge\delta N^2\). The conclusions also hold for counts of distinct eligible pencil pairs with at least one such cycle, up to factors depending on \(k\).

## Reconstruct the cycle from the reciprocal vertices

For fixed ordered \(U,V\), choose an ordered pair of original wires at each: \((A_1,B_2)\) at \(U\) and \((A_2,B_1)\) at \(V\). These choices recover \(P,Q\) uniquely. There are at most \(K=[k(k-1)]^2\) choices, including invalid ones. If an original wire \(w\) contains \(d_w\) selected points, it supplies at most \(K d_w(d_w-1)\) cycles with that join. Each such point uses at least two other wires on \(w\), and different points use disjoint sets of other wires. Thus \(d_w\le (N-1)/2\), while \(\sum_w d_w\le kM\). The total number of original-join cycles is \(O_k(MN)\).

The graph on wires that joins pairs crossing at selected points has at least \(3M\) edges. Its ordered four-cycle count with repetitions allowed is at least the fourth power of its average degree, by the adjacency-matrix trace bound. Repeated-wire walks cost \(O(N^3)\). Equal centers cost \(O_k(M)\); centers sharing an original wire cost \(O_k(MN)\) by the same sum of squares and boundedly many choices of spokes. Disjoint pencils give four distinct vertices. Therefore
\[
                  C\ \ge\ (6M/N)^4-O_k(N^3).
\]
In particular \(C=\Theta_{k,\delta}(N^4)\) at fixed density. A fixed pencil pair permits at most \(K\) choices. The estimate also covers a rule that picks the most favorable comparison available for each pair, provided the two mixed vertices in that comparison must be selected. The obstruction to a positive fraction already follows from pair uniqueness and the cap.

## External joins of high multiplicity in the real plane

Let \(s_J\) count selected points on an external line \(J\). Each original wire meets it once projectively, and each selected point uses at least three such wires. Hence \(s_J\le N/3\). The real Szemerédi–Trotter theorem for \(M\) distinct points bounds the number of distinct lines containing at least \(r\ge2\) of them by \(O(M^2/r^3+M/r)\). Its hypotheses apply to the selected points and the finite set of joins in the chosen affine chart; parallel joins are allowed. A join of \(s_J\) points supports at most \(K s_J(s_J-1)\) cycles. Summing over dyadic ranges starting at \(r\) gives
\[
  \#\{\text{cycles with external }J,\ s_J\ge r\}
       =O_k(M^2/r+MN).
\]
Indeed each range beginning at \(s\) costs \(O_k(M^2/s+Ms)\). The first terms sum from \(r\), the second up to \(N/3\). [Szemerédi–Trotter incidence theorem](https://en.wikipedia.org/wiki/Szemer%C3%A9di%E2%80%93Trotter_theorem)

At fixed positive density choose a sufficiently large constant \(r=r(k,\delta)\). For large \(N\), at least half of all cycles then have external joins with fewer than \(r\) selected points. In fact *any* set of \(o(N^4)\) lines, chosen after seeing the cycles, carries \(o(N^4)\) cycles: first divide by \(N^4\), bound the high-multiplicity contribution by \(O_k(1/r)+o(1)\), and bound the rest by \(Kr^2\) per line. Let \(r\) grow after taking the limit. Consequently even a list of all joins from a bounded number of auxiliary lines per original wire would capture a vanishing fraction.

## Two real controls

* **Near-quadratic four-point construction.** The expanding construction has cap four and \(M=N^{2-o(1)}\) selected fourfold points after duality. Its ratio \(M/N^2\) tends to zero. Here \(C=N^{4-o(1)}\) and at most an \(N^{-1+o(1)}\) fraction of cycles have original joins. Taking \(r\) a sufficiently large constant times \(\max(2,N^4/M^2)\) makes the external high-multiplicity tail at most half the main count for large \(N\). Each remaining line carries at most \(Kr^2=N^{o(1)}\) cycles. Thus \(N^{4-o(1)}\) distinct external joins occur in this actual configuration. [Construction](ExpandingCharts.md)
* **Cubic triples attain the original-join upper bound.** Dualize the marks \((t,t^3)\) for integer \(-h\le t\le h\), with \(N=2h+1\). Distinct labels give a triple exactly when their sum is zero, by the cubic line section, and every line has at most three marks. There are \(\Theta(N^2)\) triple vertices. Take \(a,b,d\) in \([-h/10,h/10]\) and use the four selected triples
\[
 U=(d,a,-a-d),\quad V=(d,b,-b-d),\quad
 P=(a,b,-a-b),\quad Q=(-a-d,-b-d,a+b+2d).
\]
Exclude equalities among the seven different linear forms giving the labels. These are a fixed finite union of proper planes and cost \(O(h^2)\) choices. (The seven forms are \(a,b,d,-a-d,-b-d,-a-b,a+b+2d\).) Then the pencils at \(P,Q\) are disjoint and the reciprocal points \(U,V\) share the original wire \(d\). The ordered data recover the shared label and the two membership labels \(a,b\), up to at most a constant number of choices. This gives \(\Theta(N^3)\) original-join cycles out of \(\Theta(N^4)\), even with every primal mark on one irreducible cubic.

The three freely formed reciprocal joins in the dual Pappus theorem still concur. Positive density forces many **different** external joins and cannot make even one join original on a positive fraction of eligible pencil pairs. A contradiction via five original wires would require a much rarer configuration, or a use of concurrence that works for external lines. These counts settle the proposed positive-fraction target and leave both root conjectures open. [Six-crossing template](SweepOrder.md)
