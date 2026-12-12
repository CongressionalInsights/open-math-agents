# From the R5 count to disjoint families of joins

**Later result.** [Two curves suffice](Cross.md) proves the cubic conclusion for aligned joins and reduces both original questions to sparse pairing alone.

The theorem `OrchardRoots.Energy.many_joins` in [Family.lean](Family.lean) uses the energy from [Green 69 reduction R5](../../reductions/Green69.green_69.R5.lean). Let $A$ be a set of $n$ points with at most $k$ points on a line. Take a table $T$ of collinear triples in disjoint roles $X,Y,Z\subseteq A$. Any two entries determine the third in the table. A physical line may support several records.

Suppose $k,n>0$ and the R5 energy is at least $\eta n^5$, with $\eta>0$. For any integer $m\ge0$ satisfying $4mk\le\eta n$, the theorem produces a set of base triples of size at least

$$
\frac{(\eta/2)(\eta/4)^m}{(m+1)^2 k^2}\, n^2.
$$

There are $m$ transfers on these triples. Every transfer fixes the middle point. For each other role, two image points agree exactly when the corresponding source points agree. All $(m+1)$ families, including the base triples, use distinct physical lines, even across different source triples. The hypotheses about the third moment, the first transition count and the quartic polynomial in R5.H3 are unnecessary for this conclusion.

## 1. Encode a cube by a record and three labels

A term of the energy supplies the following eight entries, with the equal symbols indicating the same elements of the table alphabets.

| Row | First pair of columns | Second pair of columns |
| --- | --- | --- |
| $P$ | $(P,b,c)$ | $(P,d,e)$ |
| $Q$ | $(Q,b',c)$ | $(Q,d',e)$ |
| $R$ | $(R,b,f)$ | $(R,d,g)$ |
| $S$ | $(S,b',f)$ | $(S,d',g)$ |

Take $(P,b,c)$ as the base and $(Q,S,d')$ as the anchor. They determine the whole display. In the top two rows, first recover $b'$ from $Q,c$, then $e$ from $Q,d'$ and $d$ from $P,e$. The bottom two rows follow from $S,b',d'$ and $b$. This works even when some labels coincide. [Cube.lean](Cube.lean) proves that the energy is bounded by the number of usable pairs of base and anchor.

The anchor sends $(P,b,c)$ to $(R,b,f)$. The lookup $P\mapsto R$ uses the second pair of columns, while $c\mapsto f$ uses rows $Q,S$ of the first pair. Both are reversible on their domains. Given $P,R$, at most $n^2$ anchors make this transfer, since $d,d'$ recover $Q,S$. A fixed target line contains at most $k$ possible first points. At most $kn^2$ anchors per base can therefore hit it.

## 2. Choose common transfers

There are at most $n^2$ records and $n^3$ anchors. At least $(\eta/2)n^2$ records have at least $(\eta/2)n^3$ usable anchors each. After choosing $r<m$ anchors, forbid the base line and the $r$ image lines separately at each surviving record. This excludes at most $(r+1)kn^2\le(\eta/4)n^3$ anchors there. Averaging selects a common new anchor that keeps at least $\eta/4$ of the records. [Transfer.lean](Transfer.lean) proves the selection by induction.

## 3. Keep the line IDs disjoint

A line contains at most $k^2$ ordered choices for the first two marks. Each slot is an injection on records. Consequently at most $(m+1)k^2$ base records use a given line anywhere. Choose a maximal subset with pairwise disjoint sets of lines. Each selected record accounts for at most $(m+1)^2 k^2$ preselection records, giving the displayed bound. [Family.lean](Family.lean) decodes each surviving line back to its unique record and slot. This defines one consistent marking for the entire family.

## 4. The remaining geometry

[Green.lean](Green.lean) is the reduction submitted in [PR 260977](https://github.com/lefttosolve2/open-math-agents/pull/260977), Git blob `49dee666f7744c534f8944ca0d2aa2dd9a353789`. Its H2 asks whether sufficiently many such aligned families at positive density force a linear number of points on one cubic. [High.lean](High.lean) proves that H2 implies the exact upstream R5.H3. [HighCubic.lean](HighCubic.lean) now proves R5.H3 directly, by retaining the original cubes and applying [the endpoint theorem](Endpoint.lean) in eight roles.

[Joint.lean](Joint.lean) checks that the conjunction of Green 69 and Erdős 101 is equivalent to this H2 together with the low-energy statement R5.H4. A second sufficient pair is H2 together with the sparse matching statement H1 of the submitted reduction. See [Remaining.lean](Remaining.lean) for the subsequent equivalence with R5.H4 alone.
