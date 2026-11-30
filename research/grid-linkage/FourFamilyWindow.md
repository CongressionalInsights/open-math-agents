# A forbidden five-by-five window for four-point lines

Take real projective marks in four disjoint roles. Within each role all displayed marks are distinct. Suppose there are distinct straight carriers indexed by the 25 cells \(0\le i,j\le4\), with cell \((i,j)\) containing
\[
             A_i,\quad B_j,\quad C_{i+j},\quad D_{i-j}.
\]
**Some line contains at least five marks.** This conclusion requires no curve hypothesis on the marks and no prescribed locations for the carriers.

The model comes directly from a candidate counterexample to Erdős 101. In the dual plane take the four families \(x=i, y=j, x+y=k, x-y=l\), taking all levels needed for an \(m\times m\) integer square. There are \(6m-2\) lines and \(m^2\) four-way crossings. Each parallel family also has a common projective point. Under duality those common points become lines with many marks. The theorem rules out removing these long lines by arbitrary repositioning while retaining the incidence data of even the displayed window.

## The cubic through one diagonal family

Suppose for a contradiction that every line contains at most four marks. Start with the nine marks \(A_0,\ldots,A_3,B_0,B_1,B_2,C_1,C_2\). Ten coefficients and nine homogeneous linear conditions give a nonzero cubic \(H\) vanishing at all nine.

For a lower corner \((u,v)\), take the six cells \((u+i,v+j)\) with \(0\le i,j\le2\) and \(i\ne j\). The two cyclic permutations of order three partition these cells into three rows and three columns. Their nine intersections are the three marks of each of the following lists:
\[
 (A_u,A_{u+1},A_{u+2}),\quad (B_v,B_{v+1},B_{v+2}),\quad
 (C_{u+v+1},C_{u+v+2},C_{u+v+3}).
\]
Each intersection is the unique meeting of its two distinct carriers, and the nine labels denote distinct points. The cubic nine-point theorem for two triples of lines forces the ninth zero whenever eight are known. [Projective nine-point proof](CubicProjectiveGrid.lean)

| Lower corner in order | Newly forced zero |
| --- | --- |
| (0,0) | \(C_3\) |
| (1,0) | \(C_4\) |
| (0,1) | \(B_3\) |
| (1,1) | \(C_5\) |
| (2,0) | \(A_4\) |
| (2,1) | \(C_6\) |
| (0,2) | \(B_4\) |
| (2,2) | \(C_7\) |

Hence \(H\) contains the five \(A\)'s, five \(B\)'s and seven marks \(C_1,\ldots,C_7\). Lean constructs this nonzero cubic and checks the eight applications with just the incidences within the window. [Formal theorem](FiveByFive.lean) · [Kernel verification](five-by-five-verification.json)

## Irreducibility and the other diagonal

The following arguments take place over the complex numbers so that Bézout applies directly. Any complex line contains at most four of the real marks: a complex line containing two distinct real points is their real line after complexification. Thus three linear factors, even allowing repetitions, could cover at most 12 of the 17 marks on \(H\).

The other reducible case is an irreducible conic and a line. In 23 cells (all but the two extreme sums), three designated marks are on \(H\). In each such cell at least one of those three marks lies on the line factor, since an irreducible conic cannot meet the cell's straight carrier in three points. At most four of the 17 marks lie on the line factor, and each of them occurs in at most five cells. This covers at most 20 cells. The contradiction proves \(H\) geometrically irreducible.

Reverse the column order by replacing \(j\) by \(4-j\). The fourth label is now \(D_{i+j-4}\) in the new indices. Repeating the argument gives an irreducible cubic \(G\) through the same ten \(A,B\) marks and through \(D_{-3},\ldots,D_3\). Two distinct irreducible cubics meet in at most nine distinct points by Bézout, hence the two cubics coincide. The central cell's carrier contains \(A_2,B_2,C_4,D_0\) on this irreducible cubic. A line meets it in at most three distinct points. This proves the assertion. The irreducibility count and the two Bézout applications are written proofs.

## What the window excludes at positive density

In an \(m\times m\) integer table with these sum and difference labels, even an arbitrary subset of cells having straight carriers and line cap four has size \(o(m^2)\). Indeed a fixed positive-density subset contains a translate of a positive integer dilation of the five-by-five square, by multidimensional Szemerédi. Translation and common dilation preserve both index equalities and distinctness in each role.

More generally, allow arbitrary finite sets of injective real labels for the roles, of size at most \(N\), with one assigned quadruple per selected carrier. Suppose the third and fourth labels are respectively the sum and difference of the first two on all the selected cells. The number of such carriers is \(o(N^2)\), uniformly over the labels. The positive-density extraction for the restricted sum in the third role supplies an arithmetic square with a common nonzero step. On that square the fourth labels have the required difference pattern as well. [Arithmetic square extraction](AdditivePatchDensity.md)

In an arbitrary arrangement, choosing four disjoint roles is possible on a positive fraction of its four-point lines: color every mark independently with four colors and retain lines of four distinct colors. Their expected fraction is \(24/4^4\). What this loses is control over which third and fourth marks recur across cells. For example, in the abstract array over \(U=\mathbb F_4^r\), take four separate copies of \(U\) and use the blocks \((a,b,a+b,a+\omega b)\), where \(\omega\notin\{0,1\}\). Any pair in different roles determines the whole block, and there are \(N^2/16\) blocks on \(N=4|U|\) marks. Yet even the first three fixed roles admit no three-by-three sum window: comparing cells \((0,1),(1,0)\) and then \((1,1),(2,0)\) gives \(a_1-a_0=b_1-b_0=a_2-a_1\), forcing \(a_2=a_0\) in characteristic two. This example concerns abstract blocks. Whether arbitrary dense **real straight-line** arrangements are impossible remains unresolved.
