# Bipartite graphs occur in the row-pair lift

For any finite simple bipartite graph $G=(V,E)$, there is a real projective planar configuration with at most three marks on each line and a distinguished base mark $p$, with two other marks in each selected row through $p$. There is one chosen lift per row and one allowed direction mark per edge of $G$. The induced direction graph on these chosen lifts is exactly $G$. For every edge, its direction mark is opposite $p$ in a marked complete quadrilateral.

In particular, there is no uniform fixed-biclique exclusion based just on the line caps and linear sizes, even in row-pair lifts. For any $h$, take $K_{h,h}$ and pad with isolated vertices so $|E|\le|V|$. This leaves the selected direction family of size at most the number of chosen lifts. These examples do not have fixed positive edge density. Introducing a distinct allowed direction for each edge costs that many marks, which is the distinction between a finite biclique and an unrestricted dense counterexample.

## Formal projective marks

Work first in a real vector space with independent vectors $H,e_i$ for $i\in V$. Use the projective marks
$$
 p=[H],\qquad a_i=[e_i],\qquad b_i=[e_i+H],
 \qquad q_{ij}=[e_i-e_j]\quad(ij\in E).
$$
Distinct vectors in this list are nonproportional, with $q_{ij}$ listed only once for each unordered edge.

All direction marks lie in the vector space where the $H$-coefficient and the sum of the $e_i$-coefficients both vanish. The subspace contains none of the other marks. Any three direction marks are projectively independent: any three distinct edges of a simple bipartite graph form a forest, and their signed difference vectors are independent by removing leaves. Thus a line with two direction marks has exactly those two marks.

The line through $p$ and $a_i$ contains precisely $p,a_i,b_i$, and the line through $p$ and a direction mark contains no other mark. For a line joining an $a_i$ or $b_i$ to an $a_j$ or $b_j$ with $i\ne j$, the supports in the $e$-coordinates restrict all further marks to those with the same two indices. It contains neither $p$ nor any further mark of the $a,b$ types. The only possible additional mark is $q_{ij}$, which occurs if $ij\in E$ and both endpoints are of the same type. This proves the cap of three in the formal arrangement.

## Projecting and recovering the lift

Choose a generic real linear map to $\mathbb R^3$, preserving independence of every originally independent pair and triple of the marked vector representatives. Also preserve independence of each pair of formal differences $e_i-e_j, e_s-e_t$ for unequal unordered pairs, including pairs outside $E$. All these conditions are finitely many nonzero minor conditions and are attainable simultaneously. The projectivization of the image preserves the cap of three and every intended incidence.

Fix a chart with $p$ horizontal at infinity and all other marks finite. Write the image of $H$ as $(1,0,0)$ in the resulting basis, and that of $e_i$ as $U_i=(x_i,y_i,z_i)$ with $z_i\ne0$. The chosen row endpoints are
$$
 (x_i/z_i,y_i/z_i),\qquad ((x_i+1)/z_i,y_i/z_i).
$$
Their signed horizontal gap is $1/z_i$. Dividing the first endpoint's homogeneous representative with last coordinate one by that gap gives exactly $U_i$. Its difference with $U_j$ has direction $[U_i-U_j]$, which equals one of the marked directions precisely when $ij\in E$, by the extra pair exclusions.

For each edge the lines $pa_i b_i,\ pa_j b_j,\ a_i a_j q_{ij},\ b_i b_j q_{ij}$ have the six indicated distinct intersections, with no three of these lines concurrent. They form the required complete quadrilateral. A change to a chart avoiding all marked points gives a finite Euclidean configuration with the same cap.
