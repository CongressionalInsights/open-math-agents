# Almost quadratically many four-point lines of any prescribed cross-ratio

**Proposition.** Fix a real number $r\notin\{0,1\}$ and $0<\varepsilon<1$. There exist arbitrarily large finite sets $W\subset\mathbf R^2$ with no five collinear and at least $|W|^{2-\varepsilon}$ distinct four-point lines on which the marks can be ordered with cross-ratio $r$. The first coordinates of all points of $W$ can be chosen distinct.

We use $\chi(a,b,c,d)=(d-c)(b-a)/((d-a)(b-c))$. The proposition rules out a power-saving upper bound even for one prescribed real $r$. The R7 hypothesis asks whether the density tends to zero uniformly in $r$. A density as small as $|W|^{-\varepsilon}$ is consistent with that hypothesis.

The construction adapts the concentric spheres and projection of Solymosi and Stojaković. The change is the coordinate alphabet. Powers of a real parameter give a box that grows slowly when the two additional marks have prescribed spacings. [Solymosi and Stojaković, Section 2.1](https://arxiv.org/abs/1107.0327)

## Choose the spacing

First suppose $r<0$. Choose $t=-r+\sqrt{r^2-r}>0$. For distinct inner points $p,q$, put $v=q-p$ and order the four points as $p-tv,p,q,q+tv$. In the affine coordinate that sends $p,q$ to $0,1$, the cross-ratio is $-t^2/(1+2t)=r$. For $r>1$ the value $1-r$ is negative. For $0<r<1$ the value $r/(r-1)$ is negative. Construct the corresponding negative value and permute the marks back. Swapping the middle two marks acts by $z\mapsto1-z$, and swapping the first two acts by $z\mapsto z/(z-1)$. Both operations are involutions.

## A coordinate box closed up to a small increase in size

Choose an integer $k$ with $1/k\le\varepsilon$. If $t$ is transcendental, set $h=4k$. If $t$ is algebraic of degree $e$ over $\mathbf Q$, set $h=\min(e,4k)$. For each integer $m\ge2$ define
$$
 A_m=\left\{\sum_{j=0}^{h-1}a_jt^j: a_j\in\{0,\ldots,m-1\}\right\}.
$$
The first $h$ powers of $t$ are rationally independent, so $|A_m|=m^h$. Let $h'$ be the rational dimension of the span of $1,t,\ldots,t^h$. Every element of $B_m=(1+t)A_m-tA_m$ has integer coefficients of absolute value at most $2m$ in these $h+1$ powers. When $h'=h+1$, this gives $|B_m|=O_h(m^{h+1})$. When $h'=h$, write $t^h$ as a fixed rational combination of the previous powers. A common denominator turns all coefficients into integers of size $O_{t,h}(m)$, giving $|B_m|=O_{t,h}(m^h)$. In both cases $A_m\subseteq B_m$ by taking both inputs equal.

## Choose the radius and distance

Fix an integer $D\ge48k$ and let $m$ tend to infinity. For $x,y\in A_m^D$, each squared norm $\|x\|^2$ and each squared distance $\|x-y\|^2$ is an integer polynomial in $t$ of degree at most $2h-2$. Each coefficient has absolute value at most $Dh m^2$, by expanding coordinatewise. Each of these two quantities takes $O_{D,h}(m^{s})$ values, where $s=2(2h-1)$.

A single sphere therefore contains a set $P\subseteq A_m^D$ of size $\gg m^{hD-s}$. This tends to infinity. Among ordered distinct pairs of $P$ choose a common positive squared distance $J$ attained by $\gg m^{2hD-3s}$ pairs. All constants in the remainder may depend on $t,h,D$.

For every selected pair $p,q$, adjoin $p-t(q-p)$ and $q+t(q-p)$ to $P$. Call the resulting set $S$. If $\|p\|^2=\|q\|^2=R$, the two added points have squared norm $R+t(1+t)J>R$. Thus $S$ lies on two spheres, and every affine line meets $S$ in at most four points. Each selected pair gives four distinct points with the prescribed spacing. A line contains at most two inner points, so it accounts for at most two selected ordered pairs. Consequently there are $\gg m^{2hD-3s}$ distinct lines of the chosen shape, while $|S|\le|B_m|^D=O(m^{h'D})$.

## Pass to the plane and compare powers

Choose a linear map $\mathbf R^D\to\mathbf R^2$ whose first coordinate separates the finite set $S$ and that preserves noncollinearity of every noncollinear triple of $S$. Each desired inequality excludes the zero set of a nonzero polynomial in the matrix entries. For the triple condition, its two independent difference vectors can be sent to the standard basis. Finitely many such exclusions admit a simultaneous choice. The map preserves affine parameters on every selected line. Projected lines stay distinct since a merger would make a previously noncollinear marked triple collinear. The image $W$ has $|S|$ points and retains the four-point cap.

It suffices to check $2hD-3s>(2-1/k)h'D$. We have $3s=12h-6<12h$. If $h'=h$, the exponent margin before the $3s$ loss is $hD/k\ge48h$. If $h'=h+1$, then $h=4k$ and
$$
 2hD-(2-1/k)(h+1)D=\big((h+1)/k-2\big)D
 > 2D\ge 96k>12h.
$$
The strict margin absorbs the constants for all sufficiently large $m$. As $|P|$ tends to infinity, the construction gives arbitrarily large $W$. This proves the proposition.

The companion Lean file checks the coordinate identities, the cross-ratio reordering algebra, and the exponent inequality for the growing-dimension case. The finite construction, pigeonholing, and generic projection are proved here on paper. [Lean calculations](PrescribedShapes.lean)
