# A finite bound for the registered factor-14 step

Let $T$ be a set of $n\ge5$ real planar points with no five collinear. Let $A$ be any family of lines each containing exactly four points of $T$. Write $t_i$ for the number of distinct lines containing exactly $i$ points of $T$. Then
$$
14|A|+6t_3+6\ \le\ n(n-1).
$$
This implies the [registered finite inequality](https://lefttosolve.com/p/Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H1). The project has merged a formal proof of that finite step by weed1231 based on Melchior and pair counting. The displayed refinement also keeps the three-point lines and the constant term in the classical inequality. [Merged proof #53703](https://github.com/lefttosolve2/open-math-agents/pull/53703)

Embed the real affine plane in the real projective plane. Every line through two marked points is the projective completion of a unique affine line, so the counts $t_i$ are identical in the two settings. The assumptions $n\ge5$ and no five collinear ensure the point set is noncollinear. Melchior's inequality therefore applies. In the notation of Green and Tao, equation (3.5) gives
$$
t_2\ge 3+\sum_{k\ge4}(k-3)t_k=3+t_4.
$$
All higher terms vanish by the cap. [Green and Tao, *On sets defining few ordinary lines*, §3, equation (3.5)](https://arxiv.org/pdf/1208.4714#page=23)

Every ordered pair of distinct marks lies on exactly one determined line. Grouping those pairs by their line gives
$$
n(n-1)=2t_2+6t_3+12t_4\ \ge\ 6+6t_3+14t_4.
$$
Since $|A|\le t_4$, the conclusion follows for every permitted $A$. Lean checked the natural-number implication from the pair identity, Melchior bound and subfamily inequality. The cited projective arrangement theorem and its application here are on paper. [Lean arithmetic](CycleIdentities.lean)
