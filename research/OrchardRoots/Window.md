# Reading one mark from a different role in an angular neighborhood

## The original-line statement

[Window.opposite](OppositeMarks.lean) concerns any family $T$ of distinct four-point lines among $n$ real points with no five collinear. Choose three different marks $(y,x,z)$ per line. The choice can vary by line. At each point order the incident lines of $T$ by slope in a common nonvertical chart, as in [Angular](Angular.md).

Fix an integer $C>0$. There are integers $s\ge b>0$, an arity $r$ and one [algebraic list rule](PointList.lean) $D$. Take **any** subfamily $A\subseteq T$ and any $s\le m\le n$. Fewer than $n^2/C$ lines of $A$ fail the following test.

For a target line $l$, use only **other** lines $j\in A$ with $y(j)=y(l)$ and with angular positions differing by less than $m$ in the full pencil of $T$ at that point. Both earlier and later positions are allowed. Erase an arbitrary set $W$ of source marks satisfying $b(|W|+1)\le m$. Now a tuple of $r$ scalar coordinates read solely from the surviving $x(j)$ gives a list containing $z(l)$. The pivot coordinates are unnecessary. Two lines of the same pencil cannot share a second mark, so none of the source marks is on the target line.

The [total number of candidates](WindowCount.lean) over **all** input tuples for this target is at most

$$(4m)^r(\deg D)^2.$$

For a fixed angular window this is independent of $n$. The rule is uniform even when the window grows. The exceptional lines may vary with the window and subfamily. A calculation respecting the test can use different input tuples for different deletions. No uniqueness or computational efficiency is asserted.

## Why the roles can differ

The [earlier angular argument](Angular.md) predicts a reading from earlier observations of that same kind. To obtain a different mark we need other actual four-point lines linking the two sets of labels. A triangle counting argument produces many such links within one small sample.

1. Suppose $A_0$ is a family of at least $n^2/C$ failures. Use the [sweep partition with angular keys](PencilPartition.lean). At scale $m$ there are at most $5n^2/m^2$ cells, each with at most $13m$ point labels. A key specifies a cell and pivot and guarantees the angular proximity of all its lines. The number of keys is at most $74n^2/m$. Each cell contains at most $169m^2$ lines. Thus [some cell](BalancedCell.lean) has at least $m^2/(10C)$ failures and at most $169000Cm$ keys. Keep only the failures in this cell.
2. Record the triples $(x,z,\mathrm{key})$. Any two entries identify the original record. Connect their three alphabets by the three sides of each such triangle. The graph has $O_C(m)$ vertices and $\Omega_C(m^2)$ edge-disjoint triangles. The triangle removal lemma gives $\Omega_C(m^3)$ triangles including all incidental ones. Each triangle specifies a key $c$ and an original record whose $x$ occurs at $c$ and whose $z$ occurs at $c$, possibly in different records. Some $c$ therefore gives at least $m^2/K$ original records for a constant $K(C)$. See [TableTriangles](TableTriangles.lean), [TableExtraction](TableExtraction.lean) and [the return to record IDs](TablePull.lean).
3. Let $V$ be the failures at this single key $c$. We have found [a family of four-point lines](FanRectangle.lean) whose first marks lie in $x(V)$ and last marks lie in $z(V)$. These lines need not themselves pass through the pivot of $V$. Keep at least half by [pruning](CrossSubsample.lean) to a point set $H$ with minimum degree at least $|H|/(338K)$ and $|H|\ge m/(2K)$. Each retained line meets $Y=x(V)\cap H$.
4. A surviving last mark belongs to $z(V)$, so it equals $z(l)$ for an original failed line $l\in V$. Apply [uniform recovery](UniformRecovery.lean) on $H$ with pivot set $Y$. Exclude the requested $W$ **and** $x(l)$. The size and deletion bounds are ensured by the choice of $s,b$. The inputs are now all from $x(j)$ with $j\in V$ and $j\ne l$. These satisfy the window condition at $y(l)$, contradicting failure. See [ReadAcross](ReadAcross.lean).

Step 4 works even though only the two cross-pair roles were specified in step 2. The other marks need only be original labels of the small sample. This is also why the proof uses a local sweep cell. In an arbitrary ordering of the sources the remaining labels on the cross pairs need not fit in a sample of comparable size.

What is missing for a solution is a constraint relating the input tuples at **different** pivots. The argument gives no common partition into bounded blocks with repeated matches on both sides. The full Erdős and Green problems remain open in these files.
