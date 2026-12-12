# A bounded number of pivot readings at every sample size

The inputs in [Shift](Shift.md) can be used to list all the points of a single dense block. Its polynomial tests can grow with the block size. Here the same tests work at **every** sufficiently large sample size. Different target labels may use different input tuples.

## Statement

[Recover.dense_recovery](DenseRecovery.lean) starts with the original real plane sample $S$ of $n$ points with no five collinear and any family $T$ of at least $n^2/C$ exact four-point lines. Fix integers $C>0$ and $h\ge2$. Put $R=hC$, $L=140\cdot32R^2$, and $r=4\cdot624L$.

There are a constant $m$ and a fixed [algebraic list rule](PointList.lean) $D$ on $r$ real inputs. For $n\ge Rm+1$, choose $U\subseteq T$ retaining at least a $1-1/h$ fraction and keep the point set $B$ of all its original marks. Make this selection before seeing any of the following requests.

* Each request specifies a point $p\in B$ and any set $Y\subseteq B$ meeting every line of $U$. Requests can repeat and use different pivot sets $Y$.
* A set $W$ of other marks can also be forbidden. With $q$ requests the allowed budget is
  $$4R^2\big(|W|+(52m+1)q\big)\le n.$$

Each request gets its own group $A\subseteq B$ of at most $52m$ points. **The groups are pairwise disjoint and avoid $W$ and all requested points.** A tuple of $r$ scalar coordinates of points in $Y\cap A$ lists the requested point and every point of $A$. The number of possible plane outputs from one tuple is at most $(\deg D)^2$, where $\deg D$ denotes the sum of the test degrees in the two output variables. The tuple can repeat entries.

In particular there are linearly many disjoint groups for any one point, including a point in the pivot set itself. The conclusion does not put all of $B$ on one curve. A common list with one fixed input tuple could only contain boundedly many points.

## The local argument with deletions

First work on an $n$-point sample where each label is on at least $n/R$ selected lines. Forbid a set $W$ of at most $n/(4R)$ points. Work at one fixed scale $m$ sufficiently large in terms of $R$.

1. Look at the selected lines avoiding $W$. Call a point outside $W$ remote if it is in no dense block of these lines at scale $m$ and denominator $L$. Such a block has at most $13m$ points, at least $m^2/L$ lines, and minimum degree at least $m/L$. All its selected lines retain all four marks. Fewer than $n^2/(32R^2)$ of the avoiding lines touch a remote point, since otherwise the [sweep](Sweep.md) applied to them alone supplies a qualifying block. Each remote point has at least $n/(2R)$ avoiding lines. Counting incidences gives fewer than $n/(4R)$ remote points. See [RemoteLabels](RemoteLabels.lean).
2. Every chosen point $p$, even if forbidden or remote, has two distinct selected lines through it on each of which the other marks avoid both exceptional sets. Each excluded mark different from $p$ costs at most one line through $p$. Take two other marks on each of those lines. These four labels determine $p$ by intersection. See [ClearPencil](ClearPencil.lean).
3. Choose one qualifying block for each of the four labels. All four blocks avoid $W$. Their union is $A$. In each block select $624L$ scalar readings of its pivots forcing the pivot velocities to vanish. Every injective placement preserving and reflecting collinearities and fixing these pivots is subject to a six-location list at every label of this block, by [exact lists](ExactLists.lean). See [LocalControl](LocalControl.lean).
4. Concatenate the four input tuples. On $A\cup\{p\}$ use [one simultaneous displacement](SharedControl.lean) with these inputs. Its tests depend only on $r$ and the size bound $52m+1$. It fixes each point whose coordinates are forced stationary by the velocity equations. For any label in several blocks give it the six-location list from just one containing block. Restriction to that block preserves all the required pivot constraints. Hence its image belongs to this list, so the displacement must fix the label and the tests must detect it. Now all four labels in step 2 stay fixed. Preservation of their two incidences forces $p$ itself to stay fixed. The same tests therefore detect $p$. See [JoinBlocks](JoinBlocks.lean) and [UniformRecovery](UniformRecovery.lean).

For the original statement [prune once](PinnedDensity.lean) to minimum degree at least $n/R$ and size at least $n/R$. In [LinearRequests](LinearRequests.lean), after each request forbid the entirety of its group for every later request. The budget guarantees enough room at every step. All rules and group bounds were chosen before the sample or any requests.
