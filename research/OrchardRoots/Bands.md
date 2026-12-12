# Counting near an arbitrary pencil

[ReferenceZone.lean](ReferenceZone.lean) proves the following estimate directly for the original four-point lines.

Take $n$ real points $S$ with no five collinear. Shear once so the numbers $X_p=x_p+h y_p$ are distinct. Write $f_p(t)=y_p+tX_p$. A line through two sample points corresponds to an event $(t,w)$ with $f_p(t)=w$ for its marks. Its **code** is $\{q\in S:f_q(t)>w\}$. Distance counts the coordinates where two codes differ. Ties are excluded.

Fix any point $a$ in the plane, possibly outside $S$. Its pencil supplies the codes at $(s,f_a(s))$ for all real $s$. Take $Q\subseteq S$. Let $T$ be any collection of four-point lines meeting $Q$ whose codes are each within distance $d$ of a code of this pencil. The parameter $s$ can vary by line.

For each integer $C>0$ there are $M,K$ independent of everything else such that $n,d\ge M$ imply

$$ C|T|\le nd+K(|Q|+1)d. $$

In particular, a set of $o(n)$ points meets $o(nd)$ of these lines when $n,d\to\infty$. This uniformity in $a$ lets us sum the bound over independently chosen neighborhoods in [Pairs](Pairs.md).

## Counting blocks without perturbing tied events

Subtract $f_a$ from each wire. The reference graph is now horizontal. For each index $i$ track the wires with strictly fewer than $i$ wires above them. A change in this set requires a tie at the boundary. At one time at most eight wires can be at that boundary. The proof uses connectedness of the time interval, with separate open sets on the two sides of the change. See [MovingCut](MovingCut.lean) and [CrossingTimes](CrossingTimes.lean).

Choose $1\le m\le\min(n,d)$. At an event with $b$ wires strictly above, use all $m$ indices $b<i\le b+m$. For each $i$ count the distinct earlier boundary times for levels $i$ and $i-m$ together and divide this count by $m$, rounding down. The index and the quotient specify a block.

* [BandCell](BandCell.lean) bounds the total number of possible marks in a block by $21m$ and its code diameter by $26m$. It counts wires swept by the two boundaries during the time interval.
* [LocalSlots](LocalSlots.lean) bounds the number of usable blocks times $m$ by $4100000\,nd$. Except at the initial interval, a block can charge $m$ earlier boundary times close to the reference pencil at radius $d+100m$. Each crossing pays for only boundedly many levels. [NearTimes](NearTimes.lean) applies the [zone estimate](Uniform.md) to these crossings.

Consequently $nd<C|T|$ forces a block with at least $m^2/(4100000C)$ events, by counting the $m$ copies of each event. The same observation works on every subfamily.

## Removing the dense blocks

Choose $m$ large enough in terms of $C$ alone. Apply the [two-set covering result](Uniform.md) to the wires of $Q$ at segment length $26m$ and reference radius $d$. It gives $O_m((|Q|+1)d)$ sets, each of bounded size. Apply the same finite [algebraic recovery rule](Broad.md) to each set and list every line determined by two outputs. The resulting list has size $O_C((|Q|+1)d)$.

Suppose the lines left off the list still satisfy $nd<C|T_{\rm left}|$. Find the dense block above and then a dense subconfiguration on $B$ whose points can be recovered from any sufficiently large fixed fraction of $B$. For each line mark a point in $Q$ and a different pivot. Some pivot occurs on order $m$ lines. From the first to the last event at this pivot, the intervening marked points in $Q$ change sign. They are distinct because the pivot and one more point determine the line.

Two of the bounded sets cover those changes, so one contains a fixed fraction of $B$. Its outputs include all of $B$, forcing a previously omitted line onto the list. See [ZoneFamily](ZoneFamily.lean), [ShallowCatalog](ShallowCatalog.lean) and [BankHit](BankHit.lean). Adding back the listed lines gives the claimed estimate.
