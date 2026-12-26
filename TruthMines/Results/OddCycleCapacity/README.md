# A polynomial gain in the capacity excess of odd-cycle complements

For $k\ge 5$ let $G=\overline{C}_{2k+1}$. Use the leaf count $r=d(1)$
of [Zhu's binary expansion](https://arxiv.org/abs/2402.10025),
where $d(m)=1$ for $m\ge k$ and $d(m)=d(m+1)+d(2m)$ for $1\le m<k$.
Then

$$\Theta(G)-2 \ \ge\ \frac{k^{1/320}}{2r\,2^r}
\ \ge\ \frac{k^{1/320}}4\left((2^r+1)^{1/r}-2\right).$$

See `capacity_lower` and `capacity_comparison` in
[Main.lean](Main.lean), using the strong-power definition of Shannon
capacity. The rightmost comparison is with Zhu's Theorem 1.1.

## Relation to the asymptotic question

[Agentic Information Theory, related question (ii)](https://www.gokhanmergen.com/agentic-information-theory/problems/shannon-capacity-odd-cycle-complements.html)
asks how fast this excess decays. Zhu's $r$ counts the partitions of
$2(k-1)$ into powers of two. It is $r$ that grows quasi-polynomially,
and the excess in Zhu's bound is of order $2^{-r}/r$.

The starting point here is the idea of leaving a whole subtree free from
[Mergen's December 2026 preprint](https://www.gokhanmergen.com/agentic-information-theory/papers/shannon-capacity-odd-cycle-complements.html).
The general construction there releases at most one subtree per pattern,
of width at most $d(4)\le r/4$. Its gain in the excess tends to within
$o(1)$ of $r/(r-d(4))$, hence is bounded. We allow shortcuts across
many levels, even at interior inputs. They reduce the mean number of
fixed coordinates to $o(r)$ at a polynomial rate in $k$.

This improves the asymptotic lower bound. The exact decay remains open,
and the argument retains Zhu's $r$ in the exponent. The explicit estimate
is conservative and gives no new small-cycle records.

## From patterns to capacity

A pattern fixes some letters in $1,\ldots,2k$ and leaves all remaining
coordinates free. Give it mass $2^{-f}$ if it fixes $f$ letters.
Two patterns must have fixed letters differing by one somewhere.
Every pattern must also have a **hit**, a fixed $1$ or $2k$, so we can
add a separate all-zero word. The ordinary patterns have mass one in total.

Write $a_n=\alpha(G^{\boxtimes n})$. A pattern of width $r$ and an
additional suffix of length $t$ together have $r+t-f$ free coordinates,
which can carry an optimal code of that length. This proves

$$a_{r+t}\ \ge\ a_t + \sum_p a_{r+t-f_p},$$

where the first term comes from the extra all-zero word. For $z>2$,
Bernoulli's inequality gives

$$z^{-f}\ge 2^{-f}\bigl(1-f(1-2/z)\bigr).$$

If the mean $\sum_p f_p 2^{-f_p}$ is at most $C\ge1$, take
$z=2+1/(C2^r)$. Then $z^{-r}+\sum_p z^{-f_p}>1$, since $r2^{-r}\le1$.
If capacity were below $z$, the positive sequence $a_n/z^n$ would
tend to zero. At a prefix minimum attained at $n\ge r$ the recurrence
and this strict inequality contradict minimality. These steps are in
[Fill](Fill.lean), [Recurrence](Recurrence.lean),
[Characteristic](Characteristic.lean) and [Capacity](Capacity.lean).

## Repeated shortcuts

At side $m$, each input $1\le x\le 2m$ has a family of mass $1/2$.
Patterns separate within each family and across consecutive inputs.
Endpoint inputs must produce a hit. For the root we combine the
families of inputs 1 and 2. At an ordinary split, choose a fair bit $b$
and independently sample the two families at

$$ (m+1,x+2b),\qquad (2m,2x-b). $$

The right child in a modified split carries two signals. For
same-parity inputs in increasing order and patterns that fail to
separate, a high signal persists upwards and a low signal persists
downwards. Either signal provides a hit.

* For $b=1$ with a high signal, put $y=x+2$ and replace the split
  at $(m+1,y)$ by just $(m+2,y)$. Leave all $d(2m+2)$ other slots free.
* For $b=0$ with a low signal, put $y=x$ and use just $(m+2,y+2)$,
  freeing the same slots.
* In the other cases use both children of the ordinary split at
  $(m+1,y)$.

Keeping one left family and freeing the whole right subtree preserves
mass. On consecutive left inputs $y,y+1$ the only problematic pair of
grandchild labels is $y,y+3$. When both splits are ordinary, their
right children separate this pair. When a shortcut would cause it,
the signal must persist to the other pattern unless the first right
children already separated. The other pattern therefore takes the
same shortcut. See [Release](Release.lean) and [Prune](Prune.lean).

To carry signals, follow the chain of ordinary left children, allowing
recursive savings in its right subtrees. Fold the surplus letters of
each terminal path alternately onto the last two letters of the target
path, except at side $2k-4$, where the fold is at the low end.
At side $k-1$, input $x\ge k$ with bit 0 gives the high signal.
At side $k-2$, input $x<k-2$ with bit 1 gives the low signal.
The end folds enforce persistence. Pairing complementary bits down
the chain proves that every input at side $m$ with $2m+3\le k$
takes a shortcut with probability at least $1/16$.
See [Signals](Signals.lean) and [Frequency](Frequency.lean).

## Mean cost

Let $U(m)$ bound the normalized mean fixed count for each input, and
$V(m)$ the corresponding bound for families carrying signals. Sufficient
budgets for the two recursive steps satisfy

$$
\begin{aligned}
U(m)&\ge V(2m)+U(m+2)+\tfrac{15}{16}U(2m+2),\\
V(m)&\ge V(m+1)+U(2m).
\end{aligned}
$$

The first step is used only when $2m+3\le k$. Otherwise the full width
suffices. The choices

$$U(m)=2(m/k)^{1/320}d(m),\qquad V(m)=\tfrac{129}{128}U(m)$$

work by Bernoulli's inequality and the elementary comparisons
$d(m+1)\le m d(2m)$ and $d(2m)\le 3d(2m+2)$.
[Dimension](Dimension.lean), [Estimate](Estimate.lean) and
[Construct](Construct.lean) prove these estimates and build both kinds
of families simultaneously. Using $C=U(1)$ gives the stated bound.
