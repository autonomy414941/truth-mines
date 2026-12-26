# Strict growth of fraction-graph capacity above every integer

For integers $k\ge2$ and $q>0$,

$$p>kq\quad\Longrightarrow\quad\Theta(E_{p/q})>k.$$

In particular, for **every** $p/q\ge2$, the Shannon capacity of
$E_{p/q}$ strictly exceeds its independence number if and only if
$q\nmid p$. The Lean theorems are `strict_growth` and `strict_iff`
in `TruthMines.Results.IntegerCapacity`. The graph on $p$ vertices has distinct
residues adjacent at cyclic distances strictly less than $q$.

[Van Soest, §§6.2 and 7.3](https://repository.tudelft.nl/record/uuid:0244b9b4-76ec-4d17-8cab-e28a9885c537)
identifies strict growth at all integers as a desired extension of
[Bohman and Holzman's result at two](https://holzman.technion.ac.il/files/2012/09/completr.pdf).
See also [de Boer, Buys and Zuiddam, Remark 3.10](https://arxiv.org/abs/2404.16763).
The even integers follow from two by integer scaling, as in van Soest's
Theorem 6.1. The proof here includes all odd integers. The general
questions of strict monotonicity between arbitrary parameters and jumps
of size at least one under translation by one remain open.

## A finite bound

For any positive integer $m$ with $k+1/m\le p/q$, start with a single
side of length parameter $a=1$. Recursively replace each $a<m$ by
$a+k-1$ and $ka$. Write $d$ for the final number of sides.
Then `code` proves

$$\alpha(E_{p/q}^{\boxtimes d})\ge k^d+1.$$

Each branch terminates since both new parameters increase. The choice
$m=q$ always works when $p>kq$. At $k=2$ the recursion is that of
[Zhu, Propositions 2.5–2.6](https://arxiv.org/abs/2402.10025).

## Construction

Consider a side of parameter $a$ with ordinary letters $1,\ldots,ka$
and one reserved letter 0. Send $x$ to $ax$ modulo $ka+1$.
Two ordinary letters are separated if their positive difference is
1 or has remainder in $\{2,\ldots,k-1\}$ modulo $k$. Indeed a
difference $kh+r$ with $2\le r<k$ becomes $ar-h$ modulo $ka+1$,
which is at least $a$ and at most $ka+1-a$. For separation from 0
there is one more usable difference, $ka$. Call letters separated
from 0 exposed. At a terminal side rounding down after rescaling to
$p$ vertices preserves these separations at threshold $q$.

On replacing a side, send each ordinary letter $x$ to **all** $k$ pairs

$$(x+ki,\ kx-i),\qquad 0\le i<k.$$

Send 0 only to $(0,0)$. The second coordinate separates the copies
of a single letter. For ordinary $x<y$ with a usable difference,
consider copy indices $i,j$.

* Equal indices keep the difference in the first coordinate.
* If $i<j$, a remainder at least 2 survives in the first coordinate.
  For $y=x+1$, the second difference is $k-(j-i)$.
* If $i=j+1$, subtracting $k$ from the original difference either
  preserves an allowed remainder or gives magnitude between 1 and $k-1$.
  If $i\ge j+2$, the second difference has remainder $i-j$.

The same argument with $x=i=0$ handles most exposed letters. For the
endpoint $ka$, the last copy reaches the new first endpoint and the
first copy reaches the new second endpoint. All other copies have
second remainder at least 2.

Thus every split multiplies the number of ordinary words by $k$ and
keeps the single extra word separated. Starting with $k$ ordinary
letters and zero gives $k^d+1$ words. The proof also counts disjoint
$q$-boxes in every power and constructs the integer grid, giving the
converse in `strict_iff`.
