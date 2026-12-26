# A periodic quadratic for Erdős 160

For [Erdős 160](https://www.erdosproblems.com/160), let $h(N)$ be the minimum
number of colors on $[1,N]$ such that every nonconstant four-term arithmetic
progression uses at least three colors.
[Statement.lean](Statement.lean) (`Claim.chord_upper`) and [Solution.lean](Solution.lean) (`chord_upper`, via [ChordUpper.lean](ChordUpper.lean)) give

$$
\log h(N) = O\big((\log N)^{23/31}(\log\log N)^3\big).
$$

The previous [two-record bound](README.md) has exponents $32/43$ and $2$.
The ratio of the two comparison functions is
$(\log\log N)/(\log N)^{3/1333}$, which tends to zero.
Both estimates concern all sufficiently large $N$. The order of growth is open.

## Why look at four scores?

The [shell construction](README.md#3-replacing-the-complete-block-records)
reduces the problem to two records $I,O$ on integer vectors with $n$ entries
of absolute value at most $2^{4k}$. For a progression $x,y,z,w$ with step $g$,
the required implication is

$$
I(y)=I(z),\quad O(x)=O(w) \quad\Longrightarrow\quad g=0.
$$

An interval color includes $I$ on a short list of blocks and $O$ on all
blocks. Each record must therefore be chosen from its own vertex alone.
The [earlier construction](IntegerBlock.lean) stores exact squared norms of
subblocks in $I$. Equal inner norms make the rise from $y$ to $x$ a
multiple of the squared step in that subblock. Every selected subblock
then costs a full set of coordinate readings.

Here we compare **two** rises together. On each coordinate of a progression
the sum of the two outer squares minus the sum of the two inner squares
is four times the squared step, for every starting point. This lets us
use single coordinates as entries of the selector and remove the norm
header. The difficulty is making the quadratic bounded without losing
this identity at a wrap.

## Recovering the chord estimate

Take $t=4^j$ with $j\ge1$ and put $H=t\sqrt t$, $M=16t^3$.
For any nonzero integer step the [menu of scales](ChordConstruction.lean)
includes one where the rescaled step, again denoted by $g$, satisfies
$n\le\sum_i g_i^2\le4n$. Use all $6k+1$ scales in the records.

At one scale the score of a coordinate $v$ is

$$
F_s(v)=(\{\theta_s(v)\}-1/2)^2,\qquad
\theta_s(v)=v/H+s/t+1/(2t),\quad 0\le s<t.
$$

The [inner record](ChordRecords.lean) chooses one integer $s$ for the
whole vector. For every coordinate use all $L=2(10j+1)$ cuts
$c=\pm2^{-r}$, $0\le r\le 10j$. Apply
[the sparse separation lemma](Spread.lean) to the array with entries
$v_i+Hc$. Its shift is chosen by counting entries whose fractional part
after adding $s/t$ to $v_i/H+c$ lies in $[1-1/t,1)$. Some shift puts
at most $nL/t$ entries there. This uses only the vertex.

In passing from $y$ to $z$, at most $16nL/t$ entries have step greater
than $\sqrt t/2$ in absolute value, by the energy bound on $g$. Outside
these two exceptional sets the floors of $\theta_s(v_i)+c$ agree.
Thus a code separating words within Hamming distance $17nL/t$ forces
all floors to agree if the inner records coincide. The code uses residues
modulo $10nL$, large enough to lift equality at this scale.

In [QuadraticCuts](QuadraticCuts.lean), put $u=\theta_s(y_i)$,
$v=\theta_s(z_i)$ and $\eta=2^{-10j}=t^{-5}$. The cut at $1$ gives
$\lfloor u\rfloor=\lfloor v\rfloor$. For either end of this unit interval,
write $a,b$ for the distances of $u,v$ from that end. The cut tests give
$b\le2a$ or $b\le\eta$. The same holds with the points exchanged.
Consequently if $|u-v|>\eta$ then $2u-v$ and $2v-u$ both belong to the
closed interval. The two formulas for the quadratic agree at either end.
If $|u-v|\le\eta$, the quadratic on the original interval continued to
an extrapolated point differs from the periodic score there by at most
$4\eta$. This follows by comparing each with the score at its adjacent
inner point.

Summing the resulting lower bounds over coordinates gives

$$
\sum_i(F_s(x_i)-F_s(y_i))+\sum_i(F_s(w_i)-F_s(z_i))
\ \ge\ 4n/H^2-8n\eta\ \ge\ 2n(4/M).
$$

At least one adjacent comparison therefore reaches the [selector](ScoreLists.lean)
threshold. Use the long list for each inner vertex at its chosen shift
and the short list for each outer vertex at **every** shift. A reading
stores its index and $\lfloor 8M v_i\rfloor$ modulo $10000nt^3+1$.
At the active scale the energy bound prevents aliasing. Matching inner
and outer records imply $8M|g_i|\le1$ at every index used by either
list of the selected comparison. There the score change is at most
$1/M$, contradicting the selector. This proves the required implication
for the two records.

## Counting the colors

Set $k=t^8$, $n=10^8k^2$, $m=t^7$, $D=mn$, $q=1+6\cdot4^k$.
The selector uses sampling parameters $10^4t^{12}$ and $10^6jt^4$
and list lengths $32M$ times these parameters.

| At one scale on one block | Count | Bits |
| --- | --- | --- |
| Inner cut code | $O(nj/t)$ possible errors | $O((n/t)j^2)$ |
| Inner readings | $O(t^{15})$ | $O((n/t)j)$ |
| Outer readings over all shifts | $O(jt^8)$ | $O(kj^2)$ |

The [full count](ChordCost.lean) includes $O(k)$ scales, $O(j)$ inner
blocks, all $m$ outer blocks, the sign systems, the shell labels and
the digit transfer. The total is at most $10^{30} t^{23}j^3$ bits for
an interval with $\log(q^D)\ge t^{31}$. [Interpolation](Upper.lean) uses
the next power of four for $t$ and restricts to the desired interval.
