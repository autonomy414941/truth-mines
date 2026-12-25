# Two different budgets for the two pairs in Erdős 160

The [periodic quadratic construction](QuadraticScores.md) improves the bound below to
$\log h(N)=O((\log N)^{23/31}(\log\log N)^3)$. Both proofs share the shell and selector arguments.

[Statement.lean](Statement.lean) (`Claim.upper`) and [Solution.lean](Solution.lean) (`upper`, via [Upper.lean](Upper.lean)) prove
$$
 h(N) \le \exp\big(O((\log N)^{32/43}(\log\log N)^2)\big).
$$
Here $h(N)$ is the least number of colors on $[1,N]$ giving at least three
colors on every proper four-term arithmetic progression. See
[Erdős 160](https://www.erdosproblems.com/160). The exponent is strictly
below $3/4$ since $128<129$. This improves
[Pokulevskii's thin-shell bound](https://github.com/555tery/palomar-formalization/tree/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper)
with log palette $O((\log N)^{3/4}(\log\log N)^{1/4})$.
The ratio of the two log-palette bounds is
$(\log\log N)^{7/4}/(\log N)^{1/172}$, which tends to zero.
The asymptotic order remains open. See [NOTICE.md](NOTICE.md) for
the origins of the parts of the Lean proof adapted from prior work.

## Where the saving comes from

In the thin-shell construction the outer pair of a putative ABBA
progression selects a family. The inner pair has a list of blocks
meeting every dangerous family. On one block in the list the progression
step must be nonzero. Previously the inner record specified every
coordinate of every listed block to high accuracy.

We use **two** records on each block. The expensive record is used
only at the listed blocks of the inner pair. The cheap record is used on
all blocks of the outer pair. Each vertex carries both kinds of data
since its role is unknown. A second construction inside a block uses a
long list for the inner record and a very short list for the outer
record. The latter can even afford to try every shift used by the former.
This is what allows fewer blocks at the first level.

To see the balance, take $m$ blocks of length $n=10^8 k^2$ and digits
of $O(k)$ bits each. The shell information alone costs $O(mk^2)$
bits. A complete block costs $O(kn)$ bits, forcing $m$ to be of
order $k$ or more to absorb it, up to logarithmic factors. With the
two records, the cost on a listed block falls to order $kn/t$ up to
logarithms, and each other block costs order $k^2$ up to logarithms.
Thus one can take $m=k/t$. The construction below achieves $k=t^{11}$.
Consequently $mk^2=t^{32}$ while $mnk=10^8t^{43}$.

## 1. Unequal lists

We use a variant of the list orientation argument of
[Davis, §1](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/coloring/)
and the [score formulation of Zhu](https://github.com/vzhu08/math-results/blob/main/results/progression-coloring/SELECTION.md).
Centering the test by the mean allows us to dispense with keys for
different means. This section is checked in Lean, including the dimensions
and budgets, through [Selector.at_scale](ScoreLists.lean).

Round each of $p$ scores in $[0,1]$ down to a multiple of $1/M$.
In integer units call the resulting word $X$ and its sum $S(X)$.
A uniform pair $(i,j)$, where $1\le i\le p$ and $0\le j<4pM$,
passes at $X$ when
$$
 j < 2pM + S(X) - pX_i.
$$
For a strict pass subtract another $p$ on the right. The probabilities
are exactly $1/2$ and $1/2-1/(4M)$ at every input.

The left table has $2^{a+4s}$ independent lists of $a\ge32Ms$ such pairs
and the right table has $2^{b+4u}$ independent lists of $b\ge32Mu$ pairs,
where $s,u\ge 1$. For each $X$ we want at least $4^s$ passing left lists
and fewer than $u$ strictly passing ones. A list passes if all its entries
pass. The two expected counts are $2^{4s}$ and at most
$2^{4s}e^{-16s}$. The [exponential moment bounds](ListSampling.lean)
at parameters $-1,2s$ give failure probabilities at most $e^{-2^s}$
and $e^{-su}$. The reverse budgets work on the right. We can fix each
table separately by a union bound provided
$$
 (M+1)^p(e^{-2^s}+e^{-2^u}+e^{-su})<1.
$$

[Orient](Orientation.lean) the complete bipartite graph of list indices
by independent fair coins. For each word $X$ choose a passing left list
pointing to every right list strictly passing at $M-X$. The probability
of failure is at most $(1-2^{-s})^{4^s}\le e^{-2^s}$ by independence
of the rows. Make the opposite choice for the right list at $M-X$.
The same union bound works. Retain the positions of the chosen lists.

Suppose $S(Y)-S(X)\ge2p$. If $Y_i-X_i\le1$ at every selected position
of the left list at $X$ and right list at $M-Y$, the left list strictly
passes at $Y$ and the right strictly passes at $M-X$. Their edge would
point both ways. Thus some selected coordinate increases by at least
two units. Before rounding, a mean increase of at least $4/M$
therefore forces a local increase greater than $1/M$. Denote the two
lists as functions of the original score vectors by $L(X),R(Y)$,
respectively, incorporating the complement on the right.

## 2. A block with a cheap outer record

Take $t=4^j$ with $j\ge 1$, $k=t^{11}$, $n=10^8 k^2$, $r=t$ and
$p=n/r=10^8 t^{21}$. Consider integer vectors of length $n$ with entries
of absolute value at most $2^{4k}$. [The block lemma](IntegerBlock.lean)
constructs two labels $I,O$ with
log palette sizes
$$
 O(kn\log t/t),\qquad O(k^2(\log t)^2)
$$
respectively such that for any four such vectors
$x,y=x+h,z=x+2h,w=x+3h$,
$$
 I(y)=I(z),\quad O(x)=O(w)\quad\Longrightarrow\quad h=0.
$$
Split each vector into $p$ subblocks of length $r$. Include all squared
subblock norms in $I$, once, at cost $O(pk)$. For a collision the
univariate quadratic in each subblock gives
$$
 \|x_i\|^2-\|y_i\|^2=2\|h_i\|^2.
$$
No outer norm header is required. Take the dyadic scales
$U=2^\ell/n$, $0\le \ell\le6k$. Integrality and the entry bound give
$1\le n\|h\|^2\le(2^{6k})^2$, hence $n\le\|h/U\|^2\le4n$ for some scale whenever $h\ne0$.
There are $O(k)$ scales including those below 1. At each scale write
$v$ for the vector divided by $U$, and $g=h/U$ for the putative step.
All subsequent estimates on $g$ refer to the active scale.

### A bound on each coordinate

Put $H=t\sqrt t$. At each vertex choose $c\in\{0,\ldots,t-1\}$ so that
at most $p$ coordinates have $\{v_j/H+c/t\}\ge1-1/t$, where braces
denote fractional part. Each coordinate disallows at most one shift,
so averaging suffices. Include $c$ in $I$. Form the word of indices
$$
 \left\lfloor v_j/H+c/t+1/(2t)\right\rfloor\bmod 10n .
$$
Include in $I$ a [color of the word](Packing.lean) distinguishing
distinct words at Hamming distance at most $17p$. Each such ball
contains at most $(10n^2)^{17p}$ words, by recording positions and
values. A family of $10n^2+1$ random maps to twice this many colors
can isolate each word in its ball. Store a successful map index and
value, costing $O(p\log t)$ bits.

At the active scale at most $16p$ coordinates of $g$ exceed $\sqrt t/2$
in magnitude. On all other coordinates outside the exceptional set
the bin index cannot change from $y$ to $z$. Hence the two inner words
coincide. Since the step in any one coordinate is at most $2\sqrt n$,
equal indices modulo $10n$ give equal integer indices. This
[bounds every coordinate](Spread.lean) of $g$ in magnitude by $H$.

### Modular scores with a shift chosen only by the inner vertex

Use the continuous one-periodic function
$f(u)=\min(\{u\},2t(1-\{u\}))$. For each shift $s=0,\ldots,t-1$
the score vector at $v$ is
$$
 F_s(v)_i=f\left(\frac{\|v_i\|^2}{4t^5}+\frac{s}{t}\right).
$$
[Choose a shift](Phase.lean) at the inner vertex for which at most
$p/t$ arguments have fractional part in $[1-1/t,1)$. Again use
averaging. Mark those positions in $I$. Also mark $L(F_s(v))$ there
for this shift. In $O$ mark $R(F_s(v))$ for **every** shift. Use §1 with
$$
 M=16t^4,\quad s_{\rm list}=10^4t^{16},\quad
u_{\rm list}=10^6jt^5,\quad
a=32Ms_{\rm list},\quad b=32Mu_{\rm list}.
$$
Store each mark's position and
the floors of $t^4 v_j$ modulo $100nt^4+1$ for all its coordinates $j$.
Store the shift with the inner data. Use ordered, padded lists.

At a collision, each [marked position](TwoRecords.lean) on the
relevant pair has $\|g_i\|^2\le t/t^8$. Indeed, the coordinate
differences before scaling by $t^4$ are at most $6\sqrt n$ in either
pair, so the modulus prevents aliasing. At the inner shift, passing
from $y$ to $x$ increases each argument by
$u_i=\|g_i\|^2/(2t^5)\in[0,1/(2t)]$ using the coordinate bound.
Outside the exceptional positions the score increases by exactly
$u_i$, since the shifted argument stays on the rising segment.
At every marked position $(2t+1)u_i\le1/M$. In particular, even on
the exceptional positions the error relative to a gain of $u_i$
is at most $1/M$ by the Lipschitz bound $2t$.
Consequently the [mean increase](BlockGeometry.lean) is at least
$$
 \frac{n}{2pt^5}-\frac1M=\frac{1}{2t^4}-\frac1M\ge\frac4M .
$$
Yet on either selected list the score changes by at most $1/M$.
The selector gives a contradiction.

Each marked position costs $O(r\log t)$ bits. Per scale the inner
record costs $O((n/t)\log t)$, and the outer record costs
$O(tbr\log t)=O(k(\log t)^2)$. This proves both asserted bounds.

## 3. Replacing the complete block records

Use $m=t^{10}$, $D=mn$, $q=1+6\cdot4^k$ and $P=q^D$.
The [four-term digit transfer](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/E160Upper/Digits.lean)
reduces the task to excluding nested equal pairs in an affine progression
of digit vectors, at log cost $O(D)$. We detail which estimates from
the [thin-shell argument](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/notes/Thin-shell-log-quarter.md)
survive the change from $m\asymp k\log k$ to $m=t^{10}$.

Use the [sign matrices](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/E160Upper/Mixing.lean).
For any step of a proper digit progression, in one of 1024 systems
and one of $5k+1$ scales, the transformed, scaled step $d$ has
$10^4\le\|d_j\|^2\le512\cdot10^8$ on at least $m/32$ blocks.
Before the common scalar division each coordinate is an integer signed
sum of $D$ digits and has magnitude at most $Dq$.

At each system and scale take $4^m$ families of independent center sets,
one set per block. For each set sample $\lceil1000/p_0\rceil$ uniform
centers in a large ball containing all the balls tested, where $p_0$ is the
relative volume of a radius-$\sqrt n$ ball. Say a family is good at a
vertex if in every block the nearest squared distance is in
$(n-5000,n]$. Call it dangerous there if at least $m/32$ blocks have
nearest squared distance at most $n-10000$. Each block fails goodness
with probability at most $e^{-1000}+1001e^{-2500}<e^{-500}$ by volume
scaling. The chance a vertex has no good family is at most
$\exp(-\exp(m/2))$. For each family the chance of danger is at most
$2^m e^{-500m/32}<e^{-14m}$. The chance of at least $kD$ dangerous
families is at most $\exp(-10mkD)$. A radius
$\sqrt n+3\sqrt{512\cdot10^8}$ ball has expected occupancy
$\exp(O(k))$, so $B'=2^{10^{11}k}$ bounds local
occupancies except with probability at most $\exp(-B'/2)$ per ball by
a binomial tail. The union bounds over $P$ vertices and polynomially
many systems, scales and blocks, including the $4^m$ choices for the
last test, still work since $\log P=O(kD)$ is polynomial in $t$.
In particular, [the aggregate error bound](CentreBounds.lean) only
needs $6kD+2\le\exp(m/2)$ for the first term. This is
[verified at the new parameters](Parameters.lean).

Record a good family at each scale and, per block, a label identifying
a chosen center within distance $\sqrt n$ among the nearby centers
in that family. Use $2^{400j}$ random
maps to $[2B']$. The number of maps exceeds $\log_2 P$, so some map isolates the
chosen center at each vertex by a union bound. Record the index and value.
This costs $O(k)$ per block and scale. Per vertex and system record
one list of $O(\log t)$ blocks hitting the deep blocks of every
dangerous family over all scales. Uniform sampling works since there
are only $(5k+1)kD$ tests of density at least $1/32$.

On every block store $O$ from §2 for the unscaled integer vector and
on the listed blocks also store $I$. If both pairs repeat, the outer
pair uses a common good family. In each moderate block the chosen
centers coincide by local isolation. Interpolating squared distances
to that center at the first inner vertex gives at most
$n-2\|d_j\|^2\le n-10000$. Thus the family is dangerous there. The
inner list hits a deep block, even if it is outside the moderate set.
On that block the two records from §2 force zero step. This contradicts
outer goodness at the very center certifying depth.

[The bit count](Cost.lean) is therefore bounded by a constant times
$$
 D + k(m+mk) + m k^2(\log t)^2
   + (\log t)(\log m + kn\log t/t)
 = O(t^{32}(\log t)^2).
$$
For a sufficiently large $N$ choose $j$ with
$(4^{43})^j\le\log N<(4^{43})^{j+1}$. The construction at $j+1$
covers $N$ because $\log P\ge (4^{j+1})^{43}$ there. Since
$(4^j)^{32}\le(\log N)^{32/43}$ and $j+1\le2\log\log N$,
restriction gives the stated bound.
