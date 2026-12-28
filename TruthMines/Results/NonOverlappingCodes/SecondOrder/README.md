# The logarithmic term for optimal non-overlapping codes

Write $S_n(q)$ for the maximum number of length-$n$ words on $q$
symbols such that no nonempty proper prefix of a word is a suffix
of any word in the set, including itself. Put $a=1-1/q$.

For **all** $q\ge2$ and $n\ge1024$,

$$
\left|\frac{n S_n(q)}{q^n}-
\frac{a}{e}\left(1+\frac{\log_q n}{n}\right)\right|\le\frac{68}{n}.
$$

Thus for each fixed $q$ the coefficient of $\log_q n/n$ in the
normalized optimum is exactly $a/e$. The error estimate remains
valid for growing alphabets. The numerical constant 68 is a bound
on the remainder, with no claim of optimality.

[Blackburn, Theorem 1](https://arxiv.org/abs/2611.21913v3) proves
the sharp leading upper bound with normalized error $O_q(n^{-1/4})$.
[Yoshida](https://doi.org/10.5281/zenodo.24690069) attains the displayed
expansion with error $O_q(1/n)$ in a specific family and
[identifies the coefficient for the optimum as open](https://github.com/Crazykimwipe/non-overlapping-codes-second-order).
The crucial new bound is the upper estimate with matching coefficient.
The construction below also gives a uniform lower estimate.

The entry point is
`TruthMines.NonOverlappingCodes.SecondOrder.logarithmic_correction`
in [Asymptotic.lean](Asymptotic.lean). It uses the maximum over finite
sets of words defined in [Statement.lean](../Statement.lean) (re-exported via [Basic.lean](../Basic.lean)). Both inequalities
are proved in Lean.

## Upper bound

Use the nested partition description with counts $\ell_i,r_i$.
Scale them as $A_i=\ell_i t^i$ and $B_i=r_i t^i$, and put
$d=qt-1$, $c=1/q$. Write $X_j=1-\sum_{i=1}^j A_i$ and define
$Y_j$ similarly. The convolution equations summed up to $j$ give

$$
\sum_{i=1}^j B_i X_{j-i}=d+X_j,\qquad
A_j+B_j\le d+X_{j-1}Y_{j-1}\quad(j\ge2).
$$

Take $h=\lfloor n/2\rfloor$ and the first $t>0$ at which one of
$X_h,Y_h$ vanishes. The total mass of products $A_iB_j$ with
$i,j\le h$ and $i+j>h$ then equals $d$, so $d\ge0$.
See [Prefix.lean](Prefix.lean) and [Scaling.lean](Scaling.lean).

A product of degree $n-s$ in this sum has completion weight $W_s$,
where $W_0=1$ and $W_s$ is the larger of the two convolutions of
$W$ with $A$ and $B$ at $s$. This is the scaled
[half-horizon bound](../HalfHorizonDuality.lean). In particular
$W_s\le1$. To estimate the weights accurately, let

$$
e_i=\max(0,A_i-aX_{i-1},B_i-aY_{i-1}),\qquad E=\sum_{i=1}^h e_i .
$$

Each $e_i\le d$ since $X_1,Y_1\le a$. If the left side contributes
positively, $X_i<c X_{i-1}$. After $k$ such contributions all further
left costs together are at most $c^k$. For the other side, orient the
counts so $A_1+A_2\ge c+1/8$, possible since $A_2+B_2=A_1 B_1$.
A positive right contribution at $i\ge3$ now requires $Y_{i-1}\le8d$.
Hence $E\le(k+10)d+c^k$ ([Excess.lean](Excess.lean)).

The sharper weight estimate comes from expanding around $a$.
For $s>0$ one has

$$W_s\le a+\sum_{i=1}^s e_i W_{s-i}.$$

Indeed, substitute the estimate inductively in either convolution.
The constant contribution including the endpoint is at most $a+e_s$.
Interchanging the two sums bounds the rest by the terms with $i<s$.
First using $W_j\le1$ gives $W_s\le a+E$. Using this in turn at
positive indices gives $W_s\le a+d+(a+E)E$.
This second substitution preserves the required factor $a$.

The weight at zero occurs only for even $n$ and $i=j=h$.
If $X_h=0$ then $c A_h+B_h\le d$, and the analogous inequality holds
after reversal. Hence $c A_h B_h\le d^2$. The full bound is

$$\frac{S_n(q)}{q^n}(1+d)^n\le (a+d+(a+E)E)d+d^2$$

for the scale of a maximizing profile. Take $k=\lceil\log_q n\rceil$
and include $1+kd$ in $(1+d)^k$ before optimizing over $d$.
The remaining terms are controlled by $(1+nd/4)^3\le(1+d)^n$
and $2(k+10)^2\le n$. See [Weights.lean](Weights.lean),
[Cut.lean](Cut.lean), [Envelope.lean](Envelope.lean) and
[Upper.lean](Upper.lean).

## Lower bound

A digit construction is also used in [Blackburn, Section 2](https://arxiv.org/abs/2611.21913v3).
Here we choose digits at the shifted scale $t=(1+1/n)/q$.
Take $\ell_i=\lfloor X_{i-1}/t^i\rfloor$ up to length $n$.
The digits are at most $q-1$, the first is positive, and
$0\le X_i\le t^i$. They are feasible since the second level has
at least $q-1$ words and the two endpoint terms in each subsequent
convolution already cover the preceding level.
See [Digits.lean](Digits.lean) and [Greedy.lean](Greedy.lean).

Put $d=1/n$ and $k=\lfloor\log_q(n/4)\rfloor$. For $1\le i\le k$
the digits equal $q-1$, giving $N_i=X_i-t X_{i-1}=-d$ exactly.
The cumulative equations imply, for $m\ge2$,

$$B_m=(1-t)d+N_m-\sum_{i=1}^{m-1} N_i B_{m-i}.$$

For $n-k\le m\le n$, use $|N_i|\le t^i$, $B_j\le d+t^j$ and
$t^{k+1}\le8d$ to get

$$B_m\ge ad+d\sum_{i=1}^k B_{m-i}-29d^2.$$

Drop the sum to bound the preceding counts, then substitute those
bounds back at $m=n$. This gives $n^2 B_n\ge a(n+k)-58$.
The right count at $n$ is bounded above by the size of the code
from the first $n-1$ levels. Since $(qt)^n\le e$, the required
lower bound follows. See [Renewal.lean](Renewal.lean),
[Window.lean](Window.lean), and [Lower.lean](Lower.lean).
