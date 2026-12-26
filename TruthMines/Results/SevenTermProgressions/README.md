# A lower bound for seven-term progression-free sets

Write $r_7(N)$ for the maximum size of a subset of $[1,N]$ containing no
nonconstant seven-term arithmetic progression. For all sufficiently large $N$,
[Statement.lean](Statement.lean) states `Claim.seven_term_lower` and [Solution.lean](Solution.lean) proves

$$
r_7(N) \ge N\,2^{-3.813(\log_2 N)^{1/3}}.
$$

This advances the lower bound in [Erdős problem 142](https://www.erdosproblems.com/142).
An asymptotic formula remains open. The statement constructs a finite set and
quantifies directly over all natural starting points and steps. Reversing a
decreasing progression gives one of positive step.

## Comparison

[O'Bryant, Theorem 1](https://arxiv.org/abs/0811.3057) gives leading
coefficient 6 at length seven. The closest bound we found is
[Lewis, *Paired quadratic lifts*, Theorem 1](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/paired-quadratic-lifts/main.tex#L74-L94).
For $L=\log_2 N$ its loss is $C_7 L^{1/3}+O(\log L)$ bits, with

$$
C_7=3\left(2\cdot\tfrac23\log_2(4/3)\log_2(168/11)\right)^{1/3}
\approx 3.887768455.
$$

The gain is exponential in $L^{1/3}$. Its source is a polynomial gain
at the last stage of the construction. The
[random deletion bound in Lewis, *Periodic components*](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex#L753-L786)
gives order $H^{1/3}$ at degree four and length seven. Here an explicit
alphabet gives exponent $\log_{266}8>0.3724$. We can therefore use the
earlier single-coordinate quadratic density $23/90$ and still improve
on the paired construction's coefficient.

## The new alphabet

Let $D=\{0,1,7,95,101,102,120,248\}$. If a row
$(a,b,c,d,e,f,g)$ in $D^7$ has both fifth differences zero modulo 266, then

$$
a\equiv 5b-10c+10d-5e+f,\qquad
g\equiv 5f-10e+10d-5c+b \pmod {266}.
$$

Of the $8^5$ choices for the middle five entries, only the eight constant
choices predict two members of $D$. [Quartic.lean](Quartic.lean) checks
this in the Lean kernel. Thus a quartic row of integers made of these digits
has a common low digit. Subtracting it and dividing by 266 preserves the
two integer equations. Iterating gives only constant rows, with $8^t$
available integers in $[0,266^t)$. The proof uses the weaker consequence
that the fourth difference vanishes.

## Transferring the gain

We use the [seven-position tests of Lewis](https://github.com/ZachL111/erdos-142/blob/51801158fdfaca691de9aa423e6a38eec4c5013b/periodic-lifts/main.tex#L432-L585).
The following checks and the transfer to integers are formalized here.

* [LinearDigits.lean](LinearDigits.lean) keeps nine cells out of twelve,
  trimming $1/10000$ from each end of each retained cell. Its exact density
  is $89982/120000$. The linear weights have zero sum at a fixed point.
  [LinearRows.lean](LinearRows.lean) reduces a row to the initial cell,
  step cell and six binary carries. [LinearCertificate.lean](LinearCertificate.lean)
  checks all $9\cdot12\cdot64$ cases. [LinearTest.lean](LinearTest.lean)
  shows that a row of period $p$ either lifts after multiplication by six
  at zero cost, or has cost at least $p/60000$. In the second case two
  margin inequalities certify the cost after multiplication by an integer
  from one to six.
* [QuadraticDigits.lean](QuadraticDigits.lean) uses four intervals with
  widths $60,40,44,40$ in units of $1/180$ of a cell.
  [QuadraticTest.lean](QuadraticTest.lean) proves the third differences
  of the remainders after multiplication by four alternate in sign.
  A positive first difference of order three forces the labels at positions
  one and five to vanish by extrapolation. The label at position three
  must then be odd and its interval is too short. Thus the negative of
  the first third difference is a nonnegative score, at least $p$ unless
  the remainders are quadratic.
* [Binning.lean](Binning.lean) scales all prefix scores to a common
  denominator and keeps a single class of seven binned totals. This costs
  at most $(40000000d+1)^7$ in dimension $d$. Every row in that class
  lifts at every prefix. [Digits.lean](Digits.lean) recovers the digits,
  including an extra top digit for overflow.
* [Energy.lean](Energy.lean) squares and sums the lifted digits.
  A linear row becomes quadratic, with second difference twice the sum
  of squared steps. A quadratic row becomes quartic, with fourth
  difference six times the sum of squared second differences. Hence
  nonzero leading differences survive both steps.
  [Averaging.lean](Averaging.lean) selects translates of the permitted
  radii and a window of length $N$. [Counting.lean](Counting.lean)
  multiplies the resulting density estimates.

## Exact numerical slack

[Scales.lean](Scales.lean) uses dimensions $48n,10n,4n$ with bases
$120000\cdot266^{10n^2},720\cdot266^{2n},266$ respectively. For every
$1\le N\le 2^{3866n^3}$ the loss factor is at most $P(n)R^n$, where
$P$ is an explicit degree-sixteen polynomial and

$$
R=\left(\frac{120000}{89982}\right)^{48}
  \left(\frac{720}{184}\right)^{10}
  \left(\frac{266}{8}\right)^4.
$$

Integer comparisons in the kernel give $2^{3866}\le266^{480}$ and
$R^{25}\le2^{1496}$. For large $n$, $P(n)\le 2^{0.001n}$.
[Asymptotic.lean](Asymptotic.lean) takes
$n=\lfloor L^{1/3}/15.6945\rfloor+1$ and uses
$15.6945^3<3866$ and $59.841<3.813\cdot15.6945$.
The conclusion holds throughout the intervals between construction scales.
