# Counting integer polynomials of bounded Mahler measure

For fixed $T\ge 1$ and every $\varepsilon>0$, all sufficiently large $d$ satisfy

$$
\#\{0\ne P\in\mathbb Z[X] : \deg P\le d,\ M(P)\le T\}
\ \le\ \exp(\varepsilon d).
$$

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) state and prove this as `subexponential_upTo`
and the exact-degree version as `subexponential` (proved in [Subexponential.lean](Subexponential.lean)). Both include finiteness.
The definitions use Mathlib's Mahler measure after mapping the coefficients to
$\mathbb C$. Both signs of the leading coefficient, zeros at the origin,
repeated factors and nonmonic polynomials are allowed.

## Comparison

[Dubickas and Konyagin, Acta Arithmetica 86 (1998), 325–342](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)
give the exponential upper bound $T^{(1+o(1))d}$ at fixed $T>1$, with
$1/2$ in place of $1$ below the plastic number. Their exact-degree
normalization takes positive leading coefficient and nonzero constant term.
[Dubickas, New York Journal of Mathematics 30 (2024), 828–843](https://nyjm.albany.edu/j/2024/30-37p.pdf#page=2)
reviews the degree-at-most bound in (3). His Theorem 1.1 gives a stronger
subexponential estimate on a different set, the level $M(P)=m$ for a fixed
positive **integer** $m$. That set omits the intermediate nonintegral
measures. The result here handles the whole sublevel set at every fixed real
cap. For example, the exponential rate for $M(P)\le 2$ is zero.

This is a counting result. It leaves open Lehmer's question about a possible
gap above one for the individual measures.

## Proof

Work first in exact degree $d$. Put $F=X^dP(1/X)$, $a=F(0)$,
and $U=-XF'/F$. Thus $[X^k]U=\sum_i\alpha_i^k$ for $k\ge 1$, where the
roots $\alpha_i$ are listed with multiplicity. For two inputs with equal $a$,
if $F$ first differs at coefficient $n$, then the first difference in $U$
occurs at $n$ and equals $-n\Delta F_n/a$. In particular its modulus is at
least $n/T$. See [Roots](../../Core/NumberTheory/MahlerMeasure/RootFilter.lean) and [First](../../Core/NumberTheory/MahlerMeasure/RootFilter.lean).

### Separate and reflect the exceptional roots

Choose a base $N$ and consider $J$ thresholds $S=N^{2^j}$, $0\le j<J$.
Call a root exceptional at $S$ if $|\alpha_i|^d>S$. For each root, summing
$\log S$ over its exceptional thresholds costs at most
$2d\log^+|\alpha_i|$ by the geometric series. Hence for at least one threshold,
the number $t$ of exceptional roots satisfies $t\log S\le 2d\log T/J$.
This is the selection in [Scales](Scales.lean).

Reflect those roots to $1/\overline{\alpha_i}$ and write $V$ for the
resulting power sums. Form the finite Blaschke product
$$
B(X)=\prod_{\text{exceptional }i}\frac{b_i-X}{1-\overline{b_i}X},
\qquad b_i=1/\alpha_i .
$$
Then $|B(0)|\ge1/T$ and $B(U-V)=-XB'$.
With $\|u\|_d^2=\sum_{k=0}^d |[X^k]u|^2$, multiplication by $B$ is a
contraction. [Filter](../../Core/NumberTheory/MahlerMeasure/PowerSeriesFilter.lean) proves it by summing a one-step norm
identity for each factor. In particular $\|XB'\|_d\le d$.

### Describe the regular part and the filter

* Every power through $d$ of each reflected or retained root has size at
  most $S$. Round these roots towards zero on a grid of spacing $d^{-3}$ in
  each coordinate. A sample with replacement of $\lfloor d/S\rfloor+1$
  rounded roots, scaled to total mass $d$, gives a series $W$ with
  $\|H\|_d\le10dS^2$ for $H=B(U-W)$. To find the sample,
  [Empirical](Empirical.lean) chooses each successive centered vector with
  nonpositive inner product with the current error. This bounds the squared
  error by the sum of the step bounds. [Sample](Sample.lean) includes the
  rounding cost and the logarithmic derivative.
* Write $B=P_1/Q_1$ with both degrees at most $t$. At $dS$ equally spaced
  points $x$ on the circle of radius $1-1/(2d)$, record the signs of both
  real coordinates of $P_1(x)-wQ_1(x)$ for a complex grid of mesh $S^{-10}$
  in a fixed square. The tests are real linear forms in $4(t+1)$ unknowns.
  By [Ratio](Ratio.lean), equal signs bound the distance of the two ratios
  by $16/S^{10}$, even for small denominators. Discrete Parseval and the
  geometric tail bound then give $\|B_1-B_2\|_d\le36/S^{10}$.
  [Tests](Tests.lean) uses Sauer–Shelah to bound the logarithm of the number
  of sign patterns by $88(t+1)\log S+162d/S$. This avoids paying order
  $\log d$ per exceptional root.

### Recover the polynomial

In addition to $a$, the sample and the signs, store $F_n\bmod d^6$ with
its index whenever $n\le\lfloor d/S\rfloor$ or $|[X^n]BH|>d/S^2$,
through degree $d$. There are at most $100S^8$ indices of the second kind
by the energy bound.

If two descriptions coincide, then the common sample cancels in
$$
B_1B_2(U_1-U_2)=B_2H_1-B_1H_2.
$$
At a first discrepancy $n$, the left side has coefficient of modulus at
least $n|\Delta F_n|/T^3$. At a stored index $|\Delta F_n|\ge d^6$, too
large for the right side. At any other index, replacing the crossed filters
on the right by the matching filters costs at most $d/S^2$ per term by
Cauchy–Schwarz. This gives an upper bound $4d/S^2$, impossible when
$S>4T^3$ since $n>d/S$. See [Compare](Compare.lean) and [Unique](Unique.lean).

### Total size

[Quantitative](Quantitative.lean) proves the exact-degree bound

$$
\exp\left(\frac{176d\log T}{J}+
           \frac{2204d(1+\log d)}{N}\right)
$$

for positive integers $J,N$ with $N\ge10$, $N>4T^3$,
$N\ge36\log d$ and $N^{9\cdot 2^J}\le d$.
First fix $J$ large enough, then take $N=\lceil C\log d\rceil$ with $C$
large enough. The degree-at-most statement follows by padding with zeros
at the origin and recording the original degree.

## Method provenance

The multiscale selection and the repeated choice of a vector by its effect
on squared error were inspired by the
[Alpöge–Anonymous–Claude proof suite](https://math.mit.edu/~drew/alpoge-anon-claude/),
in particular the reading edition's
[averaging step](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/98801d9fb66bbd7396f1bdd4aa67e463b75541a5/Edition/P/Arithmetic/B/BoxEnergyStepByFiberAveraging.lean#L257)
and [energy iteration](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/98801d9fb66bbd7396f1bdd4aa67e463b75541a5/Edition/P/Arithmetic/A/ApproximateFixedPointIteration.lean#L120).
Here the vectors consist of truncated complex coefficients. The proof is
self-contained within the project's existing dependencies.
