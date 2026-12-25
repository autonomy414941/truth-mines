# Hadamard Maximal Determinant Problem (`n ≡ 3 mod 4`)

Let $D(n)$ be the largest absolute determinant of an $n \times n$ sign matrix.
At **order 123** the matrix `order123.matrix` satisfies

$$|\det M| > 0.801373575947\, E(123).$$

This settles `HadamardMaxDetOrder123FourFifthsEhlich`
in [Statement.lean](Statement.lean) (`Claim.hadamardMaxDetOrder123FourFifthsEhlich_proved`) and [Solution.lean](Solution.lean). The normalization is Ehlich's bound for
$n \equiv 3 \pmod 4$, $n \ge 63$,

$$E(n)^2 = \frac{4 \cdot 11^6}{7^7} \cdot n (n - 1)^6 (n - 3)^{n - 7}.$$

## Exact determinants from multiplier orbits

[Statement.lean](Statement.lean) / [Solution.lean](Solution.lean) (proved in [MultiplierOrbits.lean](MultiplierOrbits.lean)) give thirteen explicit sign matrices.
For example, `order131_certified` proves the determinant equality, the lower bound
on $D(131)$, and the strict ratio in the table. The separate theorem
`order131_factorization` gives $|\det M| = 960 \cdot 180^4 \cdot 128^{60}$.
The ratios use squared integer comparisons with denominator $10^{12}$.
Eight exceed four fifths. Global optimality remains open.

| Order $n$ | Length $m$ | Multiplier $u$ | Sum of $b$ | Strict lower bound on $D(n)/E(n)$ |
| ---: | ---: | ---: | ---: | ---: |
| 123 | 61 | 13 | 7 | 0.801373575947 |
| 127 | 63 | 4 | 7 | 0.810327933533 |
| 131 | 65 | 16 | 7 | 0.833893710619 |
| 135 | 67 | 29 | 7 | 0.807534477267 |
| 139 | 69 | 47 | 9 | 0.718478386185 |
| 143 | 71 | 5 | 9 | 0.738377604094 |
| 147 | 73 | 8 | 7 | 0.810449945629 |
| 155 | 77 | 15 | 7 | 0.790823577136 |
| 159 | 79 | 23 | 7 | 0.810929240468 |
| 187 | 93 | 4 | 9 | 0.773634603388 |
| 203 | 101 | 36 | 9 | 0.797669318383 |
| 243 | 121 | 3 | 9 | 0.808322424898 |
| 247 | 123 | 10 | 9 | 0.814557421161 |

## Comparisons

[Butbaia et al.](https://arxiv.org/abs/2608.22518v3) give records at order 51 and
orders congruent to 3 modulo 4 from 103 through 119. All orders here are larger.
[Solution.lean](Solution.lean) checks the following comparisons against specific
values. These comparisons do not assume a complete catalog of previous records.

* At order 123 the determinant exceeds the [exact value published by Hitesh Singh
  Anottra](https://doi.org/10.5281/zenodo.23453414) by over 15%.
* At orders 135 and 139 the determinants exceed the repository's earlier
  `recordBound135` and `recordBound139`
  by over 50% and 25%, respectively.
* At orders 127, 143 and 159 the determinants each improve by over 7% on
  $4(4q)^{(3q+3)/2}(4q+16)^{(q-1)/2}$ for $q=31,35,39$, respectively.
  This is the skew-Hadamard construction at $n=4q+3$ in [Browne, Egan, Hegarty
  and Ó Catháin, Proposition 28 and the following remark](https://arxiv.org/pdf/2104.06756#page=21).

## Finding the generators

Write $n=1+2m$. The two length-$m$ sign vectors $a,b$ are constant on the
orbits of $i\mapsto ui \pmod m$. Take $\sum a_i=1$ and the indicated sum for $b$.
For a vector $a$ let $C_a(s)=\sum_i a_i a_{i+s}$ with indices modulo $m$.
The target is $c(s)=C_a(s)+C_b(s)\in\{-2,2\}$ for every nonzero shift.

The search enumerated unions of orbits of the required sizes. It kept only
one generator per autocorrelation vector and used simultaneous multiplication
by units to reduce the choices of $b$. It indexed the vectors for $a$ by
four lag values, looked up the compatible values for each $b$, and checked
the remaining lags on representatives under multiplication by $\pm u$.
At order 139 a simulated annealing search swapped signs on orbits while
preserving both sums. The search and its numerical ranking play no role in
verification. The complete generators are in the Lean file.

## How to verify a determinant

Read the generator bits from left to right with $1$ for $+1$ and $0$ for $-1$,
including leading zeros. Bit $s$ of `positiveLags`, starting with the low bit
at $s=0$, marks a nonzero lag with $c(s)=2$. The checker recomputes every lag
from the two generators. Let $A=\sum a_i$, $B=\sum b_i$ and let $\zeta$ be a
primitive $m$-th root. The bordered bicirculant determinant has absolute value

$$\left| A^2+B^2+2mB \right| \cdot
\left|\prod_{t=1}^{m-1} \sum_{s=0}^{m-1} c(s)\zeta^{st}\right|.$$

To check the claimed nonzero-frequency product $D$, set
$P(X)=\sum_s(c(s)+2)X^s$ and $F(X)=\prod_{t=1}^{m-1}P(X^t)$.
The constant shift of the coefficients vanishes at every nontrivial root.
For each nontrivial proper divisor $d$ of $m$, include a factor
$1-X^d+\sum_{s=0}^{m-1}X^s$ in $Y(X)$. At a primitive root all factors are
nonzero. At a nontrivial root of smaller order, the factor for its order vanishes.
The checker tests

$$ (XF+D)Y \equiv (F+XD)Y \pmod {X^m-1}.$$

At $\zeta$ this gives $(\zeta-1)(F(\zeta)-D)Y(\zeta)=0$, hence $F(\zeta)=D$.
The two polynomials have nonnegative coefficients and equal total coefficient
sum $W$. Evaluating at $W+2$ modulo $(W+2)^m-1$ suffices because the reduced
coefficients fit in single digits and both packed values lie below the modulus.
[CyclicEvaluation.lean](CyclicEvaluation.lean) proves this injectivity,
[ExactSpectrum.lean](ExactSpectrum.lean) checks the product, and
[ExactBicirculant.lean](ExactBicirculant.lean) connects it to the matrix determinant.

Run `lake build TruthMines.Results.HadamardMaximalDeterminant.Solution` to verify
the constructions and comparisons.

## Earlier interval certificates

The four `WitnessOrder...` modules retain the original lower bounds of
$0.691432$, $0.526327$, $0.556077$ and $0.517802$ times $E(n)$ at orders
123, 135, 139 and 143, respectively. The order-139 certificate already exceeds
$2344 \cdot 136^{68}$ from the [Đoković–Kotsireas supplementary difference
sets](https://arxiv.org/abs/1408.6116) and Browne et al., Proposition 30.
The order-135 module also verifies a length-67 quadratic-character pair with
constant joint autocorrelation $-2$ at nonzero lags.

## Background modules

* `Defs.lean`: `IsSignMatrix`, `HadamardMaxDetLowerBound`, `circulant`, `borderedBicirculant`,
  `paf`, `pafSum`, `EhlichAdmissible`, and `seqSum`.
* `PafObstructions.lean`: Wiener sum identity `sum_paf_eq_sq_seqSum`, reflection symmetry `paf_neg`,
  Diophantine obstruction `(seqSum a)^2 + (seqSum b)^2 = 4 * N + 2`, and order-parity obstruction
  `odd_length_of_ehlichAdmissible` ruling out $n \equiv 1 \pmod 4$.
* `FourierDiagonalization.lean`: Sum-difference unimodular Gram reduction, unitary complex DFT
  diagonalization of bordered bicirculants, real Wiener–Khinchin cosine-product formula
  `abs_det_borderedBicirculant_odd`, and `hadamardMaxDetLowerBound_of_wienerLowerBounds`.
* `CosineInterval.lean`: Balanced binary-tree fixed-point $2^{31}$-scale trigonometric interval
  evaluator (`checkBicirculantLowerBound`, `hadamardMaxDetLowerBound_of_check`,
  `ehlichAdmissible_of_check`, `ehlichRatio_of_check`, `beatsPriorGeneralBounds_of_check`).
* `WitnessOrder123.lean`, `WitnessOrder135.lean`,
  `WitnessOrder139.lean`, `WitnessOrder143.lean`: Explicit
  `{±1}` circulant generators and pure-kernel `rfl` proofs at default `maxHeartbeats` and
  `maxRecDepth`.
