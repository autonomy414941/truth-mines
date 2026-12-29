# Three-Variable Rado Boundedness (`minColours a ≤ 12`)

A machine-checked Lean 4 proof that every homogeneous three-variable linear equation
`a₀ x₀ + a₁ x₁ + a₂ x₂ = 0` (`a : Fin 3 → ℤ`) whose coefficients fail Rado's columns condition
admits a **12-colouring** of the positive integers without monochromatic solutions:

```lean
theorem minColours_le_12 (a : Fin 3 → ℤ) (ha : ¬ RadoCondition a) :
    minColours a ≤ 12
```

This **halves** the 2006 bound `minColours a ≤ 24` of Jacob Fox and Daniel J. Kleitman
(*On Rado's boundedness conjecture*, J. Combin. Theory Ser. A 113 (2006), 84–100, Theorem 2) and
improves the earlier 16-colour bound (`minColours_le_16`, now deduced as a one-line corollary)
by 4 colours. The sharp homogeneous threshold is the largest value of
`minColours a` addressed by Ben Green's Open Problem 21, variant
`Green21.green_21.variants.fox_kleitman_sharp`.
The kernel-checked lower bound is **5**. For `x + 14y = 2z`, the 21,241 derived clauses
in a finite LRAT refutation give a four-colour obstruction allowing zero in either input.
Colour focusing turns it into a monochromatic solution with all three inputs positive.
Thus the sharp uniform bound is in **[5, 12]**. A separate computation would
also give 5 from `3x + 6y = 11z`, but its leaf proofs were accepted by the
unsound `lrat-check` and not kept, so it is unverified
([excluded artifacts](../../../certificates/rado-three-variable-lower/README.md#excluded-artifacts)).
[Lean lower bound](Lower14/Bound.lean) · [Finite certificates](../../../certificates/rado-three-variable-lower/README.md)

The equation `x + 14y = 2z` itself needs either five or six colours. For the
six-colour upper bound, write each positive integer as $2^v u$ with $u$ odd,
and record $(v\bmod 3,u\bmod 4)$. If $y$ and $z$ have the same colour
and distinct valuations, then $v_2(x)=1+\min(v_2(y),v_2(z))$. If their
valuations equal $v$, their odd parts agree modulo four, so
$v_2(z-7y)=v+1$ and $v_2(x)=v+2$. In both cases $x$ has a different
colour. Each six-term geometric progression of positive integers of ratio
$7/2$ also takes all six colours. [Dyadic colouring](Lower14/Dyadic6.lean)

For the same equation there is an exact two-colour statement. If the red
positive integers contain no solution, then for some positive integer $n$,
all of $16n,56n,196n,686n,2401n$ are blue. Five is the longest guaranteed
progression of ratio $7/2$. Taking one class of the dyadic colouring as red
meets every six-term progression. [Five-term theorem and sharpness](Lower14/Window.lean)

The colour-focusing argument also applies to an individual colouring. Suppose `f`
avoids positive solutions to `ax + by = cz`, with `a, b, c > 0`. There is a
colouring `g` avoiding solutions even when either input is zero, where only the
positive coordinates must have the same colour. For each `R` there is a positive
integer `D` such that `g(i) = f(D*i)` for every `i ≤ R`. Consequently every
finite pattern forced on `g` occurs on a dilate in the original colouring.
[Lean theorem `exists_augmented_avoiding_limit`](PositiveTransfer.lean)

For `x + 14y = 2z`, every five-colouring avoiding positive monochromatic
solutions has some `n > 0` for which `n, 2n, 7n, 14n` have four distinct
colours. In the augmented colouring, five of these six pairs already have
different colours. If the sixth pair always had equal colours, one could
replace a factor of two by a factor of seven without changing the colour.
On 37 specified integers, the equations obtained after these replacements
exclude every five-colouring. Lean checks the equations and the finite
case split. The dilation theorem transfers the four distinct colours back
to the original colouring. [Four-colour pattern](Lower14/Rainbow.lean)

Moreover (as an unformalized heuristic remark within the linear prime-by-prime large-valuation
framework), `M = 12` is the exact degree-balance cutoff for prime-product inequalities of the form
`∏ |aᵢ|^{αᵢ} ≤ |a₁ + a₂|^{β₁₂} |a₁ + a₃|^{β₁₃} |a₂ + a₃|^{β₂₃} |a₁ + a₂ + a₃|^{γ}` (with
non-negative exponents, not all `αᵢ = 0`) deduced prime-by-prime from the failure of the 3-fold
circular Lemmas 5 and 6: summing the six valuation-pattern constraints at palette size `M` forces
`3 · deg(RHS) ≥ (12 / (M - 3) + (M - 3) / (M - 6)) · deg(LHS)`. At `M = 12`,
`12/9 + 9/6 = 17/6 < 3`, so homogeneous and super-homogeneous (`deg(RHS) ≤ deg(LHS)`)
prime-product inequalities still exist (reaching `18 > 17` in `Q_sym`); at `M = 11`,
`12/8 + 8/5 = 31/10 > 3`, so no such inequality with `deg(RHS) ≤ deg(LHS)` exists from these
3-fold circular `p`-adic lemmas alone if the inequality must cover all six valuation
patterns. Coprimality can exclude one or more patterns.

## Restrictions on an eleven-colour counterexample

Write a primitive mixed-sign equation as `ax + by = cz` with `0 < a ≤ b` and `0 < c`.
Let `s = min(a,c)` and `H = max(b,c)`. If the equation is non-Rado and every
eleven-colouring admits a monochromatic solution, then

```
H^11 ≤ 40^11 s^29.
```

Thus fixing the smallest coefficient makes the search for a counterexample finite.
All six cases `s ≤ 6` are excluded by the kernel-checked finite sieve in
[SmallMinimum.lean](SmallMinimum.lean). The height bound combines two three-colour
logarithmic partitions with a divisibility test. For signed primitive coefficients
`u,v,w`, failure of eleven colours implies

```
(|u| |v|)^20 ∣ |w|^20 |u+v+w|^32 |u+v|^15.
```

The statement holds for each choice of the pair. See
[CoefficientHeight.lean](CoefficientHeight.lean) and [PairDivisibility.lean](PairDivisibility.lean).

Let `Z = |abc|`, `D = |(a+b)(a-c)(b-c)|`, and `T = a+b-c`.
Every counterexample satisfies `s² ≤ 48 (Z/gcd(Z,D))⁴`. If each prime dividing
exactly one coefficient has exponent at most two in that coefficient, the local
criteria instead imply `Z⁴ ∣ D³ |T|`. Combining this with `D³ |T| s² ≤ 48 Z⁴`
gives `s ≤ 6`. Thus eleven colours suffice throughout this class, with unrestricted
exponents at primes dividing two coefficients. They also suffice whenever `Z ∣ D`.
[Colours11.lean](Colours11.lean) gives the three theorems directly for
`minColours a`, with arbitrary coefficient order and signs.

For arbitrary signed primitive triples, **eleven colours suffice if every prime
dividing exactly one coefficient has exponent at most eight**. Shared prime
powers are unrestricted. More generally, at each singleton prime of order
`d`, it suffices that `d ≤ 8` or that the opposite signed sum has valuation
`e` with `7e ≥ 5d`.

Under failure of eleven colours the one exception to the latter inequality
among orders up to eight is `p = 3, d = 6, e = 4`. In the compact range
two shared primes and parity give `60 Z⁴ ≤ (D |T|)³`, contradicting the real
upper bound `59 Z⁴`. In the remaining range let `A` be the smallest coefficient
magnitude. The upper bounds `A² D⁹ |T|⁷ ≤ 1245351 Z¹²` and `|T|⁴ ≤ 8⁴ A⁷`
control the four additional powers of the total sum in `D⁴⁵ |T|³⁹`.
The three distinct shared primes and the valuation at two absorb the possible
loss of `3²⁴` at the exceptional prime.
[Prime-wise inequalities and eleven-colour theorem](SingletonCompensation.lean) ·
[Real estimates](SingletonFifthArch.lean)

A direct local construction covers singleton exponents through **three**. More generally, it
suffices that every singleton prime power of exponent at least four divides
the sum of the other two signed coefficients. To see this, suppose an
eleven-colouring fails. A singleton prime to exponent `d` forces the opposite
sum to have valuation `e > 5d/8`. For `d ≤ 3`, the sole case with `e < d` is
`(d,e) = (3,2)`. A new local eleven-colouring excludes precisely this case.
A shared prime to exponents `d,d` divides the corresponding pair sum to
order greater than `8d/3`. These facts give `Z ∣ D`, so the preceding
theorem applies. The bound is stated for `minColours a` in
[SingletonCubeBound.lean](SingletonCubeBound.lean).

For the local colouring, write the coefficients at the prime as two units
and a prime cube times a unit. After normalizing the unit coefficients,
their ratio is `B = -1 + K p²` modulo `p³`, with `p ∤ K`.
Multiplication by `-B` permutes each fibre above a unit modulo `p²` in a
cycle. Choosing one representative per cycle allows its remaining vertices
to be coloured alternately. The two usual colours are combined with the
valuation modulo four. Representatives get three further colours according
to the valuation modulo three. Before assigning these colours, a
valuation-dependent unit multiplier absorbs the unit of the cube coefficient.
The representatives must exclude two pair cancellations and one triple
cancellation. For `p ≥ 13`, lift the least representative `u` modulo `p²`
to `u + p² f(r)`, where `r` is the centered residue of `Ku` modulo `p`.
Take `f(r) = -1` for positive `r`, `f(-2) = 1`, and `f(r) = 2` otherwise.
The remaining primes use kernel-checked finite tables. See
[the signed-digit inequalities](SignedSectionArithmetic.lean),
[the unit section](SignedUnitSection.lean),
[the colouring](SingletonTransversals.lean), and
[the small-prime tables](SingletonTransversalTables.lean).

Eleven colours also suffice if a coefficient of largest absolute value is coprime
to either of the other two coefficients. This includes every primitive triple in
which at most one pair has a common prime factor. The exponents of those primes
and of primes dividing a single coefficient can be arbitrarily large.
The theorem is `minColours_le_11_of_largest_coprime_pair` in
[CoprimePairMinimum.lean](CoprimePairMinimum.lean).

To see how the coprimality enters, write the signed coefficients as `u,v,w`
with `gcd(|v|,|w|) = 1` and `|u| ≤ max(|v|,|w|)`. If eleven colours fail,
each prime `p ∣ |uvw|` satisfies

```
p |u|³ |vw|⁵ ∣ |(u+v)(u+w)|³ |u+v+w|⁵.
```

The archimedean estimate bounds the right side times `s²` by `61 |u|³ |vw|⁵`,
so `p s² ≤ 61`. For `s ≥ 7` there is a prime divisor of `|uvw|`, giving
a contradiction. The finite sieve handles `s ≤ 6`.
See [PairDivisibility.lean](PairDivisibility.lean),
[CoprimePairArch.lean](CoprimePairArch.lean), and
[CoprimePairPolynomial.lean](CoprimePairPolynomial.lean).

There is also a necessary condition for every primitive counterexample. Let
`H` be its largest absolute coefficient. At least one pair of signed coefficients
`u,v` gives a primitive abc triple after dividing `|u|, |v|, |u+v|` by
`gcd(|u|,|v|)`. Write `K` for the largest of the three quotients and `r` for
the product of the distinct prime factors of their product. Then

```
H r^72 ≤ 2^9500 K^72,       r^72 ≤ 2^9501 K^71.
```

Consequently, the abc estimate with exponent `1 + 1/100` would bound the heights
of all primitive counterexamples. The two displayed inequalities are
unconditional. For `H ≤ 2^64` both hold for every pair, since `r ≤ K³` and `K ≤ 2H`.
The conditional height bound depends on the constant in the abc estimate.
See [AbcObstruction.lean](AbcObstruction.lean) and the
[proof of the reduction](../../../papers/rado-three-variable-bounds/abc-obstruction.md).

For every prime `p ≥ 7` dividing only one coefficient, let `d` be its exponent
and let `e` be the valuation of the opposite signed pair sum. Eleven colours
suffice when `3e ≤ 2d`, for arbitrary `d`. The construction lifts two digit
functions recursively to the required prime power. One choice works for every
odd modulus at least 19, and finite tables cover 7, 11, 13 and 17.
[SparseAngularDigits.lean](SparseAngularDigits.lean)

For `p = 5` or `p = 7`, order `d = 6` and `e ≤ 4` also suffice. Two
successive prime-power digit lifts certify the necessary noncancellations.
[FiniteAngularLifts.lean](FiniteAngularLifts.lean)

For odd signed coefficients in a common coset of a multiplicative subgroup
of `(ℤ/32ℤ)ˣ` excluding `−1`, ten colours suffice. Record the valuation
modulo five and one bit of the odd part. The bit separates each quotient
coset from its negative. This prevents two lowest-order terms from cancelling,
while the sum of three odd terms has odd parity.
[Dyadic coset colouring](DyadicUnitCosets.lean)

The following conditions give explicit colourings.

- For `0 < a ≤ b < c`, eleven colours suffice if `(a/c)^(5/8) + (b/c)^(1/2) ≤ 1`.
  Two logarithmic bucket indices determine the colour. For coarse index `j` and fine index `i`,
  choose the integer in `[j,j+2]` congruent to `i` modulo three and reduce it modulo eleven.
  See [TwoScale11.lean](TwoScale11.lean).
- For `0 < a ≤ b` and `0 < c`, suppose `c ≤ 2a` and `2c ≤ b`. Eleven colours
  suffice if `8 max(a,c)³ c⁵ ≤ |a−c|³ b⁵`. The theorem
  `avoidsThree_11_of_mixed_gap` uses the same two logarithmic partitions.
  See [TwoScale11.lean](TwoScale11.lean).
- For any primitive signed triple `u,v,w`, eight colours suffice when
  `gcd(|u−v|, |u−w|)` does not divide six. If all three coefficients agree
  with the same unit modulo `p^k > 3`, use four intervals for the unit part
  and `k` valuation classes. This gives four colours for
  `(22·277³, 33·227³, −6·461³)`, whose entries all equal four modulo thirteen.
  See [DiagonalResidues.lean](DiagonalResidues.lean).
- Nine colours suffice if a prime `p > 7` divides both `a−b` and
  `c²−ac+a²` but does not divide `a`. The unit ratio `−c/a` modulo
  `p` is a nontrivial cube root of unity. A nine-colouring of the
  two-dimensional torus separates the possible first nonzero digits
  of a solution. This criterion allows common factors among the
  coefficients at other primes. See [CubicRatioColouring.lean](CubicRatioColouring.lean).
- Ten colours suffice if the signed coefficients modulo a prime `p > 7` are a
  nonzero multiple of `(1,1,5)`. Divide each first nonzero digit by `p` and
  colour its position among sixteen open intervals. Their endpoints have
  denominator 210. For equal colours, the sum of any nonempty selection of
  digits with weights `1,1,5` lies strictly between consecutive integers
  after division by `p`. See [FiveRatioIntervals.lean](FiveRatioIntervals.lean).
- For signed non-Rado coefficients `u,v,w`, let `g > 1` divide both `u` and `v` with
  `g` coprime to `w`. If `|u+v| < p g²`, where `p` is the smallest prime divisor of `g`,
  nine colours suffice. Failure of nine colours would force `q g² ∣ |u+v|` for every
  prime `q` dividing `g`. See [SharedDivisor.lean](SharedDivisor.lean).
- Suppose `v₃(u) = v₃(v) = r`, `v₃(w) = t`, `r ≡ t + 1 (mod 4)`, and
  `v₃(u+v) = r+2`. Eleven colours suffice. The colour of an integer depends
  on its valuation modulo four and its unit part modulo 27. There are 36
  normalized coefficient-unit cases, each verified by the same finite test.
  See [TernarySignatures.lean](TernarySignatures.lean) and
  [TernarySignatureTables.lean](TernarySignatureTables.lean).

Sai Smaran S B independently proves the uniform bound of twelve and a bound of
nine for pairwise coprime coefficients in Theorems 1.1 and 1.2 of
[*Halving the Fox–Kleitman bound*](https://hexagonmath.org/pdf/2612.00228v1)
(December 2, 2026). The largest-coprime-pair theorem above also applies when
one or two pairs share primes, provided a largest coefficient belongs to a
coprime pair. The uniform threshold remains in `[5, 12]`.

## Definitions and Upstream Alignment

`TruthMines.RadoBoundedness.RadoCondition` and `TruthMines.RadoBoundedness.minColours` match
`Green21.RadoCondition` and `Green21.minColours` from `FormalConjectures/GreensOpenProblems/21.lean`
(up to the explicit `(x i : ℤ)` coercion):

- `RadoCondition a`: `∃ I : Finset (Fin k), I.Nonempty ∧ ∑ i ∈ I, a i = 0`.
- `minColours a`: `sInf {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0}`.

The companion theorem `avoidsColoring_12` directly exhibits the witnessing `12`-colouring
`col : ℕ → Fin 12`, while `minColours_le_15`, `avoidsColoring_16`,
`minColours_le_16`, and `minColours_le_24` follow immediately as corollaries
(`minColours_le_24` matches the statement of `Green21.green_21.variants.fox_kleitman`,
which is currently `sorry` in upstream `FormalConjectures/GreensOpenProblems/21.lean`).

## Modules

(Internal 3-variable helper lemmas unpack `a : Fin 3 → ℤ` as `(a₁, a₂, a₃)` matching `(a 0, a 1, a 2)`.)

- `TruthMines/Results/RadoBoundedness/Defs.lean`: Core definitions (`RadoCondition`, `AvoidsColoring`,
  `minColours`, `AvoidsThree`, `NonRadoThree`) and invariance lemmas under negation, nonzero
  scaling, and coordinate permutations.
- `TruthMines/Results/RadoBoundedness/PadicColoring.lean`:
  - `cayley_three_coloring`: proper 3-colouring of the Cayley graph of a non-identity element in any
    finite group.
  - `diff_graph_four_coloring`: greedy 4-colouring of `ℕ` avoiding three positive differences.
  - `avoidsThree_of_distinct_vp` (Fox–Kleitman Lemma 4): 4-colouring when the three `p`-adic
    valuations of `a, b, c` are distinct.
  - `avoidsThree_of_two_equal_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 5):
    `M`-colouring (`M ≥ 6`) whenever `0 = v_p(c) < d = v_p(a) = v_p(b)` and
    `3 * v_p(a + b) ≤ (M - 3) * d`.
  - `avoidsThree_of_one_pos_vp` (3-fold circular strengthening of Fox–Kleitman Lemma 6):
    `M`-colouring (`M ≥ 6`) whenever `0 = v_p(a) = v_p(b) ≤ v_p(a + b) < C = v_p(c)` and
    `(M - 3) * v_p(a + b) ≤ (M - 6) * C`.
  - `three_inequalities_of_not_avoids_12`: prime-by-prime aggregation at `M = 12`, proving that
    any coprime non-Rado triple with `¬ AvoidsThree a₁ a₂ a₃ 12` satisfies three exact integer
    product inequalities (`Q_sym`, `Q_S12`, `Q_hi23`) linking `|aᵢ|`, `|aᵢ + aⱼ|`, and `|a₁ + a₂ + a₃|`.
- `TruthMines/Results/RadoBoundedness/ArchimedeanColoring.lean`: Two-base product logarithmic
  12-colourings `prodLogCol M₁ M₂ R₁ R₂` (`(M₁, M₂) ∈ {(3, 4), (4, 3)}`) and single-base
  logarithmic 12-colourings `logCol 12 R` (`k = 0` and two-sided `k = 1`, with no infinite covering
  loops):
  - `avoidsThree_prod34_one_pos_two_neg`, `avoidsThree_prod43_one_pos_two_neg`:
    `a₁ x₁ = a₂ x₂ + a₃ x₃` (`0 < a₁ < a₂ ≤ a₃`).
  - `avoidsThree_prod34_alternating`, `avoidsThree_prod43_alternating`,
    `avoidsThree_prod34_alternating_swap`, and `avoidsThree_arch12_alternating_box`:
    `a₁ x₁ + a₃ x₃ = a₂ x₂` (`0 < a₁ < a₂ < a₃`), covering the quadrant `a₂ / a₁ ≥ 31 / 20`,
    `a₃ / a₂ ≥ 3 / 2` by combining `avoidsThree_prod43_alternating`,
    `avoidsThree_prod34_alternating_swap`, and `logCol 12` at the fixed base `R = 34 / 25`.
  - `avoidsThree_prod34_two_pos_one_neg` and `avoidsThree_arch12_two_pos_large_neg`:
    `a₁ x₁ + a₂ x₂ = c x₃` (`0 < a₁ ≤ a₂`), covering all `c / (a₁ + a₂) ≥ 5 / 4` using the
    `(3 × 4)` product colouring together with `k = 0` and two-sided `k = 1` `logCol 12` on the two
    intervals `D ∈ [5/4, 13/10]` and `D ∈ [13/10, 7/5]`.
- `TruthMines/Results/RadoBoundedness/MainBound.lean`: Normalization to coprime sorted triples with
  `0 < a₁`, exact algebraic contradictions against `Q_sym`, `Q_S12`, and `Q_hi23` across all five
  sign/size configurations (all positive, subadditive two-positive, one-positive two-negative,
  superadditive two-positive, and alternating signs), and the top-level theorems
  `avoidsColoring_12`, `minColours_le_12`, `minColours_le_15`,
  `avoidsColoring_16`, `minColours_le_16`, and `minColours_le_24`.
- `TruthMines/Results/RadoBoundedness/FourColours/`: four colours suffice when every coefficient has
  absolute value at most 8 (see [Four colours for small coefficients](#four-colours-for-small-coefficients)).
- `TruthMines/Results/RadoBoundedness/FiveColours/Eq3_6_11.lean`: five colours suffice for
  `3x + 6y = 11z` (see [Five colours for 3x + 6y = 11z](#five-colours-for-3x--6y--11z)).
- `TruthMines/Results/RadoBoundedness/Statement.lean` and `Solution.lean`: Package entry points declaring the core vocabulary (`RadoCondition`, `minColours`) and proving the five settled headline claims in exact 1-to-1 bijection.
- `TruthMines/Results/RadoBoundedness/Questions.lean`: Retains the open frontier question `RadoThreeVariableBound11` (the settled declarations previously registered here are now in `Statement.lean` and `Solution.lean`):
  - Settled: `RadoThreeVariableBound16` (`minColours a ≤ 16`),
    `RadoThreeVariableBound15` (`minColours a ≤ 15`),
    `RadoThreeVariableBound12` (`minColours a ≤ 12`),
    `RadoThreeVariableFourColoursCoeffEight` (`minColours a ≤ 4` for coefficients up to 8),
    `RadoThreeVariableFourRegularExists` (`∃ a, ¬ RadoCondition a ∧ 5 ≤ minColours a`).
  - Open: `RadoThreeVariableBound11` (`∀ a, ¬ RadoCondition a → minColours a ≤ 11`).

## Proof Architecture

Lowering the uniform bound from `16` to `12` combines three structural tightenings:

- **Three `M = 12` prime-product inequalities (`PadicColoring.lean`)**: At `M = 12`, failure of the
  3-fold circular Lemmas 5 and 6 at every prime `p` forces `v_p(a + b) > 3 v_p(a)` in the
  two-equal-valuation case and `3 v_p(a + b) > 2 v_p(c)` (and hence `3 v_p(a + b + c) ≥ 2 v_p(c)`)
  in the one-positive-valuation case. Multiplying across all primes yields three exact integer
  product inequalities matched to the sign/size configurations:
  - `Q_sym`: `|a₁|⁶ |a₂|⁶ |a₃|⁶ ≤ S₁₂⁴ S₁₃⁴ S₂₃⁴ S₁₂₃⁵` (super-homogeneous, degree `18 > 17`),
  - `Q_S12`: `|a₁|¹⁴ |a₂|¹⁴ |a₃|¹⁶ ≤ S₁₂¹³ S₁₃¹⁰ S₂₃¹⁰ S₁₂₃¹¹` (degree `44`),
  - `Q_hi23`: `|a₁|⁹ |a₂|¹² |a₃|¹² ≤ S₁₂⁷ S₁₃⁷ S₂₃⁸ S₁₂₃¹¹` (degree `33`).
- **Two-base product colourings and two-sided `k = 1` logarithmic 12-colourings (`ArchimedeanColoring.lean`)**:
  Factoring `12 = 3 × 4 = 4 × 3` gives independent logarithmic colourings
  `n ↦ (⌊log_{R₁} n⌋ mod M₁, ⌊log_{R₂} n⌋ mod M₂)` on two scales simultaneously, tightening the
  Archimedean exclusion thresholds compared to single-base `logCol 12` alone. On
  `c / (a₁ + a₂) ∈ [5/4, 7/5]`, after first applying `avoidsThree_prod34_two_pos_one_neg`,
  enforcing two-sided `k = 1` exclusion on single-base `logCol 12` eliminates the remaining region
  in two explicit rational intervals with no infinite covering loop.
- **Elementary contradictions across all five sign/size configurations (`MainBound.lean`)**:
  - *All positive (`0 < u₁ ≤ u₂ ≤ u₃`)*: Trivially 1-colourable (`avoidsThree_of_pos`).
  - *Two positive, subadditive negative (`u₁ ≤ u₂ < u₃ < u₁ + u₂`)*: Closed in one shot by squaring
    `Q_sym` and applying AM–GM (`4 S₂₃ S₁₂₃ ≤ u₁²`, `4 S₁₃ S₁₂₃ ≤ u₂²`).
  - *One positive, two negative (`u₁ x₁ = u₂ x₂ + u₃ x₃`, `u₁ < u₂ ≤ u₃`)*: Closed using only the
    two product colourings (`3 × 4`, `4 × 3`) and `Q_S12` in three exact integer cases
    (`4 u₃ ≤ 7 u₁`, `7/4 u₁ < u₃ ≤ 5/2 u₁`, `5/2 u₁ < u₃`).
  - *Two positive, superadditive negative (`u₁ x₁ + u₂ x₂ = u₃ x₃`, `u₁ + u₂ < u₃`)*: For
    `4 u₃ ≥ 5 (u₁ + u₂)`, `avoidsThree_arch12_two_pos_large_neg` applies directly; for
    `u₁ + u₂ < u₃ < (5/4)(u₁ + u₂)` and `¬prod34`, `Q_hi23` closes via the degree-2 weighted bound
    `5¹⁸ S₁₂⁷ S₁₂₃¹¹ ≤ 4⁷ u₃¹⁸` plus 3 monotone intervals on `u₂ / u₁ ∈ [1, 31/2]`, 24 monotone
    rational boxes on `[31/2, 40]`, and a one-shot weighted AM–GM bound (`8⁸ a⁷ b ≤ 7⁷ (a + b)⁸`)
    with 6 copies of `¬prod34` on `[40, ∞)`.
  - *Alternating signs (`u₁ x₁ + u₃ x₃ = u₂ x₂`, `u₁ < u₂ < u₃`)*: Outside the Archimedean quadrant
    (`a₂/a₁ ≥ 31/20`, `a₃/a₂ ≥ 3/2`), the small-lower-ratio band (`a₂/a₁ < 31/20`) closes against
    `Q_S12` in one tail (`a₃/a₂ ≥ 7/2`) plus 10 1D boxes, and the small-upper-ratio band
    (`a₃/a₂ < 3/2`) closes against `Q_hi23` in one tail (`a₂/a₁ ≥ 10`) plus 12 1D boxes via exact
    monotonicity of `(1 + 1/(a b))(1 - 1/b)`.

## Four Colours for Small Coefficients

No non-regular equation with coefficients up to 8 is 4-regular:

```lean
theorem avoidsColoring_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : AvoidsColoring a 4

theorem minColours_le_four_of_coeff_le_eight (a : Fin 3 → ℤ) (hb : ∀ i, a i ≠ 0 ∧ |a i| ≤ 8)
    (ha : ¬ RadoCondition a) : minColours a ≤ 4
```

The colourings come from the search in
[certificates/rado-three-variable-lower](../../../certificates/rado-three-variable-lower/README.md).
The modules under `TruthMines/Results/RadoBoundedness/FourColours/`:

- `Basic.lean`: `FourGood a b c`, four colours for `a x + b y = c z`, and bookkeeping lemmas.
- `PadicClass.lean`: colourings by the class `(v_p(n) mod m, (n / p ^ v_p(n)) mod p ^ k)` with a
  colour table. `padicCheck` is a `Bool`-valued test on the table, and
  `padicColour_not_monochromatic` proves that a table passing the test has no monochromatic
  positive solution. The test is evaluated by Lean's kernel (`decide +kernel`).
- `LogClass.lean`: the four equations `3x + 6y = z`, `7x + 8y = z`, `x + 2y = 6z` and
  `x + 8y = 3z`, coloured by `Nat.log R n mod M` with `R ∈ {2, 3, 7}`.
- `Certificates.lean`: one theorem `fourGood_a_b_c` for each of the 187 equations with
  `1 ≤ a ≤ b ≤ 8`, `1 ≤ c ≤ 8`, `gcd(a, b, c) = 1` that are not regular. The file is written by
  `experiments/rado-three-variable-lower/gen_lean.py`.
- `Main.lean`: the reduction of an arbitrary coefficient triple to that list (sign, order, common
  factor) and the two theorems above.

## Five Colours for 3x + 6y = 11z

```lean
theorem avoidsThree_3_6_11 : AvoidsThree 3 6 (-11) 5

theorem minColours_3_6_11_le_5 : minColours ![3, 6, -11] ≤ 5
```

Write `n = 11 ^ v * u` with `11 ∤ u` and colour `n` by the class of `u` modulo 11 up to sign. In a
solution the least of the 11-adic valuations of `3x`, `6y` and `11z` is attained at least twice, and
the four congruences that can result have no solution within one class; Lean's kernel checks them
for all residues (`decide +kernel`). This file proves only the upper bound. The matching lower
bound, that four colours do not suffice, is a computation in
[certificates/rado-three-variable-lower](../../../certificates/rado-three-variable-lower/README.md)
whose leaf proofs were accepted by the unsound `lrat-check` and not kept. It is unverified, though
not refuted, and is not proved in Lean
([excluded artifacts](../../../certificates/rado-three-variable-lower/README.md#excluded-artifacts)).

## Scope and Prior-Art Check

- **What is settled**: The uniform upper bound `minColours a ≤ 12` over `ℕ_{>0}` for all non-Rado
  3-variable homogeneous equations (`RadoThreeVariableBound12`), together with
  `RadoThreeVariableBound15`, `RadoThreeVariableBound16`, and `minColours_le_24`
  (matching `Green21.green_21.variants.fox_kleitman`, currently `sorry` upstream). Note that Fox
  and Kleitman's Theorem 2 proved 24-colourability of the positive integers (and even the nonzero
  rationals), whereas the logarithmic colourings in `ArchimedeanColoring.lean` colour `ℕ_{>0}`,
  matching `Green21.minColours`. For coefficients of absolute value at most 8, four colours suffice
  (`RadoThreeVariableFourColoursCoeffEight`), so no such equation is 4-regular.
- **What remains open**: Determining the exact sharp homogeneous bound asked in
  `Green21.green_21.variants.fox_kleitman_sharp`. It lies in `[5, 12]` in Lean. The lower end follows from
  `radoThreeVariableFourRegularExists_proved` with witness `![1, 14, -2]`.
  Whether `minColours a ≤ 11` holds universally (`RadoThreeVariableBound11`) is open. Fox–Kleitman's Problem 1 concerns the general threshold `k(1, 3) ∈ [4, 36]` including
  inhomogeneous equations, whose upper bound `36` is unchanged.
- **Prior-art check (`2026-12-01` UTC)**: Checked via `tools/check_prior_art.py` across all 8
  configured venues (`upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`,
  `palomar`, `lefttosolve`, `arxiv`, and key-authenticated `openalex` — all 8 returned `ok`) for
  `Green21.green_21.variants.fox_kleitman_sharp`, `"Rado's boundedness conjecture"`, and
  `"Fox Kleitman Rado"`, supplemented by direct inspection of Fox–Kleitman (2006). Relevant hits
  were Fox–Kleitman (2006, JCTA, bound `24`), `yooeonwoo/green-open-problem-21-lean` (Lean 4
  formalization of `24`), our earlier `16`-colour release (`tomato414941/rado-three-variable-bound`
  and `google-deepmind/formal-conjectures#8848`), `arXiv:2310.18163` (open-problem collection), and
  an unrefereed third-party upload by Ender Uygun (*Resolution of Rado's Boundedness Conjecture via
  the 2-Adic Milićević Variant*, Zenodo `doi:10.5281/zenodo.19781580` / OSF
  `doi:10.17605/osf.io/njkgy`, 2026, not reviewed or audited here). No peer-reviewed paper or Lean 4
  formalization establishing a uniform upper bound below `16` was found; as always, zero hits in
  public indices do not rule out unpublished or unindexed work.

## Auxiliary primes and bounded coefficient height

For a primitive triple, put $Z=|abc|$ and
$S=|(a+b)(a+c)(b+c)(a+b+c)|$. Suppose eleven colours fail. At any
prime $p\ge 7$ dividing $ZS$, the valuation of $S^3$ exceeds the
valuation of $Z^4$ by at least one. At a singleton prime this follows
from the angular colouring, and at a shared prime it follows from
$8v_p(a)<3v_p(a+b)$ after permuting the coefficients. The prime 2
contributes at least two extra powers. Only 3 and 5 can contribute
a denominator to $S^3/Z^4$.

Let $T=|a+b+c|$, and let $m$ be any squarefree divisor of $ZS$.
At a singleton prime of coefficient order $d$, failure of eleven colours
forces both the opposite pair sum and the total sum to have order at
least $(5d+1)/8$. The extra two powers of $T$ in the following divisibility
absorb the resulting losses at 3 and 5, for arbitrary $d$.

$$
32m^5 Z^{20}\mid 15 S^{15}T^2.
$$


For the ordered equation $ax+by=cz$, take the signed triple $(a,b,-c)$
and $H=\max(b,c)$. The logarithmic colourings give either $S^3\le 59Z^4$,
or both $aS^{12}\le 172^4cZ^{16}$ and $T^8\le 2^8a^5c^3$.
In the second case, take the fifth power of the first inequality and
multiply by the second. The factor $a^5$ cancels in the fourth power
of the divisibility estimate. In either case,

$$
(32m^5)^4\le 15^4\,172^{20}\,2^8 H^8 .
$$

In particular the radical of the product of all seven nonempty subset
sums is $O(H^{2/5})$. First-unit-digit colourings force every prime
through 79 to divide $ZS$. Taking $m=79\#=3217644767340672907899084554130$
in the display excludes $H\le10^{70}$. Removing the common gcd gives

```lean
theorem minColours_le_11_of_height_le_10_pow_70 (a : Fin 3 → ℤ) (hn : ¬RadoCondition a)
    (h : ∀ i, (a i).natAbs ≤ 10^70) : minColours a ≤ 11
```

The bound includes all coefficient signs, orders and shared prime factors.
[Height theorem](AbcQuality.lean) · [Radical bound](SubsetSumRadical.lean) ·
[Prime valuation inequalities](SubsetSumDivisibility.lean) ·
[Auxiliary prime certificate checker](AuxiliaryDigitCertificate.lean)

## A counterexample would give an abc sum of quality greater than 17/9

Take the four signed numbers $a,b,-c,-(a+b-c)$. Their sum is zero.
For each of the three ways to partition them into two pairs,
the difference of the pair products factors into two pair sums.
For example, $ab-c(a+b-c)=(a-c)(b-c)$. After dividing out the gcd and ordering absolute
values, each identity gives a coprime positive sum $x+y=K$.
Across the three partitions, at least one such sum satisfies
$H^{10}\le 4^{15}K^{12}$. Its radical $r=\operatorname{rad}(xyK)$
divides the product of the seven subset sums of the coefficient triple.
The radical bound above and $H>10^{70}$ imply $r^{17}<K^9$.

Thus if $(x+y)^9\le\operatorname{rad}(xy(x+y))^{17}$ for all coprime
positive $x,y$, eleven colours suffice for every non-Rado triple,
including triples with shared primes. The implication and the height
bound are unconditional. The explicit abc inequality is an additional
hypothesis in the uniform eleven-colour theorem.
[Lean statements](AbcQuality.lean) · [Three pair partitions](QuadraticAbc.lean)

## Terminal digits, coefficient height, and abc quality

At $p=3,5$, let $d$ be the valuation of the singleton coefficient and
$e$ the valuation of the sum of the opposite pair. At three, keep two
extra base-three digits at the end of the angular expansion. At five,
keep one extra base-five digit. With $k=2,1$ respectively, the colouring
uses eleven colours whenever $3(e+k)\le 2d$. A finite carry calculation
and induction on the length of the expansion prove the criterion for
all $d$. The resulting loss in the valuation estimate is bounded by a
constant at each of these two primes.

Combining all primes gives, for every squarefree $m\mid ZS$,

$$
2mZ^4\mid 3^{11}5^5 S^3.
$$

For $ax+by=cz$, use the signed triple $(a,b,-c)$ in $Z$ and $S$.
The compact case $S^3\le59Z^4$ is impossible by taking $m=41\#$.
The remaining real inequality $aS^{12}\le172^4cZ^{16}$ therefore gives
$(2m)^4a\le(172\cdot3^{11}5^5)^4c$. Now $m=79\#$ yields
$c>10^{79}a$. Combining this with $H^{11}\le40^{11}a^{29}$ yields
$H>10^{126}$ for every primitive obstruction. Taking
$m=\operatorname{rad}(ZS)$ gives $m^{116}\le10^{1260}H^{18}$.
For the coprime sum $x+y=K$ above, these inequalities give the stronger
quality estimate $\operatorname{rad}(xyK)^{17}<K^5$.

Consequently eleven colours suffice for every non-Rado integer triple
of height at most $10^{126}$, including triples with shared prime factors.
For unrestricted height, a sufficient hypothesis is the explicit inequality
$K^5\le\operatorname{rad}(xyK)^{17}$ for all positive coprime $x,y$
with $K=x+y$. [Height and quality theorems](CuspQuality.lean) ·
[Aspect ratio](TerminalCusp.lean) · [Angular construction](TerminalAngularLifts.lean) ·
[Carry table](TerminalCarryTable.lean)

## A lower bound on each pair gcd in a counterexample

Let $H=\max(b,c)$ for a primitive ordered equation $ax+by=cz$ as above, and
let $g$ be the smallest of $\gcd(a,b)$, $\gcd(a,c)$ and $\gcd(b,c)$.
An eleven-colour obstruction would satisfy $H^2\le73728g^{10}$.
Since $H>10^{126}$, each pair gcd must exceed $10^{24}$.

For a permutation $(u,v,w)$ of the signed coefficients put $G=\gcd(|v|,|w|)$,
$N=|u|^3|vw|^5$ and $D=|(u+v)(u+w)|^3|u+v+w|^5$.
The local estimates give $N\mid G^{10}D$. A prime shared by $v$ and $w$
divides them to equal order, so $G^{10}$ supplies exactly their contribution
to $N$. At every other prime the pair estimate holds directly.
Writing $x=a/c$ and $t=b/c$, the two-scale colouring forces both $|t-1|$
and $|x+t-1|$ to be at most $2x^{5/8}$. Substituting these bounds in each
of the three products gives $c^2D\le8192N$. The same estimates give $H\le3c$.

For arbitrary signed coefficients with common gcd $d$, eleven colours
therefore suffice as soon as one pair gcd is at most $10^{24}d$.
All three pairs may have common prime factors, and the coefficient height
is unrestricted. [Pair gcd theorem](PairGcdHeight.lean)

### How much cancellation a shared prime must produce

After dividing out the common coefficient gcd, any failure of eleven colours
forces two signed coefficients $u,v$ and a prime $p$ with
$d=v_p(u)=v_p(v)>0$ and

$$
\frac{8d}{3}< v_p(u+v)\le \frac{11d}{4}.
$$

In particular, eleven colours suffice if all three pair gcds are fourth-power-free.
This includes primitive triples with arbitrarily large gcds in every pair
and arbitrary exponents at primes dividing just one coefficient.

To prove the interval claim, write $U$ for the product of the three pair gcds
and $m=79\#$. If every shared prime had $11d<4v_p(u+v)$, its contribution
would satisfy $12v_p(u+v)\ge 32d+d+3$. At every other prime the terminal
divisor estimate applies. Together these give
$m^3 U Z^{16}\mid (3^{11}5^5)^4 S^{12}$ with the products $Z,S$ defined above.
For the ordered mixed-sign equation, the two pair gcds involving $a$ are
coprime and their product divides $a$. The preceding height bound therefore
gives $c\le 272aU$. In the cusp, substituting this into
$a S^{12}\le172^4c Z^{16}$ and cancelling $a U Z^{16}$ contradicts the
value of $m$. The compact bound $S^3\le59 Z^4$ gives a contradiction directly.
For $d=1,2,3$ the displayed interval contains no integer.
[Shared-prime theorem and fourth-power-free corollary](SharedCancellation.lean)

### A witness at each coefficient pair

For each of the three pairs of primitive signed coefficients $u,v$, a
counterexample to eleven colours must have a prime $p$ such that
$d=v_p(u)=v_p(v)>0$ and $8d<3v_p(u+v)\le9d$. Primitivity makes the
three witness primes distinct. Each one gives the known twelve-colour
local construction, with a different coefficient outside the shared pair.

If a specified pair has no witness, every prime dividing its gcd $G$
has $v_p(u+v)>3d$. These primes supply the extra factor $G$ in
$(79\#)G Z^4\mid 3^{11}5^5S^3$. For $H=\max(b,c)>10^{126}$,
the bounds $H^{11}\le40^{11}a^{29}$ and $H^2\le73728G^{10}$ imply
$H\le a^3$ and $H\le G^6$, hence $c\le aG^4$.
The cusp estimate $aS^{12}\le172^4cZ^{16}$ then forces
$79\#\le172\cdot3^{11}5^5$, a contradiction. The compact estimate
$S^3\le59Z^4$ also contradicts the enhanced divisor.
[Proof for all signed coefficient orders](ThreeSharedPrimes.lean)

### Seventh-power-free pair gcds

Eleven colours suffice if no pair gcd of the primitive coefficients is
divisible by the seventh power of a prime. More precisely, a counterexample
requires at least one shared prime with
$d=v_p(u)=v_p(v)>0$ and $8d<3v_p(u+v)$, $11v_p(u+v)\le30d$.
The smallest integer pair $(d,v_p(u+v))$ in this interval is $(7,19)$.

Let $U$ be the product of the three pair gcds. For the ordered equation
$ax+by=cz$, singleton prime powers divide the total signed sum to sufficient
order that $(abc)^2\mid 3^5 5^2\lvert a+b-c\rvert^3 U^4$.
The gcd of $b,c$ also satisfies $\gcd(b,c)^8\mid\lvert b-c\rvert^3$.
Combining these with the real bounds on both signed sums gives
$c^7\le 10^{16}a^7U^5$.
If no prime lay in the displayed interval, the valuation surplus at the
shared primes would supply $U^5$ in the stronger divisibility estimate
below. Here $m=97\#$ and $K=3^{11}5^5$.

$$
2^{48}3^{20}5^{20}m^8U^5Z^{112}\mid K^{28}S^{84}.
$$

The archimedean cusp bound $aS^{12}\le172^4cZ^{16}$ and the bound on
$c^7$ would imply $2^{48}3^{20}5^{20}m^8\le10^{16}(172K)^{28}$.
The actual primorial violates this inequality. The compact bound
$S^3\le59Z^4$ gives the same contradiction.
[Aspect ratio estimate](SharedCancellationHeight.lean) ·
[Valuation surplus](SharedCancellationWindow.lean) ·
[Eleven-colour theorem](SeventhPowerPairGcd.lean)

### A fourth power is necessary at each of the three pairs

Eleven colours suffice if any one pair gcd is fourth-power-free after division
by the common coefficient gcd. The other two pair gcds may have arbitrary
prime factors and exponents. More precisely, every pair in an obstruction
has a prime with common coefficient order $d$ and pair-sum order $s$ satisfying
$8d<3s<9d$. For $d=1,2,3$ there is no such integer $s$.

To see why the upper endpoint is strict, suppose one pair with gcd $G$ has
$s\ge 3d$ at every shared prime. Set $K=3^{11}5^5$ and let $g$ be the
smallest of the three pair gcds. At the other two pairs choose shared
primes $q,r$. They are distinct from one another and coprime to $G$.
For a selected prime $p$, let $w(p)=3$ for $p\le 5$ and $w(p)=1$ otherwise.
The valuation estimates give

$$
60q^{w(q)}r^{w(r)}G Z^4\mid K S^3.
$$

Each selected prime power is at least seven. At primes dividing $G$, the
inequality $3s-8d\ge d$ supplies the exponent of $G$. At the selected
primes above five, strictness of the lower bound $8d<3s$ supplies one
extra factor. The stronger dyadic inequality $9d<2s$ and the factors of
$3,5$ in $K$ cover the small selected primes and the constant $60$.

Thus $2940gZ^4\le KS^3$. Multiply its cube by the independent inequality
$2(97\#)Z^4\le KS^3$. The height bound gives $c\le272g^5$, and the
two coprime pair gcds involving $a$ give $g^2\le a$. Consequently
$c\le272ag^3$. The compact or cusp estimate would now require
$2(97\#)2940^3\le272(172K)^4$, which fails by integer arithmetic.
[Strict interval and single-pair theorem](StrictSharedPairs.lean)

## A quadratic residue forced by nine colours

For a primitive non-Rado triple of signed coefficients `a,b,c`, let `U` be
the product of their three pair gcds. If every nine-colouring admits a
positive monochromatic solution, there is an integer `D` with

$$
-(ab+bc+ca)=U^2 D.
$$

At every prime dividing $abc(a+b)(b+c)(c+a)$, the reduction of $D$ is a
nonzero square. Consequently, failure of either the integrality or the
residue test gives a nine-colouring. The identity
$-(ab+bc+ca)=a^2-(a+b)(a+c)$ explains the square. If $p$ divides both
$a$ and $b$, the two orders must equal $d>0$ and $v_p(a+b)>2d$.
After dividing by $p^{2d}$ the right side reduces to a unit square. If
$p$ divides only $c$, the local colouring criterion instead forces
$p\mid a+b$, and the same identity applies at order zero.
[Proof for signed coefficients](SharedQuadratic.lean)

## Reproduce

From the dedicated work branch, build the modules containing the restricted
eleven-colour bounds and check the declarations in all changed proof files.

```sh
lake build TruthMines.Results.RadoBoundedness.CoprimePairMinimum \
  TruthMines.Results.RadoBoundedness.Colours11 TruthMines.Results.RadoBoundedness.TwoScale11 \
  TruthMines.Results.RadoBoundedness.SharedDivisor TruthMines.Results.RadoBoundedness.TernarySignatureTables \
  TruthMines.Results.RadoBoundedness.AbcObstruction TruthMines.Results.RadoBoundedness.DiagonalResidues \
  TruthMines.Results.RadoBoundedness.SingletonCompensation TruthMines.Results.RadoBoundedness.SparseAngularDigits \
  TruthMines.Results.RadoBoundedness.SubsetSumRadical TruthMines.Results.RadoBoundedness.TernarySquareSieve \
  TruthMines.Results.RadoBoundedness.DyadicUnitCosets TruthMines.Results.RadoBoundedness.PairGcdHeight \
  TruthMines.Results.RadoBoundedness.ThreeSharedPrimes TruthMines.Results.RadoBoundedness.SeventhPowerPairGcd
git diff --name-only main...HEAD -- TruthMines/Results/RadoBoundedness | \
  rg '[.]lean$' | xargs python3 tools/verify_lean.py --compiled
python3 tools/check_submission.py --diff main
```

For the full library and the earlier bounds, run the following commands.

```sh
lake build TruthMines
python3 -B tools/check_records.py
python3 tools/verify_lean.py --json \
  TruthMines/Results/RadoBoundedness/Defs.lean \
  TruthMines/Results/RadoBoundedness/PadicColoring.lean \
  TruthMines/Results/RadoBoundedness/ArchimedeanColoring.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_12 \
  --theorem TruthMines.RadoBoundedness.minColours_le_12 \
  --theorem TruthMines.RadoBoundedness.minColours_le_15 \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_16 \
  --theorem TruthMines.RadoBoundedness.minColours_le_16 \
  --theorem TruthMines.RadoBoundedness.minColours_le_24 \
  TruthMines/Results/RadoBoundedness/MainBound.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.Results.RadoBoundedness.radoThreeVariableBound12_proved \
  --theorem TruthMines.Results.RadoBoundedness.radoThreeVariableBound15_proved \
  --theorem TruthMines.Results.RadoBoundedness.radoThreeVariableBound16_proved \
  --theorem TruthMines.Results.RadoBoundedness.radoThreeVariableFourColoursCoeffEight_proved \
  TruthMines/Results/RadoBoundedness/Solution.lean
python3 tools/verify_lean.py --json \
  --theorem TruthMines.RadoBoundedness.avoidsColoring_four_of_coeff_le_eight \
  --theorem TruthMines.RadoBoundedness.minColours_le_four_of_coeff_le_eight \
  TruthMines/Results/RadoBoundedness/FourColours/Main.lean
python3 -B -m mining
printf "import TruthMines\n#frontier\n" | lake env lean --stdin
```
