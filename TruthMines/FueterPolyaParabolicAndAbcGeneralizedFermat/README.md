# Parabolic Fueter–Pólya Uniqueness, Quadratic `NoRatPairing`, and Effective `abc` Generalized Fermat & Hall Bounds

Pure-kernel Lean 4 formalization advancing two open arithmetic problems from Levent Alpöge's December 7, 2026 Lean statement collection (`FueterPolyaConjecture.lean` and `AbcInequalityRationals.lean`).

## Modules

1. `FueterPolyaQuadraticFoundationsAndNoRatPairing.lean`
   - Verbatim formalization of `BinaryPolynomial`, `evaluation`, `NoRatPairing`, and `PairingUnique` from `FueterPolyaConjecture.lean`.
   - **Unconditional quadratic `NoRatPairing` (`noRatPairing_of_totalDegree_le_two`)**: proves that no binary rational polynomial `f : BinaryPolynomial` of `totalDegree ≤ 2` is bijective on `ℚ × ℚ → ℚ` (every such polynomial fails injectivity via explicit involutive fiber reflections on `ℚ × ℚ`), yielding the exact frontier equivalence `noRatPairing_iff_totalDegree_ge_three`.
   - **Half-integer quadratic structure & degenerate exclusions**: proves half-integer coefficient extraction (`halfIntQuad_of_nat_bijection`), excludes bilinear `A = C = 0, B ≠ 0` forms via dyadic harmonic-block lower bounds `∑_{y=1}^{2^m} 1/y ≥ 1 + m/2` (`not_nat_bijection_of_A_zero_B_ne_zero`), and excludes linear-strip lattice regimes (`not_nat_bijection_of_linear_strip`).

2. `FueterPolyaParabolicPairingUnique.lean`
   - **Unconditional parabolic & degenerate quadratic Fueter–Pólya theorem (`pairingUnique_of_parabolic_totalDegree_le_two`)**: proves that every real polynomial `f ∈ ℝ[X₀, X₁]` of `totalDegree ≤ 2` whose quadratic part is parabolic (`4 * f_{2,0} * f_{0,2} = f_{1,1}^2`) or axis-degenerate (`f_{2,0} = 0 ∨ f_{0,2} = 0`) and which induces a bijection `e : ℕ × ℕ ≃ ℕ` satisfies
     $$2 f = (X_0 + X_1)^2 + 3 X_0 + X_1 \quad\text{or}\quad 2 f = (X_0 + X_1)^2 + X_0 + 3 X_1.$$
   - **Exact non-parabolic frontier collapse (`pairingUnique_totalDegree_le_two_iff_nonparabolic`)**: reduces quadratic `PairingUnique` (`totalDegree ≤ 2`) equivalently to the strict non-parabolic, non-degenerate regime `f_{2,0} ≠ 0 ∧ f_{0,2} ≠ 0 ∧ 4 * f_{2,0} * f_{0,2} ≠ f_{1,1}^2`.

3. `AbcGeneralizedFermatAndHallBounds.lean`
   - Verbatim formalization of `naturalRadical`, `NaturalInequalityAt`, `tower`, and `AbcInequality` from `AbcInequalityRationals.lean`.
   - **Unconditional radical divisibility and submultiplicativity**: `naturalRadical_dvd`, `naturalRadical_le_self`, `naturalRadical_mul_dvd`, `naturalRadical_mul_le`, `naturalRadical_pow_dvd`, `naturalRadical_pow_le`, and `naturalRadical_triple_pow_le`.
   - **General Generalized Fermat height inequality (`naturalInequalityAt_implies_generalized_fermat_rpow_bound`)**: for any `0 ≤ ε` and `K : ℝ` satisfying `NaturalInequalityAt ε K`, every positive coprime solution `x^p + y^q = z^r` (`p, q, r ≥ 1`) satisfies `(z^r)^{1 - (1 + ε)(1/p + 1/q + 1/r)} ≤ K`.
   - **Exponent-independent uniform hyperbolic Beal & Fermat bounds and finiteness**: under `AbcInequality`, every positive coprime solution to `x^p + y^q = z^r` across all hyperbolic Beal exponents `p, q, r ≥ 3` with `p + q + r ≥ 10` satisfies `z^r ≤ (tower 3 366)^23` (`abcInequality_implies_hyperbolic_beal_uniform_bound`), proving finiteness of all coprime hyperbolic Beal power triples (`abcInequality_implies_hyperbolic_beal_power_triples_finite`), simultaneous base-and-exponent finiteness of all 6-tuples `(x, y, z, p, q, r)` with `x, y, z ≥ 2` (`abcInequality_implies_nontrivial_hyperbolic_beal_solutions_finite`), and the explicit Fermat bound `z^n ≤ (tower 3 126)^16 ∧ n ≤ 16 * tower 2 126` for all `n ≥ 4` (`abcInequality_implies_explicit_flt_bound`).
   - **Effective sharp `6 + ε` Hall's conjecture family**: under `AbcInequality`, for every precision parameter `m : ℕ` and every positive coprime Hall triple `x^3 + k = y^2` or `y^2 + k = x^3` (`k > 0`), `(y^2)^{m+1}` and `(x^3)^{m+1}` are bounded by `(tower 3 (12 * m + 150))^{6 m + 36} * k^{6(m + 1) + 36}` (`abcInequality_implies_hall_family_add_left`, `abcInequality_implies_hall_family_add_right`, and `m = 0` specialization `abcInequality_implies_explicit_hall_bound`), achieving the sharp asymptotic exponent `6 + 36/(m + 1) → 6^+`.

4. `Questions.lean`
   - Registers the four settled `@[open_question]` theorems and the three remaining open frontier propositions (`AlpogeNoRatPairingDegreeGeThree`, `AlpogeFueterPolyaPairingUnique`, and `AlpogeEffectiveAbcInequality`).
