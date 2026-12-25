# Thue-Pigeonhole Growth and Explicit Bilu-Free Mahler Measure Bounds (`TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds`)

Pure-kernel Lean 4 formalization directly over Mathlib's canonical `Polynomial.mahlerMeasure`
(`Mathlib.Analysis.Polynomial.MahlerMeasure` and `Mathlib.NumberTheory.MahlerMeasure`) and
Sylvester resultant `Polynomial.resultant` (`Mathlib.RingTheory.Polynomial.Resultant.Basic`),
advancing Piyush Kumar Jha and R. Thangadurai,
[*On Lehmer's Problem*](https://arxiv.org/abs/2610.33631) (`arXiv:2610.33631v1`,
October 24, 2026) and Peter Borwein, Edward Dobrowolski, and Michael J. Mossinghoff,
[*Lehmer's problem for polynomials with odd coefficients*](https://annals.math.princeton.edu/2007/166-2/p02)
(*Annals of Mathematics* **166** (2007), 347–366), building on the shared foundations in
`TruthMines.Results.LehmerMahlerCongruenceBounds`.

## Mathematical Results and Prior-Art Comparison

1. **Breaking the `3 / 2` Ceiling via Thue's 2D Pigeonhole Principle (`ThueSingleClassGrowth.lean`)**:
   In Jha and Thangadurai (`Corollary 1.1`), the effective Mahler measure lower bound extracted from
   Bilu's equidistribution theorem and Voutier's quantitative Smyth–Dobrowolski bound is capped at
   `exp(min(log(3 / 2), …)) ≤ 3 / 2` for every residue class satisfying
   `δ(m, r) := min_{t ∈ ℤ} |r - 1 + t m| ≥ 2` and `2 δ(m, r) < m` (Eq. (1.1) of `Corollary 1.1`
   gives a separate unbounded BDM-type branch on the even-modulus midpoint `2 δ(m, r) = m`), because
   their single-lift comparison lemma (`Lemma 3.3`) replaces every zero-resultant polynomial by the
   fixed constant `3 / 2`, while the unscaled shift `(1 + c X) - X^d (c + X)` degenerates on the
   unit circle when `2 |c| ≈ m`.
   - Using Thue's 2D pigeonhole congruence (`u (r - 1) ≡ v (mod m)` with `1 ≤ u ≤ ⌊√m⌋` and
     `|v| ≤ ⌊√m⌋`) together with a linear-growth comparison polynomial lower bound
     (`comparison_poly_mahlerMeasure_ge`: `M(P) ≥ |c_0| - 1` for `|c_0| ≥ 3` and `d ≥ 4`), we prove
     the cap-free power law
     `(m / (4 ⌊√m⌋))^(4 / 5) ≤ M(P)` and `(√m / 4)^(4 / 5) ≤ M(P)` across all even `d ≥ 2`
     whenever `m ≥ 17` and `δ(m, r) > ⌊√m⌋` (`thue_single_class_high_delta_mahler_bound`).
   - Across `m ≥ 17` and `δ(m, r) ≥ 3`, `thue_single_class_unbounded_delta_growth` proves
     `min(max(2, δ - 2), (√(2δ) / 4)^(4 / 5)) ≤ M(P)`. Its nontrivial content is asymptotic:
     `(√(2δ) / 4)^(4 / 5) ≤ 1` for `3 ≤ δ ≤ 8` (where `M(P) > 1` is trivial), exceeds `1` for
     `δ ≥ 9`, and grows as `Ω(δ^(2 / 5)) → +∞` as `δ(m, r) → +∞`. By contrast, Jha and Thangadurai
     (`Theorem 1.4`) construct monic irreducible reciprocal non-cyclotomic polynomials in every even
     degree `d ≥ 2` with `A - 1 < M(P) < A` (giving `δ < M(P) < δ + 1` in `𝒫_{m, δ + 1}` at
     `A = δ + 1, m ≥ 2δ`, and `δ - 2 < M(X^2 - (δ - 1) X + 1) < δ - 1` at `d = 2, A = δ - 1` under
     `X ↦ -X`), showing that `inf_{P ∈ 𝒫_{m, r}} M(P) = O(δ)` cannot grow with `m` alone when
     `δ(m, r)` is fixed.

2. **Odd-Modulus Boundary Doubled-Lift Power Law (`OddBoundaryDoubledLifts.lean`)**:
   Along the odd-modulus boundary `m = 2δ + 1 ≥ 7`, `r ∈ {δ + 1, δ + 2}` (`δ ≥ 3`), substituting
   `Δ = log(1 + 1 / (2δ))` and `K_δ = 36π / (δ - 1)` into Eqs. (1.2)–(1.5) of Jha–Thangadurai
   `Corollary 1.1` gives `(δ - 1) Δ < 1 / 2`, so the fifth term satisfies
   `9 Δ² / (128 K_δ²) < 9 / (512 (36π)²) ≈ 1.3743 × 10⁻⁶` (keeping `Corollary 1.1` below
   `1.00000138` for every `δ ≥ 3`, with `c_{4, 7}, c_{5, 7} ≈ 1.0000005225` and
   `c_{5, 9} ≈ 1.0000006863`), while the fourth term `Δ / 40` forces
   `c_{r, 2δ + 1} ≤ (1 + 1 / (2δ))^(1 / 40) → 1` as `δ → ∞`. Doubling the shift modulo `2δ + 1` via
   `2(r - 1) ≡ ±1 (mod 2δ + 1)` yields the cap-free growing power law
   `((2δ + 1) / 6)^d ≤ M(P)^(d + 1)` and `((2δ + 1) / 6)^(4 / 5) ≤ M(P)` across all `δ ≥ 3`
   (`odd_boundary_pos_doubled_mahler_bound` and `odd_boundary_neg_doubled_mahler_bound`).

3. **Non-Reciprocal `(3, 2)` Record and Explicit Single-Class Constants (`CompleteBiluFreeSingleClass.lean`)**:
   - **New Record at `(m, r) = (3, 2)` (`single_class_2_mod_3_nonreciprocal_mahler_bound`)**:
     Jha and Thangadurai (`Theorem 1.2` and `Theorem 6.2`) paired `(1 + X)(1 - X^d)` with two
     anti-reciprocal shifts of joint unit-torus supremum `12√3`, obtaining
     `c_{2, 3} ≥ (3√3 / 4)^(2 / 9) ≈ 1.059862` (interior coefficients `≡ 2 (mod 3)` can be even,
     so BDM does not apply). Breaking reciprocity in the auxiliary shifts — pairing
     `H_1(X) = (1 + X)(1 - X^d)` with `L_A(X) = (-2 + X) - X^d (1 + X)` (`L_A(-2) = 2^d - 4 > 0`
     for even `d ≥ 4`) and `L_C(X) = (1 - 2X) - X^d (1 + X)` (`L_C(1) = -3 ≠ 0`) — halves the
     squared unit-torus upper bound from `432` to `216` via a four-variable polynomial sum-of-squares
     identity (`nonreciprocal_mod_3_triple_torus_sq_bound`), proving
     `(3 / 2)^d ≤ M(P)^(2d + 2)` and `(3 / 2)^(2 / 5) ≤ M(P)` (`≈ 1.17607902`) for all `P ∈ 𝒫_{3, 2}`.
   - **Closed-Form Single-Class Constants Beating the `Corollary 1.1` Upper Envelope**:
     Jha and Thangadurai already establish the qualitative gap `Theorem 1.1` via Bilu equidistribution.
     To give an explicit elementary resultant constant `biluFreeSingleClassConstant m r > 1` across
     every `m ≥ 2` and `r ∈ ℤ` (`biluFreeSingleClassConstant_gt_one_and_le_mahlerMeasure`), this
     module combines our `(3, 2)` record, odd-boundary doubled lifts, interior lift
     `interior_single_lift_mahler_bound`, and Thue growth bound with self-contained helper re-proofs
     for known branches: `single_class_0_bernoulli_mahler_bound` (`r ≡ 0`, Jha–Thangadurai Lemma 3.1),
     `single_class_1_bernoulli_mahler_bound` (`r ≡ 1`, re-proving the BDM degree-wise `d / (d + 1)`
     bound from Jha–Thangadurai Theorem 2.4 combined with `d = 2` quadratic elimination to give the
     uniform `4 / 5` exponent), and `single_class_mod_5_paired_bound` (`2^(2 / 5) ≈ 1.3195` at
     `m = 5, δ = 2`). Comparing against `jhaThangaduraiEtaEnvelope m δ := min(log(3 / 2), (1 / 40) log(m / (2δ)))`
     — a two-term upper envelope retaining two of the five terms in `Corollary 1.1` Eq. (1.2), so
     `η(m, δ) ≤ jhaThangaduraiEtaEnvelope m δ` — `jhaThangaduraiCorollary11_lt_biluFreeSingleClassConstant`
     proves `exp(jhaThangaduraiEtaEnvelope m δ) < biluFreeSingleClassConstant m r` (and hence strict
     domination over `Corollary 1.1`) across every `2 ≤ δ(m, r)` with `2 δ(m, r) < m`. Note that
     `biluFreeSingleClassConstant` is a closed-form `Corollary 1.1`-dominating formula rather than a
     pointwise best-known record across specialized classes: Jha–Thangadurai Theorems 1.2, 5.1, and
     6.1 prove `2^(3 / 7) ≈ 1.3459 > 2^(2 / 5) ≈ 1.3195` at `m = 5, δ = 2` and stronger `r = 3`
     bounds for `m ≥ 11`, and `TruthMines.Results.LehmerMahlerCongruenceBounds` proves
     `(49 / 24)^(2 / 5) ≈ 1.3304 > (7 / 6)^(4 / 5) ≈ 1.1312` at `(m, r) ∈ {(7, 3), (7, 6)}`.

4. **3D Simultaneous Pigeonhole Power Law for Two-Class Families (`PigeonholeTwoClassPowerBounds.lean`)**:
   Jha and Thangadurai's `Theorem 1.3` proves the existence of `c_{m, a, b} > 1` for alternating
   two-class families `𝒫_{m, a, b}` via Bilu's qualitative equidistribution theorem, leaving
   `c_{m, a, b}` non-effective in general. Using 3D simultaneous pigeonhole approximation
   (`simultaneous_3d_pigeonhole_congruence`: `1 ≤ u ≤ K`, `|v|, |w| ≤ K` with `K = ⌊m^(2 / 3)⌋`,
   `u a ≡ v (mod m)`, `u (b - 1) ≡ w (mod m)`) and reciprocity-driven zero-resultant elimination
   (`two_class_pigeonhole_lift_eq_of_resultant_zero`), we prove the explicit Bilu-free bound
   `min(max(2, δ_a - 1), (m / (6 K))^(2 / 3)) ≤ M(P)` whenever `m ≥ 217` and
   `max(δ_a, δ_b) > K` (`pigeonhole_two_class_general_mahler_bound`), and the cap-free unbounded
   power law `(m / (6 K))^(2 / 3) ≤ M(P)` (hence `(m^(1 / 3) / 6)^(2 / 3) ≤ M(P)`) across all even
   `d ≥ 2` whenever `m ≥ 217` and `δ_a > K` (`pigeonhole_two_class_unbounded_power_law`).

5. **`Questions.lean`**:
   Registers 4 settled theorems (`ThueSingleClassUnboundedDeltaGrowthTheorem`,
   `OddBoundaryDoubledPowerLawTheorem`, `CompleteBiluFreeSingleClassAndMod3RecordTheorem`, and
   `ThreeDimensionalPigeonholeTwoClassPowerLawTheorem`) and 2 new open quantitative growth-exponent
   questions posed in this package via `@[open_question, search_keys ...]`:
   - `LinearDeltaGrowthSingleClassMahlerConjecture`: asks whether the general **lower bound** across
     all even degrees `d ≥ 2` satisfies `M(P) ≥ c · δ(m, r)` (`c > 0`), matching the `O(δ)` upper
     bound `δ < M(P) < δ + 1` already established across all even degrees `d ≥ 2` by Jha–Thangadurai
     `Theorem 1.4` (`A = δ + 1, m ≥ 2δ`) and closing the `[2 / 5, 1]` lower-bound exponent interval
     above our Thue-pigeonhole bound `Ω(δ^(2 / 5))` for degrees `d ≥ 4`.
   - `SubPigeonholeTwoClassPowerGrowthConjecture`: asks whether explicit power-law growth
     `M(P) ≥ c · (twoClassMaxDelta m a b)^α` (`c, α > 0`) extends to all degree-`≥ 4` polynomials
     below the 3D simultaneous pigeonhole threshold `twoClassMaxDelta m a b > ⌊m^(2 / 3)⌋`.

## Verification

- `lake build TruthMines.Results.LehmerMahlerThueAndBiluFreeBounds.Questions`
- `python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/LehmerMahlerThueAndBiluFreeBounds/*.lean`
- `python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers`
