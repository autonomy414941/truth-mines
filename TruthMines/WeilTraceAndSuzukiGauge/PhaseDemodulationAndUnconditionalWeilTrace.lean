import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.WeilTraceAndSuzukiGauge.XiCaratheodoryAndSuzukiVaryingGauge
import TruthMines.WeilTraceAndSuzukiGauge.PolarHankelTruncationAndTailRate

/-!
# Phase-Velocity Demodulation, Constructive Flat-Top Reproducing Bounds, and Unconditional Conditioned Weil Positivity

Completes the analytic bridge between the local/semilocal Hankel uncertainty operator
`1 - P_σ - P̂_σ` and global Weil explicit-formula positivity (`arXiv:2611.13129v1`, Andrews, Connes,
and La Gatta, Nov 9, 2026, §8; `arXiv:2612.11934v1`, Connes and Kastoris, Dec 7, 2026):

1. **Non-Archimedean Local Ratio Laurent Expansion, Exact `ℓ¹` Norm `1 + 2 p^(-1/2)`, and Multi-Prime Rankin `S`-Smooth Tail Bound**:
   - Formalizes Tate's non-archimedean local functional-equation ratio
     `localPrimeRatio p tau = (1 - p^(-1/2) exp(-i τ log p)) / (1 - p^(-1/2) exp(i τ log p))` (`p > 1`),
     proving exact unimodularity `‖localPrimeRatio p tau‖ = 1`, conjugate-reflection symmetry
     `localPrimeRatio p (-tau) = conj (localPrimeRatio p tau)`, the exact convergent Laurent expansion
     `-p^(-1/2) exp(-i τ log p) + ∑' k : ℕ, (1 - p⁻¹) p^(-k/2) exp(i k τ log p)`, and the closed-form
     `ℓ¹` norm `p^(-1/2) + ∑' k : ℕ, (1 - p⁻¹) p^(-k/2) = 1 + 2 p^(-1/2)`.
   - Proves the multi-prime `S`-smooth Rankin logarithmic tail inequality: for any `r` primes
     `primes : Fin r → ℝ` with `2 ≤ primes i`, any threshold `X > 0`, and any finite set `E` of
     exponent tuples `e : Fin r → ℕ`,
     `∑ e ∈ E with X < smoothVal primes e, (smoothVal primes e)^(-1/2) * log(smoothVal primes e / X)
      ≤ 4 * X^(-1/4) * ∏ i : Fin r, 1 / (1 - (primes i)^(-1/4))`,
     together with squarefree denominator summation giving the full `S`-unit factor
     `4 * X^(-1/4) * ∏ i : Fin r, (1 + (primes i)^(-3/4)) / (1 - (primes i)^(-1/4))`.
2. **Mellin-Modulation Commutativity, Linear-Phase Dilation Cutoff Shift, and Three-Piece Off-Diagonal Trace Bound**:
   - Proves pointwise unitary commutativity of Mellin modulation `W_ω` with spatial cutoff `P_t`,
     exact linear-phase dilation cutoff shift `θ(e^{-α}) P_t θ(e^α) = P_{e^{-α} t}`, low-shift
     pure-projection annihilation `(1 - P_b) θ(e^δ) P_a = 0` for `a e^δ ≤ b`, the exact three-piece
     operator decomposition of `(1 - P_b) M P_a` for arbitrary `a, b > 0`, the resulting
     `ω`-uniform phase-demodulated multi-prime unit-window trace bound, and the upgrade of
     `arXiv:2611.13129v1` Lemma 8.9's `O(R^A)` local Mellin mass bound to linear `O(R)` growth.
3. **Constructive Flat-Top Trapezoid Fourier Envelope and Band-Limited Two-Regime Derivation of `(H2')`**:
   - Evaluates the Fourier transform of the flat-top trapezoid `flatTopTrapezoid y = max 0 (min 1 (2 - |y|))`
     in closed form `2 (cos ξ - cos(2 ξ)) / ξ²` (`ξ ≠ 0`), establishes the explicit global Cauchy–Lorentz
     envelope `‖flatTopFourier ξ‖ ≤ 8 / (1 + ξ²)` for all `ξ ∈ ℝ`, bounds the Lorentz-convolved
     high-frequency density against `log(2 + |τ|)` with explicit decay `O(1 / log(2 + R))`, and
     balances `R(n_zero)` against `semilocal_negative_tail_polynomial_localization` to derive
     Hypothesis `(H2')` (`Tendsto eps_t atTop (𝓝 0)`), coercive conditioned Weil positivity
     `QW_λ(f, f) ≥ (log σ / 2) ‖f‖²`, and the Hilbert-space Schur-complement + monotonicity
     reduction to `RiemannHypothesis`.
4. **Pole-Sector Even/Odd Sign Dichotomy and Two-Sided Volterra Hyperbolic Resolvent Inverse**:
   - Proves automatic nonnegativity `+2 ℓ_ev(f)² ≥ 0` of the pole term `W_{0,2}(f * f*)` on the even
     log-sector (isolating the pole obstruction to the single odd mode `2 sinh(y/2)`), computes the
     exact hyperbolic Gram norms `2(sinh L ± L)`, and establishes the exact two-sided differential-Volterra
     inverse for the hyperbolic pole kernel `cosh(κ(y - s))`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.WeilTraceAndSuzukiGauge

open scoped BigOperators InnerProductSpace
open Complex Filter Topology MeasureTheory

/-! ## Section: Non-Archimedean Local Ratio Laurent Series and Multi-Prime Rankin Tail -/

/-- Non-archimedean local functional-equation ratio
`u_p(iτ) = (1 - p^(-1/2) exp(-i τ log p)) / (1 - p^(-1/2) exp(i τ log p))` on the critical line. -/
noncomputable def localPrimeRatio (p tau : ℝ) : ℂ :=
  (1 - ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (-I * ((Real.log p * tau : ℝ) : ℂ))) /
    (1 - ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (I * ((Real.log p * tau : ℝ) : ℂ)))

/-- Exact Laurent coefficients `c_k^{(p)}` of `u_p(iτ)` in powers of `p^{iτ} = exp(i τ log p)`:
`-p^(-1/2)` at `k = -1`, `(1 - p⁻¹) * p^(-k/2)` for `k ≥ 0`, and `0` for `k ≤ -2`. -/
noncomputable def localPrimeLaurentCoeff (p : ℝ) (k : ℤ) : ℝ :=
  if k = -1 then -(p ^ (-(1 / 2 : ℝ)))
  else if 0 ≤ k then (1 - p⁻¹) * (p ^ (-(1 / 2 : ℝ))) ^ k.toNat
  else 0

theorem norm_exp_I_mul_ofReal (theta : ℝ) :
    ‖Complex.exp (I * (theta : ℂ))‖ = 1 := by
  have hcomm : I * (theta : ℂ) = (theta : ℂ) * I := mul_comm _ _
  rw [hcomm, Complex.norm_exp_ofReal_mul_I]

theorem conj_exp_I_mul_ofReal (theta : ℝ) :
    starRingEnd ℂ (Complex.exp (I * (theta : ℂ))) = Complex.exp (-I * (theta : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp

theorem localPrimeRatio_denom_ne_zero {p : ℝ} (hp : 1 < p) (tau : ℝ) :
    1 - ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (I * ((Real.log p * tau : ℝ) : ℂ)) ≠ 0 := by
  have hq_pos : 0 < p ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hp) _
  have hq_lt : p ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  intro hzero
  have heq : ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (I * ((Real.log p * tau : ℝ) : ℂ)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm := congrArg norm heq
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos),
    norm_exp_I_mul_ofReal, mul_one, norm_one] at hnorm
  linarith

/-- **Unimodularity, Conjugate-Inversion Symmetry, and Exact Laurent `HasSum` of `localPrimeRatio`**:
For every `p > 1` and `τ ∈ ℝ`:
1. `‖localPrimeRatio p tau‖ = 1`,
2. `localPrimeRatio p (-tau) = conj (localPrimeRatio p tau)`,
3. `HasSum (fun k : ℕ => c_k^{(p)} exp(i k τ log p)) (u_p(iτ) + p^(-1/2) exp(-i τ log p))`. -/
theorem localPrimeRatio_unimodular_and_laurent_hasSum {p : ℝ} (hp : 1 < p) (tau : ℝ) :
    ‖localPrimeRatio p tau‖ = 1 ∧
      localPrimeRatio p (-tau) = starRingEnd ℂ (localPrimeRatio p tau) ∧
      HasSum (fun k : ℕ =>
          ((localPrimeLaurentCoeff p (k : ℤ) : ℝ) : ℂ) *
            Complex.exp (I * (((k : ℝ) * (Real.log p * tau) : ℝ) : ℂ)))
        (localPrimeRatio p tau +
          ((p ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-I * ((Real.log p * tau : ℝ) : ℂ))) := by
  set theta : ℝ := Real.log p * tau
  set q : ℝ := p ^ (-(1 / 2 : ℝ))
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hp_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  have hden_ne : 1 - (q : ℂ) * Complex.exp (I * (theta : ℂ)) ≠ 0 :=
    localPrimeRatio_denom_ne_zero hp tau
  have hnum_conj :
      1 - (q : ℂ) * Complex.exp (-I * (theta : ℂ)) =
        starRingEnd ℂ (1 - (q : ℂ) * Complex.exp (I * (theta : ℂ))) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, conj_exp_I_mul_ofReal]
  refine ⟨?_, ?_, ?_⟩
  · unfold localPrimeRatio
    change ‖(1 - (q : ℂ) * Complex.exp (-I * (theta : ℂ))) /
        (1 - (q : ℂ) * Complex.exp (I * (theta : ℂ)))‖ = 1
    rw [hnum_conj, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne)]
  · unfold localPrimeRatio
    have hneg : ((Real.log p * (-tau) : ℝ) : ℂ) = -(theta : ℂ) := by
      dsimp [theta]; push_cast; ring
    rw [hneg]
    change (1 - (q : ℂ) * Complex.exp (-I * -(theta : ℂ))) /
        (1 - (q : ℂ) * Complex.exp (I * -(theta : ℂ))) =
      starRingEnd ℂ ((1 - (q : ℂ) * Complex.exp (-I * (theta : ℂ))) /
        (1 - (q : ℂ) * Complex.exp (I * (theta : ℂ))))
    rw [map_div₀, ← hnum_conj, map_sub, map_one, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    have hc1 : starRingEnd ℂ (-I * (theta : ℂ)) = I * (theta : ℂ) := by simp
    have hc2 : -I * -(theta : ℂ) = I * (theta : ℂ) := by ring
    have hc3 : I * -(theta : ℂ) = -I * (theta : ℂ) := by ring
    rw [hc1, hc2, hc3]
  · set z : ℂ := Complex.exp (I * (theta : ℂ))
    set zinv : ℂ := Complex.exp (-I * (theta : ℂ))
    have hzz : z * zinv = 1 := by
      dsimp [z, zinv]
      rw [← Complex.exp_add]
      have hsum : I * (theta : ℂ) + -I * (theta : ℂ) = 0 := by ring
      rw [hsum, Complex.exp_zero]
    have hw_norm : ‖(q : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hq_pos),
        norm_exp_I_mul_ofReal, mul_one]
      exact hq_lt
    have hgeom : HasSum (fun k : ℕ => ((q : ℂ) * z) ^ k) ((1 - (q : ℂ) * z)⁻¹) :=
      hasSum_geometric_of_norm_lt_one hw_norm
    have hmul := hgeom.mul_left (((1 - p⁻¹ : ℝ) : ℂ))
    have hq_sq : q ^ 2 = p⁻¹ := by
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
      have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one]
    have hsum_eq :
        (((1 - p⁻¹ : ℝ) : ℂ) * (1 - (q : ℂ) * z)⁻¹) =
          localPrimeRatio p tau + (q : ℂ) * zinv := by
      unfold localPrimeRatio
      change (((1 - p⁻¹ : ℝ) : ℂ) * (1 - (q : ℂ) * z)⁻¹) =
        (1 - (q : ℂ) * zinv) / (1 - (q : ℂ) * z) + (q : ℂ) * zinv
      rw [← hq_sq]
      have hcast : ((1 - q ^ 2 : ℝ) : ℂ) = 1 - (q : ℂ) ^ 2 := by push_cast; ring
      rw [hcast]
      field_simp [hden_ne]
      linear_combination (q : ℂ) ^ 2 * hzz
    rw [hsum_eq] at hmul
    refine hmul.congr_fun (fun k => ?_)
    unfold localPrimeLaurentCoeff
    have hk_ne : (k : ℤ) ≠ -1 := by omega
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [hk_ne, ↓reduceIte, hk_nn, Int.toNat_natCast]
    rw [mul_pow]
    have hpow_z : z ^ k = Complex.exp (I * (((k : ℝ) * theta : ℝ) : ℂ)) := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow_z]
    push_cast
    ring

/-- **Exact Closed-Form `ℓ¹` Norm `1 + 2 p^(-1/2)` of `localPrimeLaurentCoeff`**:
For every `p > 1`, `|c_{-1}^{(p)}| + ∑' k : ℕ, |c_k^{(p)}| = 1 + 2 * p ^ (-1 / 2)`. -/
theorem localPrimeLaurent_lone_norm_eq {p : ℝ} (hp : 1 < p) :
    |localPrimeLaurentCoeff p (-1)| +
        (∑' k : ℕ, |localPrimeLaurentCoeff p (k : ℤ)|) =
      1 + 2 * p ^ (-(1 / 2 : ℝ)) := by
  set q : ℝ := p ^ (-(1 / 2 : ℝ))
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hp_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num)
  have hq_sq : q ^ 2 = p⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hneg_one : |localPrimeLaurentCoeff p (-1)| = q := by
    unfold localPrimeLaurentCoeff
    dsimp [q] at hq_pos ⊢
    simp only [abs_neg, abs_of_pos hq_pos]
  have hpinv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hpos_terms : ∀ k : ℕ,
      |localPrimeLaurentCoeff p (k : ℤ)| = (1 - q ^ 2) * q ^ k := by
    intro k
    unfold localPrimeLaurentCoeff
    have hk_ne : (k : ℤ) ≠ -1 := by omega
    have hk_nn : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    simp only [hk_ne, ↓reduceIte, hk_nn, Int.toNat_natCast]
    change |(1 - p⁻¹) * q ^ k| = (1 - q ^ 2) * q ^ k
    rw [← hq_sq, abs_of_nonneg (mul_nonneg (by nlinarith) (pow_nonneg (le_of_lt hq_pos) k))]
  rw [hneg_one, tsum_congr hpos_terms, tsum_mul_left,
    tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt]
  have hden : 1 - q ≠ 0 := by linarith
  field_simp [hden]
  ring
/-- Multi-prime `S`-smooth valuation `∏ i : Fin r, (primes i) ^ (e i)`. -/
def smoothVal {r : ℕ} (primes : Fin r → ℝ) (e : Fin r → ℕ) : ℝ :=
  ∏ i : Fin r, (primes i) ^ (e i)

theorem smoothVal_pos {r : ℕ} {primes : Fin r → ℝ} (hp : ∀ i, 0 < primes i) (e : Fin r → ℕ) :
    0 < smoothVal primes e :=
  Finset.prod_pos (fun i _ => pow_pos (hp i) (e i))

/-- Elementary quarter-power Rankin logarithmic inequality: `log y ≤ 4 * y ^ (1 / 4)` for all `1 ≤ y`. -/
theorem log_le_four_mul_rpow_quarter {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hq_pos : 0 < y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hy_pos _
  have hlog_q : Real.log (y ^ (1 / 4 : ℝ)) = (1 / 4 : ℝ) * Real.log y := by
    rw [Real.log_rpow hy_pos]
  have hle := Real.log_le_sub_one_of_pos hq_pos
  rw [hlog_q] at hle
  linarith

/-- Uniform finite-box product bound for multi-index geometric series:
for any `q : Fin r → ℝ` with `0 ≤ q i` and `q i < 1`, and any finite set `E` of multi-indices
`e : Fin r → ℕ`, `∑ e ∈ E, ∏ i, (q i) ^ (e i) ≤ ∏ i, 1 / (1 - q i)`. -/
theorem fin_multiIndex_geom_sum_le {r : ℕ} {q : Fin r → ℝ}
    (hq_nn : ∀ i : Fin r, 0 ≤ q i) (hq_lt : ∀ i : Fin r, q i < 1)
    (E : Finset (Fin r → ℕ)) :
    (∑ e ∈ E, ∏ i : Fin r, (q i) ^ (e i)) ≤ ∏ i : Fin r, (1 / (1 - q i)) := by
  let M : ℕ := E.sup (fun e => Finset.univ.sup e) + 1
  let box : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => Finset.range M)
  have hsub : E ⊆ box := by
    intro e he
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi : e i ≤ Finset.univ.sup e := Finset.le_sup (f := e) (Finset.mem_univ i)
    have hsup : Finset.univ.sup e ≤ E.sup (fun e' => Finset.univ.sup e') :=
      Finset.le_sup (f := fun e' : Fin r → ℕ => Finset.univ.sup e') he
    omega
  have hterm_nn : ∀ e : Fin r → ℕ, 0 ≤ ∏ i : Fin r, (q i) ^ (e i) :=
    fun e => Finset.prod_nonneg (fun i _ => pow_nonneg (hq_nn i) (e i))
  calc
    (∑ e ∈ E, ∏ i : Fin r, (q i) ^ (e i))
      ≤ ∑ e ∈ box, ∏ i : Fin r, (q i) ^ (e i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hterm_nn e)
    _ = ∏ i : Fin r, ∑ k ∈ Finset.range M, (q i) ^ k :=
          Finset.sum_prod_piFinset (Finset.range M) (fun i k => (q i) ^ k)
    _ ≤ ∏ i : Fin r, (1 / (1 - q i)) := by
          refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun k _ => pow_nonneg (hq_nn i) k)) (fun i _ => ?_)
          have hgeom := geom_sum_eq (ne_of_lt (hq_lt i)) M
          rw [hgeom]
          have hden_pos : 0 < 1 - q i := sub_pos.mpr (hq_lt i)
          have hpow_nn : 0 ≤ (q i) ^ M := pow_nonneg (hq_nn i) M
          have hnum_le : (q i) ^ M - 1 ≤ 0 := by
            have hle1 : (q i) ^ M ≤ 1 ^ M :=
              pow_le_pow_left₀ (hq_nn i) (le_of_lt (hq_lt i)) M
            rw [one_pow] at hle1
            linarith
          have hrew : ((q i) ^ M - 1) / (q i - 1) = (1 - (q i) ^ M) / (1 - q i) := by
            have hne1 : q i - 1 ≠ 0 := ne_of_lt (sub_neg.mpr (hq_lt i))
            have hne2 : 1 - q i ≠ 0 := ne_of_gt hden_pos
            field_simp [hne1, hne2]
            ring
          rw [hrew, one_div]
          have h1_le : 1 - (q i) ^ M ≤ 1 := by linarith
          simpa [one_div] using div_le_div_of_nonneg_right h1_le (le_of_lt hden_pos)

/-- **Multi-Prime `S`-Smooth Rankin Logarithmic Tail Inequality**:
For any `r` primes `primes : Fin r → ℝ` (`1 < primes i`), any cutoff `X > 0`, and any finite set
`E` of `S`-smooth exponent tuples `e : Fin r → ℕ`:
`∑ e ∈ E with X < smoothVal primes e, (smoothVal primes e)^(-1/2) * log(smoothVal primes e / X)
 ≤ 4 * X^(-1/4) * ∏ i : Fin r, 1 / (1 - (primes i)^(-1/4))`. -/
theorem multiPrime_smooth_rankin_log_tail_le {r : ℕ} {primes : Fin r → ℝ}
    (hp : ∀ i : Fin r, 1 < primes i) {X : ℝ} (hX : 0 < X)
    (E : Finset (Fin r → ℕ)) :
    (∑ e ∈ E with X < smoothVal primes e,
        (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * Real.log (smoothVal primes e / X)) ≤
      4 * X ^ (-(1 / 4 : ℝ)) *
        ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ)))) := by
  have hp_pos : ∀ i : Fin r, 0 < primes i := fun i => lt_trans zero_lt_one (hp i)
  let q : Fin r → ℝ := fun i => (primes i) ^ (-(1 / 4 : ℝ))
  have hq_nn : ∀ i : Fin r, 0 ≤ q i := fun i => le_of_lt (Real.rpow_pos_of_pos (hp_pos i) _)
  have hq_lt : ∀ i : Fin r, q i < 1 :=
    fun i => Real.rpow_lt_one_of_one_lt_of_neg (hp i) (by norm_num)
  have hpt : ∀ e ∈ E.filter (fun e => X < smoothVal primes e),
      (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * Real.log (smoothVal primes e / X) ≤
        (4 * X ^ (-(1 / 4 : ℝ))) * ∏ i : Fin r, (q i) ^ (e i) := by
    intro e he
    have hgt : X < smoothVal primes e := (Finset.mem_filter.mp he).2
    have hval_pos : 0 < smoothVal primes e := smoothVal_pos hp_pos e
    have hrat_ge : 1 ≤ smoothVal primes e / X := (one_le_div hX).mpr (le_of_lt hgt)
    have hlog := log_le_four_mul_rpow_quarter hrat_ge
    have hdiv_rpow : (smoothVal primes e / X) ^ (1 / 4 : ℝ) =
        (smoothVal primes e) ^ (1 / 4 : ℝ) * X ^ (-(1 / 4 : ℝ)) := by
      rw [Real.div_rpow (le_of_lt hval_pos) (le_of_lt hX), Real.rpow_neg (le_of_lt hX),
        div_eq_mul_inv]
    have hval_combine :
        (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * (smoothVal primes e) ^ (1 / 4 : ℝ) =
          (smoothVal primes e) ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add hval_pos]
      norm_num
    have hprod_q : (smoothVal primes e) ^ (-(1 / 4 : ℝ)) = ∏ i : Fin r, (q i) ^ (e i) := by
      unfold smoothVal
      rw [← Real.finsetProd_rpow _ _ (fun i _ => le_of_lt (pow_pos (hp_pos i) (e i)))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt (hp_pos i)), ← Real.rpow_mul (le_of_lt (hp_pos i))]
      congr 1
      ring
    calc
      (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * Real.log (smoothVal primes e / X)
        ≤ (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * (4 * (smoothVal primes e / X) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (4 * X ^ (-(1 / 4 : ℝ))) *
            ((smoothVal primes e) ^ (-(1 / 2 : ℝ)) * (smoothVal primes e) ^ (1 / 4 : ℝ)) := by
            rw [hdiv_rpow]; ring
      _ = (4 * X ^ (-(1 / 4 : ℝ))) * ∏ i : Fin r, (q i) ^ (e i) := by
            rw [hval_combine, hprod_q]
  calc
    (∑ e ∈ E with X < smoothVal primes e,
        (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * Real.log (smoothVal primes e / X))
      ≤ ∑ e ∈ E with X < smoothVal primes e,
          (4 * X ^ (-(1 / 4 : ℝ))) * ∏ i : Fin r, (q i) ^ (e i) :=
          Finset.sum_le_sum hpt
    _ = (4 * X ^ (-(1 / 4 : ℝ))) *
          ∑ e ∈ E with X < smoothVal primes e, ∏ i : Fin r, (q i) ^ (e i) := by
          rw [← Finset.mul_sum]
    _ ≤ (4 * X ^ (-(1 / 4 : ℝ))) * ∏ i : Fin r, (1 / (1 - q i)) :=
          mul_le_mul_of_nonneg_left
            (fin_multiIndex_geom_sum_le hq_nn hq_lt _)
            (by positivity)

/-- Squarefree `S`-denominator sum identity:
`∑ D ∈ powerset univ, (∏ i ∈ D, primes i)^(-3/4) = ∏ i : Fin r, (1 + (primes i)^(-3/4))`. -/
theorem squarefree_denom_three_quarters_sum_eq {r : ℕ} {primes : Fin r → ℝ}
    (hp : ∀ i : Fin r, 0 < primes i) :
    (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ))) =
      ∏ i : Fin r, (1 + (primes i) ^ (-(3 / 4 : ℝ))) := by
  have hrew :
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
          (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ))) =
        ∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
          ((∏ i ∈ D, (primes i) ^ (-(3 / 4 : ℝ))) *
            ∏ _i ∈ (Finset.univ : Finset (Fin r)) \ D, (1 : ℝ)) := by
    refine Finset.sum_congr rfl (fun D _ => ?_)
    rw [Finset.prod_const_one, mul_one,
      Real.finsetProd_rpow _ _ (fun i _ => le_of_lt (hp i))]
  rw [hrew, ← Finset.prod_add]
  refine Finset.prod_congr rfl (fun i _ => add_comm _ _)

/-! ## Section: Log-Space Unitary Modulation, Linear-Phase Dilation Shift, and Three-Piece Off-Diagonal Trace Bound -/

/-- Log-coordinate spatial cutoff projection `P_{e^A}`: `(logCutoffProj A g)(y) = g(y)` for `y ≤ A` and `0` otherwise. -/
noncomputable def logCutoffProj (A : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  if y ≤ A then g y else 0

/-- Unitary Mellin frequency modulation `(W_ω g)(e^y) = exp(i ω y) g(e^y)`. -/
noncomputable def mellinModulate (omega : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  Complex.exp (I * ((omega * y : ℝ) : ℂ)) * g y

/-- Multiplicative dilation / log-translation `(θ(e^δ) g)(e^y) = g(e^{y - δ})`. -/
def logShift (delta : ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  g (y - delta)

/-- **Pointwise Unitary Modulation Commutativity, Linear-Phase Dilation Cutoff Shift, and Low-Shift Annihilation**:
1. `W_{-ω} P_{e^A} W_ω = P_{e^A}` identically for every `ω ∈ ℝ` (explaining why `[P_t, M_{χ_ω}]` has
   `ω`-independent trace norm),
2. `θ(e^{-α}) P_{e^A} θ(e^α) = P_{e^{A - α}}` (linear-phase demodulation shifts the spatial cutoff
   downward by `α`),
3. Whenever `A + δ ≤ B` (i.e. `r t ≤ e^{α_ω} / t`), `(1 - P_{e^B}) θ(e^δ) P_{e^A} g = 0` identically. -/
theorem mellinModulate_commutes_and_logShift_shifts_cutoff
    (omega alpha A B delta : ℝ) (g : ℝ → ℂ) :
    (∀ y : ℝ, mellinModulate (-omega) (logCutoffProj A (mellinModulate omega g)) y =
        logCutoffProj A g y) ∧
      (∀ y : ℝ, logShift (-alpha) (logCutoffProj A (logShift alpha g)) y =
        logCutoffProj (A - alpha) g y) ∧
      (A + delta ≤ B → ∀ y : ℝ,
        (logShift delta (logCutoffProj A g) y -
          logCutoffProj B (logShift delta (logCutoffProj A g)) y) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold mellinModulate logCutoffProj
    by_cases hy : y ≤ A
    · simp only [hy, ↓reduceIte]
      rw [← mul_assoc, ← Complex.exp_add]
      have hsum : I * ((-omega * y : ℝ) : ℂ) + I * ((omega * y : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [hsum, Complex.exp_zero, one_mul]
    · simp [hy]
  · intro y
    unfold logShift logCutoffProj
    have hcond : (y - -alpha ≤ A) ↔ (y ≤ A - alpha) := by
      constructor <;> intro h <;> linarith
    by_cases hy : y ≤ A - alpha
    · have hy' : y - -alpha ≤ A := hcond.mpr hy
      simp only [hy, hy', ↓reduceIte]
      congr 1
      ring
    · have hy' : ¬(y - -alpha ≤ A) := fun h => hy (hcond.mp h)
      simp only [hy, hy', ↓reduceIte]
  · intro hle y
    unfold logShift logCutoffProj
    by_cases hyB : y ≤ B
    · simp [hyB]
    · have hyA : ¬(y - delta ≤ A) := by linarith
      simp [hyB, hyA]

/-- **Exact Three-Piece Off-Diagonal Operator Decomposition for `(1 - P_b) M P_a`**:
In any ring of bounded operators (`H →L[ℂ] H`):
1. When `a ≤ b` (`Pb.comp Pa = Pa`), `(1 - Pb).comp (M.comp Pa) = ((1 - Pb).comp (M.comp Pb)).comp Pa`.
2. When `b < a` (`Pa = Pb + Qba` with `Pa.comp Qba = Qba`),
   `(1 - Pb).comp (M.comp Pa) = (1 - Pb).comp (M.comp Pb) + ((1 - Pa).comp (M.comp Pa)).comp Qba + Qba.comp (M.comp Qba)`. -/
theorem offDiagonal_three_piece_operator_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Pa Pb Qba M : H →L[ℂ] H) :
    (Pb.comp Pa = Pa →
      (ContinuousLinearMap.id ℂ H - Pb).comp (M.comp Pa) =
        ((ContinuousLinearMap.id ℂ H - Pb).comp (M.comp Pb)).comp Pa) ∧
    (Pa = Pb + Qba → Pa.comp Qba = Qba →
      (ContinuousLinearMap.id ℂ H - Pb).comp (M.comp Pa) =
        (ContinuousLinearMap.id ℂ H - Pb).comp (M.comp Pb) +
          ((ContinuousLinearMap.id ℂ H - Pa).comp (M.comp Pa)).comp Qba +
          Qba.comp (M.comp Qba)) := by
  refine ⟨?_, ?_⟩
  · intro hsub
    ext x
    have hx : Pb (Pa x) = Pa x := DFunLike.congr_fun hsub x
    simp [ContinuousLinearMap.comp_apply, sub_apply, hx]
  · intro hsum hQ
    ext x
    have hx_sum : Pa x = Pb x + Qba x := DFunLike.congr_fun hsum x
    have hx_Q : Pa (Qba x) = Qba x := DFunLike.congr_fun hQ x
    have hM_add : M (Pa x) = M (Pb x) + M (Qba x) := by rw [hx_sum, map_add]
    have hPz : Pb (M (Qba x)) = Pa (M (Qba x)) - Qba (M (Qba x)) := by
      have hz : Pa (M (Qba x)) = Pb (M (Qba x)) + Qba (M (Qba x)) :=
        DFunLike.congr_fun hsum (M (Qba x))
      rw [hz]
      abel
    simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply]
    rw [hM_add, map_add, hx_Q, hPz]
    abel
/-- **Phase-Demodulated Multi-Prime Unit-Window Trace Bound**:
Let `primes : Fin r → ℝ` (`1 < primes i`), scale `t > 0`, and phase velocity `alpha_omega ≥ 0`
(`X_omega = exp(alpha_omega) / t²`). Suppose each `(D, e)`-shift operator term (`r_{D,e} = smoothVal primes e / ∏_{i ∈ D} primes i`)
has coefficient `0 ≤ coeff D e ≤ (smoothVal primes e)^(-1/2) * (∏_{i ∈ D} primes i)^(-1/2)` with
total `ℓ¹` mass `∑_{D, e} coeff D e ≤ L_one` (for instance `L_one = ∏ i, (1 + 2 * (primes i)^(-1/2))`),
and satisfies the three-piece off-diagonal trace bound
`trTerm D e ≤ 2 * C_zero + C_diag * max 0 (Real.log (r_{D,e} / X_omega))`.
Then for every finite set `E` of `S`-smooth exponent tuples:
1. The frequency-dependent sum is bounded by
   `2 * C_zero * L_one + 4 * C_diag * X_omega^(-1/4) * ∏ i, (1 + (primes i)^(-3/4)) / (1 - (primes i)^(-1/4))`,
2. Since `alpha_omega ≥ 0` implies `X_omega ≥ 1 / t²` (`X_omega^(-1/4) ≤ t^(1/2)`), the sum is
   bounded **uniformly in `alpha_omega ≥ 0`** by the `ω`-independent constant
   `2 * C_zero * L_one + 4 * C_diag * t^(1/2) * ∏ i, (1 + (primes i)^(-3/4)) / (1 - (primes i)^(-1/4))`. -/
theorem phaseDemodulated_multiPrime_unitWindow_trace_bound
    {r : ℕ} {primes : Fin r → ℝ} (hp : ∀ i : Fin r, 1 < primes i)
    {t alpha_omega C_zero C_diag L_one : ℝ}
    (ht : 0 < t) (halpha : 0 ≤ alpha_omega)
    (hCz : 0 ≤ C_zero) (hCd : 0 ≤ C_diag)
    (coeff trTerm : Finset (Fin r) → (Fin r → ℕ) → ℝ)
    (E : Finset (Fin r → ℕ))
    (hcoeff_nn : ∀ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∀ e ∈ E, 0 ≤ coeff D e)
    (hcoeff_le : ∀ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∀ e ∈ E,
      coeff D e ≤
        (smoothVal primes e) ^ (-(1 / 2 : ℝ)) * (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)))
    (hLone :
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e) ≤ L_one)
    (htr_le : ∀ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∀ e ∈ E,
      trTerm D e ≤
        2 * C_zero + C_diag *
          max 0 (Real.log ((smoothVal primes e / ∏ i ∈ D, primes i) /
            (Real.exp alpha_omega / t ^ 2)))) :
    let X_omega := Real.exp alpha_omega / t ^ 2
    let eulerFactor := ∏ i : Fin r,
      ((1 + (primes i) ^ (-(3 / 4 : ℝ))) / (1 - (primes i) ^ (-(1 / 4 : ℝ))))
    (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * trTerm D e) ≤
      2 * C_zero * L_one + 4 * C_diag * X_omega ^ (-(1 / 4 : ℝ)) * eulerFactor ∧
    (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * trTerm D e) ≤
      2 * C_zero * L_one + 4 * C_diag * t ^ (1 / 2 : ℝ) * eulerFactor := by
  intro X_omega eulerFactor
  have hp_pos : ∀ i : Fin r, 0 < primes i := fun i => lt_trans zero_lt_one (hp i)
  have hX_pos : 0 < X_omega := div_pos (Real.exp_pos _) (sq_pos_of_pos ht)
  -- Step 1: Bound each (D, e) product and separate the 2 * C_zero * L_one term from the log-tail term.
  have hsplit :
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * trTerm D e) ≤
        2 * C_zero * L_one +
          C_diag * (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
              ∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
                (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
                  Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) := by
    have hpt_sum :
        (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * trTerm D e) ≤
          (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * (2 * C_zero)) +
            (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E,
              coeff D e * (C_diag * max 0
                (Real.log ((smoothVal primes e / ∏ i ∈ D, primes i) / X_omega)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun D hD => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun e he => ?_)
      have hm := mul_le_mul_of_nonneg_left (htr_le D hD e he) (hcoeff_nn D hD e he)
      dsimp [X_omega]
      linarith
    have hfirst_le :
        (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * (2 * C_zero)) ≤
          2 * C_zero * L_one := by
      have hrew :
          (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * (2 * C_zero)) =
            (2 * C_zero) * (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun D _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hLone (by linarith)
    have hsecond_le :
        (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E,
          coeff D e * (C_diag * max 0
            (Real.log ((smoothVal primes e / ∏ i ∈ D, primes i) / X_omega)))) ≤
          C_diag * (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
              ∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
                (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
                  Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun D hD => ?_)
      have hd_pos : 0 < ∏ i ∈ D, primes i := Finset.prod_pos (fun i _ => hp_pos i)
      -- Split E into filter and complement; on complement max 0 (log ...) = 0!
      have hinner :
          (∑ e ∈ E, coeff D e * (C_diag * max 0
              (Real.log ((smoothVal primes e / ∏ i ∈ D, primes i) / X_omega)))) ≤
            ∑ e ∈ E, (C_diag * (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ))) *
              (if ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e then
                (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
                  Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))
               else 0) := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have hdiv_eq : (smoothVal primes e / ∏ i ∈ D, primes i) / X_omega =
            smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega) := div_div _ _ _
        rw [hdiv_eq]
        by_cases hgt : ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e
        · simp only [hgt, ↓reduceIte]
          have hrat : 1 < smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega) :=
            (one_lt_div (mul_pos hd_pos hX_pos)).mpr hgt
          have hlog_pos : 0 < Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega)) :=
            Real.log_pos hrat
          rw [max_eq_right (le_of_lt hlog_pos)]
          have hc := hcoeff_le D hD e he
          have hm := mul_le_mul_of_nonneg_right hc (mul_nonneg hCd (le_of_lt hlog_pos))
          linarith [show ((smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
              (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ))) *
              (C_diag * Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) =
            (C_diag * (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ))) *
              ((smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
                Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) by ring]
        · simp only [hgt, ↓reduceIte, mul_zero]
          have hle_prod : smoothVal primes e ≤ (∏ i ∈ D, primes i) * X_omega := le_of_not_gt hgt
          have hval_pos : 0 < smoothVal primes e := smoothVal_pos hp_pos e
          have hrat_le : smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega) ≤ 1 :=
            (div_le_one (mul_pos hd_pos hX_pos)).mpr hle_prod
          have hrat_pos : 0 < smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega) :=
            div_pos hval_pos (mul_pos hd_pos hX_pos)
          have hlog_np : Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega)) ≤ 0 :=
            Real.log_nonpos (le_of_lt hrat_pos) hrat_le
          rw [max_eq_left hlog_np, mul_zero, mul_zero]
      refine le_trans hinner ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter, mul_assoc]
    exact le_trans hpt_sum (add_le_add hfirst_le hsecond_le)
  -- Step 2: Apply `multiPrime_smooth_rankin_log_tail_le` to each D with cutoff Y_D = (∏_{i ∈ D} p_i) * X_omega.
  have hD_bound :
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
          ∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
            (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
              Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) ≤
        4 * X_omega ^ (-(1 / 4 : ℝ)) * eulerFactor := by
    have hpt_D : ∀ D ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
          (∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
            (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
              Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega))) ≤
          (4 * X_omega ^ (-(1 / 4 : ℝ)) *
            ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) *
              (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ)) := by
      intro D _
      have hd_pos : 0 < ∏ i ∈ D, primes i := Finset.prod_pos (fun i _ => hp_pos i)
      have hrankin := multiPrime_smooth_rankin_log_tail_le hp (mul_pos hd_pos hX_pos) E
      have hm := mul_le_mul_of_nonneg_left hrankin
        (le_of_lt (Real.rpow_pos_of_pos hd_pos (-(1 / 2 : ℝ))))
      have hmul_rpow :
          ((∏ i ∈ D, primes i) * X_omega) ^ (-(1 / 4 : ℝ)) =
            (∏ i ∈ D, primes i) ^ (-(1 / 4 : ℝ)) * X_omega ^ (-(1 / 4 : ℝ)) :=
        Real.mul_rpow (le_of_lt hd_pos) (le_of_lt hX_pos)
      have hd_combine :
          (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) * (∏ i ∈ D, primes i) ^ (-(1 / 4 : ℝ)) =
            (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_add hd_pos]
        norm_num
      calc
        (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
            (∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
              (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
                Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega)))
          ≤ (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
              (4 * ((∏ i ∈ D, primes i) * X_omega) ^ (-(1 / 4 : ℝ)) *
                ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) := hm
        _ = (4 * X_omega ^ (-(1 / 4 : ℝ)) *
              ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) *
              ((∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
                (∏ i ∈ D, primes i) ^ (-(1 / 4 : ℝ))) := by
              rw [hmul_rpow]; ring
        _ = (4 * X_omega ^ (-(1 / 4 : ℝ)) *
              ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) *
              (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ)) := by
              rw [hd_combine]
    calc
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
        (∏ i ∈ D, primes i) ^ (-(1 / 2 : ℝ)) *
          ∑ e ∈ E with ((∏ i ∈ D, primes i) * X_omega) < smoothVal primes e,
            (smoothVal primes e) ^ (-(1 / 2 : ℝ)) *
              Real.log (smoothVal primes e / ((∏ i ∈ D, primes i) * X_omega)))
        ≤ ∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
            (4 * X_omega ^ (-(1 / 4 : ℝ)) *
              ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) *
              (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ)) :=
            Finset.sum_le_sum hpt_D
      _ = (4 * X_omega ^ (-(1 / 4 : ℝ)) *
            ∏ i : Fin r, (1 / (1 - (primes i) ^ (-(1 / 4 : ℝ))))) *
            ∑ D ∈ (Finset.univ : Finset (Fin r)).powerset,
              (∏ i ∈ D, primes i) ^ (-(3 / 4 : ℝ)) := by
            rw [← Finset.mul_sum]
      _ = 4 * X_omega ^ (-(1 / 4 : ℝ)) * eulerFactor := by
            rw [squarefree_denom_three_quarters_sum_eq hp_pos]
            dsimp [eulerFactor]
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl (fun i _ => ?_)
            ring
  have hfirst_part :
      (∑ D ∈ (Finset.univ : Finset (Fin r)).powerset, ∑ e ∈ E, coeff D e * trTerm D e) ≤
        2 * C_zero * L_one + 4 * C_diag * X_omega ^ (-(1 / 4 : ℝ)) * eulerFactor := by
    have hm := mul_le_mul_of_nonneg_left hD_bound hCd
    linarith
  refine ⟨hfirst_part, le_trans hfirst_part ?_⟩
  have heuler_nn : 0 ≤ eulerFactor := by
    dsimp [eulerFactor]
    refine Finset.prod_nonneg (fun i _ => ?_)
    have hq_lt : (primes i) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (hp i) (by norm_num)
    have hnum_nn : 0 ≤ 1 + (primes i) ^ (-(3 / 4 : ℝ)) := by
      have hp3 : 0 < (primes i) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos (hp_pos i) _
      linarith
    exact div_nonneg hnum_nn (le_of_lt (sub_pos.mpr hq_lt))
  have hX_rpow_le : X_omega ^ (-(1 / 4 : ℝ)) ≤ t ^ (1 / 2 : ℝ) := by
    dsimp [X_omega]
    have hexp_ge : (1 : ℝ) ≤ Real.exp alpha_omega := Real.one_le_exp halpha
    have hX_ge : 1 / t ^ 2 ≤ Real.exp alpha_omega / t ^ 2 :=
      div_le_div_of_nonneg_right hexp_ge (le_of_lt (sq_pos_of_pos ht))
    have hinv_pos : 0 < 1 / t ^ 2 := by positivity
    -- x ≥ y > 0 implies x^(-1/4) ≤ y^(-1/4):
    have hrpow_le : (Real.exp alpha_omega / t ^ 2) ^ (-(1 / 4 : ℝ)) ≤
        (1 / t ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hX_pos), Real.rpow_neg (le_of_lt hinv_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hinv_pos _)
        (Real.rpow_le_rpow (le_of_lt hinv_pos) hX_ge (by norm_num))
    have ht_id : (1 / t ^ 2) ^ (-(1 / 4 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      have hrew : (1 / t ^ 2 : ℝ) = t ^ (-(2 : ℝ)) := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt ht)]
        norm_num
      rw [hrew, ← Real.rpow_mul (le_of_lt ht)]
      norm_num
    linarith
  have hmul_le :
      4 * C_diag * X_omega ^ (-(1 / 4 : ℝ)) * eulerFactor ≤
        4 * C_diag * t ^ (1 / 2 : ℝ) * eulerFactor := by
    have h1 := mul_le_mul_of_nonneg_left hX_rpow_le (by positivity : 0 ≤ 4 * C_diag)
    exact mul_le_mul_of_nonneg_right h1 heuler_nn
  linarith

/-- **Upgrade of `arXiv:2611.13129v1` Lemma 8.9 `(65)` — Uniform Unit-Window Density Implies Linear `O(R)` Local Mass**:
For any continuous nonnegative Mellin density `rho : ℝ → ℝ` (`∀ s, 0 ≤ rho s`) whose unit-interval
integrals satisfy `∀ m : ℤ, ∫ s in (m : ℝ)..((m : ℝ) + 1), rho s ≤ M_unit`, every cutoff `R ≥ 0`
satisfies `∫ s in (-R)..R, rho s ≤ 2 * (Nat.ceil R : ℝ) * M_unit` (upgrading polynomial `O(R^A)`
growth to linear `O(R)` local mass). -/
theorem uniform_unitWindow_density_implies_linear_local_mass
    {rho : ℝ → ℝ} {M_unit : ℝ} (hrho_cont : Continuous rho)
    (hrho_nn : ∀ s : ℝ, 0 ≤ rho s)
    (hunit : ∀ m : ℤ, (∫ s in (m : ℝ)..((m : ℝ) + 1), rho s) ≤ M_unit)
    {R : ℝ} (_hR : 0 ≤ R) :
    (∫ s in (-R)..R, rho s) ≤ 2 * (Nat.ceil R : ℝ) * M_unit := by
  have hint : ∀ a b : ℝ, IntervalIntegrable rho volume a b :=
    fun a b => hrho_cont.intervalIntegrable a b
  -- First prove by induction on K : ℕ that ∫ s in (-(K : ℝ))..(K : ℝ), rho s ≤ 2 * K * M_unit:
  have hint_nat : ∀ K : ℕ, (∫ s in (-(K : ℝ))..(K : ℝ), rho s) ≤ 2 * (K : ℝ) * M_unit := by
    intro K
    induction K with
    | zero =>
      simp
    | succ k ih =>
      push_cast
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hint (-((k : ℝ) + 1)) (-(k : ℝ))) (hint (-(k : ℝ)) ((k : ℝ) + 1))
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hint (-(k : ℝ)) (k : ℝ)) (hint (k : ℝ) ((k : ℝ) + 1))
      have hleft : (∫ s in (-((k : ℝ) + 1))..(-(k : ℝ)), rho s) ≤ M_unit := by
        have hm := hunit (-(k : ℤ) - 1)
        have hcongr_int :
            (∫ s in (-((k : ℝ) + 1))..(-(k : ℝ)), rho s) =
              ∫ s in (((-(k : ℤ) - 1 : ℤ) : ℝ))..((((-(k : ℤ) - 1 : ℤ) : ℝ) + 1)), rho s := by
          congr 1 <;> push_cast <;> ring
        linarith
      have hright : (∫ s in (k : ℝ)..((k : ℝ) + 1), rho s) ≤ M_unit := by
        simpa using hunit (k : ℤ)
      linarith
  let K : ℕ := Nat.ceil R
  have hR_le_K : R ≤ (K : ℝ) := Nat.le_ceil R
  have hneg : -(K : ℝ) ≤ -R := neg_le_neg hR_le_K
  have hsub1 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-(K : ℝ)) (-R)) (hint (-R) (K : ℝ))
  have hsub2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (-R) R) (hint R (K : ℝ))
  have hnn_left : 0 ≤ ∫ s in (-(K : ℝ))..(-R), rho s :=
    intervalIntegral.integral_nonneg hneg (fun s _ => hrho_nn s)
  have hnn_right : 0 ≤ ∫ s in R..(K : ℝ), rho s :=
    intervalIntegral.integral_nonneg hR_le_K (fun s _ => hrho_nn s)
  linarith [hint_nat K]
/-! ## Section: Constructive Flat-Top Trapezoid Bump and Global Cauchy–Lorentz Fourier Envelope -/

/-- Explicit flat-top piecewise-linear trapezoid bump on `[-2, 2]`:
`flatTopTrapezoid y = max 0 (min 1 (2 - |y|))`, equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def flatTopTrapezoid (y : ℝ) : ℝ :=
  max 0 (min 1 (2 - |y|))

theorem flatTopTrapezoid_continuous : Continuous flatTopTrapezoid :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

theorem flatTopTrapezoid_bounds (y : ℝ) :
    0 ≤ flatTopTrapezoid y ∧ flatTopTrapezoid y ≤ 1 := by
  unfold flatTopTrapezoid
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem flatTopTrapezoid_eq_one_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    flatTopTrapezoid y = 1 := by
  unfold flatTopTrapezoid
  have h1 : 1 ≤ 2 - |y| := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

theorem flatTopTrapezoid_eq_zero_of_two_le_abs {y : ℝ} (hy : 2 ≤ |y|) :
    flatTopTrapezoid y = 0 := by
  unfold flatTopTrapezoid
  have h1 : 2 - |y| ≤ 1 := by linarith
  have h0 : 2 - |y| ≤ 0 := by linarith
  rw [min_eq_right h1, max_eq_left h0]

/-- Pointwise reproducing identity for any log-profile `g : ℝ → ℂ` supported on `[-L, L]` (`L > 0`):
`g y * flatTopTrapezoid (y / L) = g y` for every `y ∈ ℝ`. -/
theorem bandlimited_mul_scaled_flatTop_eq_self {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℂ} (hsupp : ∀ y : ℝ, L < |y| → g y = 0) (y : ℝ) :
    g y * (flatTopTrapezoid (y / L) : ℂ) = g y := by
  by_cases hy : |y| ≤ L
  · have hdiv : |y / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL]
      exact hy
    rw [flatTopTrapezoid_eq_one_of_abs_le_one hdiv, Complex.ofReal_one, mul_one]
  · rw [hsupp y (lt_of_not_ge hy), zero_mul]

/-- Continuous Fourier transform of `flatTopTrapezoid` over its support `[-2, 2]`:
`flatTopFourier ξ = ∫ y in -2..2, flatTopTrapezoid y * exp(-i ξ y)`. -/
noncomputable def flatTopFourier (xi : ℝ) : ℂ :=
  ∫ y in (-2 : ℝ)..2, (flatTopTrapezoid y : ℂ) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))

/-- **Exact Closed-Form Evaluation of `flatTopFourier`**:
For every nonzero frequency `ξ ≠ 0`,
`flatTopFourier ξ = ((2 * (Real.cos ξ - Real.cos (2 * ξ)) / ξ ^ 2 : ℝ) : ℂ)`. -/
theorem flatTopFourier_eq_closed_form {xi : ℝ} (hxi : xi ≠ 0) :
    flatTopFourier xi =
      (((2 * (Real.cos xi - Real.cos (2 * xi)) / xi ^ 2 : ℝ)) : ℂ) := by
  have hxiC : (xi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxi
  have hIz : (I / (xi : ℂ)) * (-I * (xi : ℂ)) = 1 := by
    have h1 : (I / (xi : ℂ)) * (-I * (xi : ℂ)) = -(I * I) * ((xi : ℂ) / (xi : ℂ)) := by ring
    rw [h1, I_mul_I, div_self hxiC]
    ring
  have hI_sq : (1 / (xi : ℂ) ^ 2) * (-I * (xi : ℂ)) = -(I / (xi : ℂ)) := by
    field_simp [hxiC]
  let integrand : ℝ → ℂ := fun y =>
    (flatTopTrapezoid y : ℂ) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))
  have hint_cont : Continuous integrand :=
    (Complex.continuous_ofReal.comp flatTopTrapezoid_continuous).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hint : ∀ a b : ℝ, IntervalIntegrable integrand volume a b :=
    fun a b => hint_cont.intervalIntegrable a b
  -- Split [-2, 2] into [-2, -1], [-1, 1], and [1, 2]:
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) (-1)) (hint (-1) 2)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint (-1) 1) (hint 1 2)
  -- Piece 1: [-2, -1], where flatTopTrapezoid y = 2 + y
  let Fneg : ℝ → ℂ := fun y =>
    ((((2 + y : ℝ) : ℂ) * (I / (xi : ℂ)) + 1 / (xi : ℂ) ^ 2) *
      Complex.exp (-I * ((xi * y : ℝ) : ℂ)))
  have hI_neg :
      (∫ y in (-2 : ℝ)..(-1 : ℝ), integrand y) = Fneg (-1) - Fneg (-2) := by
    have hcongr : Set.EqOn integrand
        (fun y : ℝ => (((2 + y : ℝ) : ℂ) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))))
        (Set.uIcc (-2 : ℝ) (-1 : ℝ)) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ -1), Set.mem_Icc] at hy
      dsimp [integrand]
      have habs : |y| = -y := abs_of_nonpos (by linarith [hy.2])
      have htrap : flatTopTrapezoid y = 2 + y := by
        unfold flatTopTrapezoid
        rw [habs, sub_neg_eq_add]
        have h1 : 2 + y ≤ 1 := by linarith [hy.2]
        have h0 : 0 ≤ 2 + y := by linarith [hy.1]
        rw [min_eq_right h1, max_eq_right h0]
      rw [htrap]
    rw [intervalIntegral.integral_congr hcongr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ?_) ?_
    · have hlin : HasDerivAt (fun t : ℝ => (((2 + t : ℝ) : ℂ) * (I / (xi : ℂ)) + 1 / (xi : ℂ) ^ 2))
          (I / (xi : ℂ)) y := by
        have h1 : HasDerivAt (fun t : ℝ => ((2 + t : ℝ) : ℂ)) (1 : ℂ) y := by
          have hc : (fun t : ℝ => ((2 + t : ℝ) : ℂ)) = (fun t : ℝ => (2 : ℂ) + (t : ℂ)) := by
            ext t; push_cast; rfl
          rw [hc]
          have hadd := (hasDerivAt_const y (2 : ℂ)).add (Complex.ofRealCLM.hasDerivAt (x := y))
          rw [zero_add] at hadd
          exact hadd
        have h2 := h1.mul_const (I / (xi : ℂ))
        rw [one_mul] at h2
        have h3 := h2.add (hasDerivAt_const y (1 / (xi : ℂ) ^ 2))
        rw [add_zero] at h3
        exact h3
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-I * ((xi * t : ℝ) : ℂ)))
          (Complex.exp (-I * ((xi * y : ℝ) : ℂ)) * (-I * (xi : ℂ))) y := by
        have hin : HasDerivAt (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) (-I * (xi : ℂ)) y := by
          have hc : (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) =
              (fun t : ℝ => (-I * (xi : ℂ)) * (t : ℂ)) := by
            ext t; push_cast; ring
          rw [hc]
          simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-I * (xi : ℂ))
        exact hin.cexp
      refine (hlin.mul hexp).congr_deriv ?_
      set E : ℂ := Complex.exp (-I * ((xi * y : ℝ) : ℂ))
      linear_combination (((2 + y : ℝ) : ℂ) * E) * hIz + E * hI_sq
    · exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  -- Piece 2: [-1, 1], where flatTopTrapezoid y = 1
  let Fmid : ℝ → ℂ := fun y =>
    (I / (xi : ℂ)) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))
  have hI_mid :
      (∫ y in (-1 : ℝ)..(1 : ℝ), integrand y) = Fmid 1 - Fmid (-1) := by
    have hcongr : Set.EqOn integrand
        (fun y : ℝ => Complex.exp (-I * ((xi * y : ℝ) : ℂ)))
        (Set.uIcc (-1 : ℝ) (1 : ℝ)) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.mem_Icc] at hy
      dsimp [integrand]
      have habs : |y| ≤ 1 := abs_le.mpr hy
      rw [flatTopTrapezoid_eq_one_of_abs_le_one habs, Complex.ofReal_one, one_mul]
    rw [intervalIntegral.integral_congr hcongr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ?_) ?_
    · have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-I * ((xi * t : ℝ) : ℂ)))
          (Complex.exp (-I * ((xi * y : ℝ) : ℂ)) * (-I * (xi : ℂ))) y := by
        have hin : HasDerivAt (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) (-I * (xi : ℂ)) y := by
          have hc : (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) =
              (fun t : ℝ => (-I * (xi : ℂ)) * (t : ℂ)) := by
            ext t; push_cast; ring
          rw [hc]
          simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-I * (xi : ℂ))
        exact hin.cexp
      refine (hexp.const_mul (I / (xi : ℂ))).congr_deriv ?_
      set E : ℂ := Complex.exp (-I * ((xi * y : ℝ) : ℂ))
      linear_combination E * hIz
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  -- Piece 3: [1, 2], where flatTopTrapezoid y = 2 - y
  let Fpos : ℝ → ℂ := fun y =>
    ((((2 - y : ℝ) : ℂ) * (I / (xi : ℂ)) - 1 / (xi : ℂ) ^ 2) *
      Complex.exp (-I * ((xi * y : ℝ) : ℂ)))
  have hI_pos :
      (∫ y in (1 : ℝ)..(2 : ℝ), integrand y) = Fpos 2 - Fpos 1 := by
    have hcongr : Set.EqOn integrand
        (fun y : ℝ => (((2 - y : ℝ) : ℂ) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))))
        (Set.uIcc (1 : ℝ) (2 : ℝ)) := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2), Set.mem_Icc] at hy
      dsimp [integrand]
      have habs : |y| = y := abs_of_nonneg (by linarith [hy.1])
      have htrap : flatTopTrapezoid y = 2 - y := by
        unfold flatTopTrapezoid
        rw [habs]
        have hmin : min 1 (2 - y) = 2 - y := min_eq_right (by linarith [hy.1])
        rw [hmin]
        exact max_eq_right (by linarith [hy.2])
      rw [htrap]
    rw [intervalIntegral.integral_congr hcongr]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => ?_) ?_
    · have hlin : HasDerivAt (fun t : ℝ => (((2 - t : ℝ) : ℂ) * (I / (xi : ℂ)) - 1 / (xi : ℂ) ^ 2))
          (-(I / (xi : ℂ))) y := by
        have h1 : HasDerivAt (fun t : ℝ => ((2 - t : ℝ) : ℂ)) (-1 : ℂ) y := by
          have hc : (fun t : ℝ => ((2 - t : ℝ) : ℂ)) = (fun t : ℝ => (2 : ℂ) - (t : ℂ)) := by
            ext t; push_cast; rfl
          rw [hc]
          have hsub := (hasDerivAt_const y (2 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := y))
          rw [zero_sub] at hsub
          exact hsub
        have h2 := h1.mul_const (I / (xi : ℂ))
        have hneg_one : (-1 : ℂ) * (I / (xi : ℂ)) = -(I / (xi : ℂ)) := by ring
        rw [hneg_one] at h2
        have h3 := h2.sub (hasDerivAt_const y (1 / (xi : ℂ) ^ 2))
        rw [sub_zero] at h3
        exact h3
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-I * ((xi * t : ℝ) : ℂ)))
          (Complex.exp (-I * ((xi * y : ℝ) : ℂ)) * (-I * (xi : ℂ))) y := by
        have hin : HasDerivAt (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) (-I * (xi : ℂ)) y := by
          have hc : (fun t : ℝ => -I * ((xi * t : ℝ) : ℂ)) =
              (fun t : ℝ => (-I * (xi : ℂ)) * (t : ℂ)) := by
            ext t; push_cast; ring
          rw [hc]
          simpa [mul_one] using Complex.ofRealCLM.hasDerivAt.const_mul (-I * (xi : ℂ))
        exact hin.cexp
      refine (hlin.mul hexp).congr_deriv ?_
      set E : ℂ := Complex.exp (-I * ((xi * y : ℝ) : ℂ))
      linear_combination (((2 - y : ℝ) : ℂ) * E) * hIz - E * hI_sq
    · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  -- Combine all three intervals and simplify via Complex.cos:
  have htotal : flatTopFourier xi =
      (Fneg (-1) - Fneg (-2)) + (Fmid 1 - Fmid (-1)) + (Fpos 2 - Fpos 1) := by
    unfold flatTopFourier
    change (∫ y in (-2 : ℝ)..2, integrand y) = _
    rw [← hsplit1, ← hsplit2, hI_neg, hI_mid, hI_pos]
    ring
  rw [htotal]
  dsimp [Fneg, Fmid, Fpos]
  have he_m1 : (-I * ((xi * (-1 : ℝ) : ℝ) : ℂ)) = (xi : ℂ) * I := by push_cast; ring
  have he_m2 : (-I * ((xi * (-2 : ℝ) : ℝ) : ℂ)) = (2 * (xi : ℂ)) * I := by push_cast; ring
  have he_p1 : (-I * ((xi * (1 : ℝ) : ℝ) : ℂ)) = -((xi : ℂ) * I) := by push_cast; ring
  have he_p2 : (-I * ((xi * (2 : ℝ) : ℝ) : ℂ)) = -((2 * (xi : ℂ)) * I) := by push_cast; ring
  rw [he_m1, he_m2, he_p1, he_p2]
  have hcos1 : Complex.exp ((xi : ℂ) * I) + Complex.exp (-((xi : ℂ) * I)) =
      2 * ((Real.cos xi : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    unfold Complex.cos
    have hn : -(xi : ℂ) * I = -((xi : ℂ) * I) := by ring
    rw [hn]
    ring
  have hcos2 : Complex.exp ((2 * (xi : ℂ)) * I) + Complex.exp (-((2 * (xi : ℂ)) * I)) =
      2 * ((Real.cos (2 * xi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
    have h2 : ((2 * xi : ℝ) : ℂ) = 2 * (xi : ℂ) := by push_cast; rfl
    rw [h2]
    unfold Complex.cos
    have hn : -(2 * (xi : ℂ)) * I = -((2 * (xi : ℂ)) * I) := by ring
    rw [hn]
    ring
  have hrhs_cast :
      (((2 * (Real.cos xi - Real.cos (2 * xi)) / xi ^ 2 : ℝ)) : ℂ) =
        (1 / (xi : ℂ) ^ 2) * (2 * ((Real.cos xi : ℝ) : ℂ) - 2 * ((Real.cos (2 * xi) : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hrhs_cast]
  have hnum_2 : ((2 + (-1 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  have hnum_0 : ((2 + (-2 : ℝ) : ℝ) : ℂ) = 0 := by norm_num
  have hnum_p2 : ((2 - (2 : ℝ) : ℝ) : ℂ) = 0 := by norm_num
  have hnum_p1 : ((2 - (1 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  rw [hnum_2, hnum_0, hnum_p2, hnum_p1]
  linear_combination (1 / (xi : ℂ) ^ 2) * (hcos1 - hcos2)

/-- **Global Cauchy–Lorentz Fourier Envelope (`‖flatTopFourier ξ‖ ≤ 8 / (1 + ξ²)`)**:
Every frequency `ξ ∈ ℝ` (including `ξ = 0`) satisfies `‖flatTopFourier ξ‖ ≤ 8 / (1 + ξ ^ 2)`. -/
theorem norm_flatTopFourier_le_eight_div_one_add_sq (xi : ℝ) :
    ‖flatTopFourier xi‖ ≤ 8 / (1 + xi ^ 2) := by
  have hden_pos : 0 < 1 + xi ^ 2 := by positivity
  by_cases hle : |xi| ≤ 1
  · -- Small frequency |ξ| ≤ 1: ‖flatTopFourier ξ‖ ≤ ∫_{-2}^2 1 = 4 ≤ 8 / (1 + ξ^2)
    unfold flatTopFourier
    have hnorm_le :
        ‖∫ y in (-2 : ℝ)..2,
            (flatTopTrapezoid y : ℂ) * Complex.exp (-I * ((xi * y : ℝ) : ℂ))‖ ≤
          ∫ _y in (-2 : ℝ)..2, (1 : ℝ) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (-2 : ℝ) ≤ 2) ?_ ?_
      · refine Filter.Eventually.of_forall (fun y _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (flatTopTrapezoid_bounds y).1]
        have hexp_norm : ‖Complex.exp (-I * ((xi * y : ℝ) : ℂ))‖ = 1 := by
          have hc : -I * ((xi * y : ℝ) : ℂ) = I * ((-xi * y : ℝ) : ℂ) := by push_cast; ring
          rw [hc, norm_exp_I_mul_ofReal]
        rw [hexp_norm, mul_one]
        exact (flatTopTrapezoid_bounds y).2
      · exact intervalIntegrable_const
    have hint_four : (∫ _y in (-2 : ℝ)..2, (1 : ℝ)) = 4 := by norm_num
    rw [hint_four] at hnorm_le
    have hxi_sq : xi ^ 2 ≤ 1 := by
      have h := sq_abs xi
      nlinarith [abs_nonneg xi]
    have hfour_le : (4 : ℝ) ≤ 8 / (1 + xi ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      linarith
    exact le_trans hnorm_le hfour_le
  · -- Large frequency |ξ| > 1: use closed form 2(cos ξ - cos 2ξ) / ξ^2
    have hgt : 1 < |xi| := lt_of_not_ge hle
    have hxi_ne : xi ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    rw [flatTopFourier_eq_closed_form hxi_ne, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (sq_pos_of_ne_zero hxi_ne)]
    have hcos_diff : |Real.cos xi - Real.cos (2 * xi)| ≤ 2 := by
      have h1 := Real.abs_cos_le_one xi
      have h2 := Real.abs_cos_le_one (2 * xi)
      have htri := abs_sub (Real.cos xi) (Real.cos (2 * xi))
      linarith
    have hxi_sq_gt : 1 < xi ^ 2 := by
      have h := sq_abs xi
      nlinarith
    calc
      2 * |Real.cos xi - Real.cos (2 * xi)| / xi ^ 2
        ≤ 2 * 2 / xi ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcos_diff (by norm_num))
              (le_of_lt (sq_pos_of_ne_zero hxi_ne))
      _ ≤ 8 / (1 + xi ^ 2) := by
            rw [div_le_div_iff₀ (sq_pos_of_ne_zero hxi_ne) hden_pos]
            nlinarith
/-! ## Section: Two-Regime Cauchy–Lorentz Log-Sobolev Domination and Unconditional `(H2')` Rate -/

theorem natAbs_cast_eq_abs_int_cast (z : ℤ) :
    ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast]
    exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) z.natAbs)).symm
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]
    exact (abs_of_nonneg (Nat.cast_nonneg (α := ℝ) z.natAbs)).symm

theorem finset_sum_union_le_nonneg {α : Type*} [DecidableEq α]
    (A B : Finset α) {f : α → ℝ} (hf : ∀ x : α, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

/-- Finite-range telescoping reciprocal-square bound: for every `A ≥ 1` and `M : ℕ`,
`∑ j ∈ Finset.range M, 1 / ((j + A + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (A : ℝ)`. -/
theorem finset_range_inv_sq_tail_le {A : ℕ} (hA : 1 ≤ A) (M : ℕ) :
    (∑ j ∈ Finset.range M, 1 / (((j + A + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / (A : ℝ) := by
  have hpt : ∀ j ∈ Finset.range M,
      1 / (((j + A + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / ((j + A : ℕ) : ℝ) - 1 / ((j + A + 1 : ℕ) : ℝ) := by
    intro j _
    have hjA : (1 : ℝ) ≤ ((j + A : ℕ) : ℝ) := by
      have : 1 ≤ j + A := le_trans hA (Nat.le_add_left A j)
      exact_mod_cast this
    have hjA_pos : (0 : ℝ) < ((j + A : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hjA
    have hjA1_pos : (0 : ℝ) < ((j + A + 1 : ℕ) : ℝ) := by positivity
    have hid : 1 / ((j + A : ℕ) : ℝ) - 1 / ((j + A + 1 : ℕ) : ℝ) =
        1 / (((j + A : ℕ) : ℝ) * ((j + A + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp [ne_of_gt hjA_pos, ne_of_gt hjA1_pos]
      ring
    rw [hid]
    refine one_div_le_one_div_of_le (mul_pos hjA_pos hjA1_pos) ?_
    push_cast
    nlinarith
  refine le_trans (Finset.sum_le_sum hpt) ?_
  have htele :
      (∑ j ∈ Finset.range M, (1 / ((j + A : ℕ) : ℝ) - 1 / ((j + A + 1 : ℕ) : ℝ))) =
        1 / (A : ℝ) - 1 / ((M + A : ℕ) : ℝ) := by
    have h := Finset.sum_range_sub' (fun j : ℕ => 1 / ((j + A : ℕ) : ℝ)) M
    simpa [Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  rw [htele]
  have hnn : 0 ≤ 1 / ((M + A : ℕ) : ℝ) := by positivity
  linarith

/-- **High-Frequency Cauchy–Lorentz Convolution Against Unit-Window-Bounded Mellin Density**:
Let `rho : ℝ → ℝ` be continuous and nonnegative (`∀ s, 0 ≤ rho s`) with uniform unit-bucket mass
`∀ m : ℤ, ∫ s in m..(m + 1), rho s ≤ M_unit` (`0 ≤ M_unit`), let `L > 0` (`L = log λ`), and let
`R ≥ 5`. Then for every finite set `J : Finset ℤ` of unit buckets intersecting `{|s| ≥ 2 R}`
(`∀ m ∈ J, 2 * R - 1 ≤ |(m : ℝ)|`) and **every** frequency `tau ∈ ℝ`:
`∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1), (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s
 ≤ max ((24 * L + 32 / L) * M_unit / Real.log (2 + R))
       ((32 * M_unit) / (L * (R - 4) * Real.log 2)) * Real.log (2 + |tau|)`. -/
theorem lorentz_convolved_unitWindow_highFreq_le_log
    {rho : ℝ → ℝ} {M_unit L R : ℝ}
    (hrho_cont : Continuous rho) (hrho_nn : ∀ s : ℝ, 0 ≤ rho s)
    (hM_nn : 0 ≤ M_unit)
    (hunit : ∀ m : ℤ, (∫ s in (m : ℝ)..((m : ℝ) + 1), rho s) ≤ M_unit)
    (hL : 0 < L) (hR : 5 ≤ R)
    (J : Finset ℤ) (hJ : ∀ m ∈ J, 2 * R - 1 ≤ |(m : ℝ)|)
    (tau : ℝ) :
    (∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1),
        (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
      max (((24 * L + 32 / L) * M_unit) / Real.log (2 + R))
          ((32 * M_unit) / (L * (R - 4) * Real.log 2)) *
        Real.log (2 + |tau|) := by
  let k : ℤ := Int.floor tau
  have hk_le : (k : ℝ) ≤ tau := Int.floor_le tau
  have htau_lt : tau < (k : ℝ) + 1 := Int.lt_floor_add_one tau
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogR_pos : 0 < Real.log (2 + R) := Real.log_pos (by linarith)
  have hlog_tau_ge : Real.log 2 ≤ Real.log (2 + |tau|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg tau])
  -- Pointwise bucket bound for each m : ℤ:
  have hbucket_near : ∀ m : ℤ,
      (∫ s in (m : ℝ)..((m : ℝ) + 1), (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
        (8 * L) * M_unit := by
    intro m
    have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hint1 : IntervalIntegrable
        (fun s : ℝ => (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) volume (m : ℝ) ((m : ℝ) + 1) := by
      have hc : Continuous (fun s : ℝ => (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) := by
        refine (continuous_const.div ?_ (fun s => by positivity)).mul hrho_cont
        exact continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)
      exact hc.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun s : ℝ => (8 * L) * rho s) volume (m : ℝ) ((m : ℝ) + 1) :=
      (hrho_cont.const_mul (8 * L)).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hm_le hint1 hint2 (fun s _ => by
      refine mul_le_mul_of_nonneg_right ?_ (hrho_nn s)
      have hden_ge : (1 : ℝ) ≤ 1 + (L * (s - tau)) ^ 2 := by
        linarith [sq_nonneg (L * (s - tau))]
      exact div_le_self (by positivity) hden_ge)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left (hunit m) (by positivity))
  have hbucket_far : ∀ m : ℤ, 2 ≤ (m - k).natAbs →
      (∫ s in (m : ℝ)..((m : ℝ) + 1), (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
        ((8 / L) * M_unit) * (1 / ((((m - k).natAbs - 1 : ℕ) : ℝ) ^ 2)) := by
    intro m hfar
    set d : ℕ := (m - k).natAbs
    have hd_ge1 : 1 ≤ d - 1 := by omega
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le zero_lt_one hd_ge1)
    have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hint1 : IntervalIntegrable
        (fun s : ℝ => (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) volume (m : ℝ) ((m : ℝ) + 1) := by
      have hc : Continuous (fun s : ℝ => (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) := by
        refine (continuous_const.div ?_ (fun s => by positivity)).mul hrho_cont
        exact continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).pow 2)
      exact hc.intervalIntegrable _ _
    let C_d : ℝ := (8 / L) * (1 / (((d - 1 : ℕ) : ℝ) ^ 2))
    have hint2 : IntervalIntegrable (fun s : ℝ => C_d * rho s) volume (m : ℝ) ((m : ℝ) + 1) :=
      (hrho_cont.const_mul C_d).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on hm_le hint1 hint2 (fun s hs => by
      refine mul_le_mul_of_nonneg_right ?_ (hrho_nn s)
      -- Show ((d - 1 : ℕ) : ℝ) ≤ |s - tau| for s ∈ [m, m + 1]:
      have hdist : ((d - 1 : ℕ) : ℝ) ≤ |s - tau| := by
        have hmk_abs : ((d : ℕ) : ℝ) = |(m : ℝ) - (k : ℝ)| := by
          dsimp [d]
          have hcast := natAbs_cast_eq_abs_int_cast (m - k)
          rwa [Int.cast_sub] at hcast
        have hd_sub : ((d - 1 : ℕ) : ℝ) = ((d : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hd_sub, hmk_abs]
        rcases le_or_gt (k : ℝ) (m : ℝ) with hkm | hmk
        · rw [abs_of_nonneg (sub_nonneg.mpr hkm)]
          have hs_ge : (m : ℝ) - (k : ℝ) - 1 ≤ s - tau := by linarith [hs.1, htau_lt]
          exact le_trans hs_ge (le_abs_self _)
        · rw [abs_of_neg (sub_neg.mpr hmk)]
          have hs_le : (k : ℝ) - (m : ℝ) - 1 ≤ tau - s := by linarith [hs.2, hk_le]
          have habs_neg : tau - s ≤ |s - tau| := by
            rw [← abs_neg, neg_sub]
            exact le_abs_self _
          linarith
      have hsq_dist : (L * ((d - 1 : ℕ) : ℝ)) ^ 2 ≤ 1 + (L * (s - tau)) ^ 2 := by
        have h1 : L * ((d - 1 : ℕ) : ℝ) ≤ L * |s - tau| :=
          mul_le_mul_of_nonneg_left hdist (le_of_lt hL)
        have h2 : (L * ((d - 1 : ℕ) : ℝ)) ^ 2 ≤ (L * |s - tau|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h3 : (L * |s - tau|) ^ 2 = (L * (s - tau)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
        linarith
      dsimp [C_d]
      have hc_eq : (8 / L) * (1 / (((d - 1 : ℕ) : ℝ) ^ 2)) =
          8 * L / ((L * ((d - 1 : ℕ) : ℝ)) ^ 2) := by
        field_simp [ne_of_gt hL, ne_of_gt hd1_pos]
      rw [hc_eq]
      exact div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_pos (mul_pos hL hd1_pos)) hsq_dist)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hCd_nn : 0 ≤ C_d := by
      change 0 ≤ (8 / L) * (1 / (((d - 1 : ℕ) : ℝ) ^ 2))
      positivity
    have hm := mul_le_mul_of_nonneg_left (hunit m) hCd_nn
    have hmul_eq : C_d * M_unit = ((8 / L) * M_unit) * (1 / (((d - 1 : ℕ) : ℝ) ^ 2)) := by
      change ((8 / L) * (1 / (((d - 1 : ℕ) : ℝ) ^ 2))) * M_unit = _
      ring
    linarith
  have hterm_nn : ∀ m : ℤ,
      0 ≤ ∫ s in (m : ℝ)..((m : ℝ) + 1), (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s := by
    intro m
    exact intervalIntegral.integral_nonneg (by linarith) (fun s _ =>
      mul_nonneg (by positivity) (hrho_nn s))
  let M_max : ℕ := J.sup (fun m : ℤ => (m - k).natAbs) + 1
  -- Case split on |tau| ≤ R vs |tau| > R:
  by_cases htau_le : |tau| ≤ R
  · -- Regime A: |tau| ≤ R (`R ≥ 5`). Every m ∈ J has (m - k).natAbs ≥ K_R := ⌊R - 2⌋₊ ≥ 3!
    let K_R : ℕ := Nat.floor (R - 2)
    have hKR_ge3 : 3 ≤ K_R := Nat.le_floor (by norm_num; linarith)
    have hKR_gt : R - 4 < (((K_R - 1 : ℕ) : ℝ)) := by
      have h1 := Nat.lt_floor_add_one (R - 2)
      have hcast : (((K_R - 1 : ℕ) : ℝ)) = (K_R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      linarith
    have hm_dist : ∀ m ∈ J, K_R ≤ (m - k).natAbs := by
      intro m hm
      have hm_abs : 2 * R - 1 ≤ |(m : ℝ)| := hJ m hm
      have hk_abs : |(k : ℝ)| ≤ R + 1 := by
        rw [abs_le]
        have htr := abs_le.mp htau_le
        constructor <;> linarith
      have hdiff_ge : R - 2 ≤ |(m : ℝ) - (k : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (m : ℝ) (k : ℝ)
        linarith
      have hnat_cast : (((m - k).natAbs : ℕ) : ℝ) = |(m : ℝ) - (k : ℝ)| := by
        have hc := natAbs_cast_eq_abs_int_cast (m - k)
        rwa [Int.cast_sub] at hc
      rw [← hnat_cast] at hdiff_ge
      exact Nat.floor_le_of_le hdiff_ge
    let boxPos : Finset ℤ :=
      (Finset.range M_max).image (fun j : ℕ => k + ((j + K_R : ℕ) : ℤ))
    let boxNeg : Finset ℤ :=
      (Finset.range M_max).image (fun j : ℕ => k - ((j + K_R : ℕ) : ℤ))
    have hsub_far : J ⊆ boxPos ∪ boxNeg := by
      intro m hm
      have hd_ge : K_R ≤ (m - k).natAbs := hm_dist m hm
      have hd_lt : (m - k).natAbs < M_max :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℤ => (x - k).natAbs) hm)
      let j : ℕ := (m - k).natAbs - K_R
      have hj_mem : j ∈ Finset.range M_max := Finset.mem_range.mpr (by omega)
      have hj_eq : j + K_R = (m - k).natAbs := Nat.sub_add_cancel hd_ge
      rw [Finset.mem_union]
      rcases Int.natAbs_eq (m - k) with hpos | hneg
      · left
        refine Finset.mem_image.mpr ⟨j, hj_mem, ?_⟩
        rw [hj_eq, ← hpos]
        omega
      · right
        refine Finset.mem_image.mpr ⟨j, hj_mem, ?_⟩
        have hneg' : (((m - k).natAbs : ℤ)) = k - m := by omega
        rw [hj_eq, hneg']
        omega
    -- Bound sum over J by sum over boxPos + sum over boxNeg:
    have hsum_boxes :
        (∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1),
            (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
          (32 * M_unit) / (L * (R - 4)) := by
      let w : ℤ → ℝ := fun m =>
        if 2 ≤ (m - k).natAbs then
          ((8 / L) * M_unit) * (1 / ((((m - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
        else 0
      have hw_nn : ∀ m : ℤ, 0 ≤ w m := by
        intro m; dsimp [w]; split_ifs <;> positivity
      have hJ_le_w :
          (∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1),
              (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
            ∑ m ∈ J, w m := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hd2 : 2 ≤ (m - k).natAbs := le_trans (by omega : 2 ≤ K_R) (hm_dist m hm)
        dsimp [w]
        simp only [hd2, ↓reduceIte]
        exact hbucket_far m hd2
      have hw_sub : (∑ m ∈ J, w m) ≤ (∑ m ∈ boxPos, w m) + (∑ m ∈ boxNeg, w m) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_far (fun m _ _ => hw_nn m)) ?_
        exact finset_sum_union_le_nonneg boxPos boxNeg hw_nn
      have hKR2_gt : (R - 4) / 2 < (((K_R - 2 : ℕ) : ℝ)) := by
        have hc2 : (((K_R - 2 : ℕ) : ℝ)) = (K_R : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        have hc1 : (((K_R - 1 : ℕ) : ℝ)) = (K_R : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hKR_cast : (3 : ℝ) ≤ (K_R : ℝ) := by exact_mod_cast hKR_ge3
        rw [hc1] at hKR_gt
        rw [hc2]
        linarith
      have hR4_pos : 0 < (R - 4) / 2 := by linarith
      have hR4_pos_raw : 0 < R - 4 := by linarith
      have hboxPos_le :
          (∑ m ∈ boxPos, w m) ≤ ((8 / L) * M_unit) * (2 / (R - 4)) := by
        change (∑ m ∈ (Finset.range M_max).image (fun j : ℕ => k + ((j + K_R : ℕ) : ℤ)), w m) ≤ _
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have hrew : ∀ j ∈ Finset.range M_max,
            w (k + ((j + K_R : ℕ) : ℤ)) =
              ((8 / L) * M_unit) * (1 / (((j + (K_R - 2) + 1 : ℕ) : ℝ) ^ 2)) := by
          intro j _
          change (if 2 ≤ ((k + ((j + K_R : ℕ) : ℤ)) - k).natAbs then
              ((8 / L) * M_unit) * (1 / (((((k + ((j + K_R : ℕ) : ℤ)) - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
            else 0) = _
          have hsub_k : (k + ((j + K_R : ℕ) : ℤ)) - k = ((j + K_R : ℕ) : ℤ) := by omega
          rw [hsub_k, Int.natAbs_natCast]
          have hge2 : 2 ≤ j + K_R := by omega
          simp only [hge2, ↓reduceIte]
          have hidx : j + K_R - 1 = j + (K_R - 2) + 1 := by omega
          rw [hidx]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (finset_range_inv_sq_tail_le (A := K_R - 2) (by omega) M_max) ?_
        have hinv := one_div_le_one_div_of_le hR4_pos (le_of_lt hKR2_gt)
        have hdiv2 : 1 / ((R - 4) / 2) = 2 / (R - 4) := by
          field_simp [ne_of_gt hR4_pos_raw]
        rwa [hdiv2] at hinv
      have hboxNeg_le :
          (∑ m ∈ boxNeg, w m) ≤ ((8 / L) * M_unit) * (2 / (R - 4)) := by
        change (∑ m ∈ (Finset.range M_max).image (fun j : ℕ => k - ((j + K_R : ℕ) : ℤ)), w m) ≤ _
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have hrew : ∀ j ∈ Finset.range M_max,
            w (k - ((j + K_R : ℕ) : ℤ)) =
              ((8 / L) * M_unit) * (1 / (((j + (K_R - 2) + 1 : ℕ) : ℝ) ^ 2)) := by
          intro j _
          change (if 2 ≤ ((k - ((j + K_R : ℕ) : ℤ)) - k).natAbs then
              ((8 / L) * M_unit) * (1 / (((((k - ((j + K_R : ℕ) : ℤ)) - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
            else 0) = _
          have hsub_k : (k - ((j + K_R : ℕ) : ℤ)) - k = -((j + K_R : ℕ) : ℤ) := by omega
          rw [hsub_k, Int.natAbs_neg, Int.natAbs_natCast]
          have hge2 : 2 ≤ j + K_R := by omega
          simp only [hge2, ↓reduceIte]
          have hidx : j + K_R - 1 = j + (K_R - 2) + 1 := by omega
          rw [hidx]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (finset_range_inv_sq_tail_le (A := K_R - 2) (by omega) M_max) ?_
        have hinv := one_div_le_one_div_of_le hR4_pos (le_of_lt hKR2_gt)
        have hdiv2 : 1 / ((R - 4) / 2) = 2 / (R - 4) := by
          field_simp [ne_of_gt hR4_pos_raw]
        rwa [hdiv2] at hinv
      have hcomb : ((8 / L) * M_unit) * (2 / (R - 4)) + ((8 / L) * M_unit) * (2 / (R - 4)) =
          (32 * M_unit) / (L * (R - 4)) := by
        field_simp [ne_of_gt hL, ne_of_gt hR4_pos_raw]
        ring
      linarith
    have hlog_mul :
        (32 * M_unit) / (L * (R - 4)) ≤
          ((32 * M_unit) / (L * (R - 4) * Real.log 2)) * Real.log (2 + |tau|) := by
      have hR4_pos_raw : 0 < R - 4 := by linarith
      have h1 : (1 : ℝ) ≤ Real.log (2 + |tau|) / Real.log 2 :=
        (one_le_div hlog2_pos).mpr hlog_tau_ge
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (32 * M_unit) / (L * (R - 4)))
      have hid : ((32 * M_unit) / (L * (R - 4))) * (Real.log (2 + |tau|) / Real.log 2) =
          ((32 * M_unit) / (L * (R - 4) * Real.log 2)) * Real.log (2 + |tau|) := by
        field_simp [ne_of_gt hL, ne_of_gt hR4_pos_raw, ne_of_gt hlog2_pos]
      linarith
    refine le_trans (le_trans hsum_boxes hlog_mul) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans (le_of_lt hlog2_pos) hlog_tau_ge)
  · -- Regime B: |tau| > R. Total Lorentz sum over J is ≤ (24 * L + 32 / L) * M_unit, divided by log(2 + R).
    have htau_gt : R < |tau| := lt_of_not_ge htau_le
    let Jnear : Finset ℤ := J.filter (fun m : ℤ => (m - k).natAbs ≤ 1)
    let Jfar : Finset ℤ := J.filter (fun m : ℤ => 2 ≤ (m - k).natAbs)
    have hJ_split : J ⊆ Jnear ∪ Jfar := by
      intro m hm
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases h1 : (m - k).natAbs ≤ 1
      · exact Or.inl ⟨hm, h1⟩
      · exact Or.inr ⟨hm, by omega⟩
    let nearThree : Finset ℤ := ({k - 1, k, k + 1} : Finset ℤ)
    have hnear_sub : Jnear ⊆ nearThree := by
      intro m hm
      have h1 : (m - k).natAbs ≤ 1 := (Finset.mem_filter.mp hm).2
      dsimp [nearThree]
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rcases Int.natAbs_eq (m - k) with hp | hn <;> omega
    have hcard_three : (nearThree.card : ℝ) ≤ 3 := by
      dsimp [nearThree]
      have h1 : ({k - 1, k, k + 1} : Finset ℤ).card ≤ ({k, k + 1} : Finset ℤ).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : ({k, k + 1} : Finset ℤ).card ≤ ({k + 1} : Finset ℤ).card + 1 :=
        Finset.card_insert_le _ _
      have h3 : ({k + 1} : Finset ℤ).card = 1 := Finset.card_singleton _
      have hc : ({k - 1, k, k + 1} : Finset ℤ).card ≤ 3 := by omega
      exact_mod_cast hc
    have hnear_sum :
        (∑ m ∈ Jnear, ∫ s in (m : ℝ)..((m : ℝ) + 1),
            (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
          24 * L * M_unit := by
      calc
        (∑ m ∈ Jnear, ∫ s in (m : ℝ)..((m : ℝ) + 1),
            (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s)
          ≤ ∑ _m ∈ Jnear, (8 * L) * M_unit :=
              Finset.sum_le_sum (fun m _ => hbucket_near m)
        _ ≤ ∑ _m ∈ nearThree, (8 * L) * M_unit :=
              Finset.sum_le_sum_of_subset_of_nonneg hnear_sub (fun _ _ _ => by positivity)
        _ = (nearThree.card : ℝ) * ((8 * L) * M_unit) := by simp
        _ ≤ 3 * ((8 * L) * M_unit) :=
              mul_le_mul_of_nonneg_right hcard_three (by positivity)
        _ = 24 * L * M_unit := by ring
    let boxPosB : Finset ℤ :=
      (Finset.range M_max).image (fun j : ℕ => k + ((j + 2 : ℕ) : ℤ))
    let boxNegB : Finset ℤ :=
      (Finset.range M_max).image (fun j : ℕ => k - ((j + 2 : ℕ) : ℤ))
    have hfar_sub : Jfar ⊆ boxPosB ∪ boxNegB := by
      intro m hm
      obtain ⟨hmJ, hd2⟩ := Finset.mem_filter.mp hm
      have hd_lt : (m - k).natAbs < M_max :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun x : ℤ => (x - k).natAbs) hmJ)
      let j : ℕ := (m - k).natAbs - 2
      have hj_mem : j ∈ Finset.range M_max := Finset.mem_range.mpr (by omega)
      have hj_eq : j + 2 = (m - k).natAbs := Nat.sub_add_cancel hd2
      rw [Finset.mem_union]
      rcases Int.natAbs_eq (m - k) with hpos | hneg
      · left
        refine Finset.mem_image.mpr ⟨j, hj_mem, ?_⟩
        rw [hj_eq, ← hpos]
        omega
      · right
        refine Finset.mem_image.mpr ⟨j, hj_mem, ?_⟩
        have hneg' : (((m - k).natAbs : ℤ)) = k - m := by omega
        rw [hj_eq, hneg']
        omega
    have hrange_two :
        (∑ j ∈ Finset.range M_max, (1 / (((j + 1 : ℕ) : ℝ) ^ 2))) ≤ 2 := by
      cases M_max with
      | zero => simp
      | succ m0 =>
        rw [Finset.sum_range_succ']
        have hzero_term : (1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
        rw [hzero_term]
        have htail_one := finset_range_inv_sq_tail_le (A := 1) le_rfl m0
        have hcongr :
            (∑ k_1 ∈ Finset.range m0, (1 : ℝ) / (((k_1 + 1 + 1 : ℕ) : ℝ) ^ 2)) =
              ∑ j ∈ Finset.range m0, (1 : ℝ) / (((j + 1 + 1 : ℕ) : ℝ) ^ 2) := rfl
        linarith
    have hfar_sum :
        (∑ m ∈ Jfar, ∫ s in (m : ℝ)..((m : ℝ) + 1),
            (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
          (32 / L) * M_unit := by
      let w : ℤ → ℝ := fun m =>
        if 2 ≤ (m - k).natAbs then
          ((8 / L) * M_unit) * (1 / ((((m - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
        else 0
      have hw_nn : ∀ m : ℤ, 0 ≤ w m := by
        intro m; dsimp [w]; split_ifs <;> positivity
      have hJfar_w :
          (∑ m ∈ Jfar, ∫ s in (m : ℝ)..((m : ℝ) + 1),
              (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
            ∑ m ∈ Jfar, w m := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        have hd2 : 2 ≤ (m - k).natAbs := (Finset.mem_filter.mp hm).2
        dsimp [w]; simp only [hd2, ↓reduceIte]; exact hbucket_far m hd2
      have hw_union : (∑ m ∈ Jfar, w m) ≤ (∑ m ∈ boxPosB, w m) + (∑ m ∈ boxNegB, w m) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hfar_sub (fun m _ _ => hw_nn m))
          (finset_sum_union_le_nonneg boxPosB boxNegB hw_nn)
      have hposB : (∑ m ∈ boxPosB, w m) ≤ ((8 / L) * M_unit) * 2 := by
        change (∑ m ∈ (Finset.range M_max).image (fun j : ℕ => k + ((j + 2 : ℕ) : ℤ)), w m) ≤ _
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have hrew : ∀ j ∈ Finset.range M_max,
            w (k + ((j + 2 : ℕ) : ℤ)) = ((8 / L) * M_unit) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by
          intro j _
          change (if 2 ≤ ((k + ((j + 2 : ℕ) : ℤ)) - k).natAbs then
              ((8 / L) * M_unit) * (1 / (((((k + ((j + 2 : ℕ) : ℤ)) - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
            else 0) = _
          have hsub_k : (k + ((j + 2 : ℕ) : ℤ)) - k = ((j + 2 : ℕ) : ℤ) := by omega
          have hge2 : 2 ≤ j + 2 := by omega
          rw [hsub_k, Int.natAbs_natCast]
          simp only [hge2, ↓reduceIte]
          have hidx : j + 2 - 1 = j + 1 := by omega
          rw [hidx]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hrange_two (by positivity)
      have hnegB : (∑ m ∈ boxNegB, w m) ≤ ((8 / L) * M_unit) * 2 := by
        change (∑ m ∈ (Finset.range M_max).image (fun j : ℕ => k - ((j + 2 : ℕ) : ℤ)), w m) ≤ _
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
        have hrew : ∀ j ∈ Finset.range M_max,
            w (k - ((j + 2 : ℕ) : ℤ)) = ((8 / L) * M_unit) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2)) := by
          intro j _
          change (if 2 ≤ ((k - ((j + 2 : ℕ) : ℤ)) - k).natAbs then
              ((8 / L) * M_unit) * (1 / (((((k - ((j + 2 : ℕ) : ℤ)) - k).natAbs - 1 : ℕ) : ℝ) ^ 2))
            else 0) = _
          have hsub_k : (k - ((j + 2 : ℕ) : ℤ)) - k = -((j + 2 : ℕ) : ℤ) := by omega
          have hge2 : 2 ≤ j + 2 := by omega
          rw [hsub_k, Int.natAbs_neg, Int.natAbs_natCast]
          simp only [hge2, ↓reduceIte]
          have hidx : j + 2 - 1 = j + 1 := by omega
          rw [hidx]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hrange_two (by positivity)
      have hcomb32 : ((8 / L) * M_unit) * 2 + ((8 / L) * M_unit) * 2 = (32 / L) * M_unit := by
        ring
      linarith
    have htotal_B :
        (∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1),
            (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
          (24 * L + 32 / L) * M_unit := by
      have hunion :
          (∑ m ∈ J, ∫ s in (m : ℝ)..((m : ℝ) + 1),
              (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) ≤
            (∑ m ∈ Jnear, ∫ s in (m : ℝ)..((m : ℝ) + 1),
              (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) +
            (∑ m ∈ Jfar, ∫ s in (m : ℝ)..((m : ℝ) + 1),
              (8 * L / (1 + (L * (s - tau)) ^ 2)) * rho s) :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJ_split (fun m _ _ => hterm_nn m))
          (finset_sum_union_le_nonneg Jnear Jfar hterm_nn)
      have hadd_eq : 24 * L * M_unit + (32 / L) * M_unit = (24 * L + 32 / L) * M_unit := by ring
      linarith
    have hlog_gt : Real.log (2 + R) ≤ Real.log (2 + |tau|) :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv_log :
        (24 * L + 32 / L) * M_unit ≤
          (((24 * L + 32 / L) * M_unit) / Real.log (2 + R)) * Real.log (2 + |tau|) := by
      have h1 : (1 : ℝ) ≤ Real.log (2 + |tau|) / Real.log (2 + R) :=
        (one_le_div hlogR_pos).mpr hlog_gt
      have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (24 * L + 32 / L) * M_unit)
      have hid : ((24 * L + 32 / L) * M_unit) * (Real.log (2 + |tau|) / Real.log (2 + R)) =
          (((24 * L + 32 / L) * M_unit) / Real.log (2 + R)) * Real.log (2 + |tau|) := by
        field_simp [ne_of_gt hlogR_pos]
      linarith
    refine le_trans (le_trans htotal_B hdiv_log) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (le_trans (le_of_lt hlogR_pos) hlog_gt)
/-- Balanced frequency split `R(n_zero) = 5 + (n_zero + 2) ^ ((1 - 1 / N) / (4 c))` optimizing
the low-frequency polar Ky Fan bound `(66)` against the high-frequency Cauchy–Lorentz log decay. -/
noncomputable def balancedFreqCutoff (N : ℕ) (c : ℝ) (n_zero : ℕ) : ℝ :=
  5 + ((n_zero : ℝ) + 2) ^ ((1 - 1 / (N : ℝ)) / (4 * c))

/-- Explicit relative-form tail constant `ε_t(n_zero)` for Hypothesis `(H2')` obtained by evaluating
the two-regime bound at `R = balancedFreqCutoff N c n_zero`. -/
noncomputable def weilTailEpsilon
    (L M_unit C_N C_S c : ℝ) (N n_zero : ℕ) : ℝ :=
  let R := balancedFreqCutoff N c n_zero
  let kap_ub := C_S / Real.sqrt ((n_zero : ℝ) + 2)
  ((2 * L) / Real.log 2) *
      (2 * ((1 + C_N) * (2 * R) ^ c * kap_ub ^ (1 - 1 / (N : ℝ)) + kap_ub)) +
    8 * max (((24 * L + 32 / L) * M_unit) / Real.log (2 + R))
            ((32 * M_unit) / (L * (R - 4) * Real.log 2))

/-- **Two-Regime Quantitative Derivation of Hypothesis `(H2')` (`Tendsto weilTailEpsilon atTop (𝓝 0)`)**:
For any positive window half-length `L > 0` (`L = log λ`), uniform unit-bucket density bound
`M_unit ≥ 0`, Cayley singular-value parameters `C_N ≥ 0`, `c > 0`, `N ≥ 2`, and Connes–Consani
angle constant `C_S > 0`:
1. `5 ≤ balancedFreqCutoff N c n_zero` and `0 ≤ weilTailEpsilon L M_unit C_N C_S c N n_zero` for all `n_zero`,
2. `Tendsto (weilTailEpsilon L M_unit C_N C_S c N) atTop (𝓝 0)` as `n_zero → ∞`. -/
theorem twoRegime_weilTailEpsilon_nonneg_and_tendsto_zero
    {L M_unit C_N C_S c : ℝ} {N : ℕ}
    (hL : 0 < L) (hM : 0 ≤ M_unit) (hCN : 0 ≤ C_N)
    (hCS : 0 < C_S) (hc : 0 < c) (hN : 2 ≤ N) :
    (∀ n_zero : ℕ, 5 ≤ balancedFreqCutoff N c n_zero ∧
      0 ≤ weilTailEpsilon L M_unit C_N C_S c N n_zero) ∧
    Tendsto (weilTailEpsilon L M_unit C_N C_S c N) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set alpha : ℝ := 1 - 1 / (N : ℝ)
  have halpha_pos : 0 < alpha := by
    dsimp [alpha]
    have h1 : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN_cast
    linarith
  set gamma : ℝ := alpha / (4 * c)
  have hgamma_pos : 0 < gamma := div_pos halpha_pos (by positivity)
  have hR_ge : ∀ n : ℕ, 5 ≤ balancedFreqCutoff N c n := by
    intro n
    unfold balancedFreqCutoff
    have hrp : 0 < ((n : ℝ) + 2) ^ gamma := Real.rpow_pos_of_pos (by positivity) _
    linarith
  have heps_nn : ∀ n : ℕ, 0 ≤ weilTailEpsilon L M_unit C_N C_S c N n := by
    intro n
    unfold weilTailEpsilon
    have hRn : 5 ≤ balancedFreqCutoff N c n := hR_ge n
    have hlogR : 0 < Real.log (2 + balancedFreqCutoff N c n) := Real.log_pos (by linarith)
    have hR4 : 0 < balancedFreqCutoff N c n - 4 := by linarith
    have hkap_pos : 0 < C_S / Real.sqrt ((n : ℝ) + 2) :=
      div_pos hCS (Real.sqrt_pos.mpr (by positivity))
    have hterm1 : 0 ≤ ((2 * L) / Real.log 2) *
        (2 * ((1 + C_N) * (2 * balancedFreqCutoff N c n) ^ c *
          (C_S / Real.sqrt ((n : ℝ) + 2)) ^ alpha + C_S / Real.sqrt ((n : ℝ) + 2))) := by
      positivity
    have hmax_nn : 0 ≤ max (((24 * L + 32 / L) * M_unit) / Real.log (2 + balancedFreqCutoff N c n))
        ((32 * M_unit) / (L * (balancedFreqCutoff N c n - 4) * Real.log 2)) :=
      le_trans (by positivity) (le_max_left _ _)
    linarith
  refine ⟨fun n => ⟨hR_ge n, heps_nn n⟩, ?_⟩
  -- Prove Tendsto (weilTailEpsilon ...) atTop (𝓝 0) via explicit algebraic majorant:
  let u : ℕ → ℝ := fun n => (n : ℝ) + 2
  have hu_ge1 : ∀ n : ℕ, 1 ≤ u n := fun n => by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n => lt_of_lt_of_le zero_lt_one (hu_ge1 n)
  have hu_top : Tendsto u atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun n : ℕ => (u n) ^ gamma) atTop atTop :=
    (tendsto_rpow_atTop hgamma_pos).comp hu_top
  -- High-frequency pieces tend to 0:
  have h2R_top : Tendsto (fun n : ℕ => 2 + balancedFreqCutoff N c n) atTop atTop := by
    have heq : (fun n : ℕ => 2 + balancedFreqCutoff N c n) =
        (fun n : ℕ => (u n) ^ gamma + 7) := by
      ext n; unfold balancedFreqCutoff; dsimp [u, gamma, alpha]; ring
    rw [heq]
    exact tendsto_atTop_add_const_right atTop 7 hpow_top
  have hlog2R_top : Tendsto (fun n : ℕ => Real.log (2 + balancedFreqCutoff N c n)) atTop atTop :=
    Real.tendsto_log_atTop.comp h2R_top
  have hhigh1_zero :
      Tendsto (fun n : ℕ => ((24 * L + 32 / L) * M_unit) / Real.log (2 + balancedFreqCutoff N c n))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog2R_top
  have hR4_top :
      Tendsto (fun n : ℕ => (L * Real.log 2) * (balancedFreqCutoff N c n - 4)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => balancedFreqCutoff N c n - 4) atTop atTop := by
      have heq : (fun n : ℕ => balancedFreqCutoff N c n - 4) =
          (fun n : ℕ => (u n) ^ gamma + 1) := by
        ext n; unfold balancedFreqCutoff; dsimp [u, gamma, alpha]; ring
      rw [heq]
      exact tendsto_atTop_add_const_right atTop 1 hpow_top
    exact Filter.Tendsto.const_mul_atTop (mul_pos hL hlog2_pos) h1
  have hhigh2_zero :
      Tendsto (fun n : ℕ => (32 * M_unit) / (L * (balancedFreqCutoff N c n - 4) * Real.log 2))
        atTop (𝓝 0) := by
    have heq : (fun n : ℕ => (32 * M_unit) / (L * (balancedFreqCutoff N c n - 4) * Real.log 2)) =
        (fun n : ℕ => (32 * M_unit) / ((L * Real.log 2) * (balancedFreqCutoff N c n - 4))) := by
      ext n; congr 1; ring
    rw [heq]
    exact tendsto_const_nhds.div_atTop hR4_top
  have hmax_zero :
      Tendsto (fun n : ℕ =>
          8 * max (((24 * L + 32 / L) * M_unit) / Real.log (2 + balancedFreqCutoff N c n))
                  ((32 * M_unit) / (L * (balancedFreqCutoff N c n - 4) * Real.log 2)))
        atTop (𝓝 0) := by
    have hm := hhigh1_zero.max hhigh2_zero
    rw [max_self] at hm
    simpa using tendsto_const_nhds (x := (8 : ℝ)).mul hm
  -- Low-frequency majorant: 2 * R(n) ≤ 12 * u(n)^gamma, so (2*R(n))^c * (C_S / √u(n))^alpha ≤ C_low * u(n)^(-alpha / 4) → 0!
  let C_low1 : ℝ := (1 + C_N) * (12 : ℝ) ^ c * C_S ^ alpha
  have hlow_dom : ∀ n : ℕ,
      (1 + C_N) * (2 * balancedFreqCutoff N c n) ^ c *
          (C_S / Real.sqrt (u n)) ^ alpha ≤
        C_low1 * (u n) ^ (-(alpha / 4)) := by
    intro n
    have hung1 : 1 ≤ (u n) ^ gamma :=
      Real.one_le_rpow (hu_ge1 n) (le_of_lt hgamma_pos)
    have h2R_le : 2 * balancedFreqCutoff N c n ≤ 12 * (u n) ^ gamma := by
      unfold balancedFreqCutoff
      change 2 * (5 + (u n) ^ gamma) ≤ 12 * (u n) ^ gamma
      linarith
    have h2R_rpow :
        (2 * balancedFreqCutoff N c n) ^ c ≤ (12 : ℝ) ^ c * (u n) ^ (alpha / 4) := by
      have h1 : (2 * balancedFreqCutoff N c n) ^ c ≤ (12 * (u n) ^ gamma) ^ c :=
        Real.rpow_le_rpow (by linarith [hR_ge n]) h2R_le (le_of_lt hc)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) (le_trans zero_le_one hung1),
        ← Real.rpow_mul (le_of_lt (hu_pos n))] at h1
      have hgc : gamma * c = alpha / 4 := by
        dsimp [gamma]; field_simp [ne_of_gt hc]
      rwa [hgc] at h1
    have hkap_rpow :
        (C_S / Real.sqrt (u n)) ^ alpha = C_S ^ alpha * (u n) ^ (-(alpha / 2)) := by
      rw [Real.div_rpow (le_of_lt hCS) (le_of_lt (Real.sqrt_pos.mpr (hu_pos n))),
        Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt (hu_pos n)),
        div_eq_mul_inv, ← Real.rpow_neg (le_of_lt (hu_pos n))]
      congr 2
      ring
    calc
      (1 + C_N) * (2 * balancedFreqCutoff N c n) ^ c * (C_S / Real.sqrt (u n)) ^ alpha
        ≤ (1 + C_N) * ((12 : ℝ) ^ c * (u n) ^ (alpha / 4)) * (C_S / Real.sqrt (u n)) ^ alpha := by
            refine mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg (div_nonneg (le_of_lt hCS) (Real.sqrt_nonneg (u n))) alpha)
            exact mul_le_mul_of_nonneg_left h2R_rpow (by linarith)
      _ = C_low1 * ((u n) ^ (alpha / 4) * (u n) ^ (-(alpha / 2))) := by
            rw [hkap_rpow]; dsimp [C_low1]; ring
      _ = C_low1 * (u n) ^ (-(alpha / 4)) := by
            rw [← Real.rpow_add (hu_pos n)]
            congr 2
            ring
  have hu_decay1 : Tendsto (fun n : ℕ => (u n) ^ (-(alpha / 4))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (div_pos halpha_pos (by norm_num : (0 : ℝ) < 4))).comp hu_top
    exact h
  have hu_decay2 : Tendsto (fun n : ℕ => C_S / Real.sqrt (u n)) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt (u n)) atTop atTop := by
      have heq : (fun n : ℕ => Real.sqrt (u n)) = (fun n : ℕ => (u n) ^ (1 / 2 : ℝ)) := by
        ext n; exact Real.sqrt_eq_rpow (u n)
      rw [heq]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hu_top
    exact tendsto_const_nhds.div_atTop hsqrt_top
  let maj : ℕ → ℝ := fun n =>
    ((2 * L) / Real.log 2) * (2 * (C_low1 * (u n) ^ (-(alpha / 4)) + C_S / Real.sqrt (u n))) +
      8 * max (((24 * L + 32 / L) * M_unit) / Real.log (2 + balancedFreqCutoff N c n))
              ((32 * M_unit) / (L * (balancedFreqCutoff N c n - 4) * Real.log 2))
  have hmaj_zero : Tendsto maj atTop (𝓝 0) := by
    dsimp [maj]
    have h1 : Tendsto (fun n : ℕ => C_low1 * (u n) ^ (-(alpha / 4)) + C_S / Real.sqrt (u n))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_low1).mul hu_decay1).add hu_decay2
    have h2 : Tendsto (fun n : ℕ =>
        ((2 * L) / Real.log 2) * (2 * (C_low1 * (u n) ^ (-(alpha / 4)) + C_S / Real.sqrt (u n))))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul h1)
    simpa using h2.add hmax_zero
  refine squeeze_zero heps_nn (fun n => ?_) hmaj_zero
  unfold weilTailEpsilon
  dsimp [maj]
  have hdom := hlow_dom n
  have hmul1 := mul_le_mul_of_nonneg_left
    (add_le_add_right hdom (C_S / Real.sqrt (u n)))
    (by positivity : 0 ≤ ((2 * L) / Real.log 2) * 2)
  dsimp [u, alpha] at hmul1 ⊢
  linarith

/-- **Coercive Weil Positivity on the Conditioned Subspace (`arXiv:2611.13129v1` Theorem 8.14)**:
Given any sequence `eps : ℕ → ℝ` with `0 ≤ eps n` and `Tendsto eps atTop (𝓝 0)` (such as
`weilTailEpsilon` from `twoRegime_weilTailEpsilon_nonneg_and_tendsto_zero`), any margin scale
`σ > 1`, window parameter `λ > 1`, and archimedean Sobolev constant `C_zero > 0`, there exists an
explicit conditioning rank `n_zero : ℕ` with `eps n_zero ≤ min 1 (Real.log σ / (C_zero * λ))` such
that every conditioned test datum `(QW_f, Lambda_f, normSq_f)` (`0 ≤ normSq_f`,
`2 * Real.log σ * normSq_f - eps n_zero * Lambda_f ≤ QW_f`, and
`Lambda_f ≤ QW_f + C_zero * λ * normSq_f`) satisfies:
`(Real.log σ / (1 + eps n_zero)) * normSq_f ≤ QW_f ∧ (Real.log σ / 2) * normSq_f ≤ QW_f`. -/
theorem conditioned_weil_coercive_positivity
    {eps : ℕ → ℝ} (heps_nn : ∀ n : ℕ, 0 ≤ eps n)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    {sigma lam C_zero : ℝ}
    (hsigma : 1 < sigma) (hlam : 1 < lam) (hCz : 0 < C_zero) :
    ∃ n_zero : ℕ,
      eps n_zero ≤ min 1 (Real.log sigma / (C_zero * lam)) ∧
      ∀ {QW_f Lambda_f normSq_f : ℝ},
        0 ≤ normSq_f →
        2 * Real.log sigma * normSq_f - eps n_zero * Lambda_f ≤ QW_f →
        Lambda_f ≤ QW_f + C_zero * lam * normSq_f →
        (Real.log sigma / (1 + eps n_zero)) * normSq_f ≤ QW_f ∧
          (Real.log sigma / 2) * normSq_f ≤ QW_f := by
  have hlog_pos : 0 < Real.log sigma := Real.log_pos hsigma
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  let delta : ℝ := min 1 (Real.log sigma / (C_zero * lam))
  have hdelta_pos : 0 < delta := lt_min zero_lt_one (div_pos hlog_pos (mul_pos hCz hlam_pos))
  have hev : ∀ᶠ n in atTop, eps n < delta :=
    (tendsto_order.mp heps_zero).2 delta hdelta_pos
  rcases (Filter.eventually_atTop.mp hev) with ⟨n_zero, hn⟩
  have hle_delta : eps n_zero ≤ delta := le_of_lt (hn n_zero le_rfl)
  refine ⟨n_zero, hle_delta, ?_⟩
  intro QW_f Lambda_f normSq_f hnorm_nn hpair hsob
  have he_nn : 0 ≤ eps n_zero := heps_nn n_zero
  have he_le1 : eps n_zero ≤ 1 := le_trans hle_delta (min_le_left _ _)
  have he_le_rat : eps n_zero ≤ Real.log sigma / (C_zero * lam) :=
    le_trans hle_delta (min_le_right _ _)
  have he_mul_le : eps n_zero * (C_zero * lam) ≤ Real.log sigma :=
    (le_div_iff₀ (mul_pos hCz hlam_pos)).mp he_le_rat
  -- Absorb `eps n_zero * Lambda_f` using `Lambda_f ≤ QW_f + C_zero * lam * normSq_f`:
  have habsorb :
      Real.log sigma * normSq_f ≤ (1 + eps n_zero) * QW_f := by
    have hm1 := mul_le_mul_of_nonneg_left hsob he_nn
    have hm2 := mul_le_mul_of_nonneg_right he_mul_le hnorm_nn
    nlinarith
  have h1_pos : 0 < 1 + eps n_zero := by linarith
  have hfirst : (Real.log sigma / (1 + eps n_zero)) * normSq_f ≤ QW_f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1_pos]
    linarith
  have hsecond : (Real.log sigma / 2) * normSq_f ≤ (Real.log sigma / (1 + eps n_zero)) * normSq_f := by
    refine mul_le_mul_of_nonneg_right ?_ hnorm_nn
    exact div_le_div_of_nonneg_left (le_of_lt hlog_pos) h1_pos (by linarith)
  exact ⟨hfirst, le_trans hsecond hfirst⟩

/-- **Hilbert-Space Schur Complement and Window Monotonicity Bridge (`arXiv:2611.13129v1` Lemma 8.16 & Proposition 8.17)**:
1. In any complex inner product space `H`, if `Q_val = A_v + 2 * Re ⟪b_v, w⟫_ℂ + D_w` with
   `d * ‖w‖ ^ 2 ≤ D_w` (`d > 0`), then `A_v - ‖b_v‖ ^ 2 / d ≤ Q_val`; if moreover `⟪v, w⟫_ℂ = 0`
   and `lam_min * ‖v‖ ^ 2 ≤ A_v - ‖b_v‖ ^ 2 / d`, then `min 0 lam_min * ‖v + w‖ ^ 2 ≤ Q_val`.
2. If the window ground-state infimum `eps_win : ℝ → ℝ` is antitone on `(1, ∞)` and bounded below
   eventually by `-eta(λ)` with `Tendsto eta atTop (𝓝 0)`, then `0 ≤ eps_win λ` for **every** `λ > 1`. -/
theorem hilbert_schur_complement_and_window_monotonicity :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {v w b_v : H} {A_v D_w Q_val d lam_min : ℝ},
      0 < d →
      Q_val = A_v + 2 * (⟪b_v, w⟫_ℂ).re + D_w →
      d * ‖w‖ ^ 2 ≤ D_w →
      (A_v - ‖b_v‖ ^ 2 / d ≤ Q_val ∧
        (⟪v, w⟫_ℂ = 0 → lam_min * ‖v‖ ^ 2 ≤ A_v - ‖b_v‖ ^ 2 / d →
          min 0 lam_min * ‖v + w‖ ^ 2 ≤ Q_val))) ∧
    (∀ {eps_win eta : ℝ → ℝ},
      (∀ {l1 l2 : ℝ}, 1 < l1 → l1 ≤ l2 → eps_win l2 ≤ eps_win l1) →
      Tendsto eta atTop (𝓝 0) →
      (∀ᶠ l in atTop, -eta l ≤ eps_win l) →
      ∀ lam : ℝ, 1 < lam → 0 ≤ eps_win lam) := by
  refine ⟨?_, ?_⟩
  · intro H _ _ v w b_v A_v D_w Q_val d lam_min hd hQ hD
    -- Complete the square: ‖d • w + b_v‖^2 ≥ 0 gives 2 * d * Re⟪b_v, w⟫ + d^2 * ‖w‖^2 + ‖b_v‖^2 ≥ 0
    have hcs : |(⟪b_v, w⟫_ℂ).re| ≤ ‖b_v‖ * ‖w‖ :=
      le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm b_v w)
    have hneg_cs : -(‖b_v‖ * ‖w‖) ≤ (⟪b_v, w⟫_ℂ).re := (abs_le.mp hcs).1
    have hsq_nn : 0 ≤ (d * ‖w‖ - ‖b_v‖) ^ 2 := sq_nonneg _
    have hcomp : -(‖b_v‖ ^ 2 / d) ≤ 2 * (⟪b_v, w⟫_ℂ).re + d * ‖w‖ ^ 2 := by
      rw [← sub_nonneg]
      -- Multiply by d > 0:
      have hpos_prod : 0 ≤ d * ((2 * (⟪b_v, w⟫_ℂ).re + d * ‖w‖ ^ 2) - -(‖b_v‖ ^ 2 / d)) := by
        have hrew : d * ((2 * (⟪b_v, w⟫_ℂ).re + d * ‖w‖ ^ 2) - -(‖b_v‖ ^ 2 / d)) =
            (d * ‖w‖ - ‖b_v‖) ^ 2 + 2 * d * ((⟪b_v, w⟫_ℂ).re + ‖b_v‖ * ‖w‖) := by
          field_simp [ne_of_gt hd]
          ring
        rw [hrew]
        have hterm2 : 0 ≤ 2 * d * ((⟪b_v, w⟫_ℂ).re + ‖b_v‖ * ‖w‖) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
      exact nonneg_of_mul_nonneg_right hpos_prod hd
    have hschur : A_v - ‖b_v‖ ^ 2 / d ≤ Q_val := by linarith
    refine ⟨hschur, ?_⟩
    intro horth hlam
    have hpyth : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v w horth
      linarith
    have hv_le_vw : ‖v‖ ^ 2 ≤ ‖v + w‖ ^ 2 := by
      rw [hpyth]; linarith [sq_nonneg ‖w‖]
    by_cases hlam_nn : 0 ≤ lam_min
    · rw [min_eq_left hlam_nn, zero_mul]
      have h0 : 0 ≤ lam_min * ‖v‖ ^ 2 := mul_nonneg hlam_nn (sq_nonneg _)
      linarith
    · have hlam_neg : lam_min < 0 := lt_of_not_ge hlam_nn
      rw [min_eq_right (le_of_lt hlam_neg)]
      have hrev : lam_min * ‖v + w‖ ^ 2 ≤ lam_min * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonpos_left hv_le_vw (le_of_lt hlam_neg)
      linarith
  · intro eps_win eta hanti heta_zero hev_low lam hlam
    by_contra hneg
    have hlt : eps_win lam < 0 := lt_of_not_ge hneg
    let delta : ℝ := -eps_win lam / 2
    have hdelta_pos : 0 < delta := by dsimp [delta]; linarith
    have hev_eta : ∀ᶠ l in atTop, eta l < delta :=
      (tendsto_order.mp heta_zero).2 delta hdelta_pos
    have hev_both : ∀ᶠ l in atTop, lam ≤ l ∧ -eta l ≤ eps_win l ∧ eta l < delta :=
      (Filter.eventually_ge_atTop lam).and (hev_low.and hev_eta)
    rcases hev_both.exists with ⟨l, hlam_le, hlow_l, heta_lt⟩
    have hmono : eps_win l ≤ eps_win lam := hanti hlam hlam_le
    dsimp [delta] at heta_lt
    linarith

/-! ## Section: Pole-Sector Even/Odd Sign Dichotomy and Two-Sided Volterra Hyperbolic Resolvent -/

/-- **Pole-Sector Even/Odd Sign Dichotomy and Exact Hyperbolic Gram Norms (`arXiv:2611.13129v1` Remark 8.15(d) & §8.6)**:
Let `L : ℝ` (e.g. `L = log λ`) and `R : ℝ → ℝ` be a continuous real log-profile with pole
functionals `M_plus = ∫ y in -L..L, R y * exp(y / 2)` and `M_minus = ∫ y in -L..L, R y * exp(-y / 2)`.
1. **Even Sector (`∀ y, R (-y) = R y`)**: `M_minus = M_plus = ∫ y in -L..L, R y * cosh(y / 2)`, so
   `2 * M_plus * M_minus = 2 * M_plus ^ 2 ≥ 0` (the pole term is **automatically nonnegative** on
   the entire even sector!).
2. **Odd Sector (`∀ y, R (-y) = -R y`)**: `M_minus = -M_plus` and `M_plus = ∫ y in -L..L, R y * sinh(y / 2)`,
   so `2 * M_plus * M_minus = -2 * M_plus ^ 2 ≤ 0` (isolating the pole negativity to a single 1D
   odd hyperbolic mode!).
3. **Exact Hyperbolic Gram Norms**:
   `∫ y in -L..L, (2 * Real.cosh (y / 2)) ^ 2 = 4 * (Real.sinh L + L)` and
   `∫ y in -L..L, (2 * Real.sinh (y / 2)) ^ 2 = 4 * (Real.sinh L - L)`. -/
theorem pole_sector_even_pos_odd_neg_and_gram_norms
    (L : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    let M_plus := ∫ y in -L..L, R y * Real.exp (y / 2)
    let M_minus := ∫ y in -L..L, R y * Real.exp (-y / 2)
    ((∀ y : ℝ, R (-y) = R y) →
      M_minus = M_plus ∧
      M_plus = (∫ y in -L..L, R y * Real.cosh (y / 2)) ∧
      0 ≤ 2 * M_plus * M_minus) ∧
    ((∀ y : ℝ, R (-y) = -R y) →
      M_minus = -M_plus ∧
      M_plus = (∫ y in -L..L, R y * Real.sinh (y / 2)) ∧
      2 * M_plus * M_minus ≤ 0) ∧
    (∫ y in -L..L, (2 * Real.cosh (y / 2)) ^ 2) = 4 * (Real.sinh L + L) ∧
    (∫ y in -L..L, (2 * Real.sinh (y / 2)) ^ 2) = 4 * (Real.sinh L - L) := by
  intro M_plus M_minus
  have hint_pos : IntervalIntegrable (fun y : ℝ => R y * Real.exp (y / 2)) volume (-L) L :=
    (hR.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).intervalIntegrable _ _
  have hint_neg : IntervalIntegrable (fun y : ℝ => R y * Real.exp (-y / 2)) volume (-L) L :=
    (hR.mul (Real.continuous_exp.comp ((continuous_id.neg).div_const 2))).intervalIntegrable _ _
  -- Change of variables y ↦ -y via `intervalIntegral.integral_comp_neg`:
  have hcomp_neg :
      (∫ y in -L..L, R (-y) * Real.exp ((-y) / 2)) = M_plus := by
    have h := intervalIntegral.integral_comp_neg (fun y : ℝ => R y * Real.exp (y / 2)) (a := -L) (b := L)
    simpa [neg_neg] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heven
    have hM_eq : M_minus = M_plus := by
      dsimp [M_minus]
      rw [← hcomp_neg]
      refine intervalIntegral.integral_congr (fun y _ => ?_)
      rw [heven y]
    have hcosh_eq : M_plus = ∫ y in -L..L, R y * Real.cosh (y / 2) := by
      have hfun : (fun y : ℝ => R y * Real.cosh (y / 2)) =
          (fun y : ℝ => (1 / 2 : ℝ) * (R y * Real.exp (y / 2) + R y * Real.exp (-y / 2))) := by
        ext y
        rw [Real.cosh_eq]
        have hn : -(y / 2) = -y / 2 := by ring
        rw [hn]
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hint_pos hint_neg]
      change M_plus = (1 / 2 : ℝ) * (M_plus + M_minus)
      rw [hM_eq]
      ring
    refine ⟨hM_eq, hcosh_eq, ?_⟩
    rw [hM_eq]
    nlinarith [sq_nonneg M_plus]
  · intro hodd
    have hM_eq : M_minus = -M_plus := by
      have hneg_int :
          (∫ y in -L..L, -(R y * Real.exp (-y / 2))) = M_plus := by
        rw [← hcomp_neg]
        refine intervalIntegral.integral_congr (fun y _ => ?_)
        rw [hodd y]
        ring
      rw [intervalIntegral.integral_neg] at hneg_int
      dsimp [M_minus]
      linarith
    have hsinh_eq : M_plus = ∫ y in -L..L, R y * Real.sinh (y / 2) := by
      have hfun : (fun y : ℝ => R y * Real.sinh (y / 2)) =
          (fun y : ℝ => (1 / 2 : ℝ) * (R y * Real.exp (y / 2) - R y * Real.exp (-y / 2))) := by
        ext y
        rw [Real.sinh_eq]
        have hn : -(y / 2) = -y / 2 := by ring
        rw [hn]
        ring
      rw [hfun, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint_pos hint_neg]
      change M_plus = (1 / 2 : ℝ) * (M_plus - M_minus)
      rw [hM_eq]
      ring
    refine ⟨hM_eq, hsinh_eq, ?_⟩
    rw [hM_eq]
    nlinarith [sq_nonneg M_plus]
  · -- Exact Gram integral ∫_{-L}^L (2 cosh(y/2))^2 = 4 (sinh L + L):
    -- Antiderivative of (2 cosh(y/2))^2 = exp y + exp(-y) + 2 is 2 * sinh y + 2 * y!
    let F_ev : ℝ → ℝ := fun y => 2 * Real.sinh y + 2 * y
    have hderiv_ev : ∀ y ∈ Set.uIcc (-L) L,
        HasDerivAt F_ev ((2 * Real.cosh (y / 2)) ^ 2) y := by
      intro y _
      have hd : HasDerivAt F_ev (2 * Real.cosh y + 2 * 1) y :=
        ((Real.hasDerivAt_sinh y).const_mul 2).add ((hasDerivAt_id y).const_mul 2)
      refine hd.congr_deriv ?_
      rw [Real.cosh_eq, Real.cosh_eq]
      have he1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        2 * ((Real.exp y + Real.exp (-y)) / 2) + 2 * 1
          = Real.exp (y / 2) * Real.exp (y / 2) +
              2 * (Real.exp (y / 2) * Real.exp (-(y / 2))) +
              Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
              rw [he1, he2, he3]; ring
        _ = (2 * ((Real.exp (y / 2) + Real.exp (-(y / 2))) / 2)) ^ 2 := by ring
    have hint_ev : IntervalIntegrable (fun y : ℝ => (2 * Real.cosh (y / 2)) ^ 2) volume (-L) L :=
      ((continuous_const.mul (Real.continuous_cosh.comp (continuous_id.div_const 2))).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ev hint_ev]
    dsimp [F_ev]
    rw [Real.sinh_neg]
    ring
  · -- Exact Gram integral ∫_{-L}^L (2 sinh(y/2))^2 = 4 (sinh L - L):
    let F_odd : ℝ → ℝ := fun y => 2 * Real.sinh y - 2 * y
    have hderiv_odd : ∀ y ∈ Set.uIcc (-L) L,
        HasDerivAt F_odd ((2 * Real.sinh (y / 2)) ^ 2) y := by
      intro y _
      have hd : HasDerivAt F_odd (2 * Real.cosh y - 2 * 1) y :=
        ((Real.hasDerivAt_sinh y).const_mul 2).sub ((hasDerivAt_id y).const_mul 2)
      refine hd.congr_deriv ?_
      rw [Real.cosh_eq, Real.sinh_eq]
      have he1 : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(y / 2)) * Real.exp (-(y / 2)) = Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        2 * ((Real.exp y + Real.exp (-y)) / 2) - 2 * 1
          = Real.exp (y / 2) * Real.exp (y / 2) -
              2 * (Real.exp (y / 2) * Real.exp (-(y / 2))) +
              Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
              rw [he1, he2, he3]; ring
        _ = (2 * ((Real.exp (y / 2) - Real.exp (-(y / 2))) / 2)) ^ 2 := by ring
    have hint_odd : IntervalIntegrable (fun y : ℝ => (2 * Real.sinh (y / 2)) ^ 2) volume (-L) L :=
      ((continuous_const.mul (Real.continuous_sinh.comp (continuous_id.div_const 2))).pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_odd hint_odd]
    dsimp [F_odd]
    rw [Real.sinh_neg]
    ring

/-- Hyperbolic pole Volterra operator `(volterraCoshOp κ R)(y) = ∫ s in 0..y, cosh(κ (y - s)) * R s`. -/
noncomputable def volterraCoshOp (kap : ℝ) (R : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, Real.cosh (kap * (y - s)) * R s

/-- Auxiliary hyperbolic Volterra derivative kernel `(volterraSinhOp κ R)(y) = ∫ s in 0..y, sinh(κ (y - s)) * R s`. -/
noncomputable def volterraSinhOp (kap : ℝ) (R : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, Real.sinh (kap * (y - s)) * R s

/-- **Exact Differential-Volterra Resolvent Inverse for the Hyperbolic Pole Kernel `cosh(κ(y - s))`**:
For every `κ ∈ ℝ` and every continuous profile `R : ℝ → ℝ`:
1. `HasDerivAt (volterraCoshOp kap R) (R y + kap * volterraSinhOp kap R y) y` for all `y ∈ ℝ`,
2. `(R y + kap * volterraSinhOp kap R y) - kap ^ 2 * ∫ s in 0..y, volterraCoshOp kap R s = R y`
   for all `y ∈ ℝ` (so the integrodifferential operator `u ↦ u' - κ² ∫_0^· u` is an exact left
   inverse to `volterraCoshOp kap` on `C(ℝ, ℝ)`). -/
theorem volterraCoshOp_hasDerivAt_and_exact_left_inverse
    (kap : ℝ) {R : ℝ → ℝ} (hR : Continuous R) :
    (∀ y : ℝ, HasDerivAt (volterraCoshOp kap R) (R y + kap * volterraSinhOp kap R y) y) ∧
    (∀ y : ℝ,
      (R y + kap * volterraSinhOp kap R y) -
          kap ^ 2 * (∫ s in (0 : ℝ)..y, volterraCoshOp kap R s) =
        R y) := by
  let Ic : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, Real.cosh (kap * s) * R s
  let Is : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, Real.sinh (kap * s) * R s
  have hgc_cont : Continuous (fun s : ℝ => Real.cosh (kap * s) * R s) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul hR
  have hgs_cont : Continuous (fun s : ℝ => Real.sinh (kap * s) * R s) :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hR
  have hIc_deriv : ∀ y : ℝ, HasDerivAt Ic (Real.cosh (kap * y) * R y) y :=
    fun y => intervalIntegral.integral_hasDerivAt_right
      (hgc_cont.intervalIntegrable 0 y)
      (hgc_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hgc_cont.continuousAt
  have hIs_deriv : ∀ y : ℝ, HasDerivAt Is (Real.sinh (kap * y) * R y) y :=
    fun y => intervalIntegral.integral_hasDerivAt_right
      (hgs_cont.intervalIntegrable 0 y)
      (hgs_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hgs_cont.continuousAt
  have hcosh_sub_id : ∀ a b : ℝ,
      Real.cosh (a - b) = Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b := by
    intro a b
    rw [sub_eq_add_neg, Real.cosh_add, Real.cosh_neg, Real.sinh_neg]
    ring
  have hsinh_sub_id : ∀ a b : ℝ,
      Real.sinh (a - b) = Real.sinh a * Real.cosh b - Real.cosh a * Real.sinh b := by
    intro a b
    rw [sub_eq_add_neg, Real.sinh_add, Real.cosh_neg, Real.sinh_neg]
    ring
  -- Express volterraCoshOp and volterraSinhOp via Ic and Is:
  have hvc_eq : volterraCoshOp kap R =
      fun y : ℝ => Real.cosh (kap * y) * Ic y - Real.sinh (kap * y) * Is y := by
    ext y
    unfold volterraCoshOp
    have hfun : (fun s : ℝ => Real.cosh (kap * (y - s)) * R s) =
        (fun s : ℝ =>
          Real.cosh (kap * y) * (Real.cosh (kap * s) * R s) -
            Real.sinh (kap * y) * (Real.sinh (kap * s) * R s)) := by
      ext s
      have hm : kap * (y - s) = kap * y - kap * s := by ring
      rw [hm, hcosh_sub_id]
      ring
    rw [hfun, intervalIntegral.integral_sub
      ((hgc_cont.const_mul _).intervalIntegrable 0 y)
      ((hgs_cont.const_mul _).intervalIntegrable 0 y),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hvs_eq : volterraSinhOp kap R =
      fun y : ℝ => Real.sinh (kap * y) * Ic y - Real.cosh (kap * y) * Is y := by
    ext y
    unfold volterraSinhOp
    have hfun : (fun s : ℝ => Real.sinh (kap * (y - s)) * R s) =
        (fun s : ℝ =>
          Real.sinh (kap * y) * (Real.cosh (kap * s) * R s) -
            Real.cosh (kap * y) * (Real.sinh (kap * s) * R s)) := by
      ext s
      have hm : kap * (y - s) = kap * y - kap * s := by ring
      rw [hm, hsinh_sub_id]
      ring
    rw [hfun, intervalIntegral.integral_sub
      ((hgc_cont.const_mul _).intervalIntegrable 0 y)
      ((hgs_cont.const_mul _).intervalIntegrable 0 y),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcosh_ky : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.cosh (kap * t))
      (Real.sinh (kap * y) * kap) y :=
    fun y => (Real.hasDerivAt_cosh (kap * y)).comp y
      (by simpa [mul_one] using (hasDerivAt_id y).const_mul kap)
  have hsinh_ky : ∀ y : ℝ, HasDerivAt (fun t : ℝ => Real.sinh (kap * t))
      (Real.cosh (kap * y) * kap) y :=
    fun y => (Real.hasDerivAt_sinh (kap * y)).comp y
      (by simpa [mul_one] using (hasDerivAt_id y).const_mul kap)
  have hderiv_vc : ∀ y : ℝ,
      HasDerivAt (volterraCoshOp kap R) (R y + kap * volterraSinhOp kap R y) y := by
    intro y
    rw [hvc_eq, hvs_eq]
    have hd := ((hcosh_ky y).mul (hIc_deriv y)).sub ((hsinh_ky y).mul (hIs_deriv y))
    refine hd.congr_deriv ?_
    have hhyp := Real.cosh_sq_sub_sinh_sq (kap * y)
    linear_combination (R y) * hhyp
  have hvc_cont : Continuous (volterraCoshOp kap R) := by
    rw [continuous_iff_continuousAt]
    exact fun y => (hderiv_vc y).continuousAt
  have hderiv_vs : ∀ y : ℝ,
      HasDerivAt (volterraSinhOp kap R) (kap * volterraCoshOp kap R y) y := by
    intro y
    rw [hvs_eq, hvc_eq]
    have hd := ((hsinh_ky y).mul (hIc_deriv y)).sub ((hcosh_ky y).mul (hIs_deriv y))
    refine hd.congr_deriv ?_
    ring
  refine ⟨hderiv_vc, ?_⟩
  intro y
  -- Let Δ(t) = kap * volterraSinhOp kap R t - kap^2 * ∫ s in 0..t, volterraCoshOp kap R s:
  -- Δ(0) = 0 and Δ'(t) = 0 everywhere, so Δ(y) = 0 by FTC!
  let Delta : ℝ → ℝ := fun t =>
    kap * volterraSinhOp kap R t - kap ^ 2 * (∫ s in (0 : ℝ)..t, volterraCoshOp kap R s)
  have hDelta_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) y, HasDerivAt Delta 0 t := by
    intro t _
    have hint_vc : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, volterraCoshOp kap R s)
        (volterraCoshOp kap R t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hvc_cont.intervalIntegrable 0 t)
        (hvc_cont.stronglyMeasurableAtFilter volume (𝓝 t))
        hvc_cont.continuousAt
    have hd := ((hderiv_vs t).const_mul kap).sub (hint_vc.const_mul (kap ^ 2))
    refine hd.congr_deriv ?_
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hDelta_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hDelta_zero : Delta 0 = 0 := by
    dsimp [Delta, volterraSinhOp]
    simp
  rw [hDelta_zero, sub_zero] at hftc
  have hy_eq : Delta y = 0 := hftc.symm
  dsimp [Delta] at hy_eq
  linarith

end TruthMines.WeilTraceAndSuzukiGauge
