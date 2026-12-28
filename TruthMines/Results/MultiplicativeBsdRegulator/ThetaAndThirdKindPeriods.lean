module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.Coordinates

public import TruthMines.Results.MultiplicativeBsdRegulator.RealTateUniformizationAndHeight
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Complex Eulerian–Eisenstein Series, Analytic Short Tate Cubic, and Complex Tate Group Law

Establishes the complex-analytic Tate series and group-law foundation (`Section 1:
ComplexTateCubicAndGroupLaw`) for short Weierstrass elliptic curves over `ℚ`:

* Complex Eulerian–Lambert summation (`complex_tsum_eulerianRat_eq_tateS`) and the complex
  Eulerian–Eisenstein identities `∑' n, eulerianRat_k(q^(n+1)) = tateS k q` for `k ∈ {1, 3, 5}` on
  `‖q‖ < 1`.
* Complex Taylor expansions of `tateZeta` and `tateShortX`, the complex short Weierstrass cubic
  identity `y_s(u, q)² = x_s(u, q)³ + A_short(q) x_s(u, q) + B_short(q)`, and complex chord and
  tangent addition formulas on `ℂˣ \ q^ℤ`.
* The complex analytic group homomorphism
  `complexTateShortPoint_mul : ℂˣ →* Multiplicative (E_short(q)(ℂ))` with kernel `q^ℤ`.

The scaled holomorphic elliptic parametrization `(XE, YE, ZE)`, symmetric theta doubling, the
theta-ratio canonical height identity
`4 ĥ_E(S) = log ‖Ψ_S(3 z_S) / Ψ_S(2 z_S)‖ + log r_S`
(`four_mul_neronTateHeight_eq_psiTheta_and_rat`), and the punctured-cover rational-coefficient
period polynomial identity for `8 ω₁ ĥ_E(S)` (`eight_mul_omega1_neronTateHeight_period_identity`)
build on this module in `ArchimedeanHeightAndPeriods.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Complex WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology ArithmeticFunction.sigma

open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-! ## Section 1: Complex Eulerian–Eisenstein Identities, Cubic Equation, and Tate Group Law -/

section ComplexTateCubicAndGroupLaw

/-- General complex Eulerian–Lambert summation theorem (`0 ≤ ‖q‖ < 1`, `1 ≤ r`):
if `Q M v` satisfies the Eulerian remainder recurrence for `∑_{m ≥ 1} m^r v^m = E v` with
polynomial growth `‖Q M v‖ ≤ C_Q * (M + 1)^r` on `‖v‖ < 1`, then
`∑' n : ℕ, E (q ^ (n + 1)) = tateS r q`. -/
theorem complex_tsum_eulerianRat_eq_tateS {r : ℕ} (hr : 1 ≤ r) {E : ℂ → ℂ} {Q : ℕ → ℂ → ℂ}
    {C_Q : ℝ} (_hCQ : 0 ≤ C_Q)
    (hQ_norm : ∀ (M : ℕ) {v : ℂ}, ‖v‖ < 1 → ‖Q M v‖ ≤ C_Q * ((M + 1 : ℕ) : ℝ) ^ r)
    (hQ0 : ∀ v : ℂ, E v = v * Q 0 v / (1 - v) ^ (r + 1))
    (hQ_step : ∀ (M : ℕ) (v : ℂ),
      Q M v - v * Q (M + 1) v = (((M + 1 : ℕ) : ℂ) ^ r) * (1 - v) ^ (r + 1))
    {q : ℂ} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, E (q ^ (n + 1))) = tateS r q := by
  have hinner : ∀ {v : ℂ}, ‖v‖ < 1 →
      (∑' c : ℕ+, (c : ℂ) ^ r * v ^ (c : ℕ)) = E v := by
    intro v hv
    have hv1 : (1 : ℂ) - v ≠ 0 := by
      intro h0
      have heq : (1 : ℂ) = v := sub_eq_zero.mp h0
      rw [← heq, norm_one] at hv
      exact lt_irrefl 1 hv
    have hden_ne : ((1 : ℂ) - v) ^ (r + 1) ≠ 0 := pow_ne_zero _ hv1
    have hden_pos : 0 < ‖((1 : ℂ) - v) ^ (r + 1)‖ := norm_pos_iff.mpr hden_ne
    have hQ_id : ∀ M : ℕ,
        (∑ m ∈ Finset.range M, (((m + 1 : ℕ) : ℂ) ^ r) * v ^ (m + 1)) =
          E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1) := by
      intro M
      induction M with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, hQ0 v, sub_self]
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        have hmul : v ^ (M + 1) * (Q M v - v * Q (M + 1) v) =
            ((((M + 1 : ℕ) : ℂ) ^ r) * v ^ (M + 1)) * (1 - v) ^ (r + 1) := by
          rw [hQ_step M v]; ring
        have hdiv : (v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v) / (1 - v) ^ (r + 1) =
            (((M + 1 : ℕ) : ℂ) ^ r) * v ^ (M + 1) := by
          have heq_num : v ^ (M + 1) * Q M v - v ^ (M + 1 + 1) * Q (M + 1) v =
              v ^ (M + 1) * (Q M v - v * Q (M + 1) v) := by rw [pow_succ]; ring
          rw [heq_num, hmul, mul_div_cancel_right₀ _ hden_ne]
        rw [sub_div] at hdiv
        linear_combination -hdiv
    have hhas : HasSum (fun m : ℕ ↦ (((m + 1 : ℕ) : ℂ) ^ r) * v ^ (m + 1)) (E v) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm]
      · have hlim_rem : Tendsto (fun M : ℕ ↦ v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1))
            atTop (𝓝 0) := by
          have hs_pow : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ r * v ^ n‖) :=
            summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) r hv
          have ht_pow : Tendsto
              (fun M : ℕ ↦ (C_Q / ‖((1 : ℂ) - v) ^ (r + 1)‖) *
                (((M + 1 : ℕ) : ℝ) ^ r * ‖v‖ ^ (M + 1))) atTop (𝓝 0) := by
            have ht1 := (hs_pow.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul
              (C_Q / ‖((1 : ℂ) - v) ^ (r + 1)‖)
            simpa only [Function.comp_def, mul_zero, norm_mul, norm_pow, Complex.norm_natCast]
              using ht1
          refine squeeze_zero_norm (fun M ↦ ?_) ht_pow
          rw [norm_div, norm_mul, norm_pow]
          calc ‖v‖ ^ (M + 1) * ‖Q M v‖ / ‖(1 - v) ^ (r + 1)‖
              ≤ ‖v‖ ^ (M + 1) * (C_Q * ((M + 1 : ℕ) : ℝ) ^ r) / ‖(1 - v) ^ (r + 1)‖ := by
                gcongr; exact hQ_norm M hv
            _ = (C_Q / ‖((1 : ℂ) - v) ^ (r + 1)‖) *
                (((M + 1 : ℕ) : ℝ) ^ r * ‖v‖ ^ (M + 1)) := by ring
        have hlim : Tendsto (fun M : ℕ ↦ E v - v ^ (M + 1) * Q M v / (1 - v) ^ (r + 1))
            atTop (𝓝 (E v)) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := E v)).sub hlim_rem
        exact hlim.congr fun M ↦ (hQ_id M).symm
      · have hs_pow : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ r * v ^ n‖) :=
          summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℂ) r hv
        exact (summable_nat_add_iff 1).mpr hs_pow
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hcongr : (fun m : ℕ ↦ ((Equiv.pnatEquivNat.symm m : ℕ+) : ℂ) ^ r *
        v ^ ((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ)) =
        (fun m : ℕ ↦ (((m + 1 : ℕ) : ℂ) ^ r) * v ^ (m + 1)) := by
      funext m
      have hm : ((Equiv.pnatEquivNat.symm m : ℕ+) : ℕ) = m + 1 := Nat.succ_eq_add_one m
      rw [hm]
    rw [hcongr, hhas.tsum_eq]
  rw [complex_tateS_eq_tsum_sigma hq1 hr, ← tsum_prod_pow_eq_tsum_sigma r hq1,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hqn : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by omega)
  rw [← hinner hqn]
  refine tsum_congr fun c ↦ ?_
  congr 1
  have hd : ((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) = n + 1 := Nat.succ_eq_add_one n
  change (q ^ (n + 1)) ^ (c : ℕ) = _
  rw [← pow_mul, ← hd]

private theorem complex_norm_intCast_mul_pow_le {c : ℤ} {v : ℂ} (hv : ‖v‖ < 1) (k : ℕ) :
    ‖(c : ℂ) * v ^ k‖ ≤ |(c : ℝ)| := by
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg v) hv.le)

theorem complex_tsum_eulerianRat1_eq_tateS1 {q : ℂ} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat1 (q ^ (n + 1))) = tateS 1 q := by
  refine complex_tsum_eulerianRat_eq_tateS (by norm_num) (C_Q := 2) (by norm_num)
    (Q := eulerianRemPoly1) (fun M {v} hv ↦ ?_)
    (fun v ↦ by unfold eulerianRat1 eulerianRemPoly1; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly1; push_cast; ring) hq1
  have hid : eulerianRemPoly1 M v = (((-(M : ℤ)) : ℤ) : ℂ) * v + (((M : ℤ) + 1 : ℤ) : ℂ) := by
    unfold eulerianRemPoly1; push_cast; ring
  rw [hid]
  set c₁ : ℤ := -(M : ℤ)
  set c₀ : ℤ := (M : ℤ) + 1
  have h1 : ‖(c₁ : ℂ) * v‖ ≤ |(c₁ : ℝ)| := by
    simpa only [pow_one] using complex_norm_intCast_mul_pow_le (c := c₁) hv 1
  have h2 : ‖(c₀ : ℂ)‖ = |(c₀ : ℝ)| := Complex.norm_intCast c₀
  have hb1 : |(c₁ : ℝ)| ≤ ((M + 1 : ℕ) : ℝ) ^ 1 := by
    dsimp [c₁]; push_cast
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]
    linarith
  have hb0 : |(c₀ : ℝ)| ≤ ((M + 1 : ℕ) : ℝ) ^ 1 := by
    dsimp [c₀]; push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith
  linarith [norm_add_le ((c₁ : ℂ) * v) (c₀ : ℂ)]

theorem complex_tsum_eulerianRat3_eq_tateS3 {q : ℂ} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q := by
  refine complex_tsum_eulerianRat_eq_tateS (by norm_num) (C_Q := 40) (by norm_num)
    (Q := eulerianRemPoly3) (fun M {v} hv ↦ ?_)
    (fun v ↦ by unfold eulerianRat3 eulerianRemPoly3; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly3; dsimp only; push_cast; ring) hq1
  set m : ℤ := (M : ℤ)
  set c₃ : ℤ := -m ^ 3
  set c₂ : ℤ := 3 * m ^ 3 + 3 * m ^ 2 - 3 * m + 1
  set c₁ : ℤ := -3 * m ^ 3 - 6 * m ^ 2 + 4
  set c₀ : ℤ := m ^ 3 + 3 * m ^ 2 + 3 * m + 1
  have hid : eulerianRemPoly3 M v =
      (c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2 + (c₁ : ℂ) * v + (c₀ : ℂ) := by
    unfold eulerianRemPoly3; dsimp only [c₃, c₂, c₁, c₀, m]
  rw [hid]
  have ht3 : ‖(c₃ : ℂ) * v ^ 3‖ ≤ |(c₃ : ℝ)| := complex_norm_intCast_mul_pow_le hv 3
  have ht2 : ‖(c₂ : ℂ) * v ^ 2‖ ≤ |(c₂ : ℝ)| := complex_norm_intCast_mul_pow_le hv 2
  have ht1 : ‖(c₁ : ℂ) * v‖ ≤ |(c₁ : ℝ)| := by
    simpa only [pow_one] using complex_norm_intCast_mul_pow_le (c := c₁) hv 1
  have ht0 : ‖(c₀ : ℂ)‖ = |(c₀ : ℝ)| := Complex.norm_intCast c₀
  set mR : ℝ := (M : ℝ)
  have hm0 : 0 ≤ mR := Nat.cast_nonneg M
  have hp3 : 0 ≤ (mR + 1) ^ 3 := by positivity
  have hcast : ((M + 1 : ℕ) : ℝ) = mR + 1 := by push_cast; rfl
  have hb3 : |(c₃ : ℝ)| ≤ (mR + 1) ^ 3 := by
    dsimp [c₃, m, mR]; push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith
  have hb2 : |(c₂ : ℝ)| ≤ 10 * (mR + 1) ^ 3 := by
    dsimp [c₂, m, mR]; push_cast
    rw [abs_le]; constructor <;> nlinarith
  have hb1 : |(c₁ : ℝ)| ≤ 13 * (mR + 1) ^ 3 := by
    dsimp [c₁, m, mR]; push_cast
    rw [abs_le]; constructor <;> nlinarith
  have hb0 : |(c₀ : ℝ)| ≤ (mR + 1) ^ 3 := by
    dsimp [c₀, m, mR]; push_cast
    rw [abs_of_nonneg (by positivity)]; nlinarith
  rw [hcast]
  linarith [norm_add_le ((c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2 + (c₁ : ℂ) * v) (c₀ : ℂ),
    norm_add_le ((c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2) ((c₁ : ℂ) * v),
    norm_add_le ((c₃ : ℂ) * v ^ 3) ((c₂ : ℂ) * v ^ 2)]

theorem complex_tsum_eulerianRat5_eq_tateS5 {q : ℂ} (hq1 : ‖q‖ < 1) :
    (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q := by
  refine complex_tsum_eulerianRat_eq_tateS (by norm_num) (C_Q := 500) (by norm_num)
    (Q := eulerianRemPoly5) (fun M {v} hv ↦ ?_)
    (fun v ↦ by unfold eulerianRat5 eulerianRemPoly5; dsimp only; push_cast; congr 1; ring)
    (fun M v ↦ by unfold eulerianRemPoly5; dsimp only; push_cast; ring) hq1
  set m : ℤ := (M : ℤ)
  set c₅ : ℤ := -m ^ 5
  set c₄ : ℤ := 5 * m ^ 5 + 5 * m ^ 4 - 10 * m ^ 3 + 10 * m ^ 2 - 5 * m + 1
  set c₃ : ℤ := -10 * m ^ 5 - 20 * m ^ 4 + 20 * m ^ 3 + 20 * m ^ 2 - 50 * m + 26
  set c₂ : ℤ := 10 * m ^ 5 + 30 * m ^ 4 - 60 * m ^ 2 + 66
  set c₁ : ℤ := -5 * m ^ 5 - 20 * m ^ 4 - 20 * m ^ 3 + 20 * m ^ 2 + 50 * m + 26
  set c₀ : ℤ := m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1
  have hid : eulerianRemPoly5 M v =
      (c₅ : ℂ) * v ^ 5 + (c₄ : ℂ) * v ^ 4 + (c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2 +
        (c₁ : ℂ) * v + (c₀ : ℂ) := by
    unfold eulerianRemPoly5; dsimp only [c₅, c₄, c₃, c₂, c₁, c₀, m]
  rw [hid]
  have ht5 : ‖(c₅ : ℂ) * v ^ 5‖ ≤ |(c₅ : ℝ)| := complex_norm_intCast_mul_pow_le hv 5
  have ht4 : ‖(c₄ : ℂ) * v ^ 4‖ ≤ |(c₄ : ℝ)| := complex_norm_intCast_mul_pow_le hv 4
  have ht3 : ‖(c₃ : ℂ) * v ^ 3‖ ≤ |(c₃ : ℝ)| := complex_norm_intCast_mul_pow_le hv 3
  have ht2 : ‖(c₂ : ℂ) * v ^ 2‖ ≤ |(c₂ : ℝ)| := complex_norm_intCast_mul_pow_le hv 2
  have ht1 : ‖(c₁ : ℂ) * v‖ ≤ |(c₁ : ℝ)| := by
    simpa only [pow_one] using complex_norm_intCast_mul_pow_le (c := c₁) hv 1
  have ht0 : ‖(c₀ : ℂ)‖ = |(c₀ : ℝ)| := Complex.norm_intCast c₀
  set mR : ℝ := (M : ℝ)
  have hm0 : 0 ≤ mR := Nat.cast_nonneg M
  have hm2 : 0 ≤ mR ^ 2 := sq_nonneg mR
  have hm3 : 0 ≤ mR ^ 3 := pow_nonneg hm0 3
  have hm4 : 0 ≤ mR ^ 4 := pow_nonneg hm0 4
  have hm5 : 0 ≤ mR ^ 5 := pow_nonneg hm0 5
  have hp5 : (mR + 1) ^ 5 = mR ^ 5 + 5 * mR ^ 4 + 10 * mR ^ 3 + 10 * mR ^ 2 + 5 * mR + 1 := by ring
  have hcast : ((M + 1 : ℕ) : ℝ) = mR + 1 := by push_cast; rfl
  have hb5 : |(c₅ : ℝ)| ≤ (mR + 1) ^ 5 := by
    dsimp [c₅, m, mR]; push_cast; rw [abs_neg, abs_of_nonneg hm5]; linarith
  have hb4 : |(c₄ : ℝ)| ≤ 30 * (mR + 1) ^ 5 := by
    dsimp [c₄, m, mR]; push_cast; rw [abs_le]; constructor <;> linarith
  have hb3 : |(c₃ : ℝ)| ≤ 100 * (mR + 1) ^ 5 := by
    dsimp [c₃, m, mR]; push_cast; rw [abs_le]; constructor <;> linarith
  have hb2 : |(c₂ : ℝ)| ≤ 100 * (mR + 1) ^ 5 := by
    dsimp [c₂, m, mR]; push_cast; rw [abs_le]; constructor <;> linarith
  have hb1 : |(c₁ : ℝ)| ≤ 100 * (mR + 1) ^ 5 := by
    dsimp [c₁, m, mR]; push_cast; rw [abs_le]; constructor <;> linarith
  have hb0 : |(c₀ : ℝ)| ≤ (mR + 1) ^ 5 := by
    dsimp [c₀, m, mR]; push_cast; rw [abs_of_nonneg (by linarith)]; linarith
  rw [hcast]
  linarith [norm_add_le
      ((c₅ : ℂ) * v ^ 5 + (c₄ : ℂ) * v ^ 4 + (c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2 + (c₁ : ℂ) * v)
      (c₀ : ℂ),
    norm_add_le ((c₅ : ℂ) * v ^ 5 + (c₄ : ℂ) * v ^ 4 + (c₃ : ℂ) * v ^ 3 + (c₂ : ℂ) * v ^ 2)
      ((c₁ : ℂ) * v),
    norm_add_le ((c₅ : ℂ) * v ^ 5 + (c₄ : ℂ) * v ^ 4 + (c₃ : ℂ) * v ^ 3) ((c₂ : ℂ) * v ^ 2),
    norm_add_le ((c₅ : ℂ) * v ^ 5 + (c₄ : ℂ) * v ^ 4) ((c₃ : ℂ) * v ^ 3),
    norm_add_le ((c₅ : ℂ) * v ^ 5) ((c₄ : ℂ) * v ^ 4)]

theorem complex_norm_tateLiePos_le {w : ℂ} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖tateLiePos k w‖ ≤ 2 * ‖w‖ * B ^ k := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hw1 : ‖w + 1‖ ≤ 2 * B := by
    have ha := norm_add_le w 1
    rw [norm_one] at ha; linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold tateLiePos
  rw [pow_succ', mul_assoc, norm_mul, norm_mul, norm_pow]
  calc ‖w‖ * (‖w‖ ^ m * ‖w + 1‖)
      ≤ ‖w‖ * (B ^ m * (2 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hw m) hw1 (norm_nonneg _)
            (pow_nonneg hB0 m))
          (norm_nonneg w)
    _ = 2 * ‖w‖ * B ^ (m + 1) := by rw [pow_succ]; ring

theorem complex_norm_tateLieNeg_le {w : ℂ} {B : ℝ} (hB1 : 1 ≤ B) (hw : ‖w‖ ≤ B) (k : ℕ) :
    ‖tateLieNeg k w‖ ≤ ‖w‖ * (2 * B) ^ k := by
  have hw1 : ‖w + 1‖ ≤ 2 * B := by
    have ha := norm_add_le w 1
    rw [norm_one] at ha; linarith
  unfold tateLieNeg
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw1 k) (norm_nonneg w)

theorem complex_summable_tateLiePos_shift {q : ℂ} (hq1 : ‖q‖ < 1) (u : ℂ)
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ ↦ tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))) := by
  obtain ⟨C, hC1, hb⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ (2 * C * C ^ k) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    fun n ↦ ?_
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C * ‖q‖ ^ (n + 1) := hb (n + 1) (by omega)
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLiePos k (tateZetaKernel (q ^ (n + 1) * u))‖
      ≤ 2 * ‖tateZetaKernel (q ^ (n + 1) * u)‖ * C ^ k :=
        complex_norm_tateLiePos_le hC1 hwnC k hk
    _ ≤ 2 * (C * ‖q‖ ^ (n + 1)) * C ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwn (by norm_num))
          (pow_nonneg (zero_le_one.trans hC1) k)
    _ = (2 * C * C ^ k) * ‖q‖ ^ (n + 1) := by ring

theorem complex_summable_tateLieNeg_shift {q : ℂ} (hq1 : ‖q‖ < 1) (u : ℂ) (k : ℕ) :
    Summable (fun n : ℕ ↦ tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))) := by
  obtain ⟨C, hC1, hb⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦ (C * (2 * C) ^ k) * ‖q‖ ^ (n + 1))
    (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _)
    fun n ↦ ?_
  have hwn : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C * ‖q‖ ^ (n + 1) := hb (n + 1) (by omega)
  have hwnC : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C :=
    hwn.trans (mul_le_of_le_one_right (zero_le_one.trans hC1)
      (pow_le_one₀ (norm_nonneg q) hq1.le))
  calc ‖tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹))‖
      ≤ ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ * (2 * C) ^ k :=
        complex_norm_tateLieNeg_le hC1 hwnC k
    _ ≤ (C * ‖q‖ ^ (n + 1)) * (2 * C) ^ k :=
        mul_le_mul_of_nonneg_right hwn (pow_nonneg (by linarith) k)
    _ = (C * (2 * C) ^ k) * ‖q‖ ^ (n + 1) := by ring

theorem complex_tateShortB_eq {q : ℂ} (hq1 : ‖q‖ < 1) :
    tateShortB q = -7 * tateS 5 q / 12 + 1 / 864 := by
  have h12 := complex_twelve_mul_tateA6_eq hq1
  have h4 := tateA4_eq_neg_five_mul_tateS q
  unfold tateShortB
  linear_combination (1 / 12 : ℂ) * h12 - (1 / 12 : ℂ) * h4

theorem complex_shortTateCurve_isElliptic {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hpi_ne : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set τ_c : ℂ := Complex.log q / (2 * Real.pi * I)
  have hmul_τ : 2 * Real.pi * I * τ_c = Complex.log q := mul_div_cancel₀ _ hpi_ne
  have hlog_re : (Complex.log q).re < 0 := by
    rw [Complex.log_re]; exact Real.log_neg hq0 hq1
  have hmul_re : (2 * Real.pi * I * τ_c).re = -2 * Real.pi * τ_c.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hτ_im : 0 < τ_c.im := by
    have h1 : -2 * Real.pi * τ_c.im < 0 := by rwa [← hmul_re, hmul_τ]
    nlinarith [Real.pi_pos]
  let τ : UpperHalfPlane := ⟨τ_c, hτ_im⟩
  have hcexp : cexp (2 * Real.pi * I * τ) = q := by
    change cexp (2 * Real.pi * I * τ_c) = q
    rw [hmul_τ, Complex.exp_log hq_ne0]
  have hA := (E4_eq_tateE4_and_tateShortA τ).2
  have hB := (E6_eq_tateE6_and_tateShortB τ).2
  rw [hcexp] at hA hB
  have hΔ_eq : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ =
      ModularForm.discriminant τ := by
    rw [shortWeierstrassCurve_Δ, hA, hB, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ]
    ring
  exact ⟨by rw [hΔ_eq]; exact (ModularForm.discriminant_ne_zero τ).isUnit⟩

/-- Openness of `ℂˣ \ q^ℤ` under multiplicative `(1 + T)`-perturbations (`‖T‖ ≤ η`). -/
theorem complex_exists_mul_one_add_not_pow {u q : ℂ} (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ η > (0 : ℝ), ∀ {T : ℂ}, ‖T‖ ≤ η → ∀ m : ℤ, q ^ m * (u * (1 + T)) ≠ 1 := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨C₂, hC₂, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 _).trans (le_max_right _ _))
  refine ⟨1 / (2 * (B + 1)), by positivity, fun {T} hT m hm ↦ ?_⟩
  rcases m with k | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
    have hqk_ne : (1 : ℂ) - q ^ k * u ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
    have hw_le : ‖tateZetaKernel (q ^ k * u)‖ ≤ B := by
      cases k with
      | zero =>
        simpa only [pow_zero, one_mul] using
          (le_max_right 1 ‖tateZetaKernel u‖).trans (le_max_right _ _)
      | succ n =>
        have hbn := hb₁ (n + 1) (by omega)
        have hleC₁ : ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ C₁ :=
          hbn.trans (mul_le_of_le_one_right (zero_le_one.trans hC₁)
            (pow_le_one₀ (norm_nonneg q) hq1.le))
        exact hleC₁.trans ((le_max_left C₁ C₂).trans (le_max_left _ _))
    have hrel : (1 : ℂ) - tateZetaKernel (q ^ k * u) * T =
        (1 - q ^ k * (u * (1 + T))) / (1 - q ^ k * u) := by
      unfold tateZetaKernel
      rw [div_mul_eq_mul_div, one_sub_div hqk_ne]
      congr 1; ring
    have hlt : ‖tateZetaKernel (q ^ k * u) * T‖ < 1 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ k * u)‖ * ‖T‖
          ≤ B * (1 / (2 * (B + 1))) := mul_le_mul hw_le hT (norm_nonneg T) hB_pos.le
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have hne0 : (1 : ℂ) - tateZetaKernel (q ^ k * u) * T ≠ 0 := by
      intro h0
      have hrev := norm_sub_norm_le (1 : ℂ) (tateZetaKernel (q ^ k * u) * T)
      rw [h0, norm_zero, norm_one] at hrev; linarith
    apply hne0; rw [hrel, hm, sub_self, zero_div]
  · rw [zpow_negSucc] at hm
    have hqn_inv_ne : (1 : ℂ) - q ^ (n + 1) * u⁻¹ ≠ 0 := by
      intro h0
      apply hu_not_pow (Int.negSucc n)
      have h1 : q ^ (n + 1) = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp h0).symm
      rw [zpow_negSucc, h1, inv_mul_cancel₀ hu0]
    have hw_le : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := by
      have hbn := hb₂ (n + 1) (by omega)
      have hleC₂ : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ C₂ :=
        hbn.trans (mul_le_of_le_one_right (zero_le_one.trans hC₂)
          (pow_le_one₀ (norm_nonneg q) hq1.le))
      exact hleC₂.trans ((le_max_right C₁ C₂).trans (le_max_left _ _))
    have h1pT_eq : (1 : ℂ) + T = q ^ (n + 1) * u⁻¹ := by
      have hqn_ne : q ^ (n + 1) ≠ 0 := fun h0 ↦ by
        rw [h0, inv_zero, zero_mul] at hm; exact zero_ne_one hm
      apply mul_left_cancel₀ hu0
      apply mul_left_cancel₀ (inv_ne_zero hqn_ne)
      calc (q ^ (n + 1))⁻¹ * (u * (1 + T))
          = 1 := hm
        _ = ((q ^ (n + 1))⁻¹ * q ^ (n + 1)) * (u * u⁻¹) := by
            rw [inv_mul_cancel₀ hqn_ne, mul_inv_cancel₀ hu0, one_mul]
        _ = (q ^ (n + 1))⁻¹ * (u * (q ^ (n + 1) * u⁻¹)) := by ring
    have hrel : (1 : ℂ) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T =
        ((1 + T) - q ^ (n + 1) * u⁻¹) / (1 - q ^ (n + 1) * u⁻¹) := by
      unfold tateZetaKernel
      rw [add_mul, one_mul, div_mul_eq_mul_div, div_add' _ _ _ hqn_inv_ne,
        add_div' _ _ _ hqn_inv_ne]
      congr 1; ring
    have hlt : ‖(tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T‖ < 1 := by
      rw [norm_mul]
      have hw1 : ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ ≤ B + 1 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      calc ‖tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1‖ * ‖T‖
          ≤ (B + 1) * (1 / (2 * (B + 1))) := mul_le_mul hw1 hT (norm_nonneg T) (by positivity)
        _ = 1 / 2 := by field_simp [show B + 1 ≠ 0 by positivity]
        _ < 1 := by norm_num
    have hne0 : (1 : ℂ) + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T ≠ 0 := by
      intro h0
      have hrev := norm_sub_norm_le (1 : ℂ) (-((tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * T))
      rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev; linarith
    apply hne0; rw [hrel, h1pT_eq, sub_self, zero_div]

set_option maxHeartbeats 800000 in
/-- Uniform degree-5 / degree-4 Taylor approximation of `tateZeta (u * (1 + t)) q` and
`tateShortX (u * (1 + t)) q` over `ℂ` around `t = 0`. -/
theorem complex_tateZeta_and_tateShortX_mul_one_add_approx {u q : ℂ}
    (hq1 : ‖q‖ < 1) (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    ∃ (δ M : ℝ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < M ∧
      ∀ {t : ℂ}, ‖t‖ ≤ δ →
        ‖tateZeta (u * (1 + t)) q -
            (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 +
              tateC 3 u q * t ^ 3 + tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5)‖ ≤
          M * ‖t‖ ^ 6 ∧
        ‖tateShortX (u * (1 + t)) q -
            (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 +
              tateD 3 u q * t ^ 3 + tateD 4 u q * t ^ 4)‖ ≤
          M * ‖t‖ ^ 5 := by
  obtain ⟨C₁, hC₁, hb₁⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u) hq1
  obtain ⟨C₂, hC₂, hb₂⟩ := complex_eventually_norm_tateZetaKernel_shift_le (w := u⁻¹) hq1
  let B : ℝ := max (max C₁ C₂) (max 1 ‖tateZetaKernel u‖)
  have hB1 : 1 ≤ B := (le_max_left 1 _).trans (le_max_right _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let δ : ℝ := 1 / (4 * (B + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_half : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  let S_q : ℝ := (1 - ‖q‖)⁻¹
  have hSq_pos : 0 < S_q := inv_pos.mpr (sub_pos.mpr hq1)
  let M : ℝ := 4000 * (B + 1) ^ 9 * (1 + S_q)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨δ, M, hδ_pos, hδ_half, hM_pos, fun {t} ht_δ ↦ ?_⟩
  have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ_half
  have h1pt_ne0 : (1 : ℂ) + t ≠ 0 := by
    intro h0
    have hrev := norm_sub_norm_le (1 : ℂ) (-t)
    rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev; linarith
  have hpos_ne : ∀ k : ℕ, (1 : ℂ) - q ^ k * u ≠ 0 := fun k ↦
    sub_ne_zero.mpr (Ne.symm (by simpa only [zpow_natCast] using hu_not_pow k))
  have hneg_ne : ∀ n : ℕ, (1 : ℂ) - q ^ (n + 1) * u⁻¹ ≠ 0 := fun n h0 ↦ by
    apply hu_not_pow (Int.negSucc n)
    have h1 : q ^ (n + 1) = u := (mul_inv_eq_one₀ hu0).mp (sub_eq_zero.mp h0).symm
    rw [zpow_negSucc, h1, inv_mul_cancel₀ hu0]
  have hwu_B : ‖tateZetaKernel u‖ ≤ B :=
    (le_max_right 1 ‖tateZetaKernel u‖).trans (le_max_right _ _)
  have hwn_q : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ B * ‖q‖ ^ (n + 1) := fun n ↦
    (hb₁ (n + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ _))
        (pow_nonneg (norm_nonneg q) _))
  have hwn'_q : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B * ‖q‖ ^ (n + 1) := fun n ↦
    (hb₂ (n + 1) (by omega)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ _))
        (pow_nonneg (norm_nonneg q) _))
  have hwn_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u)‖ ≤ B := fun n ↦
    (hwn_q n).trans (mul_le_of_le_one_right hB_pos.le (pow_le_one₀ (norm_nonneg q) hq1.le))
  have hwn'_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1) * u⁻¹)‖ ≤ B := fun n ↦
    (hwn'_q n).trans (mul_le_of_le_one_right hB_pos.le (pow_le_one₀ (norm_nonneg q) hq1.le))
  have hw_denom : ∀ {w : ℂ}, ‖w‖ ≤ B →
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w * t‖ ∧ (1 : ℂ) - w * t ≠ 0 ∧
      (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (w + 1) * t‖ ∧ (1 : ℂ) + (w + 1) * t ≠ 0 := by
    intro w hwB
    have hwt : ‖w * t‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc ‖w‖ * ‖t‖ ≤ B * (1 / (4 * (B + 1))) := mul_le_mul hwB ht_δ (norm_nonneg t) hB_pos.le
        _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hw1t : ‖(w + 1) * t‖ ≤ 1 / 4 := by
      rw [norm_mul]
      have hw1 : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
      calc ‖w + 1‖ * ‖t‖ ≤ (B + 1) * (1 / (4 * (B + 1))) :=
            mul_le_mul hw1 ht_δ (norm_nonneg t) (by positivity)
        _ = 1 / 4 := by field_simp [show B + 1 ≠ 0 by positivity]
    have hd1 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - w * t‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (w * t)
      rw [norm_one] at hrev; linarith
    have hd2 : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (w + 1) * t‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) (-((w + 1) * t))
      rw [sub_neg_eq_add, norm_one, norm_neg] at hrev; linarith
    exact ⟨hd1, fun h0 ↦ by rw [h0, norm_zero] at hd1; linarith,
      hd2, fun h0 ↦ by rw [h0, norm_zero] at hd2; linarith⟩
  have hremZ_pos : ∀ {w : ℂ}, ‖w‖ ≤ B →
      ‖t ^ 6 * w ^ 6 * (w + 1) / (1 - w * t)‖ ≤ 2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨hd1, _, _, _⟩ := hw_denom hwB
    have hw1 : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
    have hwB1 : ‖w‖ ≤ B + 1 := by linarith
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, div_le_iff₀ (by linarith)]
    have hnum : ‖w‖ ^ 6 * ‖w + 1‖ ≤ (B + 1) ^ 6 * ‖w‖ := by
      calc ‖w‖ ^ 6 * ‖w + 1‖ = ‖w‖ * (‖w‖ ^ 5 * ‖w + 1‖) := by ring
        _ ≤ ‖w‖ * ((B + 1) ^ 5 * (B + 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB1 5) hw1
              (norm_nonneg _) (by positivity))
            (norm_nonneg w)
        _ = (B + 1) ^ 6 * ‖w‖ := by ring
    calc ‖t‖ ^ 6 * ‖w‖ ^ 6 * ‖w + 1‖
        = (‖w‖ ^ 6 * ‖w + 1‖) * ‖t‖ ^ 6 := by ring
      _ ≤ ((B + 1) ^ 6 * ‖w‖) * ‖t‖ ^ 6 :=
          mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg t) 6)
      _ = (2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6) * (1 / 2) := by ring
      _ ≤ (2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6) * ‖(1 : ℂ) - w * t‖ :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
  have hremZ_neg : ∀ {w : ℂ}, ‖w‖ ≤ B →
      ‖-t ^ 6 * w * (w + 1) ^ 6 / (1 + (w + 1) * t)‖ ≤ 2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6 := by
    intro w hwB
    obtain ⟨_, _, hd2, _⟩ := hw_denom hwB
    have hw1 : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
    rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow, div_le_iff₀ (by linarith)]
    have h6 : ‖w + 1‖ ^ 6 ≤ (B + 1) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hw1 6
    calc ‖t‖ ^ 6 * ‖w‖ * ‖w + 1‖ ^ 6
        ≤ ‖t‖ ^ 6 * ‖w‖ * (B + 1) ^ 6 := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = (2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6) * (1 / 2) := by ring
      _ ≤ (2 * (B + 1) ^ 6 * ‖w‖ * ‖t‖ ^ 6) * ‖(1 : ℂ) + (w + 1) * t‖ :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
  have hremX_pos : ∀ {w : ℂ}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w ^ 5 * (w + 1) * (5 * t * w ^ 2 + 4 * t * w - 6 * w - 5) / (1 - w * t) ^ 2‖ ≤
        100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨hd1, _, _, _⟩ := hw_denom hwB
    have hd1_sq : (1 / 4 : ℝ) ≤ ‖((1 : ℂ) - w * t) ^ 2‖ := by
      rw [norm_pow]; nlinarith
    have hw1 : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
    have hwB1 : ‖w‖ ≤ B + 1 := by linarith
    have hpoly : ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤ 25 * (B + 1) ^ 2 := by
      have ha1 := norm_sub_le ((5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w) 5
      have ha2 := norm_sub_le ((5 : ℂ) * t * w ^ 2 + 4 * t * w) (6 * w)
      have ha3 := norm_add_le ((5 : ℂ) * t * w ^ 2) (4 * t * w)
      have hm1 : ‖(5 : ℂ) * t * w ^ 2‖ ≤ 5 * (B + 1) ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        calc (5 : ℝ) * ‖t‖ * ‖w‖ ^ 2 ≤ 5 * 1 * (B + 1) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                (pow_le_pow_left₀ (norm_nonneg w) hwB1 2) (by positivity) (by norm_num)
          _ = 5 * (B + 1) ^ 2 := by ring
      have hm2 : ‖(4 : ℂ) * t * w‖ ≤ 4 * (B + 1) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc (4 : ℝ) * ‖t‖ * ‖w‖ ≤ 4 * 1 * (B + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                hwB1 (norm_nonneg w) (by norm_num)
          _ = 4 * (B + 1) := by ring
      have hm3 : ‖(6 : ℂ) * w‖ ≤ 6 * (B + 1) := by
        rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left hwB1 (by norm_num)
      have hm4 : ‖(5 : ℂ)‖ = 5 := by norm_num
      nlinarith
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have hnum : ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖ ≤
        25 * (B + 1) ^ 7 * ‖w‖ := by
      calc ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖
          = ‖w‖ * ((‖w‖ ^ 4 * ‖w + 1‖) * ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖) := by ring
        _ ≤ ‖w‖ * (((B + 1) ^ 4 * (B + 1)) * (25 * (B + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul
                (mul_le_mul (pow_le_pow_left₀ (norm_nonneg w) hwB1 4) hw1 (norm_nonneg _)
                  (by positivity))
                hpoly (norm_nonneg _) (by positivity))
              (norm_nonneg w)
        _ ≤ 25 * (B + 1) ^ 7 * ‖w‖ := by nlinarith
    have hnum8 : 25 * (B + 1) ^ 7 * ‖w‖ ≤ 25 * (B + 1) ^ 8 * ‖w‖ := by
      have h78 : (B + 1) ^ 7 ≤ (B + 1) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith [norm_nonneg w]
    calc ‖t‖ ^ 5 * ‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖
        = (‖w‖ ^ 5 * ‖w + 1‖ * ‖(5 : ℂ) * t * w ^ 2 + 4 * t * w - 6 * w - 5‖) * ‖t‖ ^ 5 := by ring
      _ ≤ (25 * (B + 1) ^ 8 * ‖w‖) * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right (hnum.trans hnum8) (pow_nonneg (norm_nonneg t) 5)
      _ = (100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5) * (1 / 4) := by ring
      _ ≤ (100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5) * ‖((1 : ℂ) - w * t) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hd1_sq (by positivity)
  have hremX_neg : ∀ {w : ℂ}, ‖w‖ ≤ B →
      ‖-t ^ 5 * w * (w + 1) ^ 5 * (5 * t * w ^ 2 + 6 * t * w + t + 6 * w + 1) /
          (1 + (w + 1) * t) ^ 2‖ ≤
        100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5 := by
    intro w hwB
    obtain ⟨_, _, hd2, _⟩ := hw_denom hwB
    have hd2_sq : (1 / 4 : ℝ) ≤ ‖((1 : ℂ) + (w + 1) * t) ^ 2‖ := by
      rw [norm_pow]; nlinarith
    have hw1 : ‖w + 1‖ ≤ B + 1 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
    have hwB1 : ‖w‖ ≤ B + 1 := by linarith
    have hpoly : ‖(5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤ 25 * (B + 1) ^ 2 := by
      have ha1 := norm_add_le ((5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w) 1
      have ha2 := norm_add_le ((5 : ℂ) * t * w ^ 2 + 6 * t * w + t) (6 * w)
      have ha3 := norm_add_le ((5 : ℂ) * t * w ^ 2 + 6 * t * w) t
      have ha4 := norm_add_le ((5 : ℂ) * t * w ^ 2) (6 * t * w)
      have hm1 : ‖(5 : ℂ) * t * w ^ 2‖ ≤ 5 * (B + 1) ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        calc (5 : ℝ) * ‖t‖ * ‖w‖ ^ 2 ≤ 5 * 1 * (B + 1) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                (pow_le_pow_left₀ (norm_nonneg w) hwB1 2) (by positivity) (by norm_num)
          _ = 5 * (B + 1) ^ 2 := by ring
      have hm2 : ‖(6 : ℂ) * t * w‖ ≤ 6 * (B + 1) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc (6 : ℝ) * ‖t‖ * ‖w‖ ≤ 6 * 1 * (B + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                hwB1 (norm_nonneg w) (by norm_num)
          _ = 6 * (B + 1) := by ring
      have hm3 : ‖(6 : ℂ) * w‖ ≤ 6 * (B + 1) := by
        rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left hwB1 (by norm_num)
      rw [norm_one] at ha1
      nlinarith
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, norm_mul, norm_neg,
      norm_pow, norm_pow]
    have hnum : ‖w + 1‖ ^ 5 * ‖(5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖ ≤
        25 * (B + 1) ^ 8 := by
      have h78 : (B + 1) ^ 7 ≤ (B + 1) ^ 8 := pow_le_pow_right₀ (by linarith) (by omega)
      calc ‖w + 1‖ ^ 5 * ‖(5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
          ≤ (B + 1) ^ 5 * (25 * (B + 1) ^ 2) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1 5) hpoly (norm_nonneg _) (by positivity)
        _ = 25 * (B + 1) ^ 7 := by ring
        _ ≤ 25 * (B + 1) ^ 8 := by linarith
    calc ‖t‖ ^ 5 * ‖w‖ * ‖w + 1‖ ^ 5 * ‖(5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖
        = ‖w‖ * (‖w + 1‖ ^ 5 * ‖(5 : ℂ) * t * w ^ 2 + 6 * t * w + t + 6 * w + 1‖) * ‖t‖ ^ 5 := by ring
      _ ≤ ‖w‖ * (25 * (B + 1) ^ 8) * ‖t‖ ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (norm_nonneg w))
            (pow_nonneg (norm_nonneg t) 5)
      _ = (100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5) * (1 / 4) := by ring
      _ ≤ (100 * (B + 1) ^ 8 * ‖w‖ * ‖t‖ ^ 5) * ‖((1 : ℂ) + (w + 1) * t) ^ 2‖ :=
          mul_le_mul_of_nonneg_left hd2_sq (by positivity)
  have hgeom_sum : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) ∧
      (∑' n : ℕ, ‖q‖ ^ (n + 1)) ≤ S_q := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left ‖q‖
    have hs' : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) :=
      hs.congr fun n ↦ by rw [pow_succ']
    refine ⟨hs', ?_⟩
    have heq : (∑' n : ℕ, ‖q‖ ^ (n + 1)) = ‖q‖ * (1 - ‖q‖)⁻¹ := by
      calc (∑' n : ℕ, ‖q‖ ^ (n + 1)) = ∑' n : ℕ, ‖q‖ * ‖q‖ ^ n :=
            tsum_congr fun n ↦ by rw [pow_succ']
        _ = ‖q‖ * ∑' n : ℕ, ‖q‖ ^ n := tsum_mul_left
        _ = ‖q‖ * (1 - ‖q‖)⁻¹ := by rw [tsum_geometric_of_lt_one (norm_nonneg q) hq1]
    rw [heq]
    exact mul_le_of_le_one_left hSq_pos.le hq1.le
  constructor
  · -- Part 1: `tateZeta (u * (1 + t)) q`
    let sc : ℕ → ℂ := fun n ↦
      (tateZetaKernel (q ^ (n + 1) * (u * (1 + t))) -
          tateZetaKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateZetaKernel (q ^ (n + 1) * u) - tateZetaKernel (q ^ (n + 1) * u⁻¹))
    let sp : ℕ → ℂ := fun n ↦
      ∑ k ∈ Finset.range 5,
        (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hsc_sum : Summable sc :=
      ((complex_summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (complex_summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((complex_summable_tateZetaKernel_shift hq1 u).sub
        (complex_summable_tateZetaKernel_shift hq1 u⁻¹))
    have hck_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := fun k hk ↦
      (complex_summable_tateLiePos_shift hq1 u hk).add (complex_summable_tateLieNeg_shift hq1 u k)
    have hsp_sum : Summable sp :=
      summable_sum fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hsp_tsum : ∑' n : ℕ, sp n =
        (∑' n : ℕ, (tateLiePos 1 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 1 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t +
        (∑' n : ℕ, (tateLiePos 2 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 2 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 2 +
        (∑' n : ℕ, (tateLiePos 3 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 3 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 3 +
        (∑' n : ℕ, (tateLiePos 4 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 4 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 4 +
        (∑' n : ℕ, (tateLiePos 5 (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg 5 (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) * t ^ 5 := by
      dsimp only [sp]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hck_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
    have hdiff_Z : tateZeta (u * (1 + t)) q -
        (tateZeta u q + tateC 1 u q * t + tateC 2 u q * t ^ 2 + tateC 3 u q * t ^ 3 +
          tateC 4 u q * t ^ 4 + tateC 5 u q * t ^ 5) =
        (t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
          (1 - tateZetaKernel u * t)) + ∑' n : ℕ, (sc n - sp n) := by
      unfold tateZeta tateC
      have htsum_sub := ((complex_summable_tateZetaKernel_shift hq1 (u * (1 + t))).sub
        (complex_summable_tateZetaKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((complex_summable_tateZetaKernel_shift hq1 u).sub
          (complex_summable_tateZetaKernel_shift hq1 u⁻¹))
      have hlead_id : tateZetaKernel (u * (1 + t)) -
          (tateZetaKernel u + tateLiePos 1 (tateZetaKernel u) * t +
            tateLiePos 2 (tateZetaKernel u) * t ^ 2 + tateLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateLiePos 4 (tateZetaKernel u) * t ^ 4 + tateLiePos 5 (tateZetaKernel u) * t ^ 5) =
          t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
            (1 - tateZetaKernel u * t) := by
        rw [tateZetaKernel_mul_one_add_eq (by simpa using hpos_ne 0) (hw_denom hwu_B).2.1]
        exact tateLiePos_taylor5 (hw_denom hwu_B).2.1
      have hsc_sp := hsc_sum.tsum_sub hsp_sum
      rw [hsc_sp, hsp_tsum]
      change (1 / 2 + tateZetaKernel (u * (1 + t)) + _) - _ = _
      linear_combination hlead_id - htsum_sub
    have hterm_le : ∀ n : ℕ, ‖sc n - sp n‖ ≤
        (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ‖q‖ ^ (n + 1) := by
      intro n
      have hterm_eq : sc n - sp n =
          (t ^ 6 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 6 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t)) +
          (-t ^ 6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 6 /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t)) := by
        dsimp only [sc, sp]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg, tateZetaKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1]
        have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1) * u⁻¹) (t := t)
          (hneg_ne n) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2
        have hp_tay := tateLiePos_taylor5 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateLieNeg_taylor5 (t := t) (hw_denom (hwn'_B n)).2.2.2
        linear_combination hneg_id + hp_tay + hn_tay
      rw [hterm_eq]
      have h1 := (hremZ_pos (hwn_B n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwn_q n) (by positivity))
          (pow_nonneg (norm_nonneg t) 6))
      have h2 := (hremZ_neg (hwn'_B n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwn'_q n) (by positivity))
          (pow_nonneg (norm_nonneg t) 6))
      have hB_le : B ≤ B + 1 := by linarith
      have hB7 : 2 * (B + 1) ^ 6 * (B * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 6 ≤
          2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1) := by
        calc 2 * (B + 1) ^ 6 * (B * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 6
            = (2 * (B + 1) ^ 6 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * B := by ring
          _ ≤ (2 * (B + 1) ^ 6 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * (B + 1) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = 2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1) := by ring
      linarith [norm_add_le
        (t ^ 6 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 6 *
          (tateZetaKernel (q ^ (n + 1) * u) + 1) /
          (1 - tateZetaKernel (q ^ (n + 1) * u) * t))
        (-t ^ 6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
          (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 6 /
          (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t))]
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖sc n - sp n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom_sum.1.mul_left _)
    have htsum_le : ‖∑' n : ℕ, (sc n - sp n)‖ ≤ (4 * (B + 1) ^ 7 * S_q) * ‖t‖ ^ 6 := by
      calc ‖∑' n : ℕ, (sc n - sp n)‖
          ≤ ∑' n : ℕ, ‖sc n - sp n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ‖q‖ ^ (n + 1) :=
            hnorm_sum.tsum_le_tsum hterm_le (hgeom_sum.1.mul_left _)
        _ = (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ∑' n : ℕ, ‖q‖ ^ (n + 1) := tsum_mul_left
        _ ≤ (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * S_q :=
            mul_le_mul_of_nonneg_left hgeom_sum.2 (by positivity)
        _ = (4 * (B + 1) ^ 7 * S_q) * ‖t‖ ^ 6 := by ring
    have hlead_le : ‖t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
        (1 - tateZetaKernel u * t)‖ ≤ (2 * (B + 1) ^ 7) * ‖t‖ ^ 6 := by
      calc ‖t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) /
              (1 - tateZetaKernel u * t)‖
          ≤ 2 * (B + 1) ^ 6 * ‖tateZetaKernel u‖ * ‖t‖ ^ 6 := hremZ_pos hwu_B
        _ ≤ 2 * (B + 1) ^ 6 * (B + 1) * ‖t‖ ^ 6 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hwu_B.trans (by linarith)) (by positivity))
              (pow_nonneg (norm_nonneg t) 6)
        _ = (2 * (B + 1) ^ 7) * ‖t‖ ^ 6 := by ring
    rw [hdiff_Z]
    have hadd := norm_add_le
      (t ^ 6 * (tateZetaKernel u) ^ 6 * (tateZetaKernel u + 1) / (1 - tateZetaKernel u * t))
      (∑' n : ℕ, (sc n - sp n))
    have hB79 : (B + 1) ^ 7 ≤ (B + 1) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
    have hM_ge : 2 * (B + 1) ^ 7 + 4 * (B + 1) ^ 7 * S_q ≤ M := by
      dsimp only [M]
      nlinarith [mul_le_mul_of_nonneg_right hB79 hSq_pos.le]
    refine hadd.trans ?_
    refine (show _ ≤ (2 * (B + 1) ^ 7 + 4 * (B + 1) ^ 7 * S_q) * ‖t‖ ^ 6 by linarith).trans ?_
    exact mul_le_mul_of_nonneg_right hM_ge (pow_nonneg (norm_nonneg t) 6)
  · -- Part 2: `tateShortX (u * (1 + t)) q`
    let scX : ℕ → ℂ := fun n ↦
      (tateXKernel (q ^ (n + 1) * (u * (1 + t))) +
          tateXKernel (q ^ (n + 1) * (u * (1 + t))⁻¹)) -
        (tateXKernel (q ^ (n + 1) * u) + tateXKernel (q ^ (n + 1) * u⁻¹))
    let spX : ℕ → ℂ := fun n ↦
      ∑ k ∈ Finset.range 4,
        (tateXLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹))) * t ^ (k + 1)
    have hscX_sum : Summable scX :=
      ((complex_summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (complex_summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).sub
      ((complex_summable_tateXKernel_shift hq1 u).add
        (complex_summable_tateXKernel_shift hq1 u⁻¹))
    have hdk_sum : ∀ k : ℕ, 1 ≤ k → Summable (fun n : ℕ ↦
        (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
          tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
      intro k hk
      have hs1 := ((complex_summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (complex_summable_tateLieNeg_shift hq1 u (k + 1))).mul_left ((k + 1 : ℕ) : ℂ)
      have hs2 := ((complex_summable_tateLiePos_shift hq1 u hk).add
        (complex_summable_tateLieNeg_shift hq1 u k)).mul_left ((k : ℕ) : ℂ)
      refine (hs1.add hs2).congr fun n ↦ ?_
      unfold tateXLiePos tateXLieNeg; ring
    have hdk_tsum : ∀ k : ℕ, 1 ≤ k →
        tateXLiePos k (tateZetaKernel u) +
          (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) = tateD k u q := by
      intro k hk
      unfold tateD tateC
      have hs1 := (complex_summable_tateLiePos_shift hq1 u (by omega : 1 ≤ k + 1)).add
        (complex_summable_tateLieNeg_shift hq1 u (k + 1))
      have hs2 := (complex_summable_tateLiePos_shift hq1 u hk).add
        (complex_summable_tateLieNeg_shift hq1 u k)
      have hlin : (∑' n : ℕ, (tateXLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateXLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) =
          ((k + 1 : ℕ) : ℂ) * (∑' n : ℕ, (tateLiePos (k + 1) (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg (k + 1) (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) +
          ((k : ℕ) : ℂ) * (∑' n : ℕ, (tateLiePos k (tateZetaKernel (q ^ (n + 1) * u)) +
            tateLieNeg k (tateZetaKernel (q ^ (n + 1) * u⁻¹)))) := by
        rw [← tsum_mul_left, ← tsum_mul_left, ← (hs1.mul_left _).tsum_add (hs2.mul_left _)]
        refine tsum_congr fun n ↦ ?_
        unfold tateXLiePos tateXLieNeg; ring
      rw [hlin]
      unfold tateXLiePos; ring
    have hspX_sum : Summable spX :=
      summable_sum fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1))
    have hspX_tsum : ∑' n : ℕ, spX n =
        (tateD 1 u q - tateXLiePos 1 (tateZetaKernel u)) * t +
        (tateD 2 u q - tateXLiePos 2 (tateZetaKernel u)) * t ^ 2 +
        (tateD 3 u q - tateXLiePos 3 (tateZetaKernel u)) * t ^ 3 +
        (tateD 4 u q - tateXLiePos 4 (tateZetaKernel u)) * t ^ 4 := by
      dsimp only [spX]
      rw [Summable.tsum_finsetSum (fun k _ ↦ (hdk_sum (k + 1) (by omega)).mul_right (t ^ (k + 1)))]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        tsum_mul_right, pow_one]
      have hd1 := eq_sub_of_add_eq' (hdk_tsum 1 (by omega))
      have hd2 := eq_sub_of_add_eq' (hdk_tsum 2 (by omega))
      have hd3 := eq_sub_of_add_eq' (hdk_tsum 3 (by omega))
      have hd4 := eq_sub_of_add_eq' (hdk_tsum 4 (by omega))
      rw [hd1, hd2, hd3, hd4]
    have hdiff_X : tateShortX (u * (1 + t)) q -
        (tateShortX u q + tateD 1 u q * t + tateD 2 u q * t ^ 2 + tateD 3 u q * t ^ 3 +
          tateD 4 u q * t ^ 4) =
        (-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
            (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
              6 * tateZetaKernel u - 5) /
          (1 - tateZetaKernel u * t) ^ 2) + ∑' n : ℕ, (scX n - spX n) := by
      unfold tateShortX
      rw [tateX_eq_series (u * (1 + t)) q, tateX_eq_series u q]
      have htsum_sub := ((complex_summable_tateXKernel_shift hq1 (u * (1 + t))).add
        (complex_summable_tateXKernel_shift hq1 (u * (1 + t))⁻¹)).tsum_sub
        ((complex_summable_tateXKernel_shift hq1 u).add
          (complex_summable_tateXKernel_shift hq1 u⁻¹))
      have hlead_id : tateXKernel (u * (1 + t)) -
          (tateXKernel u + tateXLiePos 1 (tateZetaKernel u) * t +
            tateXLiePos 2 (tateZetaKernel u) * t ^ 2 +
            tateXLiePos 3 (tateZetaKernel u) * t ^ 3 +
            tateXLiePos 4 (tateZetaKernel u) * t ^ 4) =
          -t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
              (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
                6 * tateZetaKernel u - 5) /
            (1 - tateZetaKernel u * t) ^ 2 := by
        have hu1 : (1 : ℂ) - u ≠ 0 := by simpa using hpos_ne 0
        rw [tateXKernel_mul_one_add_eq hu1 (hw_denom hwu_B).2.1,
          tateXKernel_eq_zeta_mul_add_one hu1]
        exact tateXLiePos_taylor4 (hw_denom hwu_B).2.1
      have hsc_sp := hscX_sum.tsum_sub hspX_sum
      rw [hsc_sp, hspX_tsum]
      change (tateXKernel (u * (1 + t)) + _ - 2 * tateS 1 q + 1 / 12) - _ = _
      linear_combination hlead_id - htsum_sub
    have hterm_le : ∀ n : ℕ, ‖scX n - spX n‖ ≤
        (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ‖q‖ ^ (n + 1) := by
      intro n
      have hterm_eq : scX n - spX n =
          (-t ^ 5 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 5 *
              (tateZetaKernel (q ^ (n + 1) * u) + 1) *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u)) ^ 2 +
                4 * t * tateZetaKernel (q ^ (n + 1) * u) -
                6 * tateZetaKernel (q ^ (n + 1) * u) - 5) /
            (1 - tateZetaKernel (q ^ (n + 1) * u) * t) ^ 2) +
          (-t ^ 5 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
              (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 5 *
              (5 * t * (tateZetaKernel (q ^ (n + 1) * u⁻¹)) ^ 2 +
                6 * t * tateZetaKernel (q ^ (n + 1) * u⁻¹) + t +
                6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) /
            (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t) ^ 2) := by
        dsimp only [scX, spX]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one]
        have hp_arg : q ^ (n + 1) * (u * (1 + t)) = (q ^ (n + 1) * u) * (1 + t) := by ring
        have hn_arg : q ^ (n + 1) * (u * (1 + t))⁻¹ = (q ^ (n + 1) * u⁻¹) * (1 + t)⁻¹ := by
          rw [mul_inv]; ring
        rw [hp_arg, hn_arg,
          tateXKernel_mul_one_add_eq (hpos_ne (n + 1)) (hw_denom (hwn_B n)).2.1,
          tateXKernel_div_one_add_eq (hneg_ne n) h1pt_ne0 (hw_denom (hwn'_B n)).2.2.2,
          tateXKernel_eq_zeta_mul_add_one (hpos_ne (n + 1)),
          tateXKernel_eq_zeta_mul_add_one (hneg_ne n)]
        have hp_tay := tateXLiePos_taylor4 (t := t) (hw_denom (hwn_B n)).2.1
        have hn_tay := tateXLieNeg_taylor4 (t := t) (hw_denom (hwn'_B n)).2.2.2
        set w₁ := tateZetaKernel (q ^ (n + 1) * u)
        set w₂ := tateZetaKernel (q ^ (n + 1) * u⁻¹)
        linear_combination hp_tay + hn_tay
      rw [hterm_eq]
      have h1 := (hremX_pos (hwn_B n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwn_q n) (by positivity))
          (pow_nonneg (norm_nonneg t) 5))
      have h2 := (hremX_neg (hwn'_B n)).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hwn'_q n) (by positivity))
          (pow_nonneg (norm_nonneg t) 5))
      have hB_le : B ≤ B + 1 := by linarith
      have hB9 : 100 * (B + 1) ^ 8 * (B * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 5 ≤
          100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1) := by
        calc 100 * (B + 1) ^ 8 * (B * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 5
            = (100 * (B + 1) ^ 8 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * B := by ring
          _ ≤ (100 * (B + 1) ^ 8 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * (B + 1) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
          _ = 100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1) := by ring
      linarith [norm_add_le
        (-t ^ 5 * (tateZetaKernel (q ^ (n + 1) * u)) ^ 5 *
          (tateZetaKernel (q ^ (n + 1) * u) + 1) *
          (5 * t * (tateZetaKernel (q ^ (n + 1) * u)) ^ 2 +
            4 * t * tateZetaKernel (q ^ (n + 1) * u) -
            6 * tateZetaKernel (q ^ (n + 1) * u) - 5) /
          (1 - tateZetaKernel (q ^ (n + 1) * u) * t) ^ 2)
        (-t ^ 5 * tateZetaKernel (q ^ (n + 1) * u⁻¹) *
          (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) ^ 5 *
          (5 * t * (tateZetaKernel (q ^ (n + 1) * u⁻¹)) ^ 2 +
            6 * t * tateZetaKernel (q ^ (n + 1) * u⁻¹) + t +
            6 * tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) /
          (1 + (tateZetaKernel (q ^ (n + 1) * u⁻¹) + 1) * t) ^ 2)]
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖scX n - spX n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom_sum.1.mul_left _)
    have htsum_le : ‖∑' n : ℕ, (scX n - spX n)‖ ≤ (200 * (B + 1) ^ 9 * S_q) * ‖t‖ ^ 5 := by
      calc ‖∑' n : ℕ, (scX n - spX n)‖
          ≤ ∑' n : ℕ, ‖scX n - spX n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ‖q‖ ^ (n + 1) :=
            hnorm_sum.tsum_le_tsum hterm_le (hgeom_sum.1.mul_left _)
        _ = (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ∑' n : ℕ, ‖q‖ ^ (n + 1) := tsum_mul_left
        _ ≤ (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * S_q :=
            mul_le_mul_of_nonneg_left hgeom_sum.2 (by positivity)
        _ = (200 * (B + 1) ^ 9 * S_q) * ‖t‖ ^ 5 := by ring
    have hlead_le : ‖-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
        (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
          6 * tateZetaKernel u - 5) / (1 - tateZetaKernel u * t) ^ 2‖ ≤
        (100 * (B + 1) ^ 9) * ‖t‖ ^ 5 := by
      calc ‖-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
              (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
                6 * tateZetaKernel u - 5) / (1 - tateZetaKernel u * t) ^ 2‖
          ≤ 100 * (B + 1) ^ 8 * ‖tateZetaKernel u‖ * ‖t‖ ^ 5 := hremX_pos hwu_B
        _ ≤ 100 * (B + 1) ^ 8 * (B + 1) * ‖t‖ ^ 5 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hwu_B.trans (by linarith)) (by positivity))
              (pow_nonneg (norm_nonneg t) 5)
        _ = (100 * (B + 1) ^ 9) * ‖t‖ ^ 5 := by ring
    rw [hdiff_X]
    have hadd := norm_add_le
      (-t ^ 5 * (tateZetaKernel u) ^ 5 * (tateZetaKernel u + 1) *
        (5 * t * (tateZetaKernel u) ^ 2 + 4 * t * tateZetaKernel u -
          6 * tateZetaKernel u - 5) / (1 - tateZetaKernel u * t) ^ 2)
      (∑' n : ℕ, (scX n - spX n))
    have hM_ge : 100 * (B + 1) ^ 9 + 200 * (B + 1) ^ 9 * S_q ≤ M := by
      dsimp only [M]
      nlinarith [pow_pos (by positivity : (0 : ℝ) < B + 1) 9]
    refine hadd.trans ?_
    refine (show _ ≤ (100 * (B + 1) ^ 9 + 200 * (B + 1) ^ 9 * S_q) * ‖t‖ ^ 5 by linarith).trans ?_
    exact mul_le_mul_of_nonneg_right hM_ge (pow_nonneg (norm_nonneg t) 5)


set_option maxHeartbeats 800000 in
/-- Complex Laurent–Eisenstein expansion of `tateZeta (1 + t) q` and `tateShortX (1 + t) q`
around `t = 0`. -/
theorem complex_tateZeta_and_tateShortX_one_add_approx {q : ℂ} (hq1 : ‖q‖ < 1) :
    ∃ (δ₀ M₀ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 2 ∧ 0 < M₀ ∧
      ∀ {t : ℂ}, t ≠ 0 → ‖t‖ ≤ δ₀ →
        ‖t * tateZeta (1 + t) q -
            (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
              ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
              ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
              (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6)‖ ≤
          M₀ * ‖t‖ ^ 7 ∧
        ‖t ^ 2 * tateShortX (1 + t) q -
            (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
              (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6)‖ ≤
          M₀ * ‖t‖ ^ 7 := by
  let B : ℝ := (1 - ‖q‖)⁻¹
  have hB1 : 1 ≤ B := by
    dsimp only [B]
    rw [one_le_inv₀ (sub_pos.mpr hq1)]
    linarith [norm_nonneg q]
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let δ₀ : ℝ := 1 / (4 * (B + 1))
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_half : δ₀ ≤ 1 / 2 := by
    dsimp only [δ₀]; rw [div_le_iff₀ (by positivity)]; linarith
  let M₀ : ℝ := 4000 * (B + 1) ^ 10
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  refine ⟨δ₀, M₀, hδ₀_pos, hδ₀_half, hM₀_pos, fun {t} ht0 ht_δ ↦ ?_⟩
  have ht_half : ‖t‖ ≤ 1 / 2 := ht_δ.trans hδ₀_half
  have h1pt_ne0 : (1 : ℂ) + t ≠ 0 := by
    intro h0
    have hrev := norm_sub_norm_le (1 : ℂ) (-t)
    rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev; linarith
  have hqn_den : ∀ n : ℕ, 1 - ‖q‖ ≤ ‖(1 : ℂ) - q ^ (n + 1)‖ ∧ (1 : ℂ) - q ^ (n + 1) ≠ 0 := by
    intro n
    have hpow : ‖q ^ (n + 1)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ n + 1)
    have hrev := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
    rw [norm_one] at hrev
    have hge : 1 - ‖q‖ ≤ ‖(1 : ℂ) - q ^ (n + 1)‖ := by linarith
    exact ⟨hge, fun h0 ↦ by rw [h0, norm_zero] at hge; linarith⟩
  have hwn_q : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1))‖ ≤ B * ‖q‖ ^ (n + 1) := by
    intro n
    unfold tateZetaKernel
    rw [norm_div, norm_pow, div_le_iff₀ (lt_of_lt_of_le (sub_pos.mpr hq1) (hqn_den n).1)]
    calc ‖q‖ ^ (n + 1) = (B * ‖q‖ ^ (n + 1)) * (1 - ‖q‖) := by
          dsimp only [B]; field_simp [show 1 - ‖q‖ ≠ 0 by linarith]
      _ ≤ (B * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - q ^ (n + 1)‖ :=
          mul_le_mul_of_nonneg_left (hqn_den n).1 (by positivity)
  have hwn_B : ∀ n : ℕ, ‖tateZetaKernel (q ^ (n + 1))‖ ≤ B := fun n ↦
    (hwn_q n).trans (mul_le_of_le_one_right hB_pos.le (pow_le_one₀ (norm_nonneg q) hq1.le))
  have hden1 : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - tateZetaKernel (q ^ (n + 1)) * t‖ ∧
      (1 : ℂ) - tateZetaKernel (q ^ (n + 1)) * t ≠ 0 := by
    intro n
    have hwt : ‖tateZetaKernel (q ^ (n + 1)) * t‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ (n + 1))‖ * ‖t‖
          ≤ B * (1 / (4 * (B + 1))) := mul_le_mul (hwn_B n) ht_δ (norm_nonneg t) hB_pos.le
        _ ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have hrev := norm_sub_norm_le (1 : ℂ) (tateZetaKernel (q ^ (n + 1)) * t)
    rw [norm_one] at hrev
    exact ⟨by linarith, fun h0 ↦ by rw [h0, norm_zero] at hrev; linarith⟩
  have hden2 : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + (tateZetaKernel (q ^ (n + 1)) + 1) * t‖ ∧
      (1 : ℂ) + (tateZetaKernel (q ^ (n + 1)) + 1) * t ≠ 0 := by
    intro n
    have hw1 : ‖tateZetaKernel (q ^ (n + 1)) + 1‖ ≤ B + 1 :=
      (norm_add_le _ 1).trans (by rw [norm_one]; linarith [hwn_B n])
    have hw1t : ‖(tateZetaKernel (q ^ (n + 1)) + 1) * t‖ ≤ 1 / 4 := by
      rw [norm_mul]
      calc ‖tateZetaKernel (q ^ (n + 1)) + 1‖ * ‖t‖
          ≤ (B + 1) * (1 / (4 * (B + 1))) := mul_le_mul hw1 ht_δ (norm_nonneg t) (by positivity)
        _ = 1 / 4 := by field_simp [show B + 1 ≠ 0 by positivity]
    have hrev := norm_sub_norm_le (1 : ℂ) (-((tateZetaKernel (q ^ (n + 1)) + 1) * t))
    rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
    exact ⟨by linarith, fun h0 ↦ by rw [h0, norm_zero] at hrev; linarith⟩
  have heul_sum :
      (∑' n : ℕ, eulerianRat1 (q ^ (n + 1))) = tateS 1 q ∧
      (∑' n : ℕ, eulerianRat3 (q ^ (n + 1))) = tateS 3 q ∧
      (∑' n : ℕ, eulerianRat5 (q ^ (n + 1))) = tateS 5 q :=
    ⟨complex_tsum_eulerianRat1_eq_tateS1 hq1, complex_tsum_eulerianRat3_eq_tateS3 hq1,
      complex_tsum_eulerianRat5_eq_tateS5 hq1⟩
  have hgeom_sum : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) ∧
      (∑' n : ℕ, ‖q‖ ^ (n + 1)) ≤ B := by
    have hs := (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_left ‖q‖
    have hs' : Summable (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) :=
      hs.congr fun n ↦ by rw [pow_succ']
    refine ⟨hs', ?_⟩
    have heq : (∑' n : ℕ, ‖q‖ ^ (n + 1)) = ‖q‖ * (1 - ‖q‖)⁻¹ := by
      calc (∑' n : ℕ, ‖q‖ ^ (n + 1)) = ∑' n : ℕ, ‖q‖ * ‖q‖ ^ n :=
            tsum_congr fun n ↦ by rw [pow_succ']
        _ = ‖q‖ * ∑' n : ℕ, ‖q‖ ^ n := tsum_mul_left
        _ = ‖q‖ * (1 - ‖q‖)⁻¹ := by rw [tsum_geometric_of_lt_one (norm_nonneg q) hq1]
    rw [heq]
    exact mul_le_of_le_one_left hB_pos.le hq1.le
  have hsE1 : Summable (fun n : ℕ ↦ eulerianRat1 (q ^ (n + 1))) := by
    have hs := complex_summable_tateXKernel_shift hq1 1
    simpa only [mul_one, eulerianRat1, tateXKernel] using hs
  have hsE3 : Summable (fun n : ℕ ↦ eulerianRat3 (q ^ (n + 1))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (6 * B ^ 4) * ‖q‖ ^ (n + 1))
      (hgeom_sum.1.mul_left _) fun n ↦ ?_
    unfold eulerianRat3
    have hd4 : (1 - ‖q‖) ^ 4 ≤ ‖((1 : ℂ) - q ^ (n + 1)) ^ 4‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (hqn_den n).1 4
    have hqn_le1 : ‖q ^ (n + 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
    have hnum : ‖(q ^ (n + 1)) ^ 2 + 4 * q ^ (n + 1) + 1‖ ≤ 6 := by
      have ha1 := norm_add_le ((q ^ (n + 1)) ^ 2 + 4 * q ^ (n + 1)) 1
      have ha2 := norm_add_le ((q ^ (n + 1)) ^ 2) (4 * q ^ (n + 1))
      have hp2 : ‖(q ^ (n + 1)) ^ 2‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hqn_le1
      have hp1 : ‖(4 : ℂ) * q ^ (n + 1)‖ ≤ 4 := by
        rw [norm_mul, Complex.norm_ofNat]; linarith
      rw [norm_one] at ha1; linarith
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) 4) hd4)]
    calc ‖q‖ ^ (n + 1) * ‖(q ^ (n + 1)) ^ 2 + 4 * q ^ (n + 1) + 1‖
        ≤ ‖q‖ ^ (n + 1) * 6 := mul_le_mul_of_nonneg_left hnum (pow_nonneg (norm_nonneg q) _)
      _ = (6 * B ^ 4 * ‖q‖ ^ (n + 1)) * (1 - ‖q‖) ^ 4 := by
          dsimp only [B]; field_simp [show 1 - ‖q‖ ≠ 0 by linarith]
      _ ≤ (6 * B ^ 4 * ‖q‖ ^ (n + 1)) * ‖((1 : ℂ) - q ^ (n + 1)) ^ 4‖ :=
          mul_le_mul_of_nonneg_left hd4 (by positivity)
  have hsE5 : Summable (fun n : ℕ ↦ eulerianRat5 (q ^ (n + 1))) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (120 * B ^ 6) * ‖q‖ ^ (n + 1))
      (hgeom_sum.1.mul_left _) fun n ↦ ?_
    unfold eulerianRat5
    have hd6 : (1 - ‖q‖) ^ 6 ≤ ‖((1 : ℂ) - q ^ (n + 1)) ^ 6‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (hqn_den n).1 6
    have hqn_le1 : ‖q ^ (n + 1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq1.le
    set v := q ^ (n + 1)
    have hv_pow : ∀ k : ℕ, ‖v ^ k‖ ≤ 1 := fun k ↦ by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg v) hqn_le1
    have hnum : ‖v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2 + 26 * v + 1‖ ≤ 120 := by
      have ha1 := norm_add_le (v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2 + 26 * v) 1
      have ha2 := norm_add_le (v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2) (26 * v)
      have ha3 := norm_add_le (v ^ 4 + 26 * v ^ 3) (66 * v ^ 2)
      have ha4 := norm_add_le (v ^ 4) (26 * v ^ 3)
      have hm3 : ‖(26 : ℂ) * v ^ 3‖ ≤ 26 := by
        rw [norm_mul, Complex.norm_ofNat]; linarith [hv_pow 3]
      have hm2 : ‖(66 : ℂ) * v ^ 2‖ ≤ 66 := by
        rw [norm_mul, Complex.norm_ofNat]; linarith [hv_pow 2]
      have hm1 : ‖(26 : ℂ) * v‖ ≤ 26 := by
        rw [norm_mul, Complex.norm_ofNat]; linarith
      rw [norm_one] at ha1; linarith [hv_pow 4]
    rw [norm_div, norm_mul, div_le_iff₀ (lt_of_lt_of_le (pow_pos (sub_pos.mpr hq1) 6) hd6)]
    have hv_norm : ‖v‖ = ‖q‖ ^ (n + 1) := norm_pow q (n + 1)
    rw [hv_norm]
    calc ‖q‖ ^ (n + 1) * ‖v ^ 4 + 26 * v ^ 3 + 66 * v ^ 2 + 26 * v + 1‖
        ≤ ‖q‖ ^ (n + 1) * 120 := mul_le_mul_of_nonneg_left hnum (pow_nonneg (norm_nonneg q) _)
      _ = (120 * B ^ 6 * ‖q‖ ^ (n + 1)) * (1 - ‖q‖) ^ 6 := by
          dsimp only [B]; field_simp [show 1 - ‖q‖ ≠ 0 by linarith]
      _ ≤ (120 * B ^ 6 * ‖q‖ ^ (n + 1)) * ‖((1 : ℂ) - q ^ (n + 1)) ^ 6‖ :=
          mul_le_mul_of_nonneg_left hd6 (by positivity)
  have hZ_eul : ∀ {v : ℂ}, (1 : ℂ) - v ≠ 0 →
      let w := tateZetaKernel v
      (tateLiePos 1 w + tateLieNeg 1 w = 2 * eulerianRat1 v) ∧
      (tateLiePos 2 w + tateLieNeg 2 w = -eulerianRat1 v) ∧
      (tateLiePos 3 w + tateLieNeg 3 w = (eulerianRat3 v + 2 * eulerianRat1 v) / 3) ∧
      (tateLiePos 4 w + tateLieNeg 4 w = -(eulerianRat3 v + eulerianRat1 v) / 2) ∧
      (tateLiePos 5 w + tateLieNeg 5 w =
        eulerianRat5 v / 60 + 7 * eulerianRat3 v / 12 + 2 * eulerianRat1 v / 5) ∧
      (2 * w * (w + 1) = 2 * eulerianRat1 v) ∧
      (tateXLiePos 1 w + tateXLieNeg 1 w = 0) ∧
      (tateXLiePos 2 w + tateXLieNeg 2 w = eulerianRat3 v) ∧
      (tateXLiePos 3 w + tateXLieNeg 3 w = -eulerianRat3 v) ∧
      (tateXLiePos 4 w + tateXLieNeg 4 w = eulerianRat5 v / 12 + 11 * eulerianRat3 v / 12) := by
    intro v hv1
    dsimp only
    have hv_den2 : ((1 : ℂ) - v) ^ 2 ≠ 0 := pow_ne_zero 2 hv1
    have hv_den4 : ((1 : ℂ) - v) ^ 4 ≠ 0 := pow_ne_zero 4 hv1
    have hv_den6 : ((1 : ℂ) - v) ^ 6 ≠ 0 := pow_ne_zero 6 hv1
    unfold tateXLiePos tateXLieNeg tateLiePos tateLieNeg tateZetaKernel
      eulerianRat1 eulerianRat3 eulerianRat5
    push_cast
    norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den2; field_simp [hv1]; ring
    · ring
    · apply mul_right_cancel₀ hv_den4; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
    · apply mul_right_cancel₀ hv_den6; field_simp [hv1]; ring
  constructor
  · -- Part 1: `t * tateZeta (1 + t) q`
    have hlead : t * (1 / 2 + tateZetaKernel (1 + t)) = -1 - t / 2 := by
      have hden : (1 : ℂ) - (1 + t) = -t := by ring
      unfold tateZetaKernel; rw [hden]; field_simp [ht0]; ring
    let fZ : ℕ → ℂ := fun n ↦
      tateZetaKernel (q ^ (n + 1) * (1 + t)) - tateZetaKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pZ : ℕ → ℂ := fun n ↦
      2 * eulerianRat1 (q ^ (n + 1)) * t - eulerianRat1 (q ^ (n + 1)) * t ^ 2 +
        ((eulerianRat3 (q ^ (n + 1)) + 2 * eulerianRat1 (q ^ (n + 1))) / 3) * t ^ 3 -
        ((eulerianRat3 (q ^ (n + 1)) + eulerianRat1 (q ^ (n + 1))) / 2) * t ^ 4 +
        (eulerianRat5 (q ^ (n + 1)) / 60 + 7 * eulerianRat3 (q ^ (n + 1)) / 12 +
          2 * eulerianRat1 (q ^ (n + 1)) / 5) * t ^ 5
    have hfZ_sum : Summable fZ :=
      (complex_summable_tateZetaKernel_shift hq1 (1 + t)).sub
        (complex_summable_tateZetaKernel_shift hq1 (1 + t)⁻¹)
    have hpZ_sum : Summable pZ :=
      ((((((hsE1.mul_left 2).mul_right t).sub (hsE1.mul_right (t ^ 2))).add
        (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))).sub
        (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))).add
        ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
          ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5)))
    have hpZ_tsum : t * (∑' n : ℕ, pZ n) =
        2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6 := by
      dsimp only [pZ]
      have h1 := ((hsE1.mul_left 2).mul_right t)
      have h2 := (hsE1.mul_right (t ^ 2))
      have h3 := (((hsE3.add (hsE1.mul_left 2)).div_const 3).mul_right (t ^ 3))
      have h4 := (((hsE3.add hsE1).div_const 2).mul_right (t ^ 4))
      have h5 := ((((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).add
        ((hsE1.mul_left 2).div_const 5)).mul_right (t ^ 5))
      rw [((((h1.sub h2).add h3).sub h4).tsum_add h5),
        (((h1.sub h2).add h3).tsum_sub h4),
        ((h1.sub h2).tsum_add h3),
        (h1.tsum_sub h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        hsE3.tsum_add (hsE1.mul_left 2), hsE3.tsum_add hsE1,
        ((hsE5.div_const 60).add ((hsE3.mul_left 7).div_const 12)).tsum_add
          ((hsE1.mul_left 2).div_const 5),
        (hsE5.div_const 60).tsum_add ((hsE3.mul_left 7).div_const 12),
        heul_sum.1, heul_sum.2.1, heul_sum.2.2]
      ring
    have hid_Z : t * tateZeta (1 + t) q -
        (-1 - t / 2 + 2 * tateS 1 q * t ^ 2 - tateS 1 q * t ^ 3 +
          ((tateS 3 q + 2 * tateS 1 q) / 3) * t ^ 4 -
          ((tateS 3 q + tateS 1 q) / 2) * t ^ 5 +
          (tateS 5 q / 60 + 7 * tateS 3 q / 12 + 2 * tateS 1 q / 5) * t ^ 6) =
        t * ∑' n : ℕ, (fZ n - pZ n) := by
      unfold tateZeta
      change t * (1 / 2 + tateZetaKernel (1 + t) + ∑' n : ℕ, fZ n) - _ = _
      have hsub := hfZ_sum.tsum_sub hpZ_sum
      rw [hsub]
      linear_combination hlead + hpZ_tsum
    have hterm_le : ∀ n : ℕ, ‖fZ n - pZ n‖ ≤
        (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ‖q‖ ^ (n + 1) := by
      intro n
      obtain ⟨he1, he2, he3, he4, he5, _, _, _, _, _⟩ := hZ_eul (hqn_den n).2
      have hpt : fZ n - pZ n =
          (t ^ 6 * (tateZetaKernel (q ^ (n + 1))) ^ 6 * (tateZetaKernel (q ^ (n + 1)) + 1) /
            (1 - tateZetaKernel (q ^ (n + 1)) * t)) +
          (-t ^ 6 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 6 /
            (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t)) := by
        dsimp only [fZ, pZ]
        rw [tateZetaKernel_mul_one_add_eq (hqn_den n).2 (hden1 n).2]
        have hneg_id := neg_tateZetaKernel_div_one_add_eq (z := q ^ (n + 1)) (t := t)
          (hqn_den n).2 h1pt_ne0 (hden2 n).2
        have hp_tay := tateLiePos_taylor5 (t := t) (hden1 n).2
        have hn_tay := tateLieNeg_taylor5 (t := t) (hden2 n).2
        linear_combination hneg_id + hp_tay + hn_tay +
          he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4 + he5 * t ^ 5
      rw [hpt]
      set wn := tateZetaKernel (q ^ (n + 1))
      have hwnB1 : ‖wn‖ ≤ B + 1 := (hwn_B n).trans (by linarith)
      have hw1B1 : ‖wn + 1‖ ≤ B + 1 := (norm_add_le wn 1).trans (by rw [norm_one]; linarith [hwn_B n])
      have hp1 : ‖t ^ 6 * wn ^ 6 * (wn + 1) / (1 - wn * t)‖ ≤
          2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1) := by
        rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden1 n).1),
          norm_mul, norm_mul, norm_pow, norm_pow]
        have hnum : ‖wn‖ ^ 6 * ‖wn + 1‖ ≤ (B + 1) ^ 7 * ‖q‖ ^ (n + 1) := by
          calc ‖wn‖ ^ 6 * ‖wn + 1‖ = ‖wn‖ * (‖wn‖ ^ 5 * ‖wn + 1‖) := by ring
            _ ≤ (B * ‖q‖ ^ (n + 1)) * ((B + 1) ^ 5 * (B + 1)) :=
                mul_le_mul (hwn_q n)
                  (mul_le_mul (pow_le_pow_left₀ (norm_nonneg wn) hwnB1 5) hw1B1
                    (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ ≤ ((B + 1) * ‖q‖ ^ (n + 1)) * (B + 1) ^ 6 := by
                have hBB1 : B ≤ B + 1 := by linarith
                nlinarith [pow_nonneg (norm_nonneg q) (n + 1),
                  pow_pos (by positivity : (0 : ℝ) < B + 1) 6]
            _ = (B + 1) ^ 7 * ‖q‖ ^ (n + 1) := by ring
        calc ‖t‖ ^ 6 * ‖wn‖ ^ 6 * ‖wn + 1‖ = (‖wn‖ ^ 6 * ‖wn + 1‖) * ‖t‖ ^ 6 := by ring
          _ ≤ ((B + 1) ^ 7 * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 6 :=
              mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg t) 6)
          _ = (2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * (1 / 2) := by ring
          _ ≤ (2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) - wn * t‖ :=
              mul_le_mul_of_nonneg_left (hden1 n).1 (by positivity)
      have hp2 : ‖-t ^ 6 * wn * (wn + 1) ^ 6 / (1 + (wn + 1) * t)‖ ≤
          2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1) := by
        rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden2 n).1),
          norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
        have hnum : ‖wn‖ * ‖wn + 1‖ ^ 6 ≤ (B + 1) ^ 7 * ‖q‖ ^ (n + 1) := by
          calc ‖wn‖ * ‖wn + 1‖ ^ 6 ≤ (B * ‖q‖ ^ (n + 1)) * (B + 1) ^ 6 :=
                mul_le_mul (hwn_q n) (pow_le_pow_left₀ (norm_nonneg _) hw1B1 6)
                  (by positivity) (by positivity)
            _ ≤ ((B + 1) * ‖q‖ ^ (n + 1)) * (B + 1) ^ 6 := by
                nlinarith [pow_nonneg (norm_nonneg q) (n + 1),
                  pow_pos (by positivity : (0 : ℝ) < B + 1) 6]
            _ = (B + 1) ^ 7 * ‖q‖ ^ (n + 1) := by ring
        calc ‖t‖ ^ 6 * ‖wn‖ * ‖wn + 1‖ ^ 6 = (‖wn‖ * ‖wn + 1‖ ^ 6) * ‖t‖ ^ 6 := by ring
          _ ≤ ((B + 1) ^ 7 * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 6 :=
              mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg t) 6)
          _ = (2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * (1 / 2) := by ring
          _ ≤ (2 * (B + 1) ^ 7 * ‖t‖ ^ 6 * ‖q‖ ^ (n + 1)) * ‖(1 : ℂ) + (wn + 1) * t‖ :=
              mul_le_mul_of_nonneg_left (hden2 n).1 (by positivity)
      linarith [norm_add_le (t ^ 6 * wn ^ 6 * (wn + 1) / (1 - wn * t))
        (-t ^ 6 * wn * (wn + 1) ^ 6 / (1 + (wn + 1) * t))]
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖fZ n - pZ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom_sum.1.mul_left _)
    have htsum_le : ‖∑' n : ℕ, (fZ n - pZ n)‖ ≤ (4 * (B + 1) ^ 7 * B) * ‖t‖ ^ 6 := by
      calc ‖∑' n : ℕ, (fZ n - pZ n)‖
          ≤ ∑' n : ℕ, ‖fZ n - pZ n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ‖q‖ ^ (n + 1) :=
            hnorm_sum.tsum_le_tsum hterm_le (hgeom_sum.1.mul_left _)
        _ = (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * ∑' n : ℕ, ‖q‖ ^ (n + 1) := tsum_mul_left
        _ ≤ (4 * (B + 1) ^ 7 * ‖t‖ ^ 6) * B :=
            mul_le_mul_of_nonneg_left hgeom_sum.2 (by positivity)
        _ = (4 * (B + 1) ^ 7 * B) * ‖t‖ ^ 6 := by ring
    rw [hid_Z, norm_mul]
    have hM_ge : 4 * (B + 1) ^ 7 * B ≤ M₀ := by
      dsimp only [M₀]
      have h8 : (B + 1) ^ 8 ≤ (B + 1) ^ 10 := pow_le_pow_right₀ (by linarith) (by omega)
      have hBB1 : 4 * (B + 1) ^ 7 * B ≤ 4 * (B + 1) ^ 8 := by
        calc 4 * (B + 1) ^ 7 * B ≤ 4 * (B + 1) ^ 7 * (B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * (B + 1) ^ 8 := by ring
      linarith [pow_pos (by positivity : (0 : ℝ) < B + 1) 10]
    calc ‖t‖ * ‖∑' n : ℕ, (fZ n - pZ n)‖
        ≤ ‖t‖ * ((4 * (B + 1) ^ 7 * B) * ‖t‖ ^ 6) :=
          mul_le_mul_of_nonneg_left htsum_le (norm_nonneg t)
      _ = (4 * (B + 1) ^ 7 * B) * ‖t‖ ^ 7 := by ring
      _ ≤ M₀ * ‖t‖ ^ 7 := mul_le_mul_of_nonneg_right hM_ge (pow_nonneg (norm_nonneg t) 7)
  · -- Part 2: `t ^ 2 * tateShortX (1 + t) q`
    have hlead : t ^ 2 * tateXKernel (1 + t) = 1 + t := by
      have hden : (1 : ℂ) - (1 + t) = -t := by ring
      unfold tateXKernel; rw [hden]; field_simp [ht0]
    let fX : ℕ → ℂ := fun n ↦
      tateXKernel (q ^ (n + 1) * (1 + t)) + tateXKernel (q ^ (n + 1) * (1 + t)⁻¹)
    let pX : ℕ → ℂ := fun n ↦
      2 * eulerianRat1 (q ^ (n + 1)) + eulerianRat3 (q ^ (n + 1)) * t ^ 2 -
        eulerianRat3 (q ^ (n + 1)) * t ^ 3 +
        (eulerianRat5 (q ^ (n + 1)) / 12 + 11 * eulerianRat3 (q ^ (n + 1)) / 12) * t ^ 4
    have hfX_sum : Summable fX :=
      (complex_summable_tateXKernel_shift hq1 (1 + t)).add
        (complex_summable_tateXKernel_shift hq1 (1 + t)⁻¹)
    have hpX_sum : Summable pX :=
      ((((hsE1.mul_left 2).add (hsE3.mul_right (t ^ 2))).sub (hsE3.mul_right (t ^ 3))).add
        (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4)))
    have hpX_tsum : ∑' n : ℕ, pX n =
        2 * tateS 1 q + tateS 3 q * t ^ 2 - tateS 3 q * t ^ 3 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 4 := by
      dsimp only [pX]
      have h1 := hsE1.mul_left 2
      have h2 := hsE3.mul_right (t ^ 2)
      have h3 := hsE3.mul_right (t ^ 3)
      have h4 := (((hsE5.div_const 12).add ((hsE3.mul_left 11).div_const 12)).mul_right (t ^ 4))
      rw [(((h1.add h2).sub h3).tsum_add h4),
        ((h1.add h2).tsum_sub h3),
        (h1.tsum_add h2)]
      simp only [tsum_mul_right, tsum_mul_left, tsum_div_const,
        (hsE5.div_const 12).tsum_add ((hsE3.mul_left 11).div_const 12),
        heul_sum.1, heul_sum.2.1, heul_sum.2.2]
    have hid_X : t ^ 2 * tateShortX (1 + t) q -
        (1 + t + t ^ 2 / 12 + tateS 3 q * t ^ 4 - tateS 3 q * t ^ 5 +
          (tateS 5 q / 12 + 11 * tateS 3 q / 12) * t ^ 6) =
        t ^ 2 * ∑' n : ℕ, (fX n - pX n) := by
      unfold tateShortX
      rw [tateX_eq_series (1 + t) q]
      change t ^ 2 * (tateXKernel (1 + t) + (∑' n : ℕ, fX n) - 2 * tateS 1 q + 1 / 12) - _ = _
      have hsub := hfX_sum.tsum_sub hpX_sum
      rw [hsub, hpX_tsum]
      linear_combination hlead
    have hterm_le : ∀ n : ℕ, ‖fX n - pX n‖ ≤
        (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ‖q‖ ^ (n + 1) := by
      intro n
      obtain ⟨_, _, _, _, _, he0, he1, he2, he3, he4⟩ := hZ_eul (hqn_den n).2
      have hpt : fX n - pX n =
          (-t ^ 5 * (tateZetaKernel (q ^ (n + 1))) ^ 5 * (tateZetaKernel (q ^ (n + 1)) + 1) *
              (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
                4 * t * tateZetaKernel (q ^ (n + 1)) -
                6 * tateZetaKernel (q ^ (n + 1)) - 5) /
            (1 - tateZetaKernel (q ^ (n + 1)) * t) ^ 2) +
          (-t ^ 5 * tateZetaKernel (q ^ (n + 1)) * (tateZetaKernel (q ^ (n + 1)) + 1) ^ 5 *
              (5 * t * (tateZetaKernel (q ^ (n + 1))) ^ 2 +
                6 * t * tateZetaKernel (q ^ (n + 1)) + t +
                6 * tateZetaKernel (q ^ (n + 1)) + 1) /
            (1 + (tateZetaKernel (q ^ (n + 1)) + 1) * t) ^ 2) := by
        dsimp only [fX, pX]
        rw [tateXKernel_mul_one_add_eq (hqn_den n).2 (hden1 n).2,
          tateXKernel_div_one_add_eq (hqn_den n).2 h1pt_ne0 (hden2 n).2]
        have hp_tay := tateXLiePos_taylor4 (t := t) (hden1 n).2
        have hn_tay := tateXLieNeg_taylor4 (t := t) (hden2 n).2
        set wn := tateZetaKernel (q ^ (n + 1))
        linear_combination hp_tay + hn_tay + he0 + he1 * t + he2 * t ^ 2 + he3 * t ^ 3 + he4 * t ^ 4
      rw [hpt]
      set wn := tateZetaKernel (q ^ (n + 1))
      have hwnB1 : ‖wn‖ ≤ B + 1 := (hwn_B n).trans (by linarith)
      have hw1B1 : ‖wn + 1‖ ≤ B + 1 := (norm_add_le wn 1).trans (by rw [norm_one]; linarith [hwn_B n])
      have hd1_sq : (1 / 4 : ℝ) ≤ ‖((1 : ℂ) - wn * t) ^ 2‖ := by
        rw [norm_pow]; nlinarith [(hden1 n).1]
      have hd2_sq : (1 / 4 : ℝ) ≤ ‖((1 : ℂ) + (wn + 1) * t) ^ 2‖ := by
        rw [norm_pow]; nlinarith [(hden2 n).1]
      have hpoly1 : ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖ ≤ 25 * (B + 1) ^ 2 := by
        have ha1 := norm_sub_le ((5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn) 5
        have ha2 := norm_sub_le ((5 : ℂ) * t * wn ^ 2 + 4 * t * wn) (6 * wn)
        have ha3 := norm_add_le ((5 : ℂ) * t * wn ^ 2) (4 * t * wn)
        have hm1 : ‖(5 : ℂ) * t * wn ^ 2‖ ≤ 5 * (B + 1) ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
          calc (5 : ℝ) * ‖t‖ * ‖wn‖ ^ 2 ≤ 5 * 1 * (B + 1) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                  (pow_le_pow_left₀ (norm_nonneg wn) hwnB1 2) (by positivity) (by norm_num)
            _ = 5 * (B + 1) ^ 2 := by ring
        have hm2 : ‖(4 : ℂ) * t * wn‖ ≤ 4 * (B + 1) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          calc (4 : ℝ) * ‖t‖ * ‖wn‖ ≤ 4 * 1 * (B + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                  hwnB1 (norm_nonneg wn) (by norm_num)
            _ = 4 * (B + 1) := by ring
        have hm3 : ‖(6 : ℂ) * wn‖ ≤ 6 * (B + 1) := by
          rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left hwnB1 (by norm_num)
        have hm4 : ‖(5 : ℂ)‖ = 5 := by norm_num
        nlinarith
      have hpoly2 : ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖ ≤ 25 * (B + 1) ^ 2 := by
        have ha1 := norm_add_le ((5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn) 1
        have ha2 := norm_add_le ((5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t) (6 * wn)
        have ha3 := norm_add_le ((5 : ℂ) * t * wn ^ 2 + 6 * t * wn) t
        have ha4 := norm_add_le ((5 : ℂ) * t * wn ^ 2) (6 * t * wn)
        have hm1 : ‖(5 : ℂ) * t * wn ^ 2‖ ≤ 5 * (B + 1) ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
          calc (5 : ℝ) * ‖t‖ * ‖wn‖ ^ 2 ≤ 5 * 1 * (B + 1) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                  (pow_le_pow_left₀ (norm_nonneg wn) hwnB1 2) (by positivity) (by norm_num)
            _ = 5 * (B + 1) ^ 2 := by ring
        have hm2 : ‖(6 : ℂ) * t * wn‖ ≤ 6 * (B + 1) := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          calc (6 : ℝ) * ‖t‖ * ‖wn‖ ≤ 6 * 1 * (B + 1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (ht_half.trans (by norm_num)) (by norm_num))
                  hwnB1 (norm_nonneg wn) (by norm_num)
            _ = 6 * (B + 1) := by ring
        have hm3 : ‖(6 : ℂ) * wn‖ ≤ 6 * (B + 1) := by
          rw [norm_mul, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left hwnB1 (by norm_num)
        rw [norm_one] at ha1
        nlinarith
      have hp1 : ‖-t ^ 5 * wn ^ 5 * (wn + 1) * (5 * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5) /
          (1 - wn * t) ^ 2‖ ≤ 100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1) := by
        rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd1_sq),
          norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
        have hnum : ‖wn‖ ^ 5 * ‖wn + 1‖ * ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖ ≤
            25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1) := by
          have h89 : (B + 1) ^ 8 ≤ (B + 1) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
          calc ‖wn‖ ^ 5 * ‖wn + 1‖ * ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖
              = ‖wn‖ * ((‖wn‖ ^ 4 * ‖wn + 1‖) * ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖) := by ring
            _ ≤ (B * ‖q‖ ^ (n + 1)) * (((B + 1) ^ 4 * (B + 1)) * (25 * (B + 1) ^ 2)) :=
                mul_le_mul (hwn_q n)
                  (mul_le_mul
                    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg wn) hwnB1 4) hw1B1
                      (norm_nonneg _) (by positivity))
                    hpoly1 (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ ≤ ((B + 1) * ‖q‖ ^ (n + 1)) * (25 * (B + 1) ^ 7) := by
                nlinarith [pow_nonneg (norm_nonneg q) (n + 1),
                  pow_pos (by positivity : (0 : ℝ) < B + 1) 7]
            _ = 25 * (B + 1) ^ 8 * ‖q‖ ^ (n + 1) := by ring
            _ ≤ 25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg q) _)
        calc ‖t‖ ^ 5 * ‖wn‖ ^ 5 * ‖wn + 1‖ * ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖
            = (‖wn‖ ^ 5 * ‖wn + 1‖ * ‖(5 : ℂ) * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5‖) * ‖t‖ ^ 5 := by ring
          _ ≤ (25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 5 :=
              mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg t) 5)
          _ = (100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * (1 / 4) := by ring
          _ ≤ (100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * ‖((1 : ℂ) - wn * t) ^ 2‖ :=
              mul_le_mul_of_nonneg_left hd1_sq (by positivity)
      have hp2 : ‖-t ^ 5 * wn * (wn + 1) ^ 5 * (5 * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1) /
          (1 + (wn + 1) * t) ^ 2‖ ≤ 100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1) := by
        rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd2_sq),
          norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
        have hnum : ‖wn‖ * ‖wn + 1‖ ^ 5 * ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖ ≤
            25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1) := by
          have h89 : (B + 1) ^ 8 ≤ (B + 1) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
          calc ‖wn‖ * ‖wn + 1‖ ^ 5 * ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖
              = ‖wn‖ * (‖wn + 1‖ ^ 5 * ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖) := by ring
            _ ≤ (B * ‖q‖ ^ (n + 1)) * ((B + 1) ^ 5 * (25 * (B + 1) ^ 2)) :=
                mul_le_mul (hwn_q n)
                  (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw1B1 5) hpoly2
                    (norm_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ ≤ ((B + 1) * ‖q‖ ^ (n + 1)) * (25 * (B + 1) ^ 7) := by
                nlinarith [pow_nonneg (norm_nonneg q) (n + 1),
                  pow_pos (by positivity : (0 : ℝ) < B + 1) 7]
            _ = 25 * (B + 1) ^ 8 * ‖q‖ ^ (n + 1) := by ring
            _ ≤ 25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1) :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg q) _)
        calc ‖t‖ ^ 5 * ‖wn‖ * ‖wn + 1‖ ^ 5 * ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖
            = (‖wn‖ * ‖wn + 1‖ ^ 5 * ‖(5 : ℂ) * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1‖) * ‖t‖ ^ 5 := by ring
          _ ≤ (25 * (B + 1) ^ 9 * ‖q‖ ^ (n + 1)) * ‖t‖ ^ 5 :=
              mul_le_mul_of_nonneg_right hnum (pow_nonneg (norm_nonneg t) 5)
          _ = (100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * (1 / 4) := by ring
          _ ≤ (100 * (B + 1) ^ 9 * ‖t‖ ^ 5 * ‖q‖ ^ (n + 1)) * ‖((1 : ℂ) + (wn + 1) * t) ^ 2‖ :=
              mul_le_mul_of_nonneg_left hd2_sq (by positivity)
      linarith [norm_add_le
        (-t ^ 5 * wn ^ 5 * (wn + 1) * (5 * t * wn ^ 2 + 4 * t * wn - 6 * wn - 5) / (1 - wn * t) ^ 2)
        (-t ^ 5 * wn * (wn + 1) ^ 5 * (5 * t * wn ^ 2 + 6 * t * wn + t + 6 * wn + 1) /
          (1 + (wn + 1) * t) ^ 2)]
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖fX n - pX n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hgeom_sum.1.mul_left _)
    have htsum_le : ‖∑' n : ℕ, (fX n - pX n)‖ ≤ (200 * (B + 1) ^ 9 * B) * ‖t‖ ^ 5 := by
      calc ‖∑' n : ℕ, (fX n - pX n)‖
          ≤ ∑' n : ℕ, ‖fX n - pX n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ‖q‖ ^ (n + 1) :=
            hnorm_sum.tsum_le_tsum hterm_le (hgeom_sum.1.mul_left _)
        _ = (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * ∑' n : ℕ, ‖q‖ ^ (n + 1) := tsum_mul_left
        _ ≤ (200 * (B + 1) ^ 9 * ‖t‖ ^ 5) * B :=
            mul_le_mul_of_nonneg_left hgeom_sum.2 (by positivity)
        _ = (200 * (B + 1) ^ 9 * B) * ‖t‖ ^ 5 := by ring
    rw [hid_X, norm_mul, norm_pow]
    have hM_ge : 200 * (B + 1) ^ 9 * B ≤ M₀ := by
      dsimp only [M₀]
      have hBB1 : 200 * (B + 1) ^ 9 * B ≤ 200 * (B + 1) ^ 10 := by
        calc 200 * (B + 1) ^ 9 * B ≤ 200 * (B + 1) ^ 9 * (B + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 200 * (B + 1) ^ 10 := by ring
      linarith [pow_pos (by positivity : (0 : ℝ) < B + 1) 10]
    calc ‖t‖ ^ 2 * ‖∑' n : ℕ, (fX n - pX n)‖
        ≤ ‖t‖ ^ 2 * ((200 * (B + 1) ^ 9 * B) * ‖t‖ ^ 5) :=
          mul_le_mul_of_nonneg_left htsum_le (pow_nonneg (norm_nonneg t) 2)
      _ = (200 * (B + 1) ^ 9 * B) * ‖t‖ ^ 7 := by ring
      _ ≤ M₀ * ‖t‖ ^ 7 := mul_le_mul_of_nonneg_right hM_ge (pow_nonneg (norm_nonneg t) 7)

set_option maxHeartbeats 800000 in
/-- **Simultaneous Extraction of `tateC 3 u q` and the Complex Pointwise Short Weierstrass Cubic
`y_s(u, q)² = x_s(u, q)³ + A_short(q) x_s(u, q) + B_short(q)`**:
Proved purely algebraically along `(u, 1 + q^k)` and `(u (1 + q^k), 1 + q^k)` via
`ultrametric_sq_sub_deg6_coeff_zero`. -/
theorem complex_tateC_three_and_shortY_sq_eq_cubic {u q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateC 3 u q =
        2 * tateS 1 q / 3 - 5 * tateS 3 q / 3 + tateShortX u q ^ 2 +
          tateShortX u q / 3 - tateShortY u q - 5 / 144 ∧
      tateShortY u q ^ 2 =
        tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q := by
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  obtain ⟨δ, M, hδ_pos, hδ_half, hM_pos, happrox_u⟩ :=
    complex_tateZeta_and_tateShortX_mul_one_add_approx hq1 hu0 hu_not_pow
  obtain ⟨δ₀, M₀, hδ₀_pos, _, hM₀_pos, happrox_1⟩ :=
    complex_tateZeta_and_tateShortX_one_add_approx hq1
  let δ' : ℝ := min δ δ₀
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₀_pos
  have hpow_tend : Tendsto (fun k : ℕ ↦ ‖q‖ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1
  have hev_small : ∀ᶠ k : ℕ in atTop,
      1 ≤ k ∧ ‖q ^ k‖ < δ' / 4 ∧ ‖q ^ k‖ < (1 - ‖q‖) / 2 := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < δ' / 4 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < (1 - ‖q‖) / 2 :=
      hpow_tend.eventually (gt_mem_nhds (by linarith))
    filter_upwards [Filter.eventually_ge_atTop 1, h1, h2] with k hk1 hkδ hkq
    rw [← norm_pow] at hkδ hkq
    exact ⟨hk1, hkδ, hkq⟩
  have h1pt_not_pow : ∀ {t : ℂ}, t ≠ 0 → ‖t‖ < (1 - ‖q‖) / 2 → ∀ m : ℤ, q ^ m * (1 + t) ≠ 1 := by
    intro t ht0 ht_gap m hm
    rcases m with k | n
    · cases k with
      | zero =>
        simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, one_mul] at hm
        exact ht0 (add_left_cancel (hm.trans (add_zero 1).symm))
      | succ k' =>
        rw [Int.ofNat_eq_natCast, zpow_natCast] at hm
        have hn := congrArg norm hm
        rw [norm_mul, norm_pow, norm_one] at hn
        have hqk : ‖q‖ ^ (k' + 1) ≤ ‖q‖ := by
          simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ k' + 1)
        have h1t : ‖(1 : ℂ) + t‖ ≤ 1 + ‖t‖ := by
          have ha := norm_add_le (1 : ℂ) t; rwa [norm_one] at ha
        have hprod_lt : ‖q‖ ^ (k' + 1) * ‖(1 : ℂ) + t‖ < 1 := by
          calc ‖q‖ ^ (k' + 1) * ‖(1 : ℂ) + t‖ ≤ ‖q‖ * (1 + ‖t‖) :=
                mul_le_mul hqk h1t (norm_nonneg _) (norm_nonneg q)
            _ < ‖q‖ * (1 + (1 - ‖q‖) / 2) := by
                nlinarith [hq0, ht_gap]
            _ < 1 := by nlinarith [hq1, norm_nonneg q]
        linarith
    · rw [zpow_negSucc] at hm
      have hqn_ne : q ^ (n + 1) ≠ 0 := pow_ne_zero _ hq_ne0
      have h1pt_eq : (1 : ℂ) + t = q ^ (n + 1) := by
        apply mul_left_cancel₀ (inv_ne_zero hqn_ne)
        rw [hm, inv_mul_cancel₀ hqn_ne]
      have hrev := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, h1pt_eq, norm_one, norm_neg, norm_pow] at hrev
      have hqn : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega : 1 ≤ n + 1)
      linarith
  obtain ⟨η, hη_pos, hu_shift⟩ := complex_exists_mul_one_add_not_pow hq1 hu0 hu_not_pow
  have hev_η : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < η / 4 := by
    have h1 : ∀ᶠ k : ℕ in atTop, ‖q‖ ^ k < η / 4 :=
      hpow_tend.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with k hk; rwa [← norm_pow] at hk
  set C₁ := tateC 1 u q
  set C₂ := tateC 2 u q
  set C₃ := tateC 3 u q
  set C₄ := tateC 4 u q
  set C₅ := tateC 5 u q
  set D₁ := tateD 1 u q
  set D₂ := tateD 2 u q
  set D₃ := tateD 3 u q
  set D₄ := tateD 4 u q
  set s₁ := tateS 1 q
  set s₃ := tateS 3 q
  set s₅ := tateS 5 q
  set xs := tateShortX u q
  set ys := tateShortY u q
  let A₁ : ℂ → ℂ := fun t ↦ t * (tateZeta u q + tateZeta (1 + t) q - tateZeta (u * (1 + t)) q)
  let B₁ : ℂ → ℂ := fun t ↦
    t ^ 2 * (tateShortX u q + tateShortX (1 + t) q + tateShortX (u * (1 + t)) q)
  have hEq1 : ∀ᶠ k : ℕ in atTop, (A₁ (q ^ k)) ^ 2 - B₁ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_half : ‖t‖ ≤ 1 / 2 := by
      have h1 : δ' ≤ 1 / 2 := (min_le_left δ δ₀).trans hδ_half
      linarith
    have h1pt_ne0 : (1 : ℂ) + t ≠ 0 := by
      intro h0
      have hrev := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev; linarith
    have hsq := complex_tateZeta_add_sub_sq hq0 hq1 hu0 h1pt_ne0 hu_not_pow
      (h1pt_not_pow ht_ne0 hkq) (hu_shift (by linarith))
    dsimp only [A₁, B₁]
    linear_combination t ^ 2 * hsq
  have hA1_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₁ (q ^ k) - ((-1 : ℂ) + (-1 / 2 : ℂ) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₂) * (q ^ k) ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * (q ^ k) ^ 6)‖ ≤
        (M₀ + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := (le_of_lt hkδ).trans (( by linarith : δ' / 4 ≤ δ' ).trans (min_le_left _ _))
    have ht_δ₀ : ‖t‖ ≤ δ₀ := (le_of_lt hkδ).trans (( by linarith : δ' / 4 ≤ δ' ).trans (min_le_right _ _))
    have hZ1 := (happrox_1 ht_ne0 ht_δ₀).1
    have hZu := (happrox_u ht_δ).1
    have hid : A₁ t - ((-1 : ℂ) + (-1 / 2 : ℂ) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₂) * t ^ 3 + ((s₃ + 2 * s₁) / 3 - C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) -
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) := by
      dsimp only [A₁]; ring
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖t * (tateZeta (u * (1 + t)) q -
        (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5))‖ ≤
        M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + t)) q - _‖
          ≤ ‖t‖ * (M * ‖t‖ ^ 6) := mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
        _ = M * ‖t‖ ^ 7 := by ring
    dsimp only [s₁, s₃, s₅] at hZ1 ⊢
    linarith
  have hB1_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₁ (q ^ k) - ((1 : ℂ) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        D₁ * (q ^ k) ^ 3 + (D₂ + s₃) * (q ^ k) ^ 4 + (D₃ - s₃) * (q ^ k) ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        (M₀ + M) * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht_δ : ‖t‖ ≤ δ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_left _ _))
    have ht_δ₀ : ‖t‖ ≤ δ₀ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_right _ _))
    have hX1 := (happrox_1 ht_ne0 ht_δ₀).2
    have hXu := (happrox_u ht_δ).2
    have hid : B₁ t - ((1 : ℂ) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        D₁ * t ^ 3 + (D₂ + s₃) * t ^ 4 + (D₃ - s₃) * t ^ 5 +
        (D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) := by
      dsimp only [B₁, xs]; ring
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖t ^ 2 * (tateShortX (u * (1 + t)) q -
        (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4))‖ ≤ M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + t)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
        _ = M * ‖t‖ ^ 7 := by ring
    dsimp only [s₃, s₅] at hX1 ⊢
    linarith
  obtain ⟨h1_4, h1_5, h1_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₂) ((s₃ + 2 * s₁) / 3 - C₃)
    (-(s₃ + s₁) / 2 - C₄) (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - C₅)
    1 1 (2 * xs + 1 / 12) D₁ (D₂ + s₃) (D₃ - s₃) (D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₁ B₁ (M₀ + M) (by positivity) hEq1 hA1_approx hB1_approx
  let A₂ : ℂ → ℂ := fun t ↦
    t * (tateZeta (u * (1 + t)) q + tateZeta (1 + t) q -
      tateZeta (u * (1 + (2 * t + t ^ 2))) q)
  let B₂ : ℂ → ℂ := fun t ↦
    t ^ 2 * (tateShortX (u * (1 + t)) q + tateShortX (1 + t) q +
      tateShortX (u * (1 + (2 * t + t ^ 2))) q)
  have hT2_le_3t : ∀ {t : ℂ}, ‖t‖ ≤ 1 → ‖(2 : ℂ) * t + t ^ 2‖ ≤ 3 * ‖t‖ := by
    intro t ht1
    have ha := norm_add_le ((2 : ℂ) * t) (t ^ 2)
    rw [norm_mul, Complex.norm_two, norm_pow] at ha
    have ht2 : ‖t‖ ^ 2 ≤ 1 * ‖t‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right ht1 (norm_nonneg t)
    linarith
  have hEq2 : ∀ᶠ k : ℕ in atTop, (A₂ (q ^ k)) ^ 2 - B₂ (q ^ k) = 0 := by
    filter_upwards [hev_small, hev_η] with k ⟨_, hkδ, hkq⟩ hkη
    set t := q ^ k
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht1 : ‖t‖ ≤ 1 := by
      have h1 : δ' ≤ 1 / 2 := (min_le_left δ δ₀).trans hδ_half
      linarith
    have h1pt_ne0 : (1 : ℂ) + t ≠ 0 := by
      intro h0
      have hrev := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev
      have hhalf : ‖t‖ ≤ 1 / 2 := by
        have h1 : δ' ≤ 1 / 2 := (min_le_left δ δ₀).trans hδ_half; linarith
      linarith
    have hT2_η : ‖(2 : ℂ) * t + t ^ 2‖ ≤ η := (hT2_le_3t ht1).trans (by linarith)
    have hprod_eq : (u * (1 + t)) * (1 + t) = u * (1 + (2 * t + t ^ 2)) := by ring
    have hsq := complex_tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu0 h1pt_ne0) h1pt_ne0
      (hu_shift (by linarith)) (h1pt_not_pow ht_ne0 hkq)
      (by rw [hprod_eq]; exact hu_shift hT2_η)
    rw [hprod_eq] at hsq
    dsimp only [A₂, B₂]
    linear_combination t ^ 2 * hsq
  let K_tailA : ℝ := ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖
  let K_tailB : ℝ := 9 * ‖D₃‖ + 89 * ‖D₄‖
  let M₂ : ℝ := M₀ + 1000 * M + K_tailA + K_tailB
  have hA2_approx : ∀ᶠ k : ℕ in atTop,
      ‖A₂ (q ^ k) - ((-1 : ℂ) + (-1 / 2 : ℂ) * (q ^ k) + (2 * s₁ - C₁) * (q ^ k) ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * (q ^ k) ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * (q ^ k) ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * (q ^ k) ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) *
          (q ^ k) ^ 6)‖ ≤ M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    set T₂ := (2 : ℂ) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht1 : ‖t‖ ≤ 1 := by
      have h1 : δ' ≤ 1 / 2 := (min_le_left δ δ₀).trans hδ_half; linarith
    have ht_δ : ‖t‖ ≤ δ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_left _ _))
    have ht_δ₀ : ‖t‖ ≤ δ₀ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_right _ _))
    have hT2_3t : ‖T₂‖ ≤ 3 * ‖t‖ := hT2_le_3t ht1
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_3t.trans ((by linarith : 3 * ‖t‖ ≤ δ').trans (min_le_left _ _))
    have hZ1 := (happrox_1 ht_ne0 ht_δ₀).1
    have hZu := (happrox_u ht_δ).1
    have hZu2 := (happrox_u hT2_δ).1
    let remT : ℂ := C₃ + C₄ * (24 + 8 * t + t ^ 2) +
      C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)
    have hid : A₂ t - ((-1 : ℂ) + (-1 / 2 : ℂ) * t + (2 * s₁ - C₁) * t ^ 2 +
        (-s₁ - C₁ - 3 * C₂) * t ^ 3 +
        ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃) * t ^ 4 +
        (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄) * t ^ 5 +
        (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅) * t ^ 6) =
        (t * tateZeta (1 + t) q -
          (-1 - t / 2 + 2 * s₁ * t ^ 2 - s₁ * t ^ 3 + ((s₃ + 2 * s₁) / 3) * t ^ 4 -
            ((s₃ + s₁) / 2) * t ^ 5 + (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5) * t ^ 6)) +
        t * (tateZeta (u * (1 + t)) q -
          (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5)) -
        t * (tateZeta (u * (1 + T₂)) q -
          (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5)) -
        t ^ 7 * remT := by
      dsimp only [A₂, T₂, remT]; ring
    have hremT_le : ‖t ^ 7 * remT‖ ≤ K_tailA * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remT, K_tailA]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
      have hc4 : ‖(24 : ℂ) + 8 * t + t ^ 2‖ ≤ 33 := by
        have ha1 := norm_add_le ((24 : ℂ) + 8 * t) (t ^ 2)
        have ha2 := norm_add_le (24 : ℂ) (8 * t)
        have hm8 : ‖(8 : ℂ) * t‖ ≤ 8 := by rw [norm_mul, Complex.norm_ofNat]; linarith
        have hm24 : ‖(24 : ℂ)‖ = 24 := by norm_num
        linarith [htpow 2]
      have hc5 : ‖(80 : ℂ) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4‖ ≤ 211 := by
        have h_a := norm_add_le ((80 : ℂ) + 80 * t + 40 * t ^ 2 + 10 * t ^ 3) (t ^ 4)
        have h_b := norm_add_le ((80 : ℂ) + 80 * t + 40 * t ^ 2) (10 * t ^ 3)
        have h_c := norm_add_le ((80 : ℂ) + 80 * t) (40 * t ^ 2)
        have h_d := norm_add_le (80 : ℂ) (80 * t)
        have hm80 : ‖(80 : ℂ) * t‖ ≤ 80 := by rw [norm_mul, Complex.norm_ofNat]; linarith
        have hm40 : ‖(40 : ℂ) * t ^ 2‖ ≤ 40 := by
          rw [norm_mul, Complex.norm_ofNat]; linarith [htpow 2]
        have hm10 : ‖(10 : ℂ) * t ^ 3‖ ≤ 10 := by
          rw [norm_mul, Complex.norm_ofNat]; linarith [htpow 3]
        have hm80_0 : ‖(80 : ℂ)‖ = 80 := by norm_num
        linarith [htpow 4]
      calc ‖C₃ + C₄ * (24 + 8 * t + t ^ 2) +
              C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖
          ≤ ‖C₃ + C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄ * (24 + 8 * t + t ^ 2)‖ +
              ‖C₅ * (80 + 80 * t + 40 * t ^ 2 + 10 * t ^ 3 + t ^ 4)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖C₃‖ + ‖C₄‖ * 33 + ‖C₅‖ * 211 := by rw [norm_mul, norm_mul]; gcongr
        _ = ‖C₃‖ + 33 * ‖C₄‖ + 211 * ‖C₅‖ := by ring
    have hZu2_t : ‖t * (tateZeta (u * (1 + T₂)) q -
        (tateZeta u q + C₁ * T₂ + C₂ * T₂ ^ 2 + C₃ * T₂ ^ 3 + C₄ * T₂ ^ 4 + C₅ * T₂ ^ 5))‖ ≤
        729 * M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ * (M * ‖T₂‖ ^ 6) := mul_le_mul_of_nonneg_left hZu2 (norm_nonneg t)
        _ ≤ ‖t‖ * (M * (3 * ‖t‖) ^ 6) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_3t 6) hM_pos.le)
              (norm_nonneg t)
        _ = 729 * M * ‖t‖ ^ 7 := by ring
    have hZu_t : ‖t * (tateZeta (u * (1 + t)) q -
        (tateZeta u q + C₁ * t + C₂ * t ^ 2 + C₃ * t ^ 3 + C₄ * t ^ 4 + C₅ * t ^ 5))‖ ≤
        M * ‖t‖ ^ 7 := by
      rw [norm_mul]
      calc ‖t‖ * ‖tateZeta (u * (1 + t)) q - _‖
          ≤ ‖t‖ * (M * ‖t‖ ^ 6) := mul_le_mul_of_nonneg_left hZu (norm_nonneg t)
        _ = M * ‖t‖ ^ 7 := by ring
    have hK_nonneg : 0 ≤ K_tailB * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailB]; positivity) (pow_nonneg (norm_nonneg t) 7)
    have hM_nonneg : 0 ≤ M * ‖t‖ ^ 7 := mul_nonneg hM_pos.le (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) hremT_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hZu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₁, s₃, s₅] at hZ1 ⊢
    linarith
  have hB2_approx : ∀ᶠ k : ℕ in atTop,
      ‖B₂ (q ^ k) - ((1 : ℂ) + 1 * (q ^ k) + (2 * xs + 1 / 12) * (q ^ k) ^ 2 +
        (3 * D₁) * (q ^ k) ^ 3 + (D₁ + 5 * D₂ + s₃) * (q ^ k) ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * (q ^ k) ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * (q ^ k) ^ 6)‖ ≤
        M₂ * ‖q ^ k‖ ^ 7 := by
    filter_upwards [hev_small] with k ⟨_, hkδ, _⟩
    set t := q ^ k
    set T₂ := (2 : ℂ) * t + t ^ 2
    have ht_ne0 : t ≠ 0 := pow_ne_zero k hq_ne0
    have ht1 : ‖t‖ ≤ 1 := by
      have h1 : δ' ≤ 1 / 2 := (min_le_left δ δ₀).trans hδ_half; linarith
    have ht_δ : ‖t‖ ≤ δ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_left _ _))
    have ht_δ₀ : ‖t‖ ≤ δ₀ := (le_of_lt hkδ).trans ((by linarith : δ' / 4 ≤ δ').trans (min_le_right _ _))
    have hT2_3t : ‖T₂‖ ≤ 3 * ‖t‖ := hT2_le_3t ht1
    have hT2_δ : ‖T₂‖ ≤ δ := hT2_3t.trans ((by linarith : 3 * ‖t‖ ≤ δ').trans (min_le_left _ _))
    have hX1 := (happrox_1 ht_ne0 ht_δ₀).2
    have hXu := (happrox_u ht_δ).2
    have hXu2 := (happrox_u hT2_δ).2
    let remX : ℂ := D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)
    have hid : B₂ t - ((1 : ℂ) + 1 * t + (2 * xs + 1 / 12) * t ^ 2 +
        (3 * D₁) * t ^ 3 + (D₁ + 5 * D₂ + s₃) * t ^ 4 +
        (4 * D₂ + 9 * D₃ - s₃) * t ^ 5 +
        (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12) * t ^ 6) =
        (t ^ 2 * tateShortX (1 + t) q -
          (1 + t + t ^ 2 / 12 + s₃ * t ^ 4 - s₃ * t ^ 5 +
            (s₅ / 12 + 11 * s₃ / 12) * t ^ 6)) +
        t ^ 2 * (tateShortX (u * (1 + t)) q -
          (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4)) +
        t ^ 2 * (tateShortX (u * (1 + T₂)) q -
          (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4)) +
        t ^ 7 * remX := by
      dsimp only [B₂, T₂, remX, xs]; ring
    have hremX_le : ‖t ^ 7 * remX‖ ≤ K_tailB * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 7)
      dsimp only [remX, K_tailB]
      have htpow : ∀ m : ℕ, ‖t ^ m‖ ≤ 1 := fun m ↦ by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg t) ht1
      have hd3 : ‖(6 : ℂ) + t‖ ≤ 9 := by
        have ha := norm_add_le (6 : ℂ) t
        have hm6 : ‖(6 : ℂ)‖ = 6 := by norm_num
        linarith
      have hd4 : ‖(32 : ℂ) + 24 * t + 8 * t ^ 2 + t ^ 3‖ ≤ 89 := by
        have h_a := norm_add_le ((32 : ℂ) + 24 * t + 8 * t ^ 2) (t ^ 3)
        have h_b := norm_add_le ((32 : ℂ) + 24 * t) (8 * t ^ 2)
        have h_c := norm_add_le (32 : ℂ) (24 * t)
        have hm24 : ‖(24 : ℂ) * t‖ ≤ 24 := by rw [norm_mul, Complex.norm_ofNat]; linarith
        have hm8 : ‖(8 : ℂ) * t ^ 2‖ ≤ 8 := by
          rw [norm_mul, Complex.norm_ofNat]; linarith [htpow 2]
        have hm32 : ‖(32 : ℂ)‖ = 32 := by norm_num
        linarith [htpow 3]
      calc ‖D₃ * (6 + t) + D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖
          ≤ ‖D₃ * (6 + t)‖ + ‖D₄ * (32 + 24 * t + 8 * t ^ 2 + t ^ 3)‖ := norm_add_le _ _
        _ ≤ ‖D₃‖ * 9 + ‖D₄‖ * 89 := by rw [norm_mul, norm_mul]; gcongr
        _ = 9 * ‖D₃‖ + 89 * ‖D₄‖ := by ring
    have hXu2_t : ‖t ^ 2 * (tateShortX (u * (1 + T₂)) q -
        (xs + D₁ * T₂ + D₂ * T₂ ^ 2 + D₃ * T₂ ^ 3 + D₄ * T₂ ^ 4))‖ ≤
        243 * M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + T₂)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖T₂‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu2 (pow_nonneg (norm_nonneg t) 2)
        _ ≤ ‖t‖ ^ 2 * (M * (3 * ‖t‖) ^ 5) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT2_3t 5) hM_pos.le)
              (pow_nonneg (norm_nonneg t) 2)
        _ = 243 * M * ‖t‖ ^ 7 := by ring
    have hXu_t : ‖t ^ 2 * (tateShortX (u * (1 + t)) q -
        (xs + D₁ * t + D₂ * t ^ 2 + D₃ * t ^ 3 + D₄ * t ^ 4))‖ ≤ M * ‖t‖ ^ 7 := by
      rw [norm_mul, norm_pow]
      calc ‖t‖ ^ 2 * ‖tateShortX (u * (1 + t)) q - _‖
          ≤ ‖t‖ ^ 2 * (M * ‖t‖ ^ 5) :=
            mul_le_mul_of_nonneg_left hXu (pow_nonneg (norm_nonneg t) 2)
        _ = M * ‖t‖ ^ 7 := by ring
    have hKA_nonneg : 0 ≤ K_tailA * ‖t‖ ^ 7 :=
      mul_nonneg (by dsimp only [K_tailA]; positivity) (pow_nonneg (norm_nonneg t) 7)
    have hM_nonneg : 0 ≤ M * ‖t‖ ^ 7 :=
      mul_nonneg hM_pos.le (pow_nonneg (norm_nonneg t) 7)
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hremX_le).trans ?_
    refine (add_le_add (add_le_add (norm_add_le _ _) hXu2_t) le_rfl).trans ?_
    dsimp only [M₂, s₃, s₅] at hX1 ⊢
    linarith
  obtain ⟨_, _, h2_6⟩ := ultrametric_sq_sub_deg6_coeff_zero hq0 hq1
    (-1) (-1 / 2) (2 * s₁ - C₁) (-s₁ - C₁ - 3 * C₂) ((s₃ + 2 * s₁) / 3 - 4 * C₂ - 7 * C₃)
    (-(s₃ + s₁) / 2 - C₂ - 12 * C₃ - 15 * C₄)
    (s₅ / 60 + 7 * s₃ / 12 + 2 * s₁ / 5 - 6 * C₃ - 32 * C₄ - 31 * C₅)
    1 1 (2 * xs + 1 / 12) (3 * D₁) (D₁ + 5 * D₂ + s₃) (4 * D₂ + 9 * D₃ - s₃)
    (D₂ + 12 * D₃ + 17 * D₄ + s₅ / 12 + 11 * s₃ / 12)
    A₂ B₂ M₂ (by dsimp only [M₂, K_tailA, K_tailB]; positivity) hEq2 hA2_approx hB2_approx
  have hC1 : C₁ = xs + 2 * s₁ - 1 / 12 := tateC_one_eq hu0 hu_not_pow
  have hC2 : C₂ = ys - xs / 2 + 1 / 24 - s₁ := tateC_two_eq hu0 hu_not_pow
  have hD2 : D₂ = 3 * C₃ + 2 * C₂ := by dsimp [D₂, C₃, C₂, tateD]
  have hD3 : D₃ = 4 * C₄ + 3 * C₃ := by dsimp [D₃, C₄, C₃, tateD]
  have hD4 : D₄ = 5 * C₅ + 4 * C₄ := by dsimp [D₄, C₅, C₄, tateD]
  have hA_eq : tateShortA q = -5 * s₃ - 1 / 48 := tateShortA_eq
  have hB_eq : tateShortB q = -7 * s₅ / 12 + 1 / 864 := complex_tateShortB_eq hq1
  rw [hD2, hC1, hC2] at h1_4
  simp only [hD2, hD3, hD4, hC1, hC2] at h1_5 h1_6 h2_6
  constructor
  · linear_combination -h1_4
  · rw [hA_eq, hB_eq]
    linear_combination -(xs + 2 / 3) * h1_4 - (21 / 4) * h1_5 - (23 / 4) * h1_6 + (3 / 4) * h2_6

theorem complex_tateShortY_sq_eq_cubic {u q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    tateShortY u q ^ 2 =
      tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q :=
  (complex_tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow).2

theorem complex_tateShortCurve_nonsingular {u q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu_not_pow : ∀ m : ℤ, q ^ m * u ≠ 1) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Nonsingular
      (tateShortX u q) (tateShortY u q) := by
  have : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).IsElliptic :=
    complex_shortTateCurve_isElliptic hq0 hq1
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  dsimp [shortWeierstrassCurve]
  linear_combination complex_tateShortY_sq_eq_cubic hq0 hq1 hu0 hu_not_pow

theorem complex_tateZeta_shift_coeffs {u₁ u₂ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    let S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q) =
        tateShortY u₁ q + tateShortY (u₁ * u₂) q ∧
      -S₁₂ * (tateShortX u₁ q - tateShortX (u₁ * u₂) q -
          2 * (tateShortY u₁ q - tateShortY (u₁ * u₂) q)) -
        2 * (tateShortX u₁ q ^ 2 + tateShortX u₁ q * tateShortX (u₁ * u₂) q +
          tateShortX (u₁ * u₂) q ^ 2 + tateShortA q) +
        tateShortY u₁ q + tateShortY (u₁ * u₂) q = 0 := by
  dsimp only
  obtain ⟨δ₁, M₁, hδ₁_pos, _, hM₁_pos, hap₁⟩ :=
    complex_tateZeta_and_tateShortX_mul_one_add_approx hq1 hu₁0 hu₁
  obtain ⟨δ₂, M₂, hδ₂_pos, _, hM₂_pos, hap₁₂⟩ :=
    complex_tateZeta_and_tateShortX_mul_one_add_approx hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  obtain ⟨η₁, hη₁_pos, hsh₁⟩ := complex_exists_mul_one_add_not_pow hq1 hu₁0 hu₁
  obtain ⟨η₂, hη₂_pos, hsh₁₂⟩ :=
    complex_exists_mul_one_add_not_pow hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂
  let δ := min (min δ₁ δ₂) (min η₁ (min η₂ (1 / 2)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hη₁_pos (lt_min hη₂_pos (by norm_num)))
  have hev : ∀ᶠ k : ℕ in atTop, ‖q ^ k‖ < δ := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq1).eventually
      (gt_mem_nhds hδ_pos)
    filter_upwards [ht] with k hk; rwa [← norm_pow] at hk
  set S₁₂ := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
  let A : ℂ → ℂ := fun t ↦
    tateZeta (u₁ * (1 + t)) q + tateZeta u₂ q - tateZeta ((u₁ * u₂) * (1 + t)) q
  let B : ℂ → ℂ := fun t ↦
    tateShortX (u₁ * (1 + t)) q + tateShortX u₂ q + tateShortX ((u₁ * u₂) * (1 + t)) q
  have hEq : ∀ᶠ k : ℕ in atTop, (A (q ^ k)) ^ 2 - B (q ^ k) = 0 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht_half : ‖t‖ < 1 / 2 := hk.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have h1pt_ne0 : (1 : ℂ) + t ≠ 0 := by
      intro h0
      have hrev := norm_sub_norm_le (1 : ℂ) (-t)
      rw [sub_neg_eq_add, h0, norm_zero, norm_one, norm_neg] at hrev; linarith
    have hη₁_le : ‖t‖ ≤ η₁ := hk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη₂_le : ‖t‖ ≤ η₂ := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hprod_eq : (u₁ * (1 + t)) * u₂ = (u₁ * u₂) * (1 + t) := by ring
    have hsq := complex_tateZeta_add_sub_sq hq0 hq1 (mul_ne_zero hu₁0 h1pt_ne0) hu₂0
      (hsh₁ hη₁_le) hu₂ (by rw [hprod_eq]; exact hsh₁₂ hη₂_le)
    rw [hprod_eq] at hsq
    dsimp only [A, B]
    linear_combination hsq
  let KZ : ℝ := M₁ + M₂ + ‖tateC 3 u₁ q‖ + ‖tateC 4 u₁ q‖ + ‖tateC 5 u₁ q‖ +
    ‖tateC 3 (u₁ * u₂) q‖ + ‖tateC 4 (u₁ * u₂) q‖ + ‖tateC 5 (u₁ * u₂) q‖
  let KX : ℝ := M₁ + M₂ + ‖tateD 3 u₁ q‖ + ‖tateD 4 u₁ q‖ +
    ‖tateD 3 (u₁ * u₂) q‖ + ‖tateD 4 (u₁ * u₂) q‖
  let M_tot : ℝ := KZ + KX
  have hdeg2_Z : ∀ {w t : ℂ} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
          tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)‖ ≤ Mw * ‖t‖ ^ 6 →
      ‖tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h6
    have hid : tateZeta (w * (1 + t)) q -
        (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2) =
        (tateZeta (w * (1 + t)) q -
          (tateZeta w q + tateC 1 w q * t + tateC 2 w q * t ^ 2 + tateC 3 w q * t ^ 3 +
            tateC 4 w q * t ^ 4 + tateC 5 w q * t ^ 5)) +
        t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h6_3 : Mw * ‖t‖ ^ 6 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 6 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 3 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 3) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateC 3 w q + tateC 4 w q * t + tateC 5 w q * t ^ 2)‖ ≤
        (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateC 3 w q + tateC 4 w q * t) (tateC 5 w q * t ^ 2)
      have h_b := norm_add_le (tateC 3 w q) (tateC 4 w q * t)
      have hm4 : ‖tateC 4 w q * t‖ ≤ ‖tateC 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      have hm5 : ‖tateC 5 w q * t ^ 2‖ ≤ ‖tateC 5 w q‖ := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_right (norm_nonneg _) (ht_p 2)
      linarith
    refine (norm_add_le _ _).trans ?_
    calc ‖tateZeta (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖
        ≤ Mw * ‖t‖ ^ 3 + (‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h6.trans h6_3) htail
      _ = (Mw + ‖tateC 3 w q‖ + ‖tateC 4 w q‖ + ‖tateC 5 w q‖) * ‖t‖ ^ 3 := by ring
  have hdeg2_X : ∀ {w t : ℂ} {Mw : ℝ}, 0 ≤ Mw → ‖t‖ ≤ 1 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
          tateD 4 w q * t ^ 4)‖ ≤ Mw * ‖t‖ ^ 5 →
      ‖tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2)‖ ≤
        (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
    intro w t Mw hMw ht1 h5
    have hid : tateShortX (w * (1 + t)) q -
        (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2) =
        (tateShortX (w * (1 + t)) q -
          (tateShortX w q + tateD 1 w q * t + tateD 2 w q * t ^ 2 + tateD 3 w q * t ^ 3 +
            tateD 4 w q * t ^ 4)) +
        t ^ 3 * (tateD 3 w q + tateD 4 w q * t) := by ring
    rw [hid]
    have ht_p : ∀ m : ℕ, ‖t‖ ^ m ≤ 1 := fun m ↦ pow_le_one₀ (norm_nonneg t) ht1
    have h5_3 : Mw * ‖t‖ ^ 5 ≤ Mw * ‖t‖ ^ 3 := by
      calc Mw * ‖t‖ ^ 5 = Mw * ‖t‖ ^ 3 * ‖t‖ ^ 2 := by ring
        _ ≤ Mw * ‖t‖ ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left (ht_p 2) (mul_nonneg hMw (pow_nonneg (norm_nonneg t) 3))
        _ = Mw * ‖t‖ ^ 3 := mul_one _
    have htail : ‖t ^ 3 * (tateD 3 w q + tateD 4 w q * t)‖ ≤
        (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg t) 3)
      have h_a := norm_add_le (tateD 3 w q) (tateD 4 w q * t)
      have hm4 : ‖tateD 4 w q * t‖ ≤ ‖tateD 4 w q‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ht1
      linarith
    refine (norm_add_le _ _).trans ?_
    calc ‖tateShortX (w * (1 + t)) q - _‖ + ‖t ^ 3 * _‖
        ≤ Mw * ‖t‖ ^ 3 + (‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 :=
          add_le_add (h5.trans h5_3) htail
      _ = (Mw + ‖tateD 3 w q‖ + ‖tateD 4 w q‖) * ‖t‖ ^ 3 := by ring
  have hA_approx : ∀ᶠ k : ℕ in atTop,
      ‖A (q ^ k) - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * (q ^ k) +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hz1 := hdeg2_Z hM₁_pos.le ht1 (hap₁ hδ₁_le).1
    have hz2 := hdeg2_Z hM₂_pos.le ht1 (hap₁₂ hδ₂_le).1
    have hid : A t - (S₁₂ + (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) * t +
        (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q) * t ^ 2) =
        (tateZeta (u₁ * (1 + t)) q -
          (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2)) -
        (tateZeta ((u₁ * u₂) * (1 + t)) q -
          (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t +
            tateC 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [A, S₁₂]; ring
    rw [hid]
    have hsub := norm_sub_le
      (tateZeta (u₁ * (1 + t)) q - (tateZeta u₁ q + tateC 1 u₁ q * t + tateC 2 u₁ q * t ^ 2))
      (tateZeta ((u₁ * u₂) * (1 + t)) q -
        (tateZeta (u₁ * u₂) q + tateC 1 (u₁ * u₂) q * t + tateC 2 (u₁ * u₂) q * t ^ 2))
    have hKX_nn : 0 ≤ KX * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KX]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KZ]
    linarith
  have hB_approx : ∀ᶠ k : ℕ in atTop,
      ‖B (q ^ k) - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * (q ^ k) +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * (q ^ k) ^ 2)‖ ≤ M_tot * ‖q ^ k‖ ^ 3 := by
    filter_upwards [hev] with k hk
    set t := q ^ k
    have ht1 : ‖t‖ ≤ 1 := hk.le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))) |>.trans (by norm_num)
    have hδ₁_le : ‖t‖ ≤ δ₁ := hk.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ₂_le : ‖t‖ ≤ δ₂ := hk.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hx1 := hdeg2_X hM₁_pos.le ht1 (hap₁ hδ₁_le).2
    have hx2 := hdeg2_X hM₂_pos.le ht1 (hap₁₂ hδ₂_le).2
    have hid : B t - ((tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q) +
        (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) * t +
        (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q) * t ^ 2) =
        (tateShortX (u₁ * (1 + t)) q -
          (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2)) +
        (tateShortX ((u₁ * u₂) * (1 + t)) q -
          (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t +
            tateD 2 (u₁ * u₂) q * t ^ 2)) := by
      dsimp only [B]; ring
    rw [hid]
    have hadd := norm_add_le
      (tateShortX (u₁ * (1 + t)) q -
        (tateShortX u₁ q + tateD 1 u₁ q * t + tateD 2 u₁ q * t ^ 2))
      (tateShortX ((u₁ * u₂) * (1 + t)) q -
        (tateShortX (u₁ * u₂) q + tateD 1 (u₁ * u₂) q * t + tateD 2 (u₁ * u₂) q * t ^ 2))
    have hKZ_nn : 0 ≤ KZ * ‖t‖ ^ 3 :=
      mul_nonneg (by dsimp only [KZ]; positivity) (pow_nonneg (norm_nonneg t) 3)
    dsimp only [M_tot, KX]
    linarith
  obtain ⟨_, hc1, hc2⟩ := ultrametric_sq_sub_deg2_coeff_zero hq0 hq1
    S₁₂ (tateC 1 u₁ q - tateC 1 (u₁ * u₂) q) (tateC 2 u₁ q - tateC 2 (u₁ * u₂) q)
    (tateShortX u₁ q + tateShortX u₂ q + tateShortX (u₁ * u₂) q)
    (tateD 1 u₁ q + tateD 1 (u₁ * u₂) q) (tateD 2 u₁ q + tateD 2 (u₁ * u₂) q)
    A B M_tot (by dsimp only [M_tot, KZ, KX]; positivity) hEq hA_approx hB_approx
  have hC1_1 := tateC_one_eq hu₁0 hu₁
  have hC2_1 := tateC_two_eq hu₁0 hu₁
  have hC3_1 := (complex_tateC_three_and_shortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁).1
  have hC1_12 := tateC_one_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC2_12 := tateC_two_eq (mul_ne_zero hu₁0 hu₂0) hu₁₂
  have hC3_12 := (complex_tateC_three_and_shortY_sq_eq_cubic hq0 hq1 (mul_ne_zero hu₁0 hu₂0) hu₁₂).1
  have hD1_1 : tateD 1 u₁ q = 2 * tateC 2 u₁ q + tateC 1 u₁ q := by dsimp [tateD]; ring
  have hD2_1 : tateD 2 u₁ q = 3 * tateC 3 u₁ q + 2 * tateC 2 u₁ q := by dsimp [tateD]
  have hD1_12 : tateD 1 (u₁ * u₂) q = 2 * tateC 2 (u₁ * u₂) q + tateC 1 (u₁ * u₂) q := by
    dsimp [tateD]; ring
  have hD2_12 : tateD 2 (u₁ * u₂) q = 3 * tateC 3 (u₁ * u₂) q + 2 * tateC 2 (u₁ * u₂) q := by
    dsimp [tateD]
  have hA_eq : tateShortA q = -5 * tateS 3 q - 1 / 48 := tateShortA_eq
  rw [hD1_1, hD1_12, hC1_1, hC2_1, hC1_12, hC2_12] at hc1
  rw [hD2_1, hD2_12, hC1_1, hC2_1, hC3_1, hC1_12, hC2_12, hC3_12] at hc2
  constructor
  · linear_combination (1 / 2 : ℂ) * hc1
  · rw [hA_eq]
    linear_combination hc2

theorem complex_tateZeta_chord_slope {u₁ u₂ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hu₁₂ : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1) :
    (tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q) *
        (tateShortX u₁ q - tateShortX u₂ q) =
      tateShortY u₁ q - tateShortY u₂ q := by
  have h12 := (complex_tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hu₁₂).1
  have hu₂₁ : ∀ m : ℤ, q ^ m * (u₂ * u₁) ≠ 1 := by simpa only [mul_comm] using hu₁₂
  have h21 := (complex_tateZeta_shift_coeffs hq0 hq1 hu₂0 hu₁0 hu₂ hu₁ hu₂₁).1
  rw [mul_comm u₂ u₁] at h21
  linear_combination h12 - h21

theorem complex_tateShort_not_double_root {x q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hcub : x ^ 3 + tateShortA q * x + tateShortB q = 0)
    (hder : 3 * x ^ 2 + tateShortA q = 0) : False := by
  have hΔ_ne : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).Δ ≠ 0 :=
    (complex_shortTateCurve_isElliptic hq0 hq1).isUnit.ne_zero
  rw [shortWeierstrassCurve_Δ] at hΔ_ne
  apply hΔ_ne
  linear_combination
    -16 * ((4 * tateShortA q ^ 2 - 9 * tateShortB q * x + 6 * tateShortA q * x ^ 2) * hder +
      (27 * tateShortB q - 18 * tateShortA q * x) * hcub)

theorem complex_tateShortX_eq_of_eq {u₁ u₂ q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu₁0 : u₁ ≠ 0) (hu₂0 : u₂ ≠ 0)
    (hu₁ : ∀ m : ℤ, q ^ m * u₁ ≠ 1) (hu₂ : ∀ m : ℤ, q ^ m * u₂ ≠ 1)
    (hx : tateShortX u₁ q = tateShortX u₂ q) :
    (∃ m : ℤ, q ^ m * (u₁ * u₂⁻¹) = 1) ∨ (∃ m : ℤ, q ^ m * (u₁ * u₂) = 1) := by
  by_contra hnone
  have hdiff : ∀ m : ℤ, q ^ m * (u₁ * u₂⁻¹) ≠ 1 := fun m hm ↦ hnone (Or.inl ⟨m, hm⟩)
  have hprod : ∀ m : ℤ, q ^ m * (u₁ * u₂) ≠ 1 := fun m hm ↦ hnone (Or.inr ⟨m, hm⟩)
  have hy_eq : tateShortY u₁ q = tateShortY u₂ q := by
    have hch := complex_tateZeta_chord_slope hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
    rw [hx, sub_self, mul_zero] at hch
    exact sub_eq_zero.mp hch.symm
  have hu₂_inv : ∀ m : ℤ, q ^ m * u₂⁻¹ ≠ 1 := by
    intro m hm
    apply hu₂ (-m)
    rw [_root_.zpow_neg]
    have h1 : q ^ m = u₂ := (mul_inv_eq_one₀ hu₂0).mp hm
    rw [h1, inv_mul_cancel₀ hu₂0]
  have hy_neg : tateShortY u₁ q = -tateShortY u₂ q := by
    have hch := complex_tateZeta_chord_slope hq0 hq1 hu₁0 (inv_ne_zero hu₂0) hu₁ hu₂_inv hdiff
    rw [tateShortX_inv, ← hx, sub_self, mul_zero, complex_tateShortY_inv hq1] at hch
    linear_combination -hch
  have hy₁0 : tateShortY u₁ q = 0 := by linear_combination (1 / 2 : ℂ) * (hy_eq + hy_neg)
  have hsq := complex_tateZeta_add_sub_sq hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  obtain ⟨hsh1, hsh2⟩ := complex_tateZeta_shift_coeffs hq0 hq1 hu₁0 hu₂0 hu₁ hu₂ hprod
  rw [← hx] at hsq
  rw [hy₁0] at hsh1 hsh2
  have hder : 3 * tateShortX u₁ q ^ 2 + tateShortA q = 0 := by
    set S := tateZeta u₁ q + tateZeta u₂ q - tateZeta (u₁ * u₂) q
    linear_combination (-1 / 2 : ℂ) * hsh2 + ((2 * S - 1) / 2) * hsh1 +
      (tateShortX (u₁ * u₂) q - tateShortX u₁ q) * hsq
  have hcub : tateShortX u₁ q ^ 3 + tateShortA q * tateShortX u₁ q + tateShortB q = 0 := by
    have hc := complex_tateShortY_sq_eq_cubic hq0 hq1 hu₁0 hu₁
    rw [hy₁0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact complex_tateShort_not_double_root hq0 hq1 hcub hder

theorem complex_tateZeta_tangent_slope {u q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ≠ 1) (hu2 : ∀ m : ℤ, q ^ m * (u * u) ≠ 1) :
    2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
        3 * tateShortX u q ^ 2 + tateShortA q ∧
      tateShortY u q ≠ 0 := by
  have hsq := complex_tateZeta_add_sub_sq hq0 hq1 hu0 hu0 hu hu hu2
  obtain ⟨hsh1, hsh2⟩ := complex_tateZeta_shift_coeffs hq0 hq1 hu0 hu0 hu hu hu2
  have htan : 2 * (2 * tateZeta u q - tateZeta (u * u) q) * tateShortY u q =
      3 * tateShortX u q ^ 2 + tateShortA q := by
    set S := tateZeta u q + tateZeta u q - tateZeta (u * u) q
    have hS : 2 * tateZeta u q - tateZeta (u * u) q = S := by dsimp only [S]; ring
    rw [hS]
    linear_combination (1 / 2 : ℂ) * hsh2 + ((1 - 2 * S) / 2) * hsh1 +
      (tateShortX u q - tateShortX (u * u) q) * hsq
  refine ⟨htan, fun hy0 ↦ ?_⟩
  rw [hy0, mul_zero] at htan
  have hcub : tateShortX u q ^ 3 + tateShortA q * tateShortX u q + tateShortB q = 0 := by
    have hc := complex_tateShortY_sq_eq_cubic hq0 hq1 hu0 hu
    rw [hy0, zero_pow (by norm_num)] at hc
    exact hc.symm
  exact complex_tateShort_not_double_root hq0 hq1 hcub htan.symm

/-- Analytic complex Tate point map `ℂˣ → E_short(q)(ℂ)`. -/
def complexTateShortPoint {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : ℂˣ) :
    (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point := by
  classical
  exact if h : ∃ m : ℤ, q ^ m * (u : ℂ) = 1 then 0
    else Affine.Point.some (tateShortX (u : ℂ) q) (tateShortY (u : ℂ) q)
      (complex_tateShortCurve_nonsingular hq0 hq1 u.ne_zero (fun m hm ↦ h ⟨m, hm⟩))

theorem complexTateShortPoint_of_pow {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : ℂˣ} (h : ∃ m : ℤ, q ^ m * (u : ℂ) = 1) :
    complexTateShortPoint hq0 hq1 u = 0 := by
  unfold complexTateShortPoint; split_ifs; rfl

theorem complexTateShortPoint_of_not_pow {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    {u : ℂˣ} (h : ∀ m : ℤ, q ^ m * (u : ℂ) ≠ 1) :
    complexTateShortPoint hq0 hq1 u =
      Affine.Point.some (tateShortX (u : ℂ) q) (tateShortY (u : ℂ) q)
        (complex_tateShortCurve_nonsingular hq0 hq1 u.ne_zero h) := by
  unfold complexTateShortPoint
  split_ifs with hex
  · obtain ⟨m, hm⟩ := hex; exact (h m hm).elim
  · rfl

theorem complexTateShortPoint_eq_zero_iff {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : ℂˣ) :
    complexTateShortPoint hq0 hq1 u = 0 ↔ ∃ m : ℤ, q ^ m * (u : ℂ) = 1 := by
  unfold complexTateShortPoint
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · constructor
    · intro h0; nomatch h0
    · intro hm; exact (h hm).elim

theorem complexTateShortPoint_zpow_mul {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1)
    (m : ℤ) (u : ℂˣ) :
    complexTateShortPoint hq0 hq1 ((Units.mk0 q (norm_pos_iff.mp hq0)) ^ m * u) =
      complexTateShortPoint hq0 hq1 u := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  have hiff : (∃ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : ℂˣ) : ℂ) = 1) ↔
      (∃ k : ℤ, q ^ k * (u : ℂ) = 1) := by
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + m, ?_⟩
      rwa [zpow_add₀ hq_ne0, mul_assoc]
    · rintro ⟨k, hk⟩
      refine ⟨k - m, ?_⟩
      rwa [sub_eq_add_neg, zpow_add₀ hq_ne0, mul_assoc, ← mul_assoc (q ^ (-m)),
        _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), one_mul]
  by_cases hu : ∃ k : ℤ, q ^ k * (u : ℂ) = 1
  · rw [complexTateShortPoint_of_pow hq0 hq1 (hiff.mpr hu), complexTateShortPoint_of_pow hq0 hq1 hu]
  · have hu' : ∀ k : ℤ, q ^ k * (u : ℂ) ≠ 1 := fun k hk ↦ hu ⟨k, hk⟩
    have hmu' : ∀ k : ℤ, q ^ k * (((Units.mk0 q hq_ne0) ^ m * u : ℂˣ) : ℂ) ≠ 1 :=
      fun k hk ↦ hu (hiff.mp ⟨k, hk⟩)
    rw [complexTateShortPoint_of_not_pow hq0 hq1 hmu', complexTateShortPoint_of_not_pow hq0 hq1 hu']
    simp only [Affine.Point.some.injEq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    exact ⟨complex_tateShortX_zpow_mul hq_ne0 hq1 m, complex_tateShortY_zpow_mul hq_ne0 hq1 m⟩

theorem complexTateShortPoint_inv {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u : ℂˣ) :
    complexTateShortPoint hq0 hq1 u⁻¹ = -complexTateShortPoint hq0 hq1 u := by
  classical
  have hiff : (∃ m : ℤ, q ^ m * ((u⁻¹ : ℂˣ) : ℂ) = 1) ↔ (∃ m : ℤ, q ^ m * (u : ℂ) = 1) := by
    simp only [Units.val_inv_eq_inv_val]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [_root_.zpow_neg]
      have h1 : q ^ m = (u : ℂ) := (mul_inv_eq_one₀ u.ne_zero).mp hm
      rw [h1, inv_mul_cancel₀ u.ne_zero]
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [_root_.zpow_neg]
      have h1 : q ^ m = (u : ℂ)⁻¹ := (mul_eq_one_iff_eq_inv₀ u.ne_zero).mp hm
      rw [h1, inv_inv, mul_inv_cancel₀ u.ne_zero]
  by_cases hu : ∃ m : ℤ, q ^ m * (u : ℂ) = 1
  · rw [complexTateShortPoint_of_pow hq0 hq1 (hiff.mpr hu),
      complexTateShortPoint_of_pow hq0 hq1 hu, neg_zero]
  · have hu' : ∀ m : ℤ, q ^ m * (u : ℂ) ≠ 1 := fun m hm ↦ hu ⟨m, hm⟩
    have hinv' : ∀ m : ℤ, q ^ m * ((u⁻¹ : ℂˣ) : ℂ) ≠ 1 := fun m hm ↦ hu (hiff.mp ⟨m, hm⟩)
    rw [complexTateShortPoint_of_not_pow hq0 hq1 hinv', complexTateShortPoint_of_not_pow hq0 hq1 hu',
      Affine.Point.neg_some, Affine.Point.some.injEq]
    simp only [Units.val_inv_eq_inv_val]
    refine ⟨tateShortX_inv (u : ℂ) q, ?_⟩
    rw [complex_tateShortY_inv hq1]
    simp [Affine.negY, shortWeierstrassCurve]

/-- **Complex Analytic-to-Algebraic Group Homomorphism Theorem (`complexTateShortPoint_mul`)**:
For `0 < ‖q‖ < 1` in `ℂ`, `complexTateShortPoint hq0 hq1` is a group homomorphism from `ℂˣ` to
`(shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.Point` with kernel `q^ℤ`. -/
theorem complexTateShortPoint_mul {q : ℂ} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) (u₁ u₂ : ℂˣ) :
    complexTateShortPoint hq0 hq1 (u₁ * u₂) =
      complexTateShortPoint hq0 hq1 u₁ + complexTateShortPoint hq0 hq1 u₂ := by
  classical
  have hq_ne0 : q ≠ 0 := norm_pos_iff.mp hq0
  let qU : ℂˣ := Units.mk0 q hq_ne0
  by_cases h1 : ∃ m : ℤ, q ^ m * (u₁ : ℂ) = 1
  · obtain ⟨m, hm⟩ := h1
    have hu₁_eq : u₁ = qU ^ (-m) := Units.ext (by
      simp only [qU, _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
    rw [complexTateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, zero_add, hu₁_eq, complexTateShortPoint_zpow_mul]
  · by_cases h2 : ∃ m : ℤ, q ^ m * (u₂ : ℂ) = 1
    · obtain ⟨m, hm⟩ := h2
      have hu₂_eq : u₂ = qU ^ (-m) := Units.ext (by
        simp only [qU, _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0]
        exact (mul_eq_one_iff_eq_inv₀ (zpow_ne_zero m hq_ne0)).mp (by rwa [mul_comm]))
      rw [complexTateShortPoint_of_pow hq0 hq1 ⟨m, hm⟩, add_zero, mul_comm u₁ u₂,
        hu₂_eq, complexTateShortPoint_zpow_mul]
    · by_cases h12 : ∃ m : ℤ, q ^ m * ((u₁ * u₂ : ℂˣ) : ℂ) = 1
      · rw [complexTateShortPoint_of_pow hq0 hq1 h12]
        obtain ⟨m, hm⟩ := h12
        have hu₂_eq : u₂ = qU ^ (-m) * u₁⁻¹ := Units.ext (by
          simp only [qU, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
            Units.val_mk0, _root_.zpow_neg]
          rw [Units.val_mul] at hm
          have hqm_ne : q ^ m ≠ 0 := zpow_ne_zero m hq_ne0
          apply mul_left_cancel₀ (mul_ne_zero hqm_ne u₁.ne_zero)
          calc q ^ m * (u₁ : ℂ) * (u₂ : ℂ)
              = 1 := by linear_combination hm
            _ = (q ^ m * (q ^ m)⁻¹) * ((u₁ : ℂ) * (u₁ : ℂ)⁻¹) := by
                rw [mul_inv_cancel₀ hqm_ne, mul_inv_cancel₀ u₁.ne_zero, one_mul]
            _ = q ^ m * (u₁ : ℂ) * ((q ^ m)⁻¹ * (u₁ : ℂ)⁻¹) := by ring)
        rw [hu₂_eq, complexTateShortPoint_zpow_mul, complexTateShortPoint_inv, add_neg_cancel]
      · have hu₁ : ∀ m : ℤ, q ^ m * (u₁ : ℂ) ≠ 1 := fun m hm ↦ h1 ⟨m, hm⟩
        have hu₂ : ∀ m : ℤ, q ^ m * (u₂ : ℂ) ≠ 1 := fun m hm ↦ h2 ⟨m, hm⟩
        have h12' : ∀ m : ℤ, q ^ m * ((u₁ * u₂ : ℂˣ) : ℂ) ≠ 1 := fun m hm ↦ h12 ⟨m, hm⟩
        have hu₁₂ : ∀ m : ℤ, q ^ m * ((u₁ : ℂ) * (u₂ : ℂ)) ≠ 1 :=
          fun m hm ↦ h12 ⟨m, by simpa only [Units.val_mul] using hm⟩
        have hP₁ := complexTateShortPoint_of_not_pow hq0 hq1 hu₁
        have hP₂ := complexTateShortPoint_of_not_pow hq0 hq1 hu₂
        have hP₁₂ := complexTateShortPoint_of_not_pow hq0 hq1 h12'
        by_cases hx : tateShortX (u₁ : ℂ) q = tateShortX (u₂ : ℂ) q
        · rcases complex_tateShortX_eq_of_eq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hx with
            ⟨m, hm⟩ | ⟨m, hm⟩
          · have hu₂_eq : u₂ = qU ^ m * u₁ := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
              rw [← mul_assoc] at hm
              exact ((mul_inv_eq_one₀ u₂.ne_zero).mp hm).symm)
            have hcomm : u₁ * (qU ^ m * u₁) = qU ^ m * (u₁ * u₁) := Units.ext (by
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]; ring)
            rw [hu₂_eq, hcomm, complexTateShortPoint_zpow_mul, complexTateShortPoint_zpow_mul]
            have hu11' : ∀ k : ℤ, q ^ k * ((u₁ * u₁ : ℂˣ) : ℂ) ≠ 1 := by
              intro k hk
              apply hu₁₂ (k - m)
              rw [hu₂_eq]
              simp only [qU, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] at hk ⊢
              rw [sub_eq_add_neg, zpow_add₀ hq_ne0]
              calc (q ^ k * q ^ (-m)) * ((u₁ : ℂ) * (q ^ m * (u₁ : ℂ)))
                  = q ^ k * (q ^ (-m) * q ^ m) * ((u₁ : ℂ) * (u₁ : ℂ)) := by ring
                _ = q ^ k * ((u₁ : ℂ) * (u₁ : ℂ)) := by
                    rw [_root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero m hq_ne0), mul_one]
                _ = 1 := hk
            have hu11 : ∀ k : ℤ, q ^ k * ((u₁ : ℂ) * (u₁ : ℂ)) ≠ 1 := hu11'
            have hP₁₁ := complexTateShortPoint_of_not_pow hq0 hq1 hu11'
            obtain ⟨htan, hy_ne0⟩ := complex_tateZeta_tangent_slope hq0 hq1 u₁.ne_zero hu₁ hu11
            have hy_ne_neg : tateShortY (u₁ : ℂ) q ≠
                (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.negY
                  (tateShortX (u₁ : ℂ) q) (tateShortY (u₁ : ℂ) q) := by
              simp only [Affine.negY, shortWeierstrassCurve, zero_mul, sub_zero]
              intro heq; apply hy_ne0; linear_combination (1 / 2 : ℂ) * heq
            rw [hP₁₁, hP₁, Affine.Point.add_self_of_Y_ne hy_ne_neg, Affine.Point.some.injEq]
            simp only [Units.val_mul]
            have h2y_ne0 : 2 * tateShortY (u₁ : ℂ) q ≠ 0 := mul_ne_zero (by norm_num) hy_ne0
            have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
                (tateShortX (u₁ : ℂ) q) (tateShortX (u₁ : ℂ) q)
                (tateShortY (u₁ : ℂ) q) (tateShortY (u₁ : ℂ) q) =
                2 * tateZeta (u₁ : ℂ) q - tateZeta ((u₁ : ℂ) * (u₁ : ℂ)) q := by
              rw [Affine.slope_of_Y_ne rfl hy_ne_neg]
              dsimp [Affine.negY, shortWeierstrassCurve]
              have hden : tateShortY (u₁ : ℂ) q -
                  (-tateShortY (u₁ : ℂ) q - 0 * tateShortX (u₁ : ℂ) q - 0) ≠ 0 := by
                intro h0; apply h2y_ne0; linear_combination h0
              rw [div_eq_iff hden]
              linear_combination -htan
            have hsq := complex_tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11
            have hsh1 := (complex_tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₁.ne_zero hu₁ hu₁ hu11).1
            rw [hsl]
            dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
            refine ⟨?_, ?_⟩
            · linear_combination -hsq
            · linear_combination -hsh1 +
                (2 * tateZeta (u₁ : ℂ) q - tateZeta ((u₁ : ℂ) * (u₁ : ℂ)) q) * hsq
          · exact (hu₁₂ m hm).elim
        · rw [hP₁₂, hP₁, hP₂, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq]
          simp only [Units.val_mul]
          have hsub_ne : tateShortX (u₁ : ℂ) q - tateShortX (u₂ : ℂ) q ≠ 0 := sub_ne_zero.mpr hx
          have hch := complex_tateZeta_chord_slope hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsl : (shortWeierstrassCurve (tateShortA q) (tateShortB q)).toAffine.slope
              (tateShortX (u₁ : ℂ) q) (tateShortX (u₂ : ℂ) q)
              (tateShortY (u₁ : ℂ) q) (tateShortY (u₂ : ℂ) q) =
              tateZeta (u₁ : ℂ) q + tateZeta (u₂ : ℂ) q -
                tateZeta ((u₁ : ℂ) * (u₂ : ℂ)) q := by
            rw [Affine.slope_of_X_ne hx, div_eq_iff hsub_ne]
            exact hch.symm
          have hsq := complex_tateZeta_add_sub_sq hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂
          have hsh1 := (complex_tateZeta_shift_coeffs hq0 hq1 u₁.ne_zero u₂.ne_zero hu₁ hu₂ hu₁₂).1
          rw [hsl]
          dsimp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, shortWeierstrassCurve]
          refine ⟨?_, ?_⟩
          · linear_combination -hsq
          · linear_combination -hsh1 +
              (tateZeta (u₁ : ℂ) q + tateZeta (u₂ : ℂ) q -
                tateZeta ((u₁ : ℂ) * (u₂ : ℂ)) q) * hsq

end ComplexTateCubicAndGroupLaw


end TruthMines.Results.MultiplicativeBsdRegulator

end
