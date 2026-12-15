import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import TruthMines.UnconditionalPrimeGaps.DirichletLBounds
import TruthMines.UnconditionalPrimeGaps.BorelCaratheodoryAndLogDeriv

/-!
# Explicit Zero-Free Regions for `ζ(s)` and `L(s, χ)` (Hadamard-Free)

Combines `DirichletLBounds` and `BorelCaratheodoryAndLogDeriv.landau_logDeriv_bound_with_zeros`
with the 3-4-1 trigonometric inequality and complex-conjugate zero pairing to establish explicit
classical de la Vallée Poussin zero-free regions for `riemannZeta` and `LFunction χ` with zero
Hadamard factorization or Stirling asymptotics.
-/

set_option autoImplicit false

open scoped BigOperators LSeries.notation ComplexConjugate
open Complex DirichletCharacter ArithmeticFunction Metric Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Logarithmic scale and elementary `log` inequalities -/

/-- Logarithmic height-conductor scale `log(q * (|t| + 4)) + 60 ≥ 60` (for `q ≥ 1`). -/
noncomputable def logScale (q : ℕ) (t : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (|t| + 4)) + 60

/-- Explicit zero-free region constant `c = 10⁻⁶`. -/
noncomputable def cZFR : ℝ := 1 / 1000000

lemma cZFR_pos : 0 < cZFR := by norm_num [cZFR]

lemma sixty_le_logScale {q : ℕ} (hq : 1 ≤ q) (t : ℝ) : 60 ≤ logScale q t := by
  dsimp [logScale]
  have h1 : (1 : ℝ) ≤ (q : ℝ) * (|t| + 4) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have ht4 : (4 : ℝ) ≤ |t| + 4 := by linarith [abs_nonneg t]
    nlinarith
  linarith [Real.log_nonneg h1]

lemma logScale_pos {q : ℕ} (hq : 1 ≤ q) (t : ℝ) : 0 < logScale q t :=
  lt_of_lt_of_le (by norm_num) (sixty_le_logScale hq t)

lemma log_two_pow_le (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hk : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [hexp]
    exact pow_le_pow_left₀ (by norm_num) h2 k
  rw [← Real.log_exp (k : ℝ)]
  exact Real.log_le_log (by positivity) hk

lemma log_thirty_two_le_five : Real.log 32 ≤ 5 := by
  have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
  rw [this]; exact_mod_cast log_two_pow_le 5

lemma log_fifty_thousand_le_sixteen : Real.log 50000 ≤ 16 := by
  have hle : (50000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
  exact (Real.log_le_log (by norm_num) hle).trans (by exact_mod_cast log_two_pow_le 16)

lemma log_le_div_thirty_two_add_five {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x / 32 + 5 := by
  have hsplit : Real.log x = Real.log (x / 32) + Real.log 32 := by
    rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  have h1 : Real.log (x / 32) ≤ x / 32 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith [log_thirty_two_le_five]

lemma logScale_two_mul_le {q : ℕ} (hq : 1 ≤ q) (t : ℝ) :
    logScale q (2 * t) ≤ logScale q t + 1 := by
  dsimp [logScale]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have h1 : (q : ℝ) * (|2 * t| + 4) ≤ 2 * ((q : ℝ) * (|t| + 4)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg t]
  have hlog : Real.log ((q : ℝ) * (|2 * t| + 4)) ≤
      Real.log (2 * ((q : ℝ) * (|t| + 4))) :=
    Real.log_le_log (by positivity) h1
  have hlog2 : Real.log 2 ≤ 1 := by simpa using log_two_pow_le 1
  have hrhs : Real.log (2 * ((q : ℝ) * (|t| + 4))) =
      Real.log 2 + Real.log ((q : ℝ) * (|t| + 4)) :=
    Real.log_mul (by norm_num) (by positivity)
  rw [hrhs] at hlog
  linarith

/-! ### 2. List real-part sum helpers -/

lemma list_sum_re_nonneg {s₀ : ℂ} (l : List ℂ)
    (hall : ∀ r ∈ l, 0 ≤ ((s₀ - r)⁻¹).re) :
    0 ≤ ((l.map fun r => (s₀ - r)⁻¹).sum).re := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_re]
      exact add_nonneg (hall a List.mem_cons_self)
        (ih (fun r hr => hall r (List.mem_cons.mpr (Or.inr hr))))

lemma list_sum_re_ge_of_mem {s₀ : ℂ} (l : List ℂ)
    (hall : ∀ r ∈ l, 0 ≤ ((s₀ - r)⁻¹).re) {ρ : ℂ} (hρ : ρ ∈ l) :
    ((s₀ - ρ)⁻¹).re ≤ ((l.map fun r => (s₀ - r)⁻¹).sum).re := by
  induction l with
  | nil => cases hρ
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_re]
      have hall_t : ∀ r ∈ t, 0 ≤ ((s₀ - r)⁻¹).re :=
        fun r hr => hall r (List.mem_cons.mpr (Or.inr hr))
      rcases List.mem_cons.mp hρ with rfl | hρt
      · linarith [list_sum_re_nonneg t hall_t]
      · linarith [hall a List.mem_cons_self, ih hall_t hρt]

lemma list_sum_re_ge_of_two_mem {s₀ : ℂ} (l : List ℂ)
    (hall : ∀ r ∈ l, 0 ≤ ((s₀ - r)⁻¹).re) {ρ₁ ρ₂ : ℂ}
    (hne : ρ₁ ≠ ρ₂) (h1 : ρ₁ ∈ l) (h2 : ρ₂ ∈ l) :
    ((s₀ - ρ₁)⁻¹).re + ((s₀ - ρ₂)⁻¹).re ≤ ((l.map fun r => (s₀ - r)⁻¹).sum).re := by
  induction l with
  | nil => cases h1
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, add_re]
      have hall_t : ∀ r ∈ t, 0 ≤ ((s₀ - r)⁻¹).re :=
        fun r hr => hall r (List.mem_cons.mpr (Or.inr hr))
      rcases List.mem_cons.mp h1 with rfl | h1t
      · have h2t : ρ₂ ∈ t := (List.mem_cons.mp h2).resolve_left hne.symm
        linarith [list_sum_re_ge_of_mem t hall_t h2t]
      · rcases List.mem_cons.mp h2 with rfl | h2t
        · linarith [list_sum_re_ge_of_mem t hall_t h1t]
        · linarith [hall a List.mem_cons_self, ih hall_t h1t h2t]

/-! ### 3. Entire regularized Riemann zeta `(s - 1) * ζ(s)` and Landau bounds -/

/-- Entire regularization `regZeta s = (s - 1) * ζ(s)` for `s ≠ 1`, and `regZeta 1 = 1`. -/
noncomputable def regZeta : ℂ → ℂ :=
  Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1

lemma regZeta_one : regZeta 1 = 1 := by simp [regZeta]

lemma regZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : regZeta s = (s - 1) * riemannZeta s := by
  simp [regZeta, hs]

lemma differentiable_regZeta : Differentiable ℂ regZeta := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · refine DifferentiableAt.congr_of_eventuallyEq
      (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs))) ?_
    filter_upwards [eventually_ne_nhds hs] with w hw using regZeta_of_ne_one hw
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw1 : w ≠ 1 := Set.mem_compl_singleton_iff.mp hw
      refine DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hw1))) ?_
      filter_upwards [eventually_ne_nhds hw1] with u hu using regZeta_of_ne_one hu
    · simpa only [regZeta, continuousAt_update_same] using riemannZeta_residue_one

lemma norm_regZeta_le_of_half_le_re {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    ‖regZeta z‖ ≤ 1 + 3 * ‖z‖ * (‖z‖ + 1) := by
  rcases eq_or_ne z 1 with rfl | hz1
  · rw [regZeta_one, norm_one]; norm_num
  · have hre_pos : 0 < z.re := by linarith
    have h1 := norm_riemannZeta_sub_pole_le_of_re_pos hre_pos hz1
    have hsub : regZeta z - 1 = (z - 1) * (riemannZeta z - 1 / (z - 1)) := by
      rw [regZeta_of_ne_one hz1]
      have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hne]
    have hinv_le : 1 + 1 / z.re ≤ 3 := by
      have : 1 / z.re ≤ 2 := (div_le_iff₀ hre_pos).mpr (by linarith)
      linarith
    have hzm1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
    calc ‖regZeta z‖ = ‖(regZeta z - 1) + 1‖ := by ring_nf
      _ ≤ ‖regZeta z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = 1 + ‖z - 1‖ * ‖riemannZeta z - 1 / (z - 1)‖ := by rw [hsub, norm_mul, norm_one, add_comm]
      _ ≤ 1 + (‖z‖ + 1) * (‖z‖ * 3) := by
          have hb : ‖riemannZeta z - 1 / (z - 1)‖ ≤ ‖z‖ * 3 :=
            h1.trans (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg z))
          linarith [mul_le_mul hzm1 hb (norm_nonneg _) (by positivity)]
      _ = 1 + 3 * ‖z‖ * (‖z‖ + 1) := by ring

lemma logDeriv_regZeta_eq {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s = 1 / (s - 1) - deriv regZeta s / regZeta s := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd : HasDerivAt regZeta (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s := by
    have hprod := ((hasDerivAt_id s).sub_const (1 : ℂ)).mul (differentiableAt_riemannZeta hs1).hasDerivAt
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs1] with w hw using regZeta_of_ne_one hw
  rw [hd.deriv, regZeta_of_ne_one hs1]
  field_simp [hne, hζ]
  ring

/-- Near `s = 1`, `ζ(s)` has no zeros on `‖s - 1‖ ≤ 1 / 4`. -/
theorem riemannZeta_ne_zero_of_norm_sub_one_le_quarter {s : ℂ} (hs : ‖s - 1‖ ≤ 1 / 4) :
    riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_one_ne_zero
  intro h0
  have hre : 3 / 4 ≤ s.re := by
    have h1 : |s.re - 1| ≤ ‖s - 1‖ := by simpa [sub_re] using Complex.abs_re_le_norm (s - 1)
    linarith [(abs_le.mp (h1.trans hs)).1]
  have hnorm_s : ‖s‖ ≤ 5 / 4 := by
    calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
      _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith
  have hb := norm_riemannZeta_sub_pole_le_of_re_pos (by linarith : 0 < s.re) hs1
  rw [h0, zero_sub, norm_neg, one_div, norm_inv] at hb
  have hne : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
  have hinv_ge : (4 : ℝ) ≤ ‖s - 1‖⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hne]; linarith
  have hrhs_lt : ‖s‖ * (1 + 1 / s.re) < 4 := by
    have h1 : 1 + 1 / s.re ≤ 7 / 3 := by
      have : 1 / s.re ≤ 4 / 3 := (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
    calc ‖s‖ * (1 + 1 / s.re) ≤ (5 / 4) * (7 / 3) :=
          mul_le_mul hnorm_s h1 (by positivity) (by norm_num)
      _ < 4 := by norm_num
  linarith

/-- Landau upper bounds on `(-ζ'/ζ(s₀)).re` (`1 < s₀.re ≤ 2`), both unconditional and
with a zero `ρ ∈ closedBall s₀ (1 / 6)` (`ρ ≠ 1`, `ζ(ρ) = 0`). -/
lemma re_neg_logDeriv_riemannZeta_bounds {s₀ : ℂ} (hs1 : 1 < s₀.re) (hs2 : s₀.re ≤ 2) :
    let M : ℝ := 32 * (|s₀.im| + 4) ^ 2 / (s₀.re - 1) ^ 2
    ((-deriv riemannZeta s₀ / riemannZeta s₀).re ≤
      (1 / (s₀ - 1)).re + 384 * Real.log M) ∧
    (∀ ρ ∈ closedBall s₀ (1 / 6), ρ ≠ 1 → riemannZeta ρ = 0 →
      (-deriv riemannZeta s₀ / riemannZeta s₀).re ≤
        (1 / (s₀ - 1)).re + 384 * Real.log M - ((s₀ - ρ)⁻¹).re) := by
  intro M
  have hs₀_ne1 : s₀ ≠ 1 := fun h => by subst h; simp at hs1
  have hζ_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs1.le
  have hreg_ne : regZeta s₀ ≠ 0 := by
    rw [regZeta_of_ne_one hs₀_ne1]; exact mul_ne_zero (sub_ne_zero.mpr hs₀_ne1) hζ_ne
  have hδ_pos : 0 < s₀.re - 1 := sub_pos.mpr hs1
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]; rw [one_le_div (sq_pos_of_pos hδ_pos)]
    have h2 : (s₀.re - 1) ^ 2 ≤ 1 := by nlinarith
    have h3 : (16 : ℝ) ≤ (|s₀.im| + 4) ^ 2 := by nlinarith [abs_nonneg s₀.im]
    nlinarith
  have hinv_s₀ : ‖(regZeta s₀)⁻¹‖ ≤ 2 / (s₀.re - 1) ^ 2 := by
    rw [regZeta_of_ne_one hs₀_ne1, mul_inv, norm_mul, norm_inv]
    have h1 : s₀.re - 1 ≤ ‖s₀ - 1‖ := by
      have := (le_abs_self (s₀ - 1).re).trans (Complex.abs_re_le_norm (s₀ - 1))
      simpa [sub_re] using this
    have h1' : ‖s₀ - 1‖⁻¹ ≤ 1 / (s₀.re - 1) := by rw [one_div]; exact inv_anti₀ hδ_pos h1
    have h2 := inv_norm_riemannZeta_le hs1
    have h2' : 1 + 1 / (s₀.re - 1) ≤ 2 / (s₀.re - 1) := by
      have : 1 ≤ 1 / (s₀.re - 1) := (le_div_iff₀ hδ_pos).mpr (by linarith)
      have hsp : 2 / (s₀.re - 1) = 1 / (s₀.re - 1) + 1 / (s₀.re - 1) := by ring
      linarith
    calc ‖s₀ - 1‖⁻¹ * ‖(riemannZeta s₀)⁻¹‖
        ≤ (1 / (s₀.re - 1)) * (2 / (s₀.re - 1)) :=
          mul_le_mul h1' (h2.trans h2') (norm_nonneg _) (by positivity)
      _ = 2 / (s₀.re - 1) ^ 2 := by field_simp [hδ_pos.ne']
  have hbound : ∀ z ∈ closedBall s₀ (1 / 2), ‖regZeta z / regZeta s₀‖ ≤ M := by
    intro z hz
    have hdist : ‖z - s₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := by simpa [sub_re] using Complex.abs_re_le_norm (z - s₀)
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hz_norm : ‖z‖ ≤ |s₀.im| + 5 / 2 := by
      have hs0_norm : ‖s₀‖ ≤ s₀.re + |s₀.im| := by
        calc ‖s₀‖ = ‖(s₀.re : ℂ) + (s₀.im : ℂ) * I‖ := by rw [re_add_im]
          _ ≤ ‖(s₀.re : ℂ)‖ + ‖(s₀.im : ℂ) * I‖ := norm_add_le _ _
          _ = s₀.re + |s₀.im| := by
              rw [norm_real, Real.norm_of_nonneg (by linarith), norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ |s₀.im| + 5 / 2 := by linarith
    have hnum : ‖regZeta z‖ ≤ 16 * (|s₀.im| + 4) ^ 2 := by
      have h1 := norm_regZeta_le_of_half_le_re hz_re
      nlinarith [abs_nonneg s₀.im, norm_nonneg z]
    rw [div_eq_mul_inv, norm_mul]
    calc ‖regZeta z‖ * ‖(regZeta s₀)⁻¹‖
        ≤ (16 * (|s₀.im| + 4) ^ 2) * (2 / (s₀.re - 1) ^ 2) :=
          mul_le_mul hnum hinv_s₀ (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  rcases landau_logDeriv_bound_with_zeros (by norm_num : (0 : ℝ) < 1 / 2) hM_ge1
    differentiable_regZeta.differentiableOn hreg_ne hbound with ⟨zeros, hmem, hall_z, hld⟩
  have h16_eq : ((1 / 2 : ℝ) / 3) = 1 / 6 := by norm_num
  rw [h16_eq] at hmem hall_z
  have hld0 := hld s₀ (Metric.mem_closedBall_self (by norm_num)) hreg_ne
  have h192 : 192 * Real.log M / (1 / 2 : ℝ) = 384 * Real.log M := by ring
  rw [h192] at hld0
  have hall_nn : ∀ r ∈ zeros, 0 ≤ ((s₀ - r)⁻¹).re := by
    intro r hr
    rcases hmem r hr with ⟨_, hr0⟩
    have hr_ne1 : r ≠ 1 := fun h => by subst h; rw [regZeta_one] at hr0; exact one_ne_zero hr0
    have hζr : riemannZeta r = 0 :=
      (mul_eq_zero.mp (by rwa [regZeta_of_ne_one hr_ne1] at hr0)).resolve_left (sub_ne_zero.mpr hr_ne1)
    have hr_lt : r.re < 1 := by
      by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge hζr
    rw [Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  have hre_diff : -(deriv regZeta s₀ / regZeta s₀).re +
      ((zeros.map fun r => (s₀ - r)⁻¹).sum).re ≤ 384 * Real.log M := by
    have h1 := abs_re_le_norm (deriv regZeta s₀ / regZeta s₀ - (zeros.map fun r => (s₀ - r)⁻¹).sum)
    have h2 := (abs_le.mp (h1.trans hld0)).1
    rw [sub_re] at h2; linarith
  rw [logDeriv_regZeta_eq hs₀_ne1 hζ_ne, sub_re]
  refine ⟨by linarith [list_sum_re_nonneg zeros hall_nn], ?_⟩
  intro ρ hρ_ball hρ1 hζρ
  have hreg_ρ : regZeta ρ = 0 := by rw [regZeta_of_ne_one hρ1, hζρ, mul_zero]
  have hρ_in : ρ ∈ zeros := hall_z ρ hρ_ball hreg_ρ
  linarith [list_sum_re_ge_of_mem zeros hall_nn hρ_in]

/-- Landau upper bounds on `(-L'/L(s₀, χ)).re` (`q ≥ 2`, `χ ≠ 1`, `1 < s₀.re ≤ 2`) with 0, 1, or 2 zeros. -/
lemma re_neg_logDeriv_LFunction_bounds {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₀ : ℂ} (hs1 : 1 < s₀.re) (hs2 : s₀.re ≤ 2) :
    let M : ℝ := 6 * (q : ℝ) * (|s₀.im| + 4) / (s₀.re - 1)
    ((-deriv (LFunction χ) s₀ / LFunction χ s₀).re ≤ 384 * Real.log M) ∧
    (∀ ρ ∈ closedBall s₀ (1 / 6), LFunction χ ρ = 0 →
      (-deriv (LFunction χ) s₀ / LFunction χ s₀).re ≤ 384 * Real.log M - ((s₀ - ρ)⁻¹).re) ∧
    (∀ ρ₁ ∈ closedBall s₀ (1 / 6), ∀ ρ₂ ∈ closedBall s₀ (1 / 6),
      ρ₁ ≠ ρ₂ → LFunction χ ρ₁ = 0 → LFunction χ ρ₂ = 0 →
      (-deriv (LFunction χ) s₀ / LFunction χ s₀).re ≤
        384 * Real.log M - ((s₀ - ρ₁)⁻¹).re - ((s₀ - ρ₂)⁻¹).re) := by
  intro M
  have hδ_pos : 0 < s₀.re - 1 := sub_pos.mpr hs1
  have hLs₀ : LFunction χ s₀ ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs1.le
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]; rw [one_le_div hδ_pos]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have him : (4 : ℝ) ≤ |s₀.im| + 4 := by linarith [abs_nonneg s₀.im]
    nlinarith
  have hinv : ‖(LFunction χ s₀)⁻¹‖ ≤ 2 / (s₀.re - 1) := by
    have h1 := inv_norm_LFunction_le χ hs1
    have h2 : 1 ≤ 1 / (s₀.re - 1) := (le_div_iff₀ hδ_pos).mpr (by linarith)
    have hsp : 2 / (s₀.re - 1) = 1 / (s₀.re - 1) + 1 / (s₀.re - 1) := by ring
    linarith
  have hbound : ∀ z ∈ closedBall s₀ (1 / 2), ‖LFunction χ z / LFunction χ s₀‖ ≤ M := by
    intro z hz
    have hdist : ‖z - s₀‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := by simpa [sub_re] using Complex.abs_re_le_norm (z - s₀)
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hz_norm : ‖z‖ ≤ |s₀.im| + 4 := by
      have hs0_norm : ‖s₀‖ ≤ s₀.re + |s₀.im| := by
        calc ‖s₀‖ = ‖(s₀.re : ℂ) + (s₀.im : ℂ) * I‖ := by rw [re_add_im]
          _ ≤ ‖(s₀.re : ℂ)‖ + ‖(s₀.im : ℂ) * I‖ := norm_add_le _ _
          _ = s₀.re + |s₀.im| := by
              rw [norm_real, Real.norm_of_nonneg (by linarith), norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ |s₀.im| + 4 := by linarith
    have hinv_re : 1 + 1 / z.re ≤ 3 := by
      have : 1 / z.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hnum : ‖LFunction χ z‖ ≤ 3 * (q : ℝ) * (|s₀.im| + 4) := by
      have h1 := norm_LFunction_le_of_re_pos hq hχ (by linarith : 0 < z.re)
      calc ‖LFunction χ z‖ ≤ (q : ℝ) * ‖z‖ * (1 + 1 / z.re) := h1
        _ ≤ (q : ℝ) * (|s₀.im| + 4) * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_norm (Nat.cast_nonneg q)) hinv_re (by positivity) (by positivity)
        _ = 3 * (q : ℝ) * (|s₀.im| + 4) := by ring
    rw [div_eq_mul_inv, norm_mul]
    calc ‖LFunction χ z‖ * ‖(LFunction χ s₀)⁻¹‖
        ≤ (3 * (q : ℝ) * (|s₀.im| + 4)) * (2 / (s₀.re - 1)) :=
          mul_le_mul hnum hinv (norm_nonneg _) (by positivity)
      _ = M := by dsimp [M]; ring
  rcases landau_logDeriv_bound_with_zeros (by norm_num : (0 : ℝ) < 1 / 2) hM_ge1
    (differentiable_LFunction hχ).differentiableOn hLs₀ hbound with ⟨zeros, hmem, hall_z, hld⟩
  have h16_eq : ((1 / 2 : ℝ) / 3) = 1 / 6 := by norm_num
  rw [h16_eq] at hmem hall_z
  have hld0 := hld s₀ (Metric.mem_closedBall_self (by norm_num)) hLs₀
  have h192 : 192 * Real.log M / (1 / 2 : ℝ) = 384 * Real.log M := by ring
  rw [h192] at hld0
  have hall_nn : ∀ r ∈ zeros, 0 ≤ ((s₀ - r)⁻¹).re := by
    intro r hr
    rcases hmem r hr with ⟨_, hr0⟩
    have hre_lt : r.re < 1 := by
      by_contra hge; push Not at hge
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hr0
    rw [Complex.inv_re]
    exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  have hbase : -(deriv (LFunction χ) s₀ / LFunction χ s₀).re +
      ((zeros.map fun r => (s₀ - r)⁻¹).sum).re ≤ 384 * Real.log M := by
    have h1 := abs_re_le_norm (deriv (LFunction χ) s₀ / LFunction χ s₀ -
      (zeros.map fun r => (s₀ - r)⁻¹).sum)
    have h2 := (abs_le.mp (h1.trans hld0)).1
    rw [sub_re] at h2; linarith
  have hneg_eq : (-deriv (LFunction χ) s₀ / LFunction χ s₀).re =
      -(deriv (LFunction χ) s₀ / LFunction χ s₀).re := by rw [neg_div, neg_re]
  refine ⟨by rw [hneg_eq]; linarith [list_sum_re_nonneg zeros hall_nn], ?_, ?_⟩
  · intro ρ hρ_ball hρ0
    rw [hneg_eq]; linarith [list_sum_re_ge_of_mem zeros hall_nn (hall_z ρ hρ_ball hρ0)]
  · intro ρ₁ hρ₁_ball ρ₂ hρ₂_ball hne h0₁ h0₂
    rw [hneg_eq]
    linarith [list_sum_re_ge_of_two_mem zeros hall_nn hne (hall_z ρ₁ hρ₁_ball h0₁) (hall_z ρ₂ hρ₂_ball h0₂)]

/-! ### 4. Positivity of Dirichlet series combinations on `Re(s) > 1` -/

lemma neg_logDeriv_LFunction_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -deriv (LFunction χ) s / LFunction χ s = L (↗χ * ↗Λ) s := by
  have hderiv : deriv (LFunction χ) s = deriv (L ↗χ) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
      using LFunction_eq_LSeries χ hw
  rw [hderiv, LFunction_eq_LSeries χ hs, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

lemma re_LSeries_term_vonMangoldt {σ : ℝ} (c t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.term ↗Λ ((σ : ℂ) + (c : ℂ) * I * (t : ℂ)) n).re =
      Λ n * (n : ℝ) ^ (-σ) * Real.cos (-(c * t * Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, ← Complex.cpow_neg]
  have hsplit : -((σ : ℂ) + (c : ℂ) * I * (t : ℂ)) = (-σ : ℂ) + (-((c : ℂ) * I * (t : ℂ))) := by ring
  rw [hsplit, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
  have hr : (n : ℂ) ^ (-σ : ℂ) = ((n : ℝ) ^ (-σ) : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
  have hi : (n : ℂ) ^ (-((c : ℂ) * I * (t : ℂ))) =
      Complex.exp (((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn_pos.le]
    congr 1; push_cast; ring
  rw [hr, hi, Complex.exp_mul_I]
  have hre_cos : (Complex.cos ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) +
      Complex.sin ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) * I).re =
      Real.cos (-(c * t * Real.log (n : ℝ))) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one,
      sub_self, add_zero]
  have hmul : (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) *
      (Complex.cos ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) +
       Complex.sin ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) * I)) =
      ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) *
      (Complex.cos ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) +
       Complex.sin ((-(c * t * Real.log (n : ℝ)) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [hmul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_cos]

lemma re_three_four_one_zeta_nonneg {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        4 * (-deriv riemannZeta ((σ : ℂ) + I * (t : ℂ)) / riemannZeta ((σ : ℂ) + I * (t : ℂ))).re +
        (-deriv riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ)) / riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := by simp [hσ]
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
      ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,
      ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs2]
  have hsum0 := (hasSum_re (LSeriesSummable_vonMangoldt hs0).hasSum).mul_left 3
  have hsum1 := (hasSum_re (LSeriesSummable_vonMangoldt hs1).hasSum).mul_left 4
  have hsum2 := hasSum_re (LSeriesSummable_vonMangoldt hs2).hasSum
  dsimp only [LSeries]
  rw [← ((hsum0.add hsum1).add hsum2).tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have h0 := re_LSeries_term_vonMangoldt (σ := σ) 0 t hn
  have h1 := re_LSeries_term_vonMangoldt (σ := σ) 1 t hn
  have h2 := re_LSeries_term_vonMangoldt (σ := σ) 2 t hn
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, add_zero, Real.cos_zero, mul_one] at h0
  simp only [Complex.ofReal_one, one_mul] at h1
  simp only [Complex.ofReal_ofNat] at h2
  change 0 ≤ 3 * (LSeries.term ↗Λ (σ : ℂ) n).re +
      4 * (LSeries.term ↗Λ ((σ : ℂ) + I * (t : ℂ)) n).re +
      (LSeries.term ↗Λ ((σ : ℂ) + 2 * I * (t : ℂ)) n).re
  rw [h0, h1, h2]
  let θ : ℝ := -(t * Real.log (n : ℝ))
  have h2θ : -(2 * t * Real.log (n : ℝ)) = 2 * θ := by dsimp [θ]; ring
  have h1θ : -(t * Real.log (n : ℝ)) = θ := rfl
  rw [h2θ, h1θ, Real.cos_two_mul θ]
  have hΛ : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
  have hid : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * Real.cos θ) +
      Λ n * (n : ℝ) ^ (-σ) * (2 * Real.cos θ ^ 2 - 1) =
      (Λ n * (n : ℝ) ^ (-σ)) * (2 * (Real.cos θ + 1) ^ 2) := by ring
  rw [hid]
  exact mul_nonneg hΛ (by positivity)

lemma re_three_four_one_char_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (χ ^ 2 ≠ 1 →
      0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
          4 * (-deriv (LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
                LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
          (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + 2 * I * (t : ℂ)) /
                LFunction (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re) ∧
    (χ ^ 2 = 1 →
      0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
          4 * (-deriv (LFunction χ) ((σ : ℂ) + I * (t : ℂ)) /
                LFunction χ ((σ : ℂ) + I * (t : ℂ))).re +
          (-deriv riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ)) /
                riemannZeta ((σ : ℂ) + 2 * I * (t : ℂ))).re) := by
  have hs0 : 1 < (σ : ℂ).re := by simp [hσ]
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hterm_re : ∀ (ψ : DirichletCharacter ℂ q) (c : ℝ) (n : ℕ) (hn : n ≠ 0),
      (LSeries.term (↗ψ * ↗Λ) ((σ : ℂ) + (c : ℂ) * I * (t : ℂ)) n).re =
      Λ n * (n : ℝ) ^ (-σ) * (ψ (n : ZMod q) * (n : ℂ) ^ (-((c : ℂ) * I * (t : ℂ)))).re := by
    intro ψ c n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg]
    have hsplit : -((σ : ℂ) + (c : ℂ) * I * (t : ℂ)) = (-σ : ℂ) + (-((c : ℂ) * I * (t : ℂ))) := by ring
    rw [hsplit, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    have hr : (n : ℂ) ^ (-σ : ℂ) = ((n : ℝ) ^ (-σ) : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    rw [hr]
    have hrearrange : ψ (n : ZMod q) * (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) * (n : ℂ) ^ (-((c : ℂ) * I * (t : ℂ)))) =
        ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * (ψ (n : ZMod q) * (n : ℂ) ^ (-((c : ℂ) * I * (t : ℂ)))) := by
      push_cast; ring
    rw [hrearrange, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  constructor
  · intro _
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
        neg_logDeriv_LFunction_eq_LSeries χ hs1,
        neg_logDeriv_LFunction_eq_LSeries (χ ^ 2) hs2]
    have hsum0 := (hasSum_re (LSeriesSummable_vonMangoldt hs0).hasSum).mul_left 3
    have hsum1 := (hasSum_re (LSeriesSummable_twist_vonMangoldt χ hs1).hasSum).mul_left 4
    have hsum2 := hasSum_re (LSeriesSummable_twist_vonMangoldt (χ ^ 2) hs2).hasSum
    dsimp only [LSeries]
    rw [← ((hsum0.add hsum1).add hsum2).tsum_eq]
    refine tsum_nonneg fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have h0 := re_LSeries_term_vonMangoldt (σ := σ) 0 t hn
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, add_zero, Real.cos_zero, mul_one] at h0
    have h1 := hterm_re χ 1 n hn
    have h2 := hterm_re (χ ^ 2) 2 n hn
    simp only [Complex.ofReal_one, one_mul] at h1
    simp only [Complex.ofReal_ofNat] at h2
    change 0 ≤ 3 * (LSeries.term ↗Λ (σ : ℂ) n).re +
        4 * (LSeries.term (↗χ * ↗Λ) ((σ : ℂ) + I * (t : ℂ)) n).re +
        (LSeries.term (↗(χ ^ 2) * ↗Λ) ((σ : ℂ) + 2 * I * (t : ℂ)) n).re
    rw [h0, h1, h2]
    have hΛ : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
      mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
    by_cases hu : IsUnit (n : ZMod q)
    · let z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit, one_mul,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      have hz2 : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp [z]; rw [χ.pow_apply' two_ne_zero, mul_pow, ← Complex.cpow_nat_mul]; congr 2; push_cast; ring
      rw [hz2]
      have hre_z2 : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
        have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hz_norm
          simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
        rw [sq, mul_re]; linarith
      rw [hre_z2]
      have : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * z.re) +
          Λ n * (n : ℝ) ^ (-σ) * (2 * z.re ^ 2 - 1) =
          (Λ n * (n : ℝ) ^ (-σ)) * (2 * (z.re + 1) ^ 2) := by ring
      rw [this]; exact mul_nonneg hΛ (by positivity)
    · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit (χ ^ 2) hu]; simp; positivity
  · intro hsq
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
        neg_logDeriv_LFunction_eq_LSeries χ hs1,
        ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs2]
    have hsum0 := (hasSum_re (LSeriesSummable_vonMangoldt hs0).hasSum).mul_left 3
    have hsum1 := (hasSum_re (LSeriesSummable_twist_vonMangoldt χ hs1).hasSum).mul_left 4
    have hsum2 := hasSum_re (LSeriesSummable_vonMangoldt hs2).hasSum
    dsimp only [LSeries]
    rw [← ((hsum0.add hsum1).add hsum2).tsum_eq]
    refine tsum_nonneg fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
    have h0 := re_LSeries_term_vonMangoldt (σ := σ) 0 t hn
    simp only [Complex.ofReal_zero, zero_mul, neg_zero, add_zero, Real.cos_zero, mul_one] at h0
    have h1 := hterm_re χ 1 n hn
    simp only [Complex.ofReal_one, one_mul] at h1
    have h2 : (LSeries.term ↗Λ ((σ : ℂ) + 2 * I * (t : ℂ)) n).re =
        Λ n * (n : ℝ) ^ (-σ) * ((n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, ← Complex.cpow_neg]
      have hsp : -((σ : ℂ) + 2 * I * (t : ℂ)) = (-σ : ℂ) + (-(2 * I * (t : ℂ))) := by ring
      have hr : (n : ℂ) ^ (-σ : ℂ) = ((n : ℝ) ^ (-σ) : ℝ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
      rw [hsp, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), hr]
      have hrw : (Λ n : ℂ) * (((n : ℝ) ^ (-σ) : ℝ) * (↑n : ℂ) ^ (-(2 * I * (t : ℂ)))) =
          ((Λ n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hrw, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    change 0 ≤ 3 * (LSeries.term ↗Λ (σ : ℂ) n).re +
        4 * (LSeries.term (↗χ * ↗Λ) ((σ : ℂ) + I * (t : ℂ)) n).re +
        (LSeries.term ↗Λ ((σ : ℂ) + 2 * I * (t : ℂ)) n).re
    rw [h0, h1, h2]
    have hΛ : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
      mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
    by_cases hu : IsUnit (n : ZMod q)
    · let z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_norm : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_mul, ← hu.unit_spec, DirichletCharacter.unit_norm_eq_one χ hu.unit, one_mul,
          ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
      have hχsq1 : χ (n : ZMod q) ^ 2 = 1 := by rw [← χ.pow_apply' two_ne_zero, hsq, MulChar.one_apply hu]
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp [z]; rw [mul_pow, hχsq1, one_mul, ← Complex.cpow_nat_mul]; congr 1; push_cast; ring
      rw [hz2]
      have hre_z2 : (z ^ 2).re = 2 * z.re ^ 2 - 1 := by
        have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := congrArg (· ^ 2) hz_norm
          simpa [Complex.sq_norm, Complex.normSq_apply, ← sq] using this
        rw [sq, mul_re]; linarith
      rw [hre_z2]
      have : 3 * (Λ n * (n : ℝ) ^ (-σ)) + 4 * (Λ n * (n : ℝ) ^ (-σ) * z.re) +
          Λ n * (n : ℝ) ^ (-σ) * (2 * z.re ^ 2 - 1) =
          (Λ n * (n : ℝ) ^ (-σ)) * (2 * (z.re + 1) ^ 2) := by ring
      rw [this]; exact mul_nonneg hΛ (by positivity)
    · rw [MulChar.map_nonunit χ hu, zero_mul, zero_re, mul_zero, mul_zero, add_zero]
      have hnorm1 : ‖(n : ℂ) ^ (-(2 * I * (t : ℂ)))‖ = 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]; simp
      have hre_ge : -1 ≤ ((n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
        have := abs_re_le_norm ((n : ℂ) ^ (-(2 * I * (t : ℂ))))
        rw [hnorm1] at this; exact (abs_le.mp this).1
      nlinarith

/-! ### 5. Conjugate symmetry of quadratic `LFunction` and real-point positivity -/

lemma LFunction_conj_of_sq_eq_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (s : ℂ) :
    LFunction χ (conj s) = conj (LFunction χ s) := by
  have hχ_conj : ∀ n : ℕ, conj (χ (n : ZMod q)) = χ (n : ZMod q) := by
    intro n
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq (n : ZMod q) with h | h | h <;> simp [h]
  let g : ℂ → ℂ := fun z => conj (LFunction χ (conj z))
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hL : HasDerivAt (LFunction χ) (deriv (LFunction χ) (conj z)) (conj z) :=
      (differentiable_LFunction hχ (conj z)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hL
    have hg_at : HasDerivAt g (conj (deriv (LFunction χ) (conj z))) z := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hstar_tend : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨(Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by simp), eventually_nhdsWithin_of_forall fun t ht =>
            (map_ne_zero (starRingEnd ℂ)).mpr ht⟩
      have hcomp := (Complex.continuous_conj.continuousAt.tendsto).comp (hL.comp hstar_tend)
      refine hcomp.congr fun t => ?_
      dsimp [g]
      simp only [map_mul, map_inv₀, map_sub, map_add]
      simp
    exact hg_at.differentiableAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → LFunction χ z = g z := by
    intro z hz
    have hcz : 1 < (conj z).re := by simpa using hz
    dsimp [g]
    rw [LFunction_eq_LSeries χ hz, LFunction_eq_LSeries χ hcz, LSeries, LSeries,
      Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, map_div₀, hχ_conj n]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
          ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          RingHomCompTriple.comp_apply, RingHom.id_apply]
  have han1 : AnalyticOnNhd ℂ (LFunction χ) Set.univ :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ g Set.univ :=
    hg_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hev : LFunction χ =ᶠ[nhds (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < ((2 : ℂ)).re)] with z hz using heq_gt1 z hz
  have hall := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (Set.mem_univ 2) hev
    (Set.mem_univ (conj s))
  dsimp [g] at hall
  simpa using hall

lemma re_zeta_add_quadratic_nonneg {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
        (-deriv (LFunction χ) (σ : ℂ) / LFunction χ (σ : ℂ)).re := by
  have hs0 : 1 < (σ : ℂ).re := by simp [hσ]
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
      neg_logDeriv_LFunction_eq_LSeries χ hs0]
  have hsum0 := hasSum_re (LSeriesSummable_vonMangoldt hs0).hasSum
  have hsum1 := hasSum_re (LSeriesSummable_twist_vonMangoldt χ hs0).hasSum
  dsimp only [LSeries]
  rw [← (hsum0.add hsum1).tsum_eq]
  refine tsum_nonneg fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hcp : ((n : ℂ) ^ (σ : ℂ))⁻¹ = ((n : ℝ) ^ (-σ) : ℝ) := by
    rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      Complex.ofReal_cpow hn_pos.le]
  change 0 ≤ (LSeries.term ↗Λ (σ : ℂ) n).re + (LSeries.term (↗χ * ↗Λ) (σ : ℂ) n).re
  simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, div_eq_mul_inv, hcp]
  have hΛ : 0 ≤ Λ n * (n : ℝ) ^ (-σ) :=
    mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hsq (n : ZMod q) with h | h | h
  · rw [h]; simp [← Complex.ofReal_mul, hΛ]
  · rw [h]; simp [← Complex.ofReal_mul]; linarith
  · rw [h]; simp [← Complex.ofReal_mul]

/-! ### 6. Main Explicit Zero-Free Region for `ζ(s)` -/

/-- **Classical de la Vallée Poussin Zero-Free Region for `ζ(s)`**:
`riemannZeta s ≠ 0` whenever `s.re ≥ 1 - cZFR / logScale 1 s.im` (`cZFR = 10⁻⁶`). -/
theorem riemannZeta_zero_free_region {s : ℂ} (hs : 1 - cZFR / logScale 1 s.im ≤ s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hge1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hge1
  push Not at hge1
  let Lsc : ℝ := logScale 1 s.im
  have hL60 : 60 ≤ Lsc := sixty_le_logScale le_rfl s.im
  have hL_pos : 0 < Lsc := by linarith
  by_cases ht_small : |s.im| ≤ 1 / 8
  · refine riemannZeta_ne_zero_of_norm_sub_one_le_quarter ?_
    have hre_diff : |s.re - 1| ≤ 1 / 8 := by
      rw [abs_of_neg (by linarith)]
      have : cZFR / Lsc ≤ 1 / 8 := by
        dsimp [cZFR]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
      linarith
    calc ‖s - 1‖ = ‖((s.re - 1 : ℝ) : ℂ) + (s.im : ℂ) * I‖ := by
          congr 1; apply Complex.ext <;> simp
      _ ≤ ‖((s.re - 1 : ℝ) : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
      _ = |s.re - 1| + |s.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, norm_I, mul_one]
      _ ≤ 1 / 4 := by linarith
  push Not at ht_small
  intro hζ0
  let η : ℝ := 1 / 50000
  let σ₀ : ℝ := 1 + η / Lsc
  have hη_pos : 0 < η := by norm_num [η]
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (div_pos hη_pos hL_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀, η]; have : (1 : ℝ) / 50000 / Lsc ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
    linarith
  let s₀ : ℂ := (σ₀ : ℂ) + I * (s.im : ℂ)
  let s₂ : ℂ := (σ₀ : ℂ) + 2 * I * (s.im : ℂ)
  have h341 : 0 ≤ 3 * (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re +
      4 * (-deriv riemannZeta s₀ / riemannZeta s₀).re +
      (-deriv riemannZeta s₂ / riemannZeta s₂).re :=
    re_three_four_one_zeta_nonneg hσ₀_gt1 s.im
  have hs_ne1 : s ≠ 1 := fun h => by subst h; simp at hge1
  have hs_dist : s ∈ closedBall s₀ (1 / 6) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - s₀ = ((s.re - σ₀ : ℝ) : ℂ) := by dsimp [s₀]; apply Complex.ext <;> simp
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    have h1 : -(s.re - σ₀) ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
    refine h1.trans ?_
    dsimp [η, cZFR]; rw [div_le_div_iff₀ hL_pos (by norm_num)]; linarith
  have hb0 := (re_neg_logDeriv_riemannZeta_bounds (s₀ := (σ₀ : ℂ)) (by simp [hσ₀_gt1]) (by simp [hσ₀_le2])).1
  have hb1 := (re_neg_logDeriv_riemannZeta_bounds (s₀ := s₀)
    (by dsimp [s₀]; simp [hσ₀_gt1]) (by dsimp [s₀]; simp [hσ₀_le2])).2 s hs_dist hs_ne1 hζ0
  have hb2 := (re_neg_logDeriv_riemannZeta_bounds (s₀ := s₂)
    (by dsimp [s₂]; simp [hσ₀_gt1]) (by dsimp [s₂]; simp [hσ₀_le2])).1
  have hpole0 : (1 / ((σ₀ : ℂ) - 1)).re = 50000 * Lsc := by
    have : ((σ₀ : ℂ) - 1) = ((η / Lsc : ℝ) : ℂ) := by dsimp [σ₀]; push_cast; ring
    rw [this, one_div, ← Complex.ofReal_inv, ofReal_re, inv_div]; dsimp [η]; ring
  have htsq : (1 / 64 : ℝ) < s.im ^ 2 := by
    have h1 : (1 / 8 : ℝ) ^ 2 < |s.im| ^ 2 := pow_lt_pow_left₀ ht_small (by norm_num) (by norm_num)
    rw [sq_abs] at h1; norm_num at h1; exact h1
  have hpole1 : (1 / (s₀ - 1)).re ≤ 64 * (η / Lsc) := by
    have heq : s₀ - 1 = ((η / Lsc : ℝ) : ℂ) + I * (s.im : ℂ) := by dsimp [s₀, σ₀]; push_cast; ring
    rw [heq, one_div, Complex.inv_re]
    have hnsq : (1 / 64 : ℝ) ≤ Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * (s.im : ℂ)) := by
      rw [Complex.normSq_apply]; simp; nlinarith
    have hre_num : (((η / Lsc : ℝ) : ℂ) + I * (s.im : ℂ)).re = η / Lsc := by simp
    rw [hre_num]
    calc (η / Lsc) / Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * (s.im : ℂ))
        ≤ (η / Lsc) / (1 / 64) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnsq
      _ = 64 * (η / Lsc) := by ring
  have hpole2 : (1 / (s₂ - 1)).re ≤ 16 * (η / Lsc) := by
    have heq : s₂ - 1 = ((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ) := by dsimp [s₂, σ₀]; push_cast; ring
    rw [heq, one_div, Complex.inv_re]
    have hnsq : (1 / 16 : ℝ) ≤ Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ)) := by
      rw [Complex.normSq_apply]; simp; nlinarith
    have hre_num : (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ)).re = η / Lsc := by simp
    rw [hre_num]
    calc (η / Lsc) / Complex.normSq (((η / Lsc : ℝ) : ℂ) + I * ((2 * s.im : ℝ) : ℂ))
        ≤ (η / Lsc) / (1 / 16) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hnsq
      _ = 16 * (η / Lsc) := by ring
  have hzero_pull : (1000000 / 21 : ℝ) * Lsc ≤ ((s₀ - s)⁻¹).re := by
    have hdiff : s₀ - s = ((σ₀ - s.re : ℝ) : ℂ) := by dsimp [s₀]; apply Complex.ext <;> simp
    rw [hdiff, ← Complex.ofReal_inv, ofReal_re, ← one_div]
    have hub : σ₀ - s.re ≤ (21 / 1000000 : ℝ) / Lsc := by
      have : σ₀ - s.re ≤ (η + cZFR) / Lsc := by dsimp [σ₀]; rw [add_div]; linarith
      dsimp [η, cZFR] at this; linarith
    calc (1000000 / 21 : ℝ) * Lsc = 1 / ((21 / 1000000 : ℝ) / Lsc) := by field_simp
      _ ≤ 1 / (σ₀ - s.re) := one_div_le_one_div_of_le (by linarith) hub
  have hlogL : Real.log Lsc ≤ Lsc / 32 + 5 := log_le_div_thirty_two_add_five hL_pos
  have hlog_t4 : Real.log (|s.im| + 4) = Lsc - 60 := by dsimp [Lsc, logScale]; simp
  have hlog0 : Real.log (32 * (|(σ₀ : ℂ).im| + 4) ^ 2 / ((σ₀ : ℂ).re - 1) ^ 2) ≤ 2 * (Lsc / 32 + 5) + 42 := by
    simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
    have hsub : σ₀ - 1 = η / Lsc := by dsimp [σ₀]; ring
    rw [hsub]
    have heq : 32 * (4 : ℝ) ^ 2 / (η / Lsc) ^ 2 = 32 * 16 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
      dsimp [η]; field_simp [hL_pos.ne']; ring
    rw [heq, Real.log_mul (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    have hlog16 : Real.log 16 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (16 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    push_cast; linarith [log_thirty_two_le_five, log_fifty_thousand_le_sixteen]
  have hlog1 : Real.log (32 * (|s₀.im| + 4) ^ 2 / (s₀.re - 1) ^ 2) ≤ 2 * Lsc + 2 * (Lsc / 32 + 5) := by
    have hs0im : s₀.im = s.im := by dsimp [s₀]; simp
    have hs0re : s₀.re - 1 = η / Lsc := by dsimp [s₀, σ₀]; simp
    rw [hs0im, hs0re]
    have heq : 32 * (|s.im| + 4) ^ 2 / (η / Lsc) ^ 2 = 32 * (|s.im| + 4) ^ 2 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
      dsimp [η]; field_simp [hL_pos.ne']
    rw [heq, Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, hlog_t4]
    push_cast; linarith [log_thirty_two_le_five, log_fifty_thousand_le_sixteen]
  have hlog2 : Real.log (32 * (|s₂.im| + 4) ^ 2 / (s₂.re - 1) ^ 2) ≤ 2 * Lsc + 2 * (Lsc / 32 + 5) + 5 := by
    have hs2re : s₂.re - 1 = η / Lsc := by dsimp [s₂, σ₀]; simp
    have hs2im : |s₂.im| + 4 ≤ 2 * (|s.im| + 4) := by
      have : s₂.im = 2 * s.im := by dsimp [s₂]; simp
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg s.im]
    rw [hs2re]
    have hle : 32 * (|s₂.im| + 4) ^ 2 / (η / Lsc) ^ 2 ≤ 32 * 4 * (|s.im| + 4) ^ 2 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
      have hsq : (|s₂.im| + 4) ^ 2 ≤ 4 * (|s.im| + 4) ^ 2 := by nlinarith [abs_nonneg s₂.im]
      have hid : 32 * (4 * (|s.im| + 4) ^ 2) / (η / Lsc) ^ 2 =
          32 * 4 * (|s.im| + 4) ^ 2 * Lsc ^ 2 * (50000 : ℝ) ^ 2 := by
        dsimp [η]; field_simp [hL_pos.ne']
      rw [← hid]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine (Real.log_le_log (by positivity) hle).trans ?_
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow, hlog_t4]
    have hlog4 : Real.log 4 ≤ 5 :=
      (Real.log_le_log (by norm_num) (by norm_num : (4 : ℝ) ≤ 32)).trans log_thirty_two_le_five
    push_cast; linarith [log_thirty_two_le_five, log_fifty_thousand_le_sixteen]
  have hηL : η / Lsc ≤ 1 := (div_le_one hL_pos).mpr (by dsimp [η]; linarith)
  have h0_fin : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤
      50000 * Lsc + 384 * (2 * (Lsc / 32 + 5) + 42) := by linarith [hb0, hpole0, hlog0]
  have h1_fin : (-deriv riemannZeta s₀ / riemannZeta s₀).re ≤
      64 + 384 * (2 * Lsc + 2 * (Lsc / 32 + 5)) - (1000000 / 21 : ℝ) * Lsc := by
    linarith [hb1, hpole1, hηL, hlog1, hzero_pull]
  have h2_fin : (-deriv riemannZeta s₂ / riemannZeta s₂).re ≤
      16 + 384 * (2 * Lsc + 2 * (Lsc / 32 + 5) + 5) := by
    linarith [hb2, hpole2, hηL, hlog2]
  linarith [h341, h0_fin, h1_fin, h2_fin, hL60]

end TruthMines.UnconditionalPrimeGaps
