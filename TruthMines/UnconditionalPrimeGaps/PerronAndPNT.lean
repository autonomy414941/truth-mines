import TruthMines.UnconditionalPrimeGaps.CesaroPerronFormula
import TruthMines.UnconditionalPrimeGaps.SiegelZeroWTrickElimination
import TruthMines.UnconditionalPrimeGaps.ArithmeticProgressionConductorReduction

/-!
# Unconditional Prime Number Theorem and Zero-Free Dirichlet Character Sum Bounds

Combines `CesaroPerronFormula` and `PageAndLogDerivBounds` via finite-difference recovery of
Cesàro sums to prove:
1. `unconditional_pnt_psiReal_large` and `unconditional_pnt_psi`: for every `A : ℕ`, there exists
   `C > 0` such that for all `X ≥ 2`, `|psi X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A`.
2. `unconditional_zero_free_char_sum_bound`: for every `A B_Q : ℕ`, there exists `X₀ ≥ 32` such
   that for all `X ≥ X₀`, `2 ≤ d ≤ Q₁` with `(Q₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_Q`, and every
   nonprincipal `χ : DirichletCharacter ℂ d` zero-free on
   `1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re`,
   `‖∑_{1 ≤ n ≤ X} (Λ n : ℂ) * χ n‖ ≤ 10 * (X : ℝ) / (Real.log (X : ℝ)) ^ A`.
-/

set_option autoImplicit false

open scoped BigOperators LSeries.notation Interval
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Set Filter Topology

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Elementary `log` / `exp` growth helpers -/

lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [one_div, Real.log_inv] at h1
  linarith

lemma two_le_log_sixteen : (2 : ℝ) ≤ Real.log 16 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
  rw [h16, Real.log_pow]
  push_cast
  linarith [half_le_log_two]

lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith [half_le_log_two]
  calc Real.exp 1 ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr h1
    _ = 4 := Real.exp_log (by norm_num)

lemma pow_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) (hm : 1 ≤ m) :
    (x / (m : ℝ)) ^ m ≤ Real.exp x := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have h1 : x / (m : ℝ) + 1 ≤ Real.exp (x / (m : ℝ)) := Real.add_one_le_exp (x / (m : ℝ))
  have h0 : x / (m : ℝ) ≤ x / (m : ℝ) + 1 := by linarith
  have hpow : (x / (m : ℝ)) ^ m ≤ (Real.exp (x / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (div_nonneg hx hm_pos.le) (h0.trans h1) m
  have hexp : (Real.exp (x / (m : ℝ))) ^ m = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hm_pos.ne']
  rwa [hexp] at hpow

lemma cube_div_twenty_seven_le_exp {v : ℝ} (hv : 0 ≤ v) :
    v ^ 3 / 27 ≤ Real.exp v := by
  have h := pow_le_exp_of_nonneg hv 3 (by norm_num)
  have heq : (v / ((3 : ℕ) : ℝ)) ^ 3 = v ^ 3 / 27 := by push_cast; ring
  rwa [heq] at h

/-! ### 2. Contour bound for general holomorphic functions and pole integral at `s = 1` -/

lemma holomorphic_integral_contour_bound (G : ℂ → ℂ)
    {σ₁ σ₀ T X S₀ B : ℝ}
    (hσ₁_lo : 1 / 2 ≤ σ₁) (hσ₁_hi : σ₁ ≤ σ₀) (hσ₀_gt1 : 1 < σ₀) (hσ₀_hi : σ₀ ≤ 2)
    (hT : 2 ≤ T) (hX : 1 ≤ X) (hS₀_nn : 0 ≤ S₀) (hB_nn : 0 ≤ B)
    (hG_cont : Continuous (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)))
    (hG_line : ∀ t : ℝ, ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ S₀)
    (hG_diff : DifferentiableOn ℂ G ([[σ₁, σ₀]] ×ℂ [[-T, T]]))
    (hG_bound : ∀ s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]], ‖G s‖ ≤ B) :
    Integrable (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I) *
      cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) ∧
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, G ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤
      B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hT_pos : 0 < T := by linarith
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hσ₁_pos : 0 < σ₁ := by linarith
  let J : ℝ → ℂ := fun t => G ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)
  have hJ_bound : ∀ t : ℝ, ‖J t‖ ≤ S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ := by
    intro t
    dsimp [J, cesaroKernel]
    rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
    have hre : ((σ₀ : ℂ) + (t : ℂ) * I).re = σ₀ := by simp
    rw [hre]
    have heq1 : ((σ₀ : ℂ) + (t : ℂ) * I) + 1 = ((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [heq1]
    have hden : 1 + t ^ 2 ≤
        ‖((σ₀ : ℂ) + (t : ℂ) * I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      have := sq_add_sq_le_norm_denom (m := 1) zero_le_one
        (by rw [abs_of_pos hσ₀_pos]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith) t
      simpa using this
    calc ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ *
          (X ^ (σ₀ + 1) / ‖((σ₀ : ℂ) + (t : ℂ) * I) * (((σ₀ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖)
        ≤ S₀ * (X ^ (σ₀ + 1) / (1 + t ^ 2)) :=
          mul_le_mul (hG_line t)
            (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hden)
            (by positivity) hS₀_nn
      _ = S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ := by ring
  have hJ_cont : Continuous J := by
    refine hG_cont.mul ?_
    dsimp [cesaroKernel]
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    refine mul_ne_zero (fun h0 => ?_) (fun h1 => ?_)
    · have := congrArg Complex.re h0; simp at this; linarith
    · have := congrArg Complex.re h1; simp at this; linarith
  have hJ_maj : Integrable (fun t : ℝ => S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (S₀ * X ^ (σ₀ + 1))
  have hJ_int : Integrable J :=
    hJ_maj.mono' hJ_cont.aestronglyMeasurable (Eventually.of_forall hJ_bound)
  refine ⟨hJ_int, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  have hsplit : (∫ t : ℝ, J t) =
      (∫ t in (-T)..T, J t) + (∫ t in (Set.Ioc (-T) T)ᶜ, J t) := by
    have h1 := (integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc hJ_int).symm
    rwa [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at h1
  have hcompl_le : (∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹) ≤ 2 / T := by
    have hcompl := integral_add_compl (s := Set.Ioc (-T) T) measurableSet_Ioc
      integrable_inv_one_add_sq
    have hIoc : (∫ t : ℝ in Set.Ioc (-T) T, (1 + t ^ 2)⁻¹) = 2 * Real.arctan T := by
      rw [← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := T)
        (fun u _ => Real.hasDerivAt_arctan' u) integrable_inv_one_add_sq.intervalIntegrable
      rw [hftc, Real.arctan_neg]; ring
    rw [hIoc, integral_univ_inv_one_add_sq] at hcompl
    have heq : (∫ t : ℝ in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹) =
        2 * (Real.pi / 2 - Real.arctan T) := by linarith
    rw [heq, ← Real.arctan_inv_of_pos hT_pos, div_eq_mul_inv]
    have harctan_le : Real.arctan T⁻¹ ≤ T⁻¹ := by
      have hftc0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T⁻¹)
        (fun u _ => Real.hasDerivAt_arctan' u) integrable_inv_one_add_sq.intervalIntegrable
      rw [Real.arctan_zero, sub_zero] at hftc0
      have hle : ‖∫ u : ℝ in (0 : ℝ)..T⁻¹, (1 + u ^ 2)⁻¹‖ ≤ 1 * |T⁻¹ - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])
      rw [hftc0, sub_zero, one_mul, abs_of_nonneg (inv_nonneg.mpr hT_pos.le),
        Real.norm_of_nonneg (Real.arctan_nonneg.mpr (inv_nonneg.mpr hT_pos.le))] at hle
      exact hle
    linarith
  have htail_norm : ‖∫ t in (Set.Ioc (-T) T)ᶜ, J t‖ ≤ 2 * S₀ * X ^ (σ₀ + 1) / T := by
    calc ‖∫ t in (Set.Ioc (-T) T)ᶜ, J t‖
        ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, ‖J t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in (Set.Ioc (-T) T)ᶜ, S₀ * X ^ (σ₀ + 1) * (1 + t ^ 2)⁻¹ :=
          integral_mono hJ_int.norm.integrableOn hJ_maj.integrableOn hJ_bound
      _ = S₀ * X ^ (σ₀ + 1) * ∫ t in (Set.Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ :=
          integral_const_mul _ _
      _ ≤ S₀ * X ^ (σ₀ + 1) * (2 / T) :=
          mul_le_mul_of_nonneg_left hcompl_le (by positivity)
      _ = 2 * S₀ * X ^ (σ₀ + 1) / T := by ring
  let K : ℂ → ℂ := fun s => G s * cesaroKernel X s
  let z : ℂ := ⟨σ₁, -T⟩
  let w : ℂ := ⟨σ₀, T⟩
  have hK_diff : DifferentiableOn ℂ K ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    change DifferentiableOn ℂ (fun s => G s * cesaroKernel X s) ([[σ₁, σ₀]] ×ℂ [[-T, T]])
    refine hG_diff.mul ?_
    unfold cesaroKernel
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
    have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
    rw [Set.uIcc_of_le hσ₁_hi] at hx
    have hs_pos : 0 < s.re := lt_of_lt_of_le hσ₁_pos hx.1
    refine mul_ne_zero (fun h0 => ?_) (fun h1 => ?_)
    · rw [h0] at hs_pos; simp at hs_pos
    · have := congrArg Complex.re h1; simp at this; linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn K z w hK_diff
  simp only [z, w, smul_eq_mul, Complex.ofReal_neg] at hrect
  have hK_shift : I * (∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I)) =
      I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)) +
      (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I)) -
      (∫ x in σ₁..σ₀, K ((x : ℂ) + -(T : ℂ) * I)) := by
    linear_combination hrect
  have hleft_norm : ‖∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    rcases integrable_inv_sq_add_sq (by norm_num : (0 : ℝ) < 1 / 2) with ⟨hint_half, hval_half⟩
    have hpt_left : ∀ t ∈ Set.Ioc (-T) T,
        ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by
      intro t ht
      have hs_mem : (σ₁ : ℂ) + (t : ℂ) * I ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]] := by
        constructor
        · rw [Set.uIcc_of_le hσ₁_hi]; simp [hσ₁_hi]
        · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; simp [ht.1.le, ht.2]
      dsimp [K, cesaroKernel]
      rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
      have hre : ((σ₁ : ℂ) + (t : ℂ) * I).re = σ₁ := by simp
      rw [hre]
      have heq1 : ((σ₁ : ℂ) + (t : ℂ) * I) + 1 = ((σ₁ + 1 : ℝ) : ℂ) + (t : ℂ) * I := by
        push_cast; ring
      rw [heq1]
      have hden := sq_add_sq_le_norm_denom (m := 1 / 2) (by norm_num)
        (by rw [abs_of_pos hσ₁_pos]; linarith)
        (by rw [abs_of_pos (by linarith)]; linarith) t
      calc ‖G ((σ₁ : ℂ) + (t : ℂ) * I)‖ *
            (X ^ (σ₁ + 1) / ‖((σ₁ : ℂ) + (t : ℂ) * I) * (((σ₁ + 1 : ℝ) : ℂ) + (t : ℂ) * I)‖)
          ≤ B * (X ^ (σ₁ + 1) / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
            mul_le_mul (hG_bound _ hs_mem)
              (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) hden)
              (by positivity) hB_nn
        _ = B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by ring
    have hK_cont_left : ContinuousOn (fun t : ℝ => K ((σ₁ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
      refine hK_diff.continuousOn.comp (by fun_prop) fun t ht => ?_
      constructor
      · rw [Set.uIcc_of_le hσ₁_hi]; simp [hσ₁_hi]
      · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; simpa using ht
    have hK_int_Ioc : IntegrableOn (fun t : ℝ => ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖) (Set.Ioc (-T) T) :=
      (hK_cont_left.norm.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ‖∫ t in Set.Ioc (-T) T, K ((σ₁ : ℂ) + (t : ℂ) * I)‖
        ≤ ∫ t in Set.Ioc (-T) T, ‖K ((σ₁ : ℂ) + (t : ℂ) * I)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc (-T) T, B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
          setIntegral_mono_on hK_int_Ioc (hint_half.const_mul _).integrableOn measurableSet_Ioc hpt_left
      _ ≤ ∫ t : ℝ, B * X ^ (σ₁ + 1) * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) :=
          setIntegral_le_integral (hint_half.const_mul _) (Eventually.of_forall fun _ => by positivity)
      _ = B * X ^ (σ₁ + 1) * (Real.pi / (1 / 2 : ℝ)) := by
          rw [integral_const_mul, hval_half]
      _ = B * X ^ (σ₁ + 1) * (2 * Real.pi) := by ring
  have hhoriz_norm : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ x in σ₁..σ₀, K ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        2 * B * X ^ (σ₀ + 1) / T ^ 2 := by
    intro sgn hsgn
    have h1 : ‖∫ x in σ₁..σ₀, K ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤
        (B * X ^ (σ₀ + 1) / T ^ 2) * |σ₀ - σ₁| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le hσ₁_hi] at hx
      let s : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * I
      have hs_mem : s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]] := by
        constructor
        · rw [Set.uIcc_of_le hσ₁_hi]; dsimp [s]; simp [hx.1.le, hx.2]
        · rw [Set.uIcc_of_le (by linarith : -T ≤ T)]; dsimp [s]; simp
          have : |sgn * T| = T := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]
          exact abs_le.mp (le_of_eq this)
      dsimp [K, cesaroKernel]
      rw [norm_mul, norm_div, norm_exp_log_mul hX_pos]
      have hre : s.re = x := by dsimp [s]; simp
      rw [hre]
      have hX_pow : X ^ (x + 1) ≤ X ^ (σ₀ + 1) :=
        Real.rpow_le_rpow_of_exponent_le hX (by linarith [hx.2])
      have hden1 : T ≤ ‖s‖ := by
        have him : |s.im| = T := by dsimp [s]; simp [abs_mul, hsgn, abs_of_pos hT_pos]
        exact him ▸ Complex.abs_im_le_norm s
      have hden2 : T ≤ ‖s + 1‖ := by
        have him : |(s + 1).im| = T := by dsimp [s]; simp [abs_mul, hsgn, abs_of_pos hT_pos]
        exact him ▸ Complex.abs_im_le_norm (s + 1)
      have hden : T ^ 2 ≤ ‖s * (s + 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hden1 hden2 hT_pos.le (norm_nonneg _)
      calc ‖G s‖ * (X ^ (x + 1) / ‖s * (s + 1)‖)
          ≤ B * (X ^ (σ₀ + 1) / T ^ 2) :=
            mul_le_mul (hG_bound s hs_mem)
              (div_le_div₀ (Real.rpow_nonneg hX_pos.le _) hX_pow (sq_pos_of_pos hT_pos) hden)
              (by positivity) hB_nn
        _ = B * X ^ (σ₀ + 1) / T ^ 2 := by ring
    refine h1.trans ?_
    have hlen : |σ₀ - σ₁| ≤ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσ₁_hi)]; linarith
    calc (B * X ^ (σ₀ + 1) / T ^ 2) * |σ₀ - σ₁|
        ≤ (B * X ^ (σ₀ + 1) / T ^ 2) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * B * X ^ (σ₀ + 1) / T ^ 2 := by ring
  have hh_top := hhoriz_norm 1 (by norm_num)
  have hh_bot := hhoriz_norm (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, Complex.ofReal_neg] at hh_top hh_bot
  have hmid_norm : ‖∫ t in (-T)..T, J t‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * B * X ^ (σ₀ + 1) / T := by
    have hJK : (∫ t in (-T)..T, J t) = ∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I) := rfl
    rw [hJK]
    have hI_norm : ‖∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I)‖ =
        ‖I * (∫ t in (-T)..T, K ((σ₀ : ℂ) + (t : ℂ) * I))‖ := by
      rw [norm_mul, norm_I, one_mul]
    rw [hI_norm, hK_shift]
    have htri1 := norm_sub_le
      (I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)) +
        (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I)))
      (∫ x in σ₁..σ₀, K ((x : ℂ) + -(T : ℂ) * I))
    have htri2 := norm_add_le
      (I * (∫ t in (-T)..T, K ((σ₁ : ℂ) + (t : ℂ) * I)))
      (∫ x in σ₁..σ₀, K ((x : ℂ) + (T : ℂ) * I))
    rw [norm_mul, norm_I, one_mul] at htri2
    have h4T2 : 4 * B * X ^ (σ₀ + 1) / T ^ 2 ≤ 2 * B * X ^ (σ₀ + 1) / T := by
      have hdiv : 2 / T ≤ 1 := (div_le_one hT_pos).mpr hT
      have hid : 4 * B * X ^ (σ₀ + 1) / T ^ 2 = (2 * B * X ^ (σ₀ + 1) / T) * (2 / T) := by
        field_simp [hT_pos.ne']; ring
      rw [hid]
      exact mul_le_of_le_one_right (by positivity) hdiv
    have hsum2 : 2 * B * X ^ (σ₀ + 1) / T ^ 2 + 2 * B * X ^ (σ₀ + 1) / T ^ 2 =
        4 * B * X ^ (σ₀ + 1) / T ^ 2 := by ring
    linarith
  have htot_J : ‖∫ t : ℝ, J t‖ ≤
      B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * (S₀ + B) * X ^ (σ₀ + 1) / T := by
    rw [hsplit]
    have htri := norm_add_le (∫ t in (-T)..T, J t) (∫ t in (Set.Ioc (-T) T)ᶜ, J t)
    have hcomb : 2 * B * X ^ (σ₀ + 1) / T + 2 * S₀ * X ^ (σ₀ + 1) / T =
        2 * (S₀ + B) * X ^ (σ₀ + 1) / T := by ring
    linarith
  have hpi_ge1 : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
  have hdiv_pi : (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) ≤
      (S₀ + B) * X ^ (σ₀ + 1) / T := by
    have h1 : (1 / (2 * Real.pi)) * 2 ≤ 1 := by
      rw [one_div_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hid : (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) =
        ((1 / (2 * Real.pi)) * 2) * ((S₀ + B) * X ^ (σ₀ + 1) / T) := by ring
    rw [hid]
    exact mul_le_of_le_one_left (by positivity) h1
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, J t‖
      ≤ (1 / (2 * Real.pi)) *
          (B * X ^ (σ₁ + 1) * (2 * Real.pi) + 2 * (S₀ + B) * X ^ (σ₀ + 1) / T) :=
        mul_le_mul_of_nonneg_left htot_J (by positivity)
    _ = B * X ^ (σ₁ + 1) + (1 / (2 * Real.pi)) * (2 * (S₀ + B) * X ^ (σ₀ + 1) / T) := by
        have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi_ne]
    _ ≤ B * X ^ (σ₁ + 1) + (S₀ + B) * X ^ (σ₀ + 1) / T := by linarith

lemma cesaro_pole_integral_eq {σ₀ X : ℝ} (hσ₀ : 1 < σ₀) (hX : 1 ≤ X) :
    Integrable (fun t : ℝ =>
      (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) *
        cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) =
      (((X - 1) ^ 2 / 2 : ℝ) : ℂ) := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hσ_sub : 0 < σ₀ - 1 := sub_pos.mpr hσ₀
  have hσ₀_pos : 0 < σ₀ := by linarith
  have hpt : ∀ t : ℝ,
      (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I) =
      ((X / 2 : ℝ) : ℂ) * cesaroKernel X (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I) -
      ((1 / 2 : ℝ) : ℂ) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I) := by
    intro t
    let s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    have hs_m1_eq : ((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I = s - 1 := by
      dsimp [s]; push_cast; ring
    rw [hs_m1_eq]
    change (1 / (s - 1)) * cesaroKernel X s =
      ((X / 2 : ℝ) : ℂ) * cesaroKernel X (s - 1) - ((1 / 2 : ℝ) : ℂ) * cesaroKernel X s
    dsimp [cesaroKernel]
    have hexp_X : (X : ℂ) = Complex.exp (Real.log X : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hX_pos]
    have hexp_shift : (X : ℂ) * Complex.exp ((Real.log X : ℂ) * ((s - 1) + 1)) =
        Complex.exp ((Real.log X : ℂ) * (s + 1)) := by
      rw [hexp_X, ← Complex.exp_add]
      congr 1; ring
    have hsm1_ne : s - 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; dsimp [s] at this; simp at this; linarith
    have hs_ne : s ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; dsimp [s] at this; simp at this; linarith
    have hsp1_ne : s + 1 ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; dsimp [s] at this; simp at this; linarith
    have hsp0 : (s - 1) + 1 = s := by ring
    have hrw1 : ((X / 2 : ℝ) : ℂ) * (Complex.exp ((Real.log X : ℂ) * ((s - 1) + 1)) /
        ((s - 1) * ((s - 1) + 1))) =
        ((1 / 2 : ℝ) : ℂ) * ((X : ℂ) * Complex.exp ((Real.log X : ℂ) * ((s - 1) + 1))) /
        ((s - 1) * s) := by
      rw [hsp0]; push_cast; ring
    rw [hrw1, hexp_shift]
    push_cast
    field_simp [hsm1_ne, hs_ne, hsp1_ne]
    ring
  have hi1 := (integrable_and_norm_cesaroKernel_vertical hX_pos hσ_sub
    (le_abs_self (σ₀ - 1)) (by rw [abs_of_pos (by linarith)]; linarith)).1
  have hi2 := (integrable_and_norm_cesaroKernel_vertical hX_pos hσ₀_pos
    (le_abs_self σ₀) (by rw [abs_of_pos (by linarith)]; linarith)).1
  have hint_lhs : Integrable (fun t : ℝ =>
      (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    have hfun : (fun t : ℝ =>
        (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => ((X / 2 : ℝ) : ℂ) * cesaroKernel X (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I) -
          ((1 / 2 : ℝ) : ℂ) * cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I) := by
      ext t; exact hpt t
    rw [hfun]
    exact (hi1.const_mul _).sub (hi2.const_mul _)
  refine ⟨hint_lhs, ?_⟩
  simp_rw [hpt]
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul]
  have hdist : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (((X / 2 : ℝ) : ℂ) * (∫ t : ℝ, cesaroKernel X (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
       ((1 / 2 : ℝ) : ℂ) * (∫ t : ℝ, cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I))) =
      ((X / 2 : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, cesaroKernel X (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)) -
      ((1 / 2 : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, cesaroKernel X ((σ₀ : ℂ) + (t : ℂ) * I)) := by ring
  rw [hdist, cesaro_perron_single_term hX_pos hσ_sub, cesaro_perron_single_term hX_pos hσ₀_pos,
    max_eq_right (sub_nonneg.mpr hX)]
  push_cast
  ring

/-! ### 3. Cesàro bounds for `Λ` and `χ * Λ`, plus finite-difference recovery -/

/-- Real-argument Chebyshev sum `ψ(Y) = ∑_{1 ≤ n ≤ ⌊Y⌋₊} Λ(n)`. -/
noncomputable def psiReal (Y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, Λ n

/-- Cesàro Chebyshev sum `∑_{1 ≤ n ≤ ⌊Y⌋₊} (Y - n) Λ(n)`. -/
noncomputable def cesaroPsi (Y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (Y - (n : ℝ)) * Λ n

lemma psiReal_natCast (X : ℕ) : psiReal (X : ℝ) = psi X := by
  dsimp [psiReal, psi]
  rw [Nat.floor_natCast]

lemma cesaroPsi_contour_bound {Y T : ℝ} (hY : 16 ≤ Y) (hT : 2 ≤ T) :
    let L₁ : ℝ := logScale 1 T
    let B : ℝ := 400000000 * L₁ ^ 2
    let σ₁ : ℝ := 1 - cZFR / (8 * L₁)
    |cesaroPsi Y - (Y - 1) ^ 2 / 2| ≤
      B * Y ^ (σ₁ + 1) + (21000 * Real.log Y + B) * (4 * Y ^ 2) / T := by
  intro L₁ B σ₁
  have hY1 : 1 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hlogY_ge2 : 2 ≤ Real.log Y :=
    two_le_log_sixteen.trans (Real.log_le_log (by norm_num) hY)
  have hlogY_pos : 0 < Real.log Y := by linarith
  let σ₀ : ℝ := 1 + 1 / Real.log Y
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (one_div_pos.mpr hlogY_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀]
    have : 1 / Real.log Y ≤ 1 := (div_le_one hlogY_pos).mpr (by linarith)
    linarith
  have hL₁_60 : 60 ≤ L₁ := sixty_le_logScale le_rfl T
  have hσ₁_lo : 1 / 2 ≤ σ₁ := by
    dsimp [σ₁, cZFR]
    have : (1 / 1000000 : ℝ) / (8 * L₁) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hσ₁_hi : σ₁ ≤ σ₀ := by
    have : 0 ≤ cZFR / (8 * L₁) := div_nonneg cZFR_pos.le (by linarith)
    dsimp [σ₁]; linarith
  let G : ℂ → ℂ := fun s => -deriv regZeta s / regZeta s
  have hG_diff_rect : DifferentiableOn ℂ G ([[σ₁, σ₀]] ×ℂ [[-T, T]]) := by
    dsimp [G]
    have hd_num : Differentiable ℂ (fun s => -deriv regZeta s) :=
      (differentiable_regZeta.contDiff.differentiable_deriv_two).neg
    refine DifferentiableOn.div hd_num.differentiableOn differentiable_regZeta.differentiableOn ?_
    intro s hs
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [regZeta_one]; exact one_ne_zero
    · rw [regZeta_of_ne_one hs1]
      refine mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_zero_free_region ?_)
      have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
      have hy_im : s.im ∈ [[-T, T]] := hs.2
      rw [Set.uIcc_of_le hσ₁_hi] at hx
      rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy_im
      have him_abs : |s.im| ≤ |T| := by
        rw [abs_of_pos (by linarith : 0 < T)]
        exact abs_le.mpr hy_im
      have hLs_le : logScale 1 s.im ≤ L₁ := logScale_mono_abs le_rfl him_abs
      have hLs_pos : 0 < logScale 1 s.im := logScale_pos le_rfl s.im
      have hdiv : cZFR / (8 * L₁) ≤ cZFR / logScale 1 s.im :=
        div_le_div_of_nonneg_left cZFR_pos.le hLs_pos (by linarith)
      linarith [hx.1]
  have hG_bound_rect : ∀ s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]], ‖G s‖ ≤ B := by
    intro s hs
    dsimp [G]
    rw [neg_div, norm_neg]
    have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
    have hy_im : s.im ∈ [[-T, T]] := hs.2
    rw [Set.uIcc_of_le hσ₁_hi] at hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy_im
    have him_abs : |s.im| ≤ |T| := by
      rw [abs_of_pos (by linarith : 0 < T)]
      exact abs_le.mpr hy_im
    have hLs_le : logScale 1 s.im ≤ L₁ := logScale_mono_abs le_rfl him_abs
    have hLs_pos : 0 < logScale 1 s.im := logScale_pos le_rfl s.im
    have hdiv : cZFR / (8 * L₁) ≤ cZFR / (8 * logScale 1 s.im) :=
      div_le_div_of_nonneg_left cZFR_pos.le (by positivity) (by linarith)
    have h1 := norm_logDeriv_regZeta_le_of_zfr (by linarith [hx.1]) (hx.2.trans hσ₀_le2)
    have hsq_le : (logScale 1 s.im) ^ 2 ≤ L₁ ^ 2 :=
      pow_le_pow_left₀ hLs_pos.le hLs_le 2
    dsimp [B]
    nlinarith
  have hG_cont_line : Continuous (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    dsimp [G]
    have hd_num : Continuous (fun t : ℝ => -deriv regZeta ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      ((differentiable_regZeta.contDiff.differentiable_deriv_two).neg.continuous).comp (by fun_prop)
    have hd_den : Continuous (fun t : ℝ => regZeta ((σ₀ : ℂ) + (t : ℂ) * I)) :=
      differentiable_regZeta.continuous.comp (by fun_prop)
    refine hd_num.div hd_den fun t => ?_
    have hs1 : (σ₀ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h1; have := congrArg Complex.re h1; simp at this; linarith
    rw [regZeta_of_ne_one hs1]
    exact mul_ne_zero (sub_ne_zero.mpr hs1)
      (riemannZeta_ne_zero_of_one_le_re (by simp [hσ₀_gt1.le]))
  have hS₀_L : (∑' n : ℕ, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) ≤ 20000 * Real.log Y := by
    have hs0_re : 1 < (σ₀ : ℂ).re := by simp [hσ₀_gt1]
    have hterm_nn : ∀ n : ℕ, ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖ = (LSeries.term ↗Λ (σ₀ : ℂ) n).re := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hcp : ((n : ℂ) ^ (σ₀ : ℂ))⁻¹ = ((n : ℝ) ^ (-σ₀) : ℝ) := by
          rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow hn_pos.le]
        simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, hcp, ← Complex.ofReal_mul,
          Complex.norm_real, ofReal_re]
        exact Real.norm_of_nonneg (mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _))
    simp_rw [hterm_nn]
    have hre_sum : (∑' n : ℕ, (LSeries.term ↗Λ (σ₀ : ℂ) n).re) =
        (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re := by
      rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0_re]
      exact (hasSum_re (LSeriesSummable_vonMangoldt hs0_re).hasSum).tsum_eq
    rw [hre_sum]
    have hb0 := (re_neg_logDeriv_riemannZeta_bounds hs0_re (by simp [hσ₀_le2])).1
    have hpole : (1 / ((σ₀ : ℂ) - 1)).re = Real.log Y := by
      have : (σ₀ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) := by dsimp [σ₀]; push_cast; ring
      rw [this, one_div, ← Complex.ofReal_inv, ofReal_re, one_div, inv_inv]
    have hlogM : Real.log (32 * (|(σ₀ : ℂ).im| + 4) ^ 2 / ((σ₀ : ℂ).re - 1) ^ 2) ≤
        10 + 2 * Real.log Y := by
      simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
      have hsub : σ₀ - 1 = 1 / Real.log Y := by dsimp [σ₀]; ring
      rw [hsub]
      have heq : 32 * (4 : ℝ) ^ 2 / (1 / Real.log Y) ^ 2 = 32 * 16 * (Real.log Y) ^ 2 := by
        field_simp [hlogY_pos.ne']; ring
      rw [heq, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have hlog16 : Real.log 16 ≤ 5 :=
        (Real.log_le_log (by norm_num) (by norm_num : (16 : ℝ) ≤ 32)).trans log_thirty_two_le_five
      have hlog_u : Real.log (Real.log Y) ≤ Real.log Y :=
        (Real.log_le_sub_one_of_pos hlogY_pos).trans (by linarith)
      push_cast; linarith [log_thirty_two_le_five]
    linarith
  have hG_line_eq : ∀ t : ℝ,
      L ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) =
        1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1) + G ((σ₀ : ℂ) + (t : ℂ) * I) := by
    intro t
    let s : ℂ := (σ₀ : ℂ) + (t : ℂ) * I
    have hs_gt1 : 1 < s.re := by dsimp [s]; simp [hσ₀_gt1]
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs_gt1; simp at hs_gt1
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs_gt1.le
    change L ↗Λ s = 1 / (s - 1) + (-deriv regZeta s / regZeta s)
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_gt1, logDeriv_regZeta_eq hs_ne1 hζ_ne]
    ring
  have hG_line_bound : ∀ t : ℝ, ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 21000 * Real.log Y := by
    intro t
    have heq : G ((σ₀ : ℂ) + (t : ℂ) * I) =
        L ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) - 1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1) := by
      linear_combination -(hG_line_eq t)
    rw [heq]
    have h1 : ‖L ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ 20000 * Real.log Y := by
      dsimp [LSeries]
      have hs0_sum : LSeriesSummable ↗Λ (σ₀ : ℂ) :=
        LSeriesSummable_vonMangoldt (by simp [hσ₀_gt1])
      have hnorm_eq : (fun n : ℕ => ‖LSeries.term ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) n‖) =
          (fun n : ℕ => ‖LSeries.term ↗Λ (σ₀ : ℂ) n‖) := by
        ext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
      have hsum_t : Summable (fun n : ℕ => ‖LSeries.term ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) n‖) := by
        rw [hnorm_eq]; exact hs0_sum.norm
      exact (norm_tsum_le_tsum_norm hsum_t).trans (by rw [hnorm_eq]; exact hS₀_L)
    have h2 : ‖(1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)‖ ≤ Real.log Y := by
      rw [one_div, norm_inv]
      have hre_ge : 1 / Real.log Y ≤ ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖ := by
        have hre : (((σ₀ : ℂ) + (t : ℂ) * I) - 1).re = 1 / Real.log Y := by
          dsimp [σ₀]; simp
        have h0 : (((σ₀ : ℂ) + (t : ℂ) * I) - 1).re ≤ ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        rwa [hre] at h0
      calc ‖((σ₀ : ℂ) + (t : ℂ) * I) - 1‖⁻¹
          ≤ (1 / Real.log Y)⁻¹ := inv_anti₀ (one_div_pos.mpr hlogY_pos) hre_ge
        _ = Real.log Y := by rw [one_div, inv_inv]
    exact (norm_sub_le _ _).trans (by linarith)
  rcases holomorphic_integral_contour_bound G hσ₁_lo hσ₁_hi hσ₀_gt1 hσ₀_le2 hT hY1
    (by positivity) (by dsimp [B]; positivity) hG_cont_line hG_line_bound
    hG_diff_rect hG_bound_rect with ⟨hint_G, hbound_G⟩
  rcases cesaro_pole_integral_eq hσ₀_gt1 hY1 with ⟨hint_pole, hval_pole⟩
  have hperron := cesaro_perron_LSeries ↗Λ (by linarith : 0 < σ₀) hY1
    (LSeriesSummable_vonMangoldt (by simp [hσ₀_gt1]))
  have hcast_lhs : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((Y - (n : ℝ) : ℝ) : ℂ) * (Λ n : ℂ)) =
      (cesaroPsi Y : ℂ) := by
    dsimp [cesaroPsi]; push_cast; rfl
  rw [hcast_lhs] at hperron
  have hsplit_int : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ t : ℝ, L ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)) =
      (((Y - 1) ^ 2 / 2 : ℝ) : ℂ) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, G ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    have hcongr : (fun t : ℝ => L ↗Λ ((σ₀ : ℂ) + (t : ℂ) * I) *
        cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ => (1 / (((σ₀ : ℂ) + (t : ℂ) * I) - 1)) *
          cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I) +
          G ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I) := by
      ext t; rw [hG_line_eq t, add_mul]
    rw [hcongr, integral_add hint_pole hint_G, mul_add, hval_pole]
  rw [hsplit_int] at hperron
  have hdiff_C : ((cesaroPsi Y - (Y - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, G ((σ₀ : ℂ) + (t : ℂ) * I) * cesaroKernel Y ((σ₀ : ℂ) + (t : ℂ) * I)) := by
    rw [Complex.ofReal_sub, hperron]; ring
  have habs : |cesaroPsi Y - (Y - 1) ^ 2 / 2| =
      ‖((cesaroPsi Y - (Y - 1) ^ 2 / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hYpow : Y ^ (σ₀ + 1) ≤ 4 * Y ^ 2 := by
    have hsp : σ₀ + 1 = 2 + 1 / Real.log Y := by dsimp [σ₀]; ring
    rw [hsp, Real.rpow_add hY_pos, Real.rpow_two]
    have hexp1 : Y ^ (1 / Real.log Y) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hY_pos, mul_one_div, div_self hlogY_pos.ne']
    rw [hexp1]
    nlinarith [exp_one_le_four]
  rw [habs, hdiff_C]
  refine hbound_G.trans ?_
  have h2 : (21000 * Real.log Y + B) * Y ^ (σ₀ + 1) / T ≤
      (21000 * Real.log Y + B) * (4 * Y ^ 2) / T := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left hYpow (by dsimp [B]; positivity)
  linarith

lemma cesaro_char_contour_bound {q Q₁ : ℕ} [NeZero q] (hq : 2 ≤ q) (hQ₁ : 1 ≤ Q₁)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hzfr : ∀ z : ℂ, 1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re → LFunction χ z ≠ 0)
    {Y T : ℝ} (hY : 16 ≤ Y) (hT : 2 ≤ T) :
    let LQ : ℝ := logScale Q₁ T
    let Lq : ℝ := logScale q T
    let B : ℝ := 200000000 * (Lq + LQ) * LQ
    let σ₁ : ℝ := 1 - cZFR / (8 * LQ)
    ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((Y - (n : ℝ) : ℝ) : ℂ) * ((χ (n : ZMod q)) * (Λ n : ℂ))‖ ≤
      B * Y ^ (σ₁ + 1) + (20000 * Real.log Y + B) * (4 * Y ^ 2) / T := by
  intro LQ Lq B σ₁
  have hY1 : 1 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq
  have hlogY_ge2 : 2 ≤ Real.log Y :=
    two_le_log_sixteen.trans (Real.log_le_log (by norm_num) hY)
  have hlogY_pos : 0 < Real.log Y := by linarith
  let σ₀ : ℝ := 1 + 1 / Real.log Y
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right 1 (one_div_pos.mpr hlogY_pos)
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀]
    have : 1 / Real.log Y ≤ 1 := (div_le_one hlogY_pos).mpr (by linarith)
    linarith
  have hLQ_60 : 60 ≤ LQ := sixty_le_logScale hQ₁ T
  have hLq_60 : 60 ≤ Lq := sixty_le_logScale hq1 T
  have hσ₁_lo : 1 / 2 ≤ σ₁ := by
    dsimp [σ₁, cZFR]
    have : (1 / 1000000 : ℝ) / (8 * LQ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hσ₁_hi : σ₁ ≤ σ₀ := by
    have : 0 ≤ cZFR / (8 * LQ) := div_nonneg cZFR_pos.le (by linarith)
    dsimp [σ₁]; linarith
  let G : ℂ → ℂ := fun s => -deriv (LFunction χ) s / LFunction χ s
  have hG_diff_rect : DifferentiableOn ℂ G ([[σ₁, σ₀]] ×ℂ [[-T, T]]) := by
    dsimp [G]
    have hd_num : Differentiable ℂ (fun s => -deriv (LFunction χ) s) :=
      ((differentiable_LFunction hχ).contDiff.differentiable_deriv_two).neg
    refine DifferentiableOn.div hd_num.differentiableOn
      (differentiable_LFunction hχ).differentiableOn ?_
    intro s hs
    refine hzfr s ?_
    have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
    have hy_im : s.im ∈ [[-T, T]] := hs.2
    rw [Set.uIcc_of_le hσ₁_hi] at hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy_im
    have him_abs : |s.im| ≤ |T| := by
      rw [abs_of_pos (by linarith : 0 < T)]
      exact abs_le.mpr hy_im
    have hLs_le : logScale Q₁ s.im ≤ LQ := logScale_mono_abs hQ₁ him_abs
    have hLs_pos : 0 < logScale Q₁ s.im := logScale_pos hQ₁ s.im
    have hdiv : cZFR / (8 * LQ) ≤ cZFR / (2 * logScale Q₁ s.im) :=
      div_le_div_of_nonneg_left cZFR_pos.le (by positivity) (by linarith)
    linarith [hx.1]
  have hG_bound_rect : ∀ s ∈ [[σ₁, σ₀]] ×ℂ [[-T, T]], ‖G s‖ ≤ B := by
    intro s hs
    have hx : s.re ∈ [[σ₁, σ₀]] := hs.1
    have hy_im : s.im ∈ [[-T, T]] := hs.2
    rw [Set.uIcc_of_le hσ₁_hi] at hx
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at hy_im
    have him_abs : |s.im| ≤ |T| := by
      rw [abs_of_pos (by linarith : 0 < T)]
      exact abs_le.mpr hy_im
    have hLQs : logScale Q₁ s.im ≤ LQ := logScale_mono_abs hQ₁ him_abs
    have hLqs : logScale q s.im ≤ Lq := logScale_mono_abs hq1 him_abs
    have hLQs_pos : 0 < logScale Q₁ s.im := logScale_pos hQ₁ s.im
    have hLqs_pos : 0 < logScale q s.im := logScale_pos hq1 s.im
    have hdiv : cZFR / (8 * LQ) ≤ cZFR / (8 * logScale Q₁ s.im) :=
      div_le_div_of_nonneg_left cZFR_pos.le (by positivity) (by linarith)
    have h1 := norm_neg_logDeriv_LFunction_le_of_zfr hq hQ₁ hχ hzfr
      (by linarith [hx.1]) (hx.2.trans hσ₀_le2)
    have hprod_le : (logScale q s.im + logScale Q₁ s.im) * logScale Q₁ s.im ≤
        (Lq + LQ) * LQ :=
      mul_le_mul (by linarith) hLQs hLQs_pos.le (by linarith)
    dsimp [G, B]
    linarith
  have hs0_re : 1 < (σ₀ : ℂ).re := by simp [hσ₀_gt1]
  have hsum_χ : LSeriesSummable (↗χ * ↗Λ) (σ₀ : ℂ) :=
    LSeriesSummable_twist_vonMangoldt χ hs0_re
  have hS₀_χ : (∑' n : ℕ, ‖LSeries.term (↗χ * ↗Λ) (σ₀ : ℂ) n‖) ≤ 20000 * Real.log Y := by
    have hle_pt : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗Λ) (σ₀ : ℂ) n‖ ≤
        (LSeries.term ↗Λ (σ₀ : ℂ) n).re := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
        have hcp : ((n : ℂ) ^ (σ₀ : ℂ))⁻¹ = ((n : ℝ) ^ (-σ₀) : ℝ) := by
          rw [← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
            Complex.ofReal_cpow hn_pos.le]
        simp only [LSeries.term, hn, ↓reduceIte, Pi.mul_apply, div_eq_mul_inv, hcp]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
          Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
          ← Complex.ofReal_mul, ofReal_re]
        have hχn : ‖χ (n : ZMod q)‖ ≤ 1 := by
          by_cases hu : IsUnit (n : ZMod q)
          · rw [← hu.unit_spec, DirichletCharacter.unit_norm_eq_one]
          · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
        have hΛnn : 0 ≤ Λ n * (n : ℝ) ^ (-σ₀) :=
          mul_nonneg vonMangoldt_nonneg (Real.rpow_nonneg hn_pos.le _)
        nlinarith
    have hsum_Λ_re : Summable (fun n : ℕ => (LSeries.term ↗Λ (σ₀ : ℂ) n).re) :=
      (hasSum_re (LSeriesSummable_vonMangoldt hs0_re).hasSum).summable
    have htsum_le : (∑' n : ℕ, ‖LSeries.term (↗χ * ↗Λ) (σ₀ : ℂ) n‖) ≤
        ∑' n : ℕ, (LSeries.term ↗Λ (σ₀ : ℂ) n).re :=
      hsum_χ.norm.tsum_le_tsum hle_pt hsum_Λ_re
    have hre_sum : (∑' n : ℕ, (LSeries.term ↗Λ (σ₀ : ℂ) n).re) =
        (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re := by
      rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0_re]
      exact (hasSum_re (LSeriesSummable_vonMangoldt hs0_re).hasSum).tsum_eq
    rw [hre_sum] at htsum_le
    have hb0 := (re_neg_logDeriv_riemannZeta_bounds hs0_re (by simp [hσ₀_le2])).1
    have hpole : (1 / ((σ₀ : ℂ) - 1)).re = Real.log Y := by
      have : (σ₀ : ℂ) - 1 = ((1 / Real.log Y : ℝ) : ℂ) := by dsimp [σ₀]; push_cast; ring
      rw [this, one_div, ← Complex.ofReal_inv, ofReal_re, one_div]; field_simp [hlogY_pos.ne']
    have hlogM : Real.log (32 * (|(σ₀ : ℂ).im| + 4) ^ 2 / ((σ₀ : ℂ).re - 1) ^ 2) ≤
        10 + 2 * Real.log Y := by
      simp only [ofReal_im, abs_zero, zero_add, ofReal_re]
      have hsub : σ₀ - 1 = 1 / Real.log Y := by dsimp [σ₀]; ring
      rw [hsub]
      have heq : 32 * (4 : ℝ) ^ 2 / (1 / Real.log Y) ^ 2 = 32 * 16 * (Real.log Y) ^ 2 := by
        field_simp [hlogY_pos.ne']; ring
      rw [heq, Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      have hlog16 : Real.log 16 ≤ 5 :=
        (Real.log_le_log (by norm_num) (by norm_num : (16 : ℝ) ≤ 32)).trans log_thirty_two_le_five
      have hlog_u : Real.log (Real.log Y) ≤ Real.log Y :=
        (Real.log_le_sub_one_of_pos hlogY_pos).trans (by linarith)
      push_cast; linarith [log_thirty_two_le_five]
    linarith
  have hGL : ∀ t : ℝ, G ((σ₀ : ℂ) + (t : ℂ) * I) =
      L (↗χ * ↗Λ) ((σ₀ : ℂ) + (t : ℂ) * I) := by
    intro t
    exact neg_logDeriv_LFunction_eq_LSeries χ (by simp [hσ₀_gt1])
  have hcb := holomorphic_cesaro_contour_bound (↗χ * ↗Λ) G hσ₁_lo hσ₁_hi hσ₀_gt1 hσ₀_le2
    hT hY1 (by positivity) (by dsimp [B]; positivity) hsum_χ hS₀_χ hGL
    hG_diff_rect hG_bound_rect
  have hYpow : Y ^ (σ₀ + 1) ≤ 4 * Y ^ 2 := by
    have hsp : σ₀ + 1 = 2 + 1 / Real.log Y := by dsimp [σ₀]; ring
    rw [hsp, Real.rpow_add hY_pos, Real.rpow_two]
    have hexp1 : Y ^ (1 / Real.log Y) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos hY_pos, mul_one_div, div_self hlogY_pos.ne']
    rw [hexp1]
    nlinarith [exp_one_le_four]
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
      ((Y - (n : ℝ) : ℝ) : ℂ) * ((χ (n : ZMod q)) * (Λ n : ℂ))) =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((Y - (n : ℝ) : ℝ) : ℂ) * ((↗χ * ↗Λ) n) := rfl
  rw [hsum_eq]
  refine hcb.trans ?_
  have h2 : (20000 * Real.log Y + B) * Y ^ (σ₀ + 1) / T ≤
      (20000 * Real.log Y + B) * (4 * Y ^ 2) / T := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_left hYpow (by dsimp [B]; positivity)
  linarith

/-! ### 4. Finite-difference recovery of `psiReal` and character sums -/

lemma abs_psiReal_sub_le_of_cesaro {X H E : ℝ} (hX : 2 ≤ X) (hH_pos : 0 < H) (hHX : H ≤ X / 2)
    (hEm : |cesaroPsi (X - H) - (X - H - 1) ^ 2 / 2| ≤ E)
    (hE0 : |cesaroPsi X - (X - 1) ^ 2 / 2| ≤ E)
    (hEp : |cesaroPsi (X + H) - (X + H - 1) ^ 2 / 2| ≤ E) :
    |psiReal X - X| ≤ 1 + H / 2 + 2 * E / H := by
  have hXmH_nn : 0 ≤ X - H := by linarith
  have hXpH_nn : 0 ≤ X + H := by linarith
  have hup_diff : H * psiReal X ≤ cesaroPsi (X + H) - cesaroPsi X := by
    dsimp [psiReal, cesaroPsi]
    have hsub_set : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X + H⌋₊ := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      exact Finset.mem_Icc.mpr ⟨hn1, hn2.trans (Nat.floor_mono (by linarith))⟩
    have hsplit := (Finset.sum_sdiff hsub_set (f := fun n : ℕ => (X + H - (n : ℝ)) * Λ n)).symm
    rw [hsplit]
    have hextra_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊ \ Finset.Icc 1 ⌊X⌋₊,
        (X + H - (n : ℝ)) * Λ n := by
      refine Finset.sum_nonneg fun n hn => ?_
      have hn_le : n ≤ ⌊X + H⌋₊ := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hn).1).2
      have hn_real : (n : ℝ) ≤ X + H := (Nat.le_floor_iff hXpH_nn).mp hn_le
      exact mul_nonneg (by linarith) vonMangoldt_nonneg
    have hmatch : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (X + H - (n : ℝ)) * Λ n) -
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (X - (n : ℝ)) * Λ n) =
        H * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Λ n := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  have hlo_diff : cesaroPsi X - cesaroPsi (X - H) ≤ H * psiReal X := by
    dsimp [psiReal, cesaroPsi]
    have hsub_set : Finset.Icc 1 ⌊X - H⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      exact Finset.mem_Icc.mpr ⟨hn1, hn2.trans (Nat.floor_mono (by linarith))⟩
    have hsplit1 := (Finset.sum_sdiff hsub_set (f := fun n : ℕ => (X - (n : ℝ)) * Λ n)).symm
    have hsplit2 := (Finset.sum_sdiff hsub_set (f := fun n : ℕ => H * Λ n)).symm
    rw [Finset.mul_sum, hsplit1, hsplit2]
    have hmatch : (∑ n ∈ Finset.Icc 1 ⌊X - H⌋₊, (X - (n : ℝ)) * Λ n) -
        (∑ n ∈ Finset.Icc 1 ⌊X - H⌋₊, (X - H - (n : ℝ)) * Λ n) =
        ∑ n ∈ Finset.Icc 1 ⌊X - H⌋₊, H * Λ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hextra_le : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊ \ Finset.Icc 1 ⌊X - H⌋₊, (X - (n : ℝ)) * Λ n) ≤
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊ \ Finset.Icc 1 ⌊X - H⌋₊, H * Λ n := by
      refine Finset.sum_le_sum fun n hn => ?_
      rcases Finset.mem_sdiff.mp hn with ⟨hn_in, hn_out⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_in).1
      have hgt : X - H < (n : ℝ) := by
        by_contra hle; push Not at hle
        exact hn_out (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hXmH_nn).mpr hle⟩)
      exact mul_le_mul_of_nonneg_right (by linarith) vonMangoldt_nonneg
    linarith
  have hup_H : H * (psiReal X - X) ≤ H * (H / 2 + 2 * E / H) := by
    have h1 := (abs_le.mp hEp).2
    have h2 := (abs_le.mp hE0).1
    have h3 : ((X + H - 1) ^ 2 / 2 + E) - ((X - 1) ^ 2 / 2 - E) =
        H * X - H + H ^ 2 / 2 + 2 * E := by ring
    have h4 : H * (H / 2 + 2 * E / H) = H ^ 2 / 2 + 2 * E := by field_simp [hH_pos.ne']
    linarith
  have hlo_H : H * (X - psiReal X) ≤ H * (1 + H / 2 + 2 * E / H) := by
    have h1 := (abs_le.mp hE0).1
    have h2 := (abs_le.mp hEm).2
    have h3 : ((X - 1) ^ 2 / 2 - E) - ((X - H - 1) ^ 2 / 2 + E) =
        H * X - H - H ^ 2 / 2 - 2 * E := by ring
    have h4 : H * (1 + H / 2 + 2 * E / H) = H + H ^ 2 / 2 + 2 * E := by
      field_simp [hH_pos.ne']
    linarith
  have h_upper : psiReal X - X ≤ 1 + H / 2 + 2 * E / H := by
    have := le_of_mul_le_mul_left hup_H hH_pos
    linarith
  have h_lower : -(1 + H / 2 + 2 * E / H) ≤ psiReal X - X := by
    have := le_of_mul_le_mul_left hlo_H hH_pos
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

lemma norm_char_sum_le_of_cesaro (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ Λ n)
    {X H E_a : ℝ} (hX : 2 ≤ X) (hH_pos : 0 < H)
    (hE0 : ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ E_a)
    (hEp : ‖∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊, ((X + H - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ E_a) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤ 2 * E_a / H + (psiReal (X + H) - psiReal X) := by
  have hX_nn : 0 ≤ X := by linarith
  have hXpH_nn : 0 ≤ X + H := by linarith
  have hsub_set : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 ⌊X + H⌋₊ := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    exact Finset.mem_Icc.mpr ⟨hn1, hn2.trans (Nat.floor_mono (by linarith))⟩
  have hid : (H : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) =
      ((∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊, ((X + H - (n : ℝ) : ℝ) : ℂ) * a n) -
       (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * a n)) -
      (∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊ \ Finset.Icc 1 ⌊X⌋₊,
        ((X + H - (n : ℝ) : ℝ) : ℂ) * a n) := by
    have hsp := (Finset.sum_sdiff hsub_set
      (f := fun n : ℕ => ((X + H - (n : ℝ) : ℝ) : ℂ) * a n)).symm
    rw [hsp]
    have hcancel : (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X + H - (n : ℝ) : ℝ) : ℂ) * a n) -
        (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * a n) =
        (H : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    linear_combination -hcancel
  have hextra_norm : ‖∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊ \ Finset.Icc 1 ⌊X⌋₊,
      ((X + H - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ H * (psiReal (X + H) - psiReal X) := by
    have hpsi_diff : psiReal (X + H) - psiReal X =
        ∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊ \ Finset.Icc 1 ⌊X⌋₊, Λ n := by
      dsimp [psiReal]
      have hsp := (Finset.sum_sdiff hsub_set (f := fun n : ℕ => Λ n)).symm
      linarith
    rw [hpsi_diff, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rcases Finset.mem_sdiff.mp hn with ⟨hn_in, hn_out⟩
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_in).1
    have hn_le : (n : ℝ) ≤ X + H := (Nat.le_floor_iff hXpH_nn).mp (Finset.mem_Icc.mp hn_in).2
    have hn_gt : X < (n : ℝ) := by
      by_contra hle; push Not at hle
      exact hn_out (Finset.mem_Icc.mpr ⟨hn1, (Nat.le_floor_iff hX_nn).mpr hle⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) (ha n) (norm_nonneg _) hH_pos.le
  have hH_mul : H * ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ ≤
      2 * E_a + H * (psiReal (X + H) - psiReal X) := by
    have hlhs : H * ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n‖ =
        ‖(H : ℂ) * (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
    rw [hlhs, hid]
    have ht1 := norm_sub_le
      ((∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊, ((X + H - (n : ℝ) : ℝ) : ℂ) * a n) -
       (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * a n))
      (∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊ \ Finset.Icc 1 ⌊X⌋₊,
        ((X + H - (n : ℝ) : ℝ) : ℂ) * a n)
    have ht2 := norm_sub_le
      (∑ n ∈ Finset.Icc 1 ⌊X + H⌋₊, ((X + H - (n : ℝ) : ℝ) : ℂ) * a n)
      (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ((X - (n : ℝ) : ℝ) : ℂ) * a n)
    linarith
  have hrew_rhs : H * (2 * E_a / H + (psiReal (X + H) - psiReal X)) =
      2 * E_a + H * (psiReal (X + H) - psiReal X) := by
    field_simp [hH_pos.ne']
  exact le_of_mul_le_mul_left (hH_mul.trans (le_of_eq hrew_rhs.symm)) hH_pos

/-! ### 5. Unconditional Prime Number Theorem and Zero-Free Character Sum Theorem -/

private lemma log_pow_decay_of_large {M K_scale : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K_scale) :
    ∃ X_min : ℝ, 32 ≤ X_min ∧ ∀ {X Y : ℝ}, X_min ≤ X → X / 2 ≤ Y → Y ≤ 2 * X →
      let L_T : ℝ := (K_scale : ℝ) * (Real.log (Real.log X) + 1)
      Y ^ (-(cZFR / (8 * L_T))) ≤ 1 / (Real.log X) ^ M ∧
      (Real.log X) ^ M ≤ X / 4 := by
  let V₀ : ℝ := 1728 * (K_scale : ℝ) * (M : ℝ) / cZFR + 4
  let U₀ : ℝ := 4 * ((M + 1 : ℕ) : ℝ) ^ (M + 1) + 4
  let X_min : ℝ := max (max 32 (Real.exp U₀ + 1)) (Real.exp (Real.exp V₀) + 1)
  refine ⟨X_min, le_trans (le_max_left _ _) (le_max_left _ _), fun {X Y} hX hY_lo hY_hi => ?_⟩
  intro L_T
  have hX32 : 32 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_U₀ : Real.exp U₀ < X := by
    have h1 : Real.exp U₀ + 1 ≤ max 32 (Real.exp U₀ + 1) := le_max_right _ _
    have h2 : max 32 (Real.exp U₀ + 1) ≤ X := le_trans (le_max_left _ _) hX
    linarith
  have hX_V₀ : Real.exp (Real.exp V₀) < X := by
    have := le_trans (le_max_right (max 32 (Real.exp U₀ + 1)) _) hX
    linarith
  have hu_gt_V : Real.exp V₀ < Real.log X := by
    rw [← Real.log_exp (Real.exp V₀)]
    exact Real.log_lt_log (Real.exp_pos _) hX_V₀
  have hu_gt_U : U₀ < Real.log X := by
    rw [← Real.log_exp U₀]
    exact Real.log_lt_log (Real.exp_pos _) hX_U₀
  have hu_pos : 0 < Real.log X := lt_trans (Real.exp_pos _) hu_gt_V
  have hv_gt : V₀ < Real.log (Real.log X) := by
    rw [← Real.log_exp V₀]
    exact Real.log_lt_log (Real.exp_pos _) hu_gt_V
  let v : ℝ := Real.log (Real.log X)
  have hV₀_ge4 : 4 ≤ V₀ := by
    dsimp [V₀]
    have : 0 ≤ 1728 * (K_scale : ℝ) * (M : ℝ) / cZFR :=
      div_nonneg (by positivity) cZFR_pos.le
    linarith
  have hv_ge4 : 4 ≤ v := le_trans hV₀_ge4 hv_gt.le
  have hv_pos : 0 < v := by linarith
  have hlogY_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log Y := by
    have hlog2 : Real.log 2 ≤ 1 := by simpa only [pow_one, Nat.cast_one] using log_two_pow_le 1
    have h1 : Real.log (X / 2) ≤ Real.log Y := Real.log_le_log (by linarith) hY_lo
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have hu_ge4 : 4 ≤ Real.log X := by
      dsimp [U₀] at hu_gt_U
      have : (0 : ℝ) ≤ 4 * ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by positivity
      linarith
    linarith
  have hcube : v ^ 3 / 27 ≤ Real.log X := by
    have := cube_div_twenty_seven_le_exp hv_pos.le
    rwa [Real.exp_log hu_pos] at this
  have hLT_pos : 0 < L_T := by
    dsimp [L_T]
    have : (1 : ℝ) ≤ (K_scale : ℝ) := by exact_mod_cast hK
    positivity
  have hLT_le : L_T ≤ 2 * (K_scale : ℝ) * v := by
    dsimp [L_T]
    have : (1 : ℝ) ≤ (K_scale : ℝ) := by exact_mod_cast hK
    nlinarith
  have hexp_bound : (M : ℝ) * v ≤ (cZFR / (8 * L_T)) * Real.log Y := by
    have hV_big : 1728 * (K_scale : ℝ) * (M : ℝ) / cZFR ≤ v := by
      dsimp [V₀] at hv_gt; linarith
    have hc_mul : 1728 * (K_scale : ℝ) * (M : ℝ) ≤ v * cZFR :=
      (div_le_iff₀ cZFR_pos).mp hV_big
    have hstep : (M : ℝ) * v * (8 * L_T) ≤ cZFR * Real.log Y := by
      calc (M : ℝ) * v * (8 * L_T)
          ≤ (M : ℝ) * v * (8 * (2 * (K_scale : ℝ) * v)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1728 * (K_scale : ℝ) * (M : ℝ)) * (v ^ 2 / 108) := by ring
        _ ≤ (v * cZFR) * (v ^ 2 / 108) :=
            mul_le_mul_of_nonneg_right hc_mul (by positivity)
        _ = cZFR * ((1 / 4 : ℝ) * (v ^ 3 / 27)) := by ring
        _ ≤ cZFR * ((1 / 4 : ℝ) * Real.log X) :=
            mul_le_mul_of_nonneg_left (by linarith) cZFR_pos.le
        _ ≤ cZFR * ((1 / 2 : ℝ) * Real.log X) :=
            mul_le_mul_of_nonneg_left (by linarith) cZFR_pos.le
        _ ≤ cZFR * Real.log Y :=
            mul_le_mul_of_nonneg_left hlogY_ge cZFR_pos.le
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity : 0 < 8 * L_T)).mpr hstep
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by linarith : 0 < Y)]
    have hneg : Real.log Y * -(cZFR / (8 * L_T)) ≤ -((M : ℝ) * v) := by linarith
    calc Real.exp (Real.log Y * -(cZFR / (8 * L_T)))
        ≤ Real.exp (-((M : ℝ) * v)) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp ((M : ℝ) * v))⁻¹ := Real.exp_neg _
      _ = 1 / (Real.log X) ^ M := by
          rw [one_div]
          congr 1
          dsimp [v]
          rw [mul_comm, ← Real.rpow_def_of_pos hu_pos, Real.rpow_natCast]
  · have hpow_exp := pow_le_exp_of_nonneg hu_pos.le (M + 1) (by omega)
    rw [Real.exp_log (by linarith : 0 < X)] at hpow_exp
    have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by positivity
    have hu_ge : 4 * ((M + 1 : ℕ) : ℝ) ^ (M + 1) ≤ Real.log X := by
      dsimp [U₀] at hu_gt_U; linarith
    have h1 : 4 * (Real.log X) ^ M ≤ (Real.log X / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) := by
      rw [div_pow, pow_succ']
      have hdiv4 : (4 : ℝ) ≤ Real.log X / ((M + 1 : ℕ) : ℝ) ^ (M + 1) :=
        (le_div_iff₀ hM1_pos).mpr hu_ge
      calc 4 * (Real.log X) ^ M
          ≤ (Real.log X / ((M + 1 : ℕ) : ℝ) ^ (M + 1)) * (Real.log X) ^ M :=
            mul_le_mul_of_nonneg_right hdiv4 (by positivity)
        _ = (Real.log X * (Real.log X) ^ M) / ((M + 1 : ℕ) : ℝ) ^ (M + 1) := by ring
    linarith

/-- Uniform Cesàro error bound across `Y ∈ [X / 2, 2 * X]` at truncation height
`T = (Real.log X) ^ (2 * A + 8)`. -/
private lemma uniform_cesaro_scale_bound (A B_Q : ℕ) :
    ∃ X_min : ℝ, 32 ≤ X_min ∧ ∀ {X Y : ℝ}, X_min ≤ X → X / 2 ≤ Y → Y ≤ 2 * X →
      let u : ℝ := Real.log X
      let M : ℕ := 2 * A + 8
      let K_scale : ℕ := B_Q + M + 63
      let T : ℝ := u ^ M
      let L_T : ℝ := (K_scale : ℝ) * (Real.log u + 1)
      let B_max : ℝ := 400000000 * L_T ^ 2
      2 ≤ T ∧ 4 ≤ u ∧ u ^ M ≤ X / 4 ∧
      logScale 1 T ≤ L_T ∧
      (∀ {Q₁ : ℕ}, 1 ≤ Q₁ → (Q₁ : ℝ) ≤ u ^ B_Q → logScale Q₁ T ≤ L_T) ∧
      B_max * Y ^ (1 - cZFR / (8 * L_T) + 1) +
        (21000 * Real.log Y + B_max) * (4 * Y ^ 2) / T ≤
        X ^ 2 / u ^ (2 * A + 3) := by
  let M : ℕ := 2 * A + 8
  let K_scale : ℕ := B_Q + M + 63
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hK1 : 1 ≤ K_scale := by dsimp [K_scale]; omega
  rcases log_pow_decay_of_large (M := M) (K_scale := K_scale) hM1 hK1 with ⟨X_min₁, hX₁_32, hdecay⟩
  let X_min : ℝ := max X_min₁ (Real.exp (20000000000 * (K_scale : ℝ) ^ 2 + 4) + 1)
  refine ⟨X_min, le_trans hX₁_32 (le_max_left _ _), fun {X Y} hX hY_lo hY_hi => ?_⟩
  intro u M' K' T L_T B_max
  have hX₁ : X_min₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX32 : 32 ≤ X := le_trans hX₁_32 hX₁
  have hX_exp : Real.exp (20000000000 * (K_scale : ℝ) ^ 2 + 4) < X := by
    have := le_trans (le_max_right X_min₁ _) hX; linarith
  have hu_big : 20000000000 * (K_scale : ℝ) ^ 2 + 4 < u := by
    dsimp [u]
    rw [← Real.log_exp (20000000000 * (K_scale : ℝ) ^ 2 + 4)]
    exact Real.log_lt_log (Real.exp_pos _) hX_exp
  have hK_ge1 : (1 : ℝ) ≤ (K_scale : ℝ) := by exact_mod_cast hK1
  have hK2_ge1 : (1 : ℝ) ≤ (K_scale : ℝ) ^ 2 := one_le_pow₀ hK_ge1
  have hu_ge4 : 4 ≤ u := by linarith only [hu_big, hK2_ge1]
  have hu_pos : 0 < u := by linarith only [hu_ge4]
  have hu_u2 : u ≤ u ^ 2 := by nlinarith only [hu_ge4]
  have hu_u3 : u ≤ u ^ 3 := by
    calc u = u * 1 := by ring
      _ ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hu_ge4]) hu_pos.le
      _ = u ^ 3 := by ring
  have hT_ge2 : 2 ≤ T := by
    dsimp [T, M']
    have h4M : (4 : ℝ) ^ 1 ≤ u ^ (2 * A + 8) := by
      calc (4 : ℝ) ^ 1 ≤ 4 ^ (2 * A + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ u ^ (2 * A + 8) := pow_le_pow_left₀ (by norm_num) hu_ge4 _
    linarith
  rcases hdecay hX₁ hY_lo hY_hi with ⟨hY_decay, huM_X4⟩
  have hlogT4 : Real.log (|T| + 4) ≤ (M : ℝ) * Real.log u + 1 := by
    rw [abs_of_pos (by linarith : 0 < T)]
    have hle : T + 4 ≤ 2 * u ^ M := by
      have : (4 : ℝ) ≤ u ^ M := by
        dsimp [M]; calc (4 : ℝ) = 4 ^ 1 := by ring
          _ ≤ 4 ^ (2 * A + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ u ^ (2 * A + 8) := pow_le_pow_left₀ (by norm_num) hu_ge4 _
      dsimp [T, M']; linarith
    have h1 : Real.log (T + 4) ≤ Real.log (2 * u ^ M) :=
      Real.log_le_log (by linarith) hle
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by simpa only [pow_one, Nat.cast_one] using log_two_pow_le 1
    linarith
  have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith only [hu_ge4])
  have hexp_LT : L_T = (B_Q : ℝ) * Real.log u + (M : ℝ) * Real.log u + 63 * Real.log u +
      (B_Q : ℝ) + (M : ℝ) + 63 := by
    dsimp [L_T, K', M', K_scale, M]; push_cast; ring
  have hB_nn : (0 : ℝ) ≤ (B_Q : ℝ) := Nat.cast_nonneg B_Q
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hBu_nn : 0 ≤ (B_Q : ℝ) * Real.log u := mul_nonneg hB_nn hlogu_nn
  have hL1_le : logScale 1 T ≤ L_T := by
    rw [hexp_LT]
    dsimp [logScale]
    rw [Nat.cast_one, one_mul]
    linarith only [hlogT4, hlogu_nn, hB_nn, hM_nn, hBu_nn]
  have hLQ_le : ∀ {Q₁ : ℕ}, 1 ≤ Q₁ → (Q₁ : ℝ) ≤ u ^ B_Q → logScale Q₁ T ≤ L_T := by
    intro Q₁ hQ₁ hQ₁_le
    rw [hexp_LT]
    dsimp [logScale]
    have hQ₁_pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ₁)
    rw [Real.log_mul hQ₁_pos.ne' (by positivity)]
    have hlogQ : Real.log (Q₁ : ℝ) ≤ (B_Q : ℝ) * Real.log u := by
      calc Real.log (Q₁ : ℝ) ≤ Real.log (u ^ B_Q) := Real.log_le_log hQ₁_pos hQ₁_le
        _ = (B_Q : ℝ) * Real.log u := Real.log_pow u B_Q
    linarith only [hlogQ, hlogT4, hlogu_nn, hB_nn, hM_nn]
  have hLT_le_Ku : L_T ≤ (K_scale : ℝ) * u := by
    dsimp [L_T, K', K_scale, M', M]
    have h1 : Real.log u + 1 ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
    nlinarith
  have hLT_pos : 0 < L_T := by dsimp [L_T, K']; positivity
  have hB_le : B_max ≤ 400000000 * (K_scale : ℝ) ^ 2 * u ^ 2 := by
    dsimp [B_max]
    have hsq : L_T ^ 2 ≤ ((K_scale : ℝ) * u) ^ 2 :=
      pow_le_pow_left₀ hLT_pos.le hLT_le_Ku 2
    nlinarith
  have hY_pos : 0 < Y := by linarith
  have hterm1 : B_max * Y ^ (1 - cZFR / (8 * L_T) + 1) ≤
      (1 / 2 : ℝ) * (X ^ 2 / u ^ (2 * A + 3)) := by
    have hsp : 1 - cZFR / (8 * L_T) + 1 = 2 + (-(cZFR / (8 * L_T))) := by ring
    rw [hsp, Real.rpow_add hY_pos, Real.rpow_two]
    have hY2 : Y ^ 2 ≤ 4 * X ^ 2 := by nlinarith
    have hprod1 : Y ^ 2 * Y ^ (-(cZFR / (8 * L_T))) ≤ (4 * X ^ 2) * (1 / u ^ M) :=
      mul_le_mul hY2 hY_decay (Real.rpow_nonneg hY_pos.le _) (by positivity)
    have hBM : B_max * ((4 * X ^ 2) * (1 / u ^ M)) ≤
        (400000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (4 * X ^ 2 / u ^ (2 * A + 8)) := by
      dsimp [M] at hprod1 ⊢
      rw [mul_one_div]
      exact mul_le_mul_of_nonneg_right hB_le (by positivity)
    have hpow_split : u ^ (2 * A + 8) = u ^ 2 * u ^ 3 * u ^ (2 * A + 3) := by ring
    have hcancel : (400000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (4 * X ^ 2 / u ^ (2 * A + 8)) =
        (1600000000 * (K_scale : ℝ) ^ 2 / u ^ 3) * (X ^ 2 / u ^ (2 * A + 3)) := by
      rw [hpow_split]; field_simp [hu_pos.ne']; ring
    have hcoef : 1600000000 * (K_scale : ℝ) ^ 2 / u ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu_big, hu_u3, hK2_ge1]
    calc B_max * (Y ^ 2 * Y ^ (-(cZFR / (8 * L_T))))
        ≤ B_max * ((4 * X ^ 2) * (1 / u ^ M)) :=
          mul_le_mul_of_nonneg_left hprod1 (by dsimp [B_max]; positivity)
      _ ≤ (400000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (4 * X ^ 2 / u ^ (2 * A + 8)) := hBM
      _ = (1600000000 * (K_scale : ℝ) ^ 2 / u ^ 3) * (X ^ 2 / u ^ (2 * A + 3)) := hcancel
      _ ≤ (1 / 2 : ℝ) * (X ^ 2 / u ^ (2 * A + 3)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
  have hterm2 : (21000 * Real.log Y + B_max) * (4 * Y ^ 2) / T ≤
      (1 / 2 : ℝ) * (X ^ 2 / u ^ (2 * A + 3)) := by
    have hlogY_le : Real.log Y ≤ 2 * u := by
      have h1 : Real.log Y ≤ Real.log (2 * X) := Real.log_le_log hY_pos hY_hi
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by simpa only [pow_one, Nat.cast_one] using log_two_pow_le 1
      dsimp [u]; linarith
    have hnum1 : 21000 * Real.log Y + B_max ≤ 401000000 * (K_scale : ℝ) ^ 2 * u ^ 2 := by
      have h1 : 42000 * u ≤ 1000000 * (K_scale : ℝ) ^ 2 * u ^ 2 := by
        calc 42000 * u = (42000 * 1) * u := by ring
          _ ≤ (1000000 * (K_scale : ℝ) ^ 2) * u ^ 2 :=
            mul_le_mul (by linarith only [hK2_ge1]) hu_u2 hu_pos.le (by positivity)
          _ = 1000000 * (K_scale : ℝ) ^ 2 * u ^ 2 := by ring
      linarith only [hlogY_le, hB_le, h1]
    have hY2 : 4 * Y ^ 2 ≤ 16 * X ^ 2 := by nlinarith
    have hmul : (21000 * Real.log Y + B_max) * (4 * Y ^ 2) ≤
        (401000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (16 * X ^ 2) :=
      mul_le_mul hnum1 hY2 (by positivity) (by positivity)
    have hT_eq : T = u ^ 2 * u ^ 3 * u ^ (2 * A + 3) := by dsimp [T, M']; ring
    have hcancel : (401000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (16 * X ^ 2) / T =
        (6416000000 * (K_scale : ℝ) ^ 2 / u ^ 3) * (X ^ 2 / u ^ (2 * A + 3)) := by
      rw [hT_eq]; field_simp [hu_pos.ne']; ring
    have hcoef : 6416000000 * (K_scale : ℝ) ^ 2 / u ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hu_big, hu_u3, hK2_ge1]
    calc (21000 * Real.log Y + B_max) * (4 * Y ^ 2) / T
        ≤ (401000000 * (K_scale : ℝ) ^ 2 * u ^ 2) * (16 * X ^ 2) / T :=
          div_le_div_of_nonneg_right hmul (by linarith)
      _ = (6416000000 * (K_scale : ℝ) ^ 2 / u ^ 3) * (X ^ 2 / u ^ (2 * A + 3)) := hcancel
      _ ≤ (1 / 2 : ℝ) * (X ^ 2 / u ^ (2 * A + 3)) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
  refine ⟨hT_ge2, hu_ge4, huM_X4, hL1_le, hLQ_le, by linarith⟩

/-- Large-`X` real-argument Prime Number Theorem: for all `X ≥ X_min(A)`,
`|psiReal X - X| ≤ 3 * X / (Real.log X) ^ A`. -/
theorem unconditional_pnt_psiReal_large (A : ℕ) :
    ∃ X_min : ℝ, 32 ≤ X_min ∧ ∀ {X : ℝ}, X_min ≤ X →
      |psiReal X - X| ≤ 3 * X / (Real.log X) ^ A := by
  rcases uniform_cesaro_scale_bound A 0 with ⟨X_min, hX_min32, hscale⟩
  refine ⟨X_min, hX_min32, fun {X} hX => ?_⟩
  have hX32 : 32 ≤ X := le_trans hX_min32 hX
  let u : ℝ := Real.log X
  rcases hscale hX (by linarith : X / 2 ≤ X) (by linarith : X ≤ 2 * X) with
    ⟨hT2, hu4, huM_X4, hL1_le, _, _⟩
  have hu_pos : 0 < u := by linarith
  let H : ℝ := X / u ^ (A + 2)
  have hH_pos : 0 < H := div_pos (by linarith) (by positivity)
  have huA2_ge16 : (16 : ℝ) ≤ u ^ (A + 2) := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ u ^ (A + 2) := pow_le_pow_left₀ (by norm_num) hu4 _
  have hHX : H ≤ X / 2 := by
    dsimp [H]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  let E : ℝ := X ^ 2 / u ^ (2 * A + 3)
  have hY_bound : ∀ {Y : ℝ}, X / 2 ≤ Y → Y ≤ 2 * X →
      |cesaroPsi Y - (Y - 1) ^ 2 / 2| ≤ E := by
    intro Y hY_lo hY_hi
    have hY16 : 16 ≤ Y := by linarith
    let T : ℝ := u ^ (2 * A + 8)
    rcases hscale hX hY_lo hY_hi with ⟨hT_2, _, _, hL1_T, _, hmain_Y⟩
    have hc := cesaroPsi_contour_bound (Y := Y) (T := T) hY16 hT_2
    let L₁ : ℝ := logScale 1 T
    let L_T : ℝ := ((0 + (2 * A + 8) + 63 : ℕ) : ℝ) * (Real.log u + 1)
    have hL1_pos : 0 < L₁ := logScale_pos le_rfl T
    have hB_le : 400000000 * L₁ ^ 2 ≤ 400000000 * L_T ^ 2 := by
      have := pow_le_pow_left₀ hL1_pos.le hL1_T 2
      nlinarith
    have hpow_le : Y ^ (1 - cZFR / (8 * L₁) + 1) ≤ Y ^ (1 - cZFR / (8 * L_T) + 1) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : cZFR / (8 * L_T) ≤ cZFR / (8 * L₁) :=
        div_le_div_of_nonneg_left cZFR_pos.le (by positivity) (by linarith)
      linarith
    have h1 : (400000000 * L₁ ^ 2) * Y ^ (1 - cZFR / (8 * L₁) + 1) ≤
        (400000000 * L_T ^ 2) * Y ^ (1 - cZFR / (8 * L_T) + 1) :=
      mul_le_mul hB_le hpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
    have h2 : (21000 * Real.log Y + 400000000 * L₁ ^ 2) * (4 * Y ^ 2) / T ≤
        (21000 * Real.log Y + 400000000 * L_T ^ 2) * (4 * Y ^ 2) / T := by
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hc.trans ((add_le_add h1 h2).trans hmain_Y)
  have hfd := abs_psiReal_sub_le_of_cesaro (by linarith : 2 ≤ X) hH_pos hHX
    (hY_bound (by linarith) (by linarith))
    (hY_bound (by linarith) (by linarith))
    (hY_bound (by linarith) (by linarith))
  refine hfd.trans ?_
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h1_le : 1 ≤ X / u ^ A := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc u ^ A ≤ u ^ (2 * A + 8) := pow_le_pow_right₀ hu1 (by omega)
      _ ≤ X / 4 := huM_X4
      _ ≤ X := by linarith
  have hH2_le : H / 2 ≤ X / u ^ A := by
    have h1 : H ≤ X / u ^ A := by
      dsimp [H]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (pow_le_pow_right₀ hu1 (by omega))
    have : 0 ≤ X / u ^ A := by positivity
    linarith
  have h2EH_le : 2 * E / H ≤ X / u ^ A := by
    have heq : 2 * E / H = (2 / u) * (X / u ^ A) := by
      dsimp [E, H]
      have hpow : u ^ (2 * A + 3) = u ^ A * u ^ (A + 2) * u := by ring
      rw [hpow]
      have hX_ne : X ≠ 0 := by linarith
      field_simp [hu_pos.ne', hX_ne]
    rw [heq]
    have h2u : 2 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
    exact mul_le_of_le_one_left (by positivity) h2u
  calc 1 + H / 2 + 2 * E / H
      ≤ X / u ^ A + X / u ^ A + X / u ^ A := by linarith
    _ = 3 * X / u ^ A := by ring

/-- **Unconditional Prime Number Theorem (`ψ(X) = X + O_A(X / (log X)^A)`)**:
For every `A : ℕ`, there exists `C > 0` such that for all `X : ℕ` with `2 ≤ X`,
`|psi X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A`. -/
theorem unconditional_pnt_psi (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |psi X - (X : ℝ)| ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases unconditional_pnt_psiReal_large A with ⟨X_min, hX_min32, hlarge⟩
  let N₀ : ℕ := ⌈X_min⌉₊ + 2
  let C : ℝ := 3 + ∑ k ∈ Finset.Icc 2 N₀,
    |psi k - (k : ℝ)| * (Real.log (k : ℝ)) ^ A / (k : ℝ)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 N₀,
      |psi k - (k : ℝ)| * (Real.log (k : ℝ)) ^ A / (k : ℝ) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    positivity
  refine ⟨C, by dsimp [C]; linarith, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    have : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
    exact Real.log_pos this
  by_cases hle : X ≤ N₀
  · have hmem : X ∈ Finset.Icc 2 N₀ := Finset.mem_Icc.mpr ⟨hX2, hle⟩
    have hsingle : |psi X - (X : ℝ)| * (Real.log (X : ℝ)) ^ A / (X : ℝ) ≤ C := by
      have h1 : |psi X - (X : ℝ)| * (Real.log (X : ℝ)) ^ A / (X : ℝ) ≤
          ∑ k ∈ Finset.Icc 2 N₀,
            |psi k - (k : ℝ)| * (Real.log (k : ℝ)) ^ A / (k : ℝ) := by
        refine Finset.single_le_sum
          (f := fun k : ℕ => |psi k - (k : ℝ)| * (Real.log (k : ℝ)) ^ A / (k : ℝ))
          (fun k hk => ?_) hmem
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hlog_nn : 0 ≤ Real.log (k : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        positivity
      dsimp [C]; linarith
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    have := (div_le_iff₀ hX_pos).mp hsingle
    linarith
  · push Not at hle
    have hX_ge : X_min ≤ (X : ℝ) := by
      calc X_min ≤ (⌈X_min⌉₊ : ℝ) := Nat.le_ceil X_min
        _ ≤ (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith
        _ ≤ (X : ℝ) := by exact_mod_cast hle.le
    have h1 := hlarge hX_ge
    rw [psiReal_natCast] at h1
    refine h1.trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp [C]; nlinarith

/-- **Unconditional Zero-Free Character Sum Bound**:
For any `A B_Q : ℕ`, there exists `X₀ ≥ 32` such that for all `X ≥ X₀`, `2 ≤ q`, `1 ≤ Q₁` with
`(q : ℝ) ≤ (Real.log X) ^ B_Q` and `(Q₁ : ℝ) ≤ (Real.log X) ^ B_Q`, and every nonprincipal
`χ : DirichletCharacter ℂ q` zero-free on `1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re`:
`‖∑_{1 ≤ n ≤ X} (Λ n : ℂ) * χ n‖ ≤ 10 * (X : ℝ) / (Real.log (X : ℝ)) ^ A`. -/
theorem unconditional_zero_free_char_sum_bound (A B_Q : ℕ) :
    ∃ X₀ : ℕ, 32 ≤ X₀ ∧
      ∀ {X q Q₁ : ℕ} [NeZero q], X₀ ≤ X → 2 ≤ q → 1 ≤ Q₁ →
        (q : ℝ) ≤ (Real.log (X : ℝ)) ^ B_Q →
        (Q₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_Q →
        ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
          (∀ z : ℂ, 1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re → LFunction χ z ≠ 0) →
          ‖∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
            10 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases uniform_cesaro_scale_bound A B_Q with ⟨X_min₁, hX₁_32, hscale⟩
  rcases unconditional_pnt_psiReal_large (A + 2) with ⟨X_min₂, hX₂_32, hpnt⟩
  let X₀ : ℕ := max 32 (⌈max X_min₁ X_min₂⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X q Q₁} _ hX hq hQ₁ hq_le hQ₁_le χ hχ hzfr => ?_⟩
  have hX_R1 : X_min₁ ≤ (X : ℝ) := by
    have h1 : X_min₁ ≤ max X_min₁ X_min₂ := le_max_left _ _
    have h2 : (⌈max X_min₁ X_min₂⌉₊ : ℝ) ≤ (X₀ : ℝ) := by
      have : ⌈max X_min₁ X_min₂⌉₊ + 2 ≤ X₀ := le_max_right _ _
      have hcast : ((⌈max X_min₁ X_min₂⌉₊ + 2 : ℕ) : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h3 : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [Nat.le_ceil (max X_min₁ X_min₂)]
  have hX_R2 : X_min₂ ≤ (X : ℝ) := by
    have h1 : X_min₂ ≤ max X_min₁ X_min₂ := le_max_right _ _
    have h2 : (⌈max X_min₁ X_min₂⌉₊ : ℝ) ≤ (X₀ : ℝ) := by
      have : ⌈max X_min₁ X_min₂⌉₊ + 2 ≤ X₀ := le_max_right _ _
      have hcast : ((⌈max X_min₁ X_min₂⌉₊ + 2 : ℕ) : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have h3 : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    linarith [Nat.le_ceil (max X_min₁ X_min₂)]
  have hX32 : (32 : ℝ) ≤ (X : ℝ) := le_trans hX₁_32 hX_R1
  let XR : ℝ := (X : ℝ)
  let u : ℝ := Real.log XR
  rcases hscale hX_R1 (by linarith : XR / 2 ≤ XR) (by linarith : XR ≤ 2 * XR) with
    ⟨hT2, hu4, _, _, hLQ_bound, _⟩
  have hu_pos : 0 < u := by linarith
  have hu1 : (1 : ℝ) ≤ u := by linarith
  let H : ℝ := XR / u ^ (A + 2)
  have hH_pos : 0 < H := div_pos (by linarith) (by positivity)
  have huA2_ge16 : (16 : ℝ) ≤ u ^ (A + 2) := by
    calc (16 : ℝ) = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (A + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ u ^ (A + 2) := pow_le_pow_left₀ (by norm_num) hu4 _
  have hHX : H ≤ XR / 2 := by
    dsimp [H]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  let E_a : ℝ := XR ^ 2 / u ^ (2 * A + 3)
  let a : ℕ → ℂ := fun n => χ (n : ZMod q) * (Λ n : ℂ)
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ Λ n := by
    intro n
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have hχn : ‖χ (n : ZMod q)‖ ≤ 1 := by
      by_cases hu_n : IsUnit (n : ZMod q)
      · rw [← hu_n.unit_spec, DirichletCharacter.unit_norm_eq_one]
      · rw [MulChar.map_nonunit _ hu_n, norm_zero]; norm_num
    exact mul_le_of_le_one_left vonMangoldt_nonneg hχn
  have hY_char : ∀ {Y : ℝ}, XR / 2 ≤ Y → Y ≤ 2 * XR →
      ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ((Y - (n : ℝ) : ℝ) : ℂ) * a n‖ ≤ E_a := by
    intro Y hY_lo hY_hi
    have hY16 : 16 ≤ Y := by linarith only [hX32, hY_lo]
    let T : ℝ := u ^ (2 * A + 8)
    rcases hscale hX_R1 hY_lo hY_hi with ⟨hT_2, _, _, _, hLQ_T, hmain_Y⟩
    have hcc := cesaro_char_contour_bound hq hQ₁ hχ hzfr (Y := Y) (T := T) hY16 hT_2
    let LQ : ℝ := logScale Q₁ T
    let Lq : ℝ := logScale q T
    let L_T : ℝ := ((B_Q + (2 * A + 8) + 63 : ℕ) : ℝ) * (Real.log u + 1)
    have hLQ_le : LQ ≤ L_T := hLQ_T hQ₁ hQ₁_le
    have hLq_le : Lq ≤ L_T := hLQ_T (by omega) hq_le
    have hLQ_pos : 0 < LQ := logScale_pos hQ₁ T
    have hLq_pos : 0 < Lq := logScale_pos (by omega) T
    have hB_le : 200000000 * (Lq + LQ) * LQ ≤ 400000000 * L_T ^ 2 := by
      have hsum_le : Lq + LQ ≤ 2 * L_T := by linarith only [hLq_le, hLQ_le]
      have hLT_nn : 0 ≤ 2 * L_T := by linarith only [hLQ_pos, hLQ_le]
      have hprod : (Lq + LQ) * LQ ≤ (2 * L_T) * L_T :=
        mul_le_mul hsum_le hLQ_le hLQ_pos.le hLT_nn
      calc 200000000 * (Lq + LQ) * LQ
          = 200000000 * ((Lq + LQ) * LQ) := by ring
        _ ≤ 200000000 * ((2 * L_T) * L_T) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = 400000000 * L_T ^ 2 := by ring
    have hpow_le : Y ^ (1 - cZFR / (8 * LQ) + 1) ≤ Y ^ (1 - cZFR / (8 * L_T) + 1) := by
      refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) ?_
      have hc : cZFR / (8 * L_T) ≤ cZFR / (8 * LQ) :=
        div_le_div_of_nonneg_left cZFR_pos.le (by positivity) (by linarith only [hLQ_le])
      linarith only [hc]
    have h1 : (200000000 * (Lq + LQ) * LQ) * Y ^ (1 - cZFR / (8 * LQ) + 1) ≤
        (400000000 * L_T ^ 2) * Y ^ (1 - cZFR / (8 * L_T) + 1) :=
      mul_le_mul hB_le hpow_le (Real.rpow_nonneg (by linarith only [hY16]) _) (by positivity)
    have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith only [hY16])
    have h2 : (20000 * Real.log Y + 200000000 * (Lq + LQ) * LQ) * (4 * Y ^ 2) / T ≤
        (21000 * Real.log Y + 400000000 * L_T ^ 2) * (4 * Y ^ 2) / T := by
      refine div_le_div_of_nonneg_right ?_ (by linarith only [hT_2])
      exact mul_le_mul_of_nonneg_right (by linarith only [hlogY_nn, hB_le]) (by positivity)
    exact hcc.trans ((add_le_add h1 h2).trans hmain_Y)
  have hXR_pos : 0 < XR := by linarith only [hX32]
  have hfd := norm_char_sum_le_of_cesaro a ha_le (by linarith only [hX32] : 2 ≤ XR) hH_pos
    (hY_char (by linarith only [hXR_pos]) (by linarith only [hXR_pos]))
    (hY_char (by linarith only [hXR_pos, hH_pos]) (by linarith only [hXR_pos, hHX]))
  have hsum_comm : (∑ n ∈ Finset.Icc 1 X, (Λ n : ℂ) * χ (n : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 ⌊XR⌋₊, a n := by
    dsimp [XR, a]
    rw [Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hsum_comm]
  refine hfd.trans ?_
  have hpnt0 := hpnt hX_R2
  have hpntH := hpnt (le_trans hX_R2 (by linarith only [hH_pos] : XR ≤ XR + H))
  have hpsi_diff : psiReal (XR + H) - psiReal XR ≤
      H + 3 * (XR + H) / (Real.log (XR + H)) ^ (A + 2) + 3 * XR / u ^ (A + 2) := by
    have h1 := (abs_le.mp hpntH).2
    have h2 := (abs_le.mp hpnt0).1
    change -(3 * XR / u ^ (A + 2)) ≤ psiReal XR - XR at h2
    linarith only [h1, h2]
  have hpntH_le : 3 * (XR + H) / (Real.log (XR + H)) ^ (A + 2) ≤ 6 * XR / u ^ A := by
    have hlog_ge : u ≤ Real.log (XR + H) :=
      Real.log_le_log hXR_pos (by linarith only [hH_pos])
    have hpow_ge : u ^ A ≤ (Real.log (XR + H)) ^ (A + 2) := by
      calc u ^ A ≤ u ^ (A + 2) := pow_le_pow_right₀ hu1 (by omega)
        _ ≤ (Real.log (XR + H)) ^ (A + 2) := pow_le_pow_left₀ hu_pos.le hlog_ge _
    calc 3 * (XR + H) / (Real.log (XR + H)) ^ (A + 2)
        ≤ 3 * (2 * XR) / u ^ A :=
          div_le_div₀ (by positivity) (by linarith only [hXR_pos, hHX]) (by positivity) hpow_ge
      _ = 6 * XR / u ^ A := by ring
  have hpnt0_le : 3 * XR / u ^ (A + 2) ≤ 3 * XR / u ^ A :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hu1 (by omega))
  have hH_le : H ≤ (1 / 2 : ℝ) * (XR / u ^ A) := by
    have hu2_ge2 : (2 : ℝ) ≤ u ^ 2 := by nlinarith only [hu4]
    have hpow_ge : 2 * u ^ A ≤ u ^ (A + 2) := by
      calc 2 * u ^ A ≤ u ^ 2 * u ^ A := mul_le_mul_of_nonneg_right hu2_ge2 (by positivity)
        _ = u ^ (A + 2) := by ring
    calc H = XR / u ^ (A + 2) := rfl
      _ ≤ XR / (2 * u ^ A) := div_le_div_of_nonneg_left hXR_pos.le (by positivity) hpow_ge
      _ = (1 / 2 : ℝ) * (XR / u ^ A) := by ring
  have h2Ea_le : 2 * E_a / H ≤ (1 / 2 : ℝ) * (XR / u ^ A) := by
    have heq : 2 * E_a / H = (2 / u) * (XR / u ^ A) := by
      dsimp [E_a, H]
      have hpow : u ^ (2 * A + 3) = u ^ A * u ^ (A + 2) * u := by ring
      rw [hpow]
      field_simp [hu_pos.ne', hXR_pos.ne']
    rw [heq]
    have h2u : 2 / u ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith only [hu4]
    exact mul_le_mul_of_nonneg_right h2u (by positivity)
  calc 2 * E_a / H + (psiReal (XR + H) - psiReal XR)
      ≤ (1 / 2 : ℝ) * (XR / u ^ A) +
          ((1 / 2 : ℝ) * (XR / u ^ A) + 6 * XR / u ^ A + 3 * XR / u ^ A) :=
          add_le_add h2Ea_le
            (hpsi_diff.trans (add_le_add (add_le_add hH_le hpntH_le) hpnt0_le))
    _ = 10 * XR / u ^ A := by ring

end TruthMines.UnconditionalPrimeGaps
