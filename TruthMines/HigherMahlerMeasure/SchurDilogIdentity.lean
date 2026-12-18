import TruthMines.HigherMahlerMeasure.SchurOuterAndParityWindow

/-!
# Schur–Blaschke Dilogarithm Identity and Translated Outer Dilogarithm Theorem

This module establishes the exact Schur–Blaschke `H^2(𝔻)` dilogarithm identity and the global
translated outer dilogarithm inequality for outer polynomials:

1. **Translated outer power-sum energy and circle Parseval identity
   (`translatedOuterEnergy`, `two_mul_circleAverage_log_norm_sub_sq_eq_translatedOuterEnergy`)**:
   for `lam : Fin d → ℂ` (`∀ j, ‖lam j‖ ≤ 1`) and `mu : Fin m → ℂ` (`∀ i, ‖mu i‖ ≤ 1`),
   `2 * circleAverage ((log ‖(conjOuterPoly d lam).eval ·‖ - log ‖(conjOuterPoly m mu).eval ·‖)^2) 0 1`
   equals `∑'_{n=0}^∞ ‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖^2 / (n + 1)^2`.
2. **Schur–Blaschke exact dilogarithm identity
   (`two_mul_circleAverage_log_norm_schurLift_sub_sq_eq_realDilog`)**:
   whenever `1 ≤ d`, `‖γ‖ < 1`, and `Q : ℂ[X]` satisfies `Q.natDegree ≤ d - 1`, `Q.coeff 0 = 1`,
   and `∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0`, the Schur lift `G = Q + C γ * X * conjReflect (d - 1) Q`
   satisfies
   `2 * circleAverage ((Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)^2) 0 1 = realDilog (‖γ‖^2)`.
3. **Translated Outer Dilogarithm Theorem
   (`translatedOuterEnergy_ge_realDilog`,
   `realDilog_le_two_mul_circleAverage_log_norm_conjOuterPoly_sub_sq`)**:
   for every `1 ≤ d`, `lam : Fin d → ℂ` with `∀ j, ‖lam j‖ ≤ 1`, and `mu : Fin (d - 1) → ℂ` with
   `∀ i, ‖mu i‖ ≤ 1` (or any polynomial `Q : ℂ[X]` with `Q.natDegree ≤ d - 1`, `Q.coeff 0 = 1`,
   and `∀ z, ‖z‖ < 1 → Q.eval z ≠ 0`),
   `realDilog ((∏ j, ‖lam j‖)^2) ≤ 2 * circleAverage ((log ‖G.eval z‖ - log ‖Q.eval z‖)^2) 0 1`,
   with exact equality at `Q₀ = schurDeflate d G` whenever `∏ j, ‖lam j‖ < 1`.
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset Filter MeasureTheory
open scoped Topology

/-! ## Section 1: Translated outer power-sum energy and circle Parseval identity -/

/-- Weighted `H^2(𝔻)` power-sum energy between `conjOuterPoly d lam` and `conjOuterPoly m mu`:
`∑_{n=0}^∞ ‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖^2 / (n + 1)^2`. -/
noncomputable def translatedOuterEnergy (d m : ℕ) (lam : Fin d → ℂ) (mu : Fin m → ℂ) : ℝ :=
  ∑' n : ℕ, ‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)

lemma norm_powerSum_sub_le_of_le_one {d m : ℕ} {lam : Fin d → ℂ} {mu : Fin m → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) (hmu : ∀ i : Fin m, ‖mu i‖ ≤ 1) (k : ℕ) :
    ‖powerSum d lam k - powerSum m mu k‖ ≤ (d : ℝ) + (m : ℝ) := by
  calc
    ‖powerSum d lam k - powerSum m mu k‖
      ≤ ‖powerSum d lam k‖ + ‖powerSum m mu k‖ := norm_sub_le _ _
    _ ≤ (d : ℝ) + (m : ℝ) :=
      add_le_add (norm_powerSum_le_of_le_one hlam k) (norm_powerSum_le_of_le_one hmu k)

lemma summable_translatedOuterEnergy_term {d m : ℕ} {lam : Fin d → ℂ} {mu : Fin m → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) (hmu : ∀ i : Fin m, ‖mu i‖ ≤ 1) :
    Summable (fun n : ℕ ↦
      ‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded
    (summable_inv_nat_succ_sq.mul_left (((d : ℝ) + (m : ℝ)) ^ 2)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
    mul_one_div]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_powerSum_sub_le_of_le_one hlam hmu (n + 1)) 2)
    (sq_nonneg _)

private lemma fourierCoeffOn_log_conjOuterPoly_zero {d : ℕ} {lam : Fin d → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ ((Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 θ)‖ : ℝ) : ℂ)) 0 = 0 := by
  rw [fourierCoeffOn_two_pi_eq]
  have hint : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((0 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
        ((Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 x)‖ : ℝ) : ℂ)) =
      (((∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 x)‖) : ℝ) : ℂ) := by
    simp only [Int.cast_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
    exact intervalIntegral.integral_ofReal
  rw [hint, ← Complex.ofReal_mul]
  have hlogM := (higherMahlerMeasure_two_conjOuterPoly_eq_half_outerPowerSumEnergy hlam).1
  rw [← higherMahlerMeasure_one, higherMahlerMeasure, Real.circleAverage_def] at hlogM
  simpa [smul_eq_mul] using congr_arg (fun r : ℝ ↦ (r : ℂ)) hlogM

private lemma fourierCoeffOn_log_conjOuterPoly_pos {d : ℕ} {lam : Fin d → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) (n : ℕ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 θ)‖ : ℝ) : ℂ))
        (n + 1 : ℤ) =
      -starRingEnd ℂ (powerSum d lam (n + 1)) / (2 * (n + 1 : ℂ)) := by
  set H := reflectedRootPoly d lam
  have hH_ne : H ≠ 0 := (reflectedRootPoly_monic d lam).ne_zero
  let fG : ℝ → ℂ :=
    fun θ ↦ ((Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 θ)‖ : ℝ) : ℂ)
  let f_sum : ℝ → ℂ :=
    fun θ ↦ ∑ j : Fin d, ((Real.log ‖circleMap 0 1 θ - lam j‖ : ℝ) : ℂ)
  have hnull : volume ({θ : ℝ | θ ∈ Set.Ioc 0 (2 * Real.pi) ∧ H.eval (circleMap 0 1 θ) = 0}) = 0 := by
    refine Set.Finite.measure_zero ?_ volume
    refine Set.Finite.of_finite_image (f := circleMap 0 1)
      (H.roots.finite_toSet.subset ?_) ?_
    · intro z hz
      let ⟨θ, hθ, hθz⟩ := hz
      rw [← hθz]
      exact (Polynomial.mem_roots hH_ne).mpr hθ.2
    · refine (injOn_circleMap_of_abs_sub_le (c := 0) (a := 0) (b := 2 * Real.pi)
        one_ne_zero (by simp)).mono fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le Real.two_pi_pos.le]
      exact hθ.1
  have hae_eq : fG =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] f_sum := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ_not hθ_mem
    have hev_ne : H.eval (circleMap 0 1 θ) ≠ 0 := fun h0 ↦ hθ_not ⟨hθ_mem, h0⟩
    have hz1 : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by simp [circleMap]
    dsimp [fG, f_sum]
    rw [norm_eval_conjOuterPoly_eq_reflectedRootPoly_on_unitCircle d lam hz1]
    dsimp [H, reflectedRootPoly] at hev_ne ⊢
    rw [Polynomial.eval_prod] at hev_ne ⊢
    simp only [eval_sub, eval_X, eval_C] at hev_ne ⊢
    have hfac_ne : ∀ j : Fin d, ‖circleMap 0 1 θ - lam j‖ ≠ 0 := fun j ↦
      norm_ne_zero_iff.mpr ((Finset.prod_ne_zero_iff.mp hev_ne) j (Finset.mem_univ j))
    rw [norm_prod, Real.log_prod fun j _ ↦ hfac_ne j, Complex.ofReal_sum]
  have hcongr := congr_fun (fourierCoeffOn_congr_ae Real.two_pi_pos hae_eq) (n + 1 : ℤ)
  change fourierCoeffOn Real.two_pi_pos fG (n + 1 : ℤ) = _
  rw [hcongr, fourierCoeffOn_two_pi_eq]
  have hi_j : ∀ j : Fin d, IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
        ((Real.log ‖circleMap 0 1 x - lam j‖ : ℝ) : ℂ))
      volume 0 (2 * Real.pi) := by
    intro j
    have hmeas : Measurable
        (fun x : ℝ ↦ Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - lam j‖ : ℝ) : ℂ)) := by
      fun_prop
    have hdom := intervalIntegrable_abs_log_circleMap_sub_pow 1 (lam j)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le] at hdom ⊢
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
      have hrw : -(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I) =
          (((-((n + 1 : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hrw]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs, pow_one]
  have hint_sum : (∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) * f_sum x) =
      ∑ j : Fin d, ∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
          ((Real.log ‖circleMap 0 1 x - lam j‖ : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hi_j j]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [f_sum]; rw [Finset.mul_sum]
  rw [hint_sum, Finset.mul_sum]
  have hsum_fc : (∑ j : Fin d,
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-(((n + 1 : ℤ) : ℂ) * (x : ℂ) * Complex.I)) *
            ((Real.log ‖circleMap 0 1 x - lam j‖ : ℝ) : ℂ)) =
      ∑ j : Fin d, -(starRingEnd ℂ (lam j)) ^ (n + 1) / (2 * (n + 1 : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← fourierCoeffOn_two_pi_eq, fourierCoeffOn_log_circleMap_sub (lam j) n]
    have hd : diskRoot (lam j) = lam j := by simp [diskRoot, hlam j]
    rw [hd]
  rw [hsum_fc]
  dsimp [powerSum]
  rw [map_sum, ← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_pow]

private lemma tsum_int_two_mul_of_zero_and_symm {F : ℤ → ℝ} {u : ℕ → ℝ}
    (h0 : F 0 = 0)
    (hpos : ∀ n : ℕ, F ((n + 1 : ℕ) : ℤ) = (1 / 4) * u n)
    (hneg : ∀ n : ℕ, F (-((n : ℤ) + 1)) = (1 / 4) * u n)
    (hu : Summable u) :
    2 * (∑' i : ℤ, F i) = ∑' n : ℕ, u n := by
  have hsum_quarter : Summable (fun n : ℕ ↦ (1 / 4) * u n) := hu.mul_left (1 / 4)
  have hsum_neg : Summable (fun n : ℕ ↦ F (-((n : ℤ) + 1))) :=
    hsum_quarter.congr fun n ↦ (hneg n).symm
  have hsum_pos_shift : Summable (fun n : ℕ ↦ F ((n + 1 : ℕ) : ℤ)) :=
    hsum_quarter.congr fun n ↦ (hpos n).symm
  have hsum_nat : Summable (fun k : ℕ ↦ F (k : ℤ)) :=
    (summable_nat_add_iff (f := fun k : ℕ ↦ F (k : ℤ)) 1).mp hsum_pos_shift
  rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg, hsum_nat.tsum_eq_zero_add]
  simp only [Nat.cast_zero, h0]
  simp_rw [hpos, hneg, tsum_mul_left]
  ring

/-- **Exact Parseval circle-average identity for `translatedOuterEnergy`**:
for `lam : Fin d → ℂ` (`∀ j, ‖lam j‖ ≤ 1`) and `mu : Fin m → ℂ` (`∀ i, ‖mu i‖ ≤ 1`),
`2 * circleAverage ((log ‖(conjOuterPoly d lam).eval z‖ - log ‖(conjOuterPoly m mu).eval z‖)^2) 0 1 =
  translatedOuterEnergy d m lam mu`. -/
theorem two_mul_circleAverage_log_norm_sub_sq_eq_translatedOuterEnergy
    {d m : ℕ} {lam : Fin d → ℂ} {mu : Fin m → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) (hmu : ∀ i : Fin m, ‖mu i‖ ≤ 1) :
    2 * circleAverage
        (fun z ↦
          (Real.log ‖(conjOuterPoly d lam).eval z‖ -
            Real.log ‖(conjOuterPoly m mu).eval z‖) ^ 2) 0 1 =
      translatedOuterEnergy d m lam mu := by
  let g₁ : ℝ → ℝ := fun θ ↦ Real.log ‖(conjOuterPoly d lam).eval (circleMap 0 1 θ)‖
  let g₂ : ℝ → ℝ := fun θ ↦ Real.log ‖(conjOuterPoly m mu).eval (circleMap 0 1 θ)‖
  let g : ℝ → ℝ := fun θ ↦ g₁ θ - g₂ θ
  let f₁ : ℝ → ℂ := fun θ ↦ ((g₁ θ : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun θ ↦ ((g₂ θ : ℝ) : ℂ)
  let f : ℝ → ℂ := fun θ ↦ ((g θ : ℝ) : ℂ)
  have hf₁_meas : Measurable f₁ := by dsimp [f₁, g₁]; fun_prop
  have hf₂_meas : Measurable f₂ := by dsimp [f₂, g₂]; fun_prop
  have hf_eq : f = f₁ - f₂ := by
    ext θ; dsimp [f, f₁, f₂, g]; simp
  have hf_meas : Measurable f := hf_eq ▸ hf₁_meas.sub hf₂_meas
  have hL2₁ : MemLp f₁ 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [memLp_two_iff_integrable_sq_norm hf₁_meas.aestronglyMeasurable]
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_higherMahlerMeasure 2 (conjOuterPoly d lam))
    refine hint.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioc
    dsimp [f₁, g₁]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hL2₂ : MemLp f₂ 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [memLp_two_iff_integrable_sq_norm hf₂_meas.aestronglyMeasurable]
    have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
      (intervalIntegrable_higherMahlerMeasure 2 (conjOuterPoly m mu))
    refine hint.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioc
    dsimp [f₂, g₂]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hf_eq : f = f₁ - f₂ := by
    ext θ; dsimp [f, f₁, f₂, g]; simp
  have hL2 : MemLp f 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [hf_eq]; exact hL2₁.sub hL2₂
  have hparseval := tsum_sq_fourierCoeffOn Real.two_pi_pos hL2
  have hrhs_eq : (2 * Real.pi - 0)⁻¹ • (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) =
      circleAverage
        (fun z ↦
          (Real.log ‖(conjOuterPoly d lam).eval z‖ -
            Real.log ‖(conjOuterPoly m mu).eval z‖) ^ 2) 0 1 := by
    rw [sub_zero, smul_eq_mul, Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [f, g, g₁, g₂]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs_eq] at hparseval
  have hfc_sub : ∀ k : ℤ,
      fourierCoeffOn Real.two_pi_pos f k =
        fourierCoeffOn Real.two_pi_pos f₁ k - fourierCoeffOn Real.two_pi_pos f₂ k := by
    intro k
    rw [fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq, fourierCoeffOn_two_pi_eq]
    have hi₁ : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₁ x)
        volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      have h1 : Integrable f₁ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hL2₁.integrable one_le_two
      have hmeas : Measurable
          (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₁ x) := by fun_prop
      refine h1.mono hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
        have hrw : -((k : ℂ) * (x : ℂ) * Complex.I) =
            (((-((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hrw]; exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul]
    have hi₂ : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₂ x)
        volume 0 (2 * Real.pi) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
      have h2 : Integrable f₂ (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
        hL2₂.integrable one_le_two
      have hmeas : Measurable
          (fun x : ℝ ↦ Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₂ x) := by fun_prop
      refine h2.mono hmeas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [norm_mul]
      have hexp1 : ‖Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I))‖ = 1 := by
        have hrw : -((k : ℂ) * (x : ℂ) * Complex.I) =
            (((-((k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hrw]; exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul]
    have hsub_int : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f x) =
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₁ x) -
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-((k : ℂ) * (x : ℂ) * Complex.I)) * f₂ x) := by
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [f, f₁, f₂, g]; push_cast; ring
    rw [hsub_int, mul_sub]
  have hfc0_sq : ‖fourierCoeffOn Real.two_pi_pos f 0‖ ^ 2 = 0 := by
    rw [hfc_sub 0, fourierCoeffOn_log_conjOuterPoly_zero hlam,
      fourierCoeffOn_log_conjOuterPoly_zero hmu, sub_self, norm_zero, sq, mul_zero]
  have hsq_pos : ∀ n : ℕ,
      ‖fourierCoeffOn Real.two_pi_pos f ((n + 1 : ℕ) : ℤ)‖ ^ 2 =
        (1 / 4) *
          (‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    intro n
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; rfl
    rw [hcast, hfc_sub ((n : ℤ) + 1), fourierCoeffOn_log_conjOuterPoly_pos hlam n,
      fourierCoeffOn_log_conjOuterPoly_pos hmu n]
    have hdiff : -starRingEnd ℂ (powerSum d lam (n + 1)) / (2 * (n + 1 : ℂ)) -
        (-starRingEnd ℂ (powerSum m mu (n + 1)) / (2 * (n + 1 : ℂ))) =
        -starRingEnd ℂ (powerSum d lam (n + 1) - powerSum m mu (n + 1)) / (2 * (n + 1 : ℂ)) := by
      rw [map_sub]; ring
    rw [hdiff, norm_div, norm_neg, RingHomIsometric.norm_map, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hn_norm : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    have hn_ne : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [hn_norm, div_pow, mul_pow]
    field_simp [hn_ne]
    ring
  have hsq_neg : ∀ n : ℕ,
      ‖fourierCoeffOn Real.two_pi_pos f (-((n : ℤ) + 1))‖ ^ 2 =
        (1 / 4) *
          (‖powerSum d lam (n + 1) - powerSum m mu (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2)) := by
    intro n
    have hsym := fourierCoeffOn_real_neg g ((n : ℤ) + 1)
    change fourierCoeffOn Real.two_pi_pos f (-((n : ℤ) + 1)) =
      starRingEnd ℂ (fourierCoeffOn Real.two_pi_pos f ((n : ℤ) + 1)) at hsym
    rw [hsym, RingHomIsometric.norm_map]
    have hcast : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, hsq_pos n]
  rw [← hparseval]
  exact tsum_int_two_mul_of_zero_and_symm hfc0_sq hsq_pos hsq_neg
    (summable_translatedOuterEnergy_term hlam hmu)

/-! ## Section 2: Schur–Blaschke exact dilogarithm identity -/

private lemma re_mul_re_eq (w₁ w₂ : ℂ) :
    w₁.re * w₂.re = ((w₁ * w₂).re + (w₁ * starRingEnd ℂ w₂).re) / 2 := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma circleAverage_re_of_continuous {F : ℂ → ℂ}
    (hcont : Continuous fun θ : ℝ ↦ F (circleMap 0 1 θ)) :
    circleAverage (fun z ↦ (F z).re) 0 1 = (circleAverage F 0 1).re := by
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, Complex.real_smul]
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi), (F (circleMap 0 1 θ)).re) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap 0 1 θ)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)
  rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma circleAverage_blaschke_pow_zero (m : ℕ) {Q : ℂ[X]}
    (hQ_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) (c : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    circleAverage
        (fun z ↦ (c * (z * (conjReflect m Q).eval z / Q.eval z) ^ k).re) 0 1 = 0 := by
  let Θ : ℂ → ℂ := fun z ↦ z * (conjReflect m Q).eval z / Q.eval z
  let F : ℂ → ℂ := fun z ↦ c * (Θ z) ^ k
  have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q.eval z ≠ 0 := by
    intro z hz
    exact hQ_ne z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hΘ_cont : ContinuousOn Θ (Metric.closedBall 0 1) :=
    (continuous_id.mul (conjReflect m Q).continuous).continuousOn.div
      Q.continuous.continuousOn hden_ne
  have hF_cont1 : ContinuousOn F (Metric.closedBall 0 1) :=
    continuousOn_const.mul (hΘ_cont.pow k)
  have hF_cont : ContinuousOn F (Metric.closedBall 0 |1|) := by
    rwa [abs_one]
  have hF_diff : ∀ z ∈ Metric.ball (0 : ℂ) |1| \ (∅ : Set ℂ), DifferentiableAt ℂ F z := by
    intro z hz
    rw [abs_one, Set.sdiff_empty] at hz
    have hΘ_d : DifferentiableAt ℂ Θ z :=
      (differentiableAt_id.mul (conjReflect m Q).differentiableAt).div
        Q.differentiableAt (hden_ne z (Metric.ball_subset_closedBall hz))
    exact (differentiableAt_const c).mul (hΘ_d.pow k)
  have hmva : circleAverage F 0 1 = F 0 :=
    circleAverage_of_differentiable_on_off_countable Set.countable_empty hF_cont hF_diff
  have hF0 : F 0 = 0 := by
    dsimp [F, Θ]
    rw [zero_mul, zero_div, zero_pow (by omega), mul_zero]
  have hF_circ : Continuous fun θ : ℝ ↦ F (circleMap 0 1 θ) :=
    hF_cont1.comp_continuous (by fun_prop) fun θ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, circleMap]
  rw [circleAverage_re_of_continuous hF_circ, hmva, hF0, Complex.zero_re]

/-- **Schur–Blaschke Exact Dilogarithm Identity**: whenever `1 ≤ d`, `‖γ‖ < 1`, and `Q : ℂ[X]`
satisfies `Q.natDegree ≤ d - 1` and `∀ z, ‖z‖ ≤ 1 → Q.eval z ≠ 0`, the Schur lift
`G = Q + C γ * X * conjReflect (d - 1) Q` satisfies
`2 * circleAverage ((Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)^2) 0 1 = realDilog (‖γ‖^2)`. -/
theorem two_mul_circleAverage_log_norm_schurLift_sub_sq_eq_realDilog
    {d : ℕ} (_hd : 1 ≤ d) {γ : ℂ} (hγ : ‖γ‖ < 1) {Q : ℂ[X]}
    (hQ_deg : Q.natDegree ≤ d - 1)
    (hQ_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → Q.eval z ≠ 0) :
    let G := Q + C γ * X * conjReflect (d - 1) Q
    2 * circleAverage
        (fun z ↦ (Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖) ^ 2) 0 1 =
      realDilog (‖γ‖ ^ 2) := by
  intro G
  set m : ℕ := d - 1
  let Θ : ℂ → ℂ := fun z ↦ z * (conjReflect m Q).eval z / Q.eval z
  let c : ℕ → ℂ := fun n ↦ (-γ) ^ (n + 1) / (n + 1 : ℂ)
  let u : ℕ → ℂ → ℝ := fun n z ↦ (c n * (Θ z) ^ (n + 1)).re
  have hΘ_norm : ∀ z : ℂ, ‖z‖ = 1 → ‖Θ z‖ = 1 := by
    intro z hz
    have hQz : Q.eval z ≠ 0 := hQ_ne z hz.le
    dsimp [Θ]
    rw [eval_conjReflect_on_unitCircle hQ_deg hz, norm_div, norm_mul, norm_mul,
      hz, one_mul, norm_pow, hz, one_pow, one_mul, RingHomIsometric.norm_map,
      div_self (norm_ne_zero_iff.mpr hQz)]
  have hΘ_conj : ∀ z : ℂ, ‖z‖ = 1 → Θ z * starRingEnd ℂ (Θ z) = 1 := by
    intro z hz
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hΘ_norm z hz, one_pow, Complex.ofReal_one]
  have hΘ_circ_cont : Continuous fun θ : ℝ ↦ Θ (circleMap 0 1 θ) := by
    have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q.eval z ≠ 0 := fun z hz ↦
      hQ_ne z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have hΘ_cont : ContinuousOn Θ (Metric.closedBall 0 1) :=
      (continuous_id.mul (conjReflect m Q).continuous).continuousOn.div
        Q.continuous.continuousOn hden_ne
    exact hΘ_cont.comp_continuous (by fun_prop) fun θ ↦ by
      simp [Metric.mem_closedBall, dist_zero_right, circleMap]
  have hu_circ_cont : ∀ n : ℕ, Continuous fun θ : ℝ ↦ u n (circleMap 0 1 θ) := by
    intro n
    dsimp [u]
    exact Complex.continuous_re.comp (continuous_const.mul (hΘ_circ_cont.pow (n + 1)))
  have horth_gt : ∀ {a b : ℕ}, b < a →
      circleAverage (fun z ↦ u a z * u b z) 0 1 = 0 := by
    intro a b hba
    have hcongr : circleAverage (fun z ↦ u a z * u b z) 0 1 =
        circleAverage (fun z ↦
          ((c a * c b * (Θ z) ^ (a + b + 2)).re +
            (c a * starRingEnd ℂ (c b) * (Θ z) ^ (a - b)).re) / 2) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      dsimp [u]
      rw [re_mul_re_eq]
      congr 2
      · congr 1
        calc
          (c a * (Θ z) ^ (a + 1)) * (c b * (Θ z) ^ (b + 1))
            = c a * c b * ((Θ z) ^ (a + 1) * (Θ z) ^ (b + 1)) := by ring
          _ = c a * c b * (Θ z) ^ (a + b + 2) := by
                rw [← pow_add]; congr 2; omega
      · congr 1
        have hpow_split : a + 1 = (a - b) + (b + 1) := by omega
        rw [map_mul, map_pow, hpow_split, pow_add]
        calc
          c a * ((Θ z) ^ (a - b) * (Θ z) ^ (b + 1)) *
              (starRingEnd ℂ (c b) * (starRingEnd ℂ (Θ z)) ^ (b + 1))
            = c a * starRingEnd ℂ (c b) * (Θ z) ^ (a - b) *
                ((Θ z * starRingEnd ℂ (Θ z)) ^ (b + 1)) := by
                rw [mul_pow]; ring
          _ = c a * starRingEnd ℂ (c b) * (Θ z) ^ (a - b) := by
                rw [hΘ_conj z hz1, one_pow, mul_one]
    rw [hcongr]
    have h1 := circleAverage_blaschke_pow_zero m hQ_ne (c a * c b) (by omega : 1 ≤ a + b + 2)
    have h2 := circleAverage_blaschke_pow_zero m hQ_ne (c a * starRingEnd ℂ (c b))
      (by omega : 1 ≤ a - b)
    rw [Real.circleAverage_def] at h1 h2 ⊢
    simp only [smul_eq_mul] at h1 h2 ⊢
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ (c a * c b * (Θ (circleMap 0 1 θ)) ^ (a + b + 2)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp (continuous_const.mul (hΘ_circ_cont.pow _))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun θ : ℝ ↦ (c a * starRingEnd ℂ (c b) * (Θ (circleMap 0 1 θ)) ^ (a - b)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp (continuous_const.mul (hΘ_circ_cont.pow _))).intervalIntegrable _ _
    have hdiv : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((c a * c b * (Θ (circleMap 0 1 θ)) ^ (a + b + 2)).re +
          (c a * starRingEnd ℂ (c b) * (Θ (circleMap 0 1 θ)) ^ (a - b)).re) / 2) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            (c a * c b * (Θ (circleMap 0 1 θ)) ^ (a + b + 2)).re) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (c a * starRingEnd ℂ (c b) * (Θ (circleMap 0 1 θ)) ^ (a - b)).re)) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hi1 hi2]
    rw [hdiv]
    have hpi_inv : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
    have hz1_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c a * c b * (Θ (circleMap 0 1 θ)) ^ (a + b + 2)).re) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hpi_inv
    have hz2_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c a * starRingEnd ℂ (c b) * (Θ (circleMap 0 1 θ)) ^ (a - b)).re) = 0 :=
      (mul_eq_zero.mp h2).resolve_left hpi_inv
    rw [hz1_int, hz2_int]
    ring
  have horth : ∀ {a b : ℕ}, a ≠ b →
      circleAverage (fun z ↦ u a z * u b z) 0 1 = 0 := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hcomm : (fun z ↦ u a z * u b z) = fun z ↦ u b z * u a z := by
        ext z; exact mul_comm _ _
      rw [hcomm]; exact horth_gt hlt
    · exact horth_gt hgt
  have hdiag : ∀ n : ℕ,
      circleAverage (fun z ↦ u n z * u n z) 0 1 =
        ((‖γ‖ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) / 2 := by
    intro n
    have hcn_norm : ‖c n‖ ^ 2 = (‖γ‖ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
      dsimp [c]
      rw [norm_div, norm_pow, norm_neg]
      have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      rw [hn, div_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]
    have hcongr : circleAverage (fun z ↦ u n z * u n z) 0 1 =
        circleAverage (fun z ↦
          ((c n * c n * (Θ z) ^ (2 * n + 2)).re + ‖c n‖ ^ 2) / 2) 0 1 := by
      refine circleAverage_congr_sphere fun z hz ↦ ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      dsimp [u]
      rw [re_mul_re_eq]
      congr 2
      · congr 1
        calc
          (c n * (Θ z) ^ (n + 1)) * (c n * (Θ z) ^ (n + 1))
            = c n * c n * ((Θ z) ^ (n + 1) * (Θ z) ^ (n + 1)) := by ring
          _ = c n * c n * (Θ z) ^ (2 * n + 2) := by rw [← pow_add]; congr 2; omega
      · have hprod : (c n * (Θ z) ^ (n + 1)) * starRingEnd ℂ (c n * (Θ z) ^ (n + 1)) =
            ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
          rw [map_mul, map_pow]
          calc
            (c n * (Θ z) ^ (n + 1)) * (starRingEnd ℂ (c n) * (starRingEnd ℂ (Θ z)) ^ (n + 1))
              = (c n * starRingEnd ℂ (c n)) * ((Θ z * starRingEnd ℂ (Θ z)) ^ (n + 1)) := by
                  rw [mul_pow]; ring
            _ = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
                  rw [hΘ_conj z hz1, one_pow, mul_one, Complex.mul_conj,
                    Complex.normSq_eq_norm_sq]
        rw [hprod, Complex.ofReal_re]
    rw [hcongr]
    have h1 := circleAverage_blaschke_pow_zero m hQ_ne (c n * c n) (by omega : 1 ≤ 2 * n + 2)
    rw [Real.circleAverage_def] at h1 ⊢
    simp only [smul_eq_mul] at h1 ⊢
    have hi1 : IntervalIntegrable
        (fun θ : ℝ ↦ (c n * c n * (Θ (circleMap 0 1 θ)) ^ (2 * n + 2)).re)
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp (continuous_const.mul (hΘ_circ_cont.pow _))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun _θ : ℝ ↦ ‖c n‖ ^ 2) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hdiv : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((c n * c n * (Θ (circleMap 0 1 θ)) ^ (2 * n + 2)).re + ‖c n‖ ^ 2) / 2) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
            (c n * c n * (Θ (circleMap 0 1 θ)) ^ (2 * n + 2)).re) +
          (∫ _θ in (0 : ℝ)..(2 * Real.pi), ‖c n‖ ^ 2)) / 2 := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add hi1 hi2]
    have hpi_inv : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
    have hz1_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c n * c n * (Θ (circleMap 0 1 θ)) ^ (2 * n + 2)).re) = 0 :=
      (mul_eq_zero.mp h1).resolve_left hpi_inv
    rw [hdiv, hz1_int, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hcn_norm]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi_ne]
  have hpart_sq : ∀ N : ℕ,
      2 * circleAverage (fun z ↦ (∑ n ∈ Finset.range N, u n z) ^ 2) 0 1 =
        ∑ n ∈ Finset.range N, (‖γ‖ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
    intro N
    induction N with
    | zero =>
        simp [Real.circleAverage_def]
    | succ N ih =>
        have hcross : circleAverage
            (fun z ↦ (∑ n ∈ Finset.range N, u n z) * u N z) 0 1 = 0 := by
          rw [Real.circleAverage_def, smul_eq_mul]
          have hsum_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) * u N (circleMap 0 1 θ)) =
              ∑ n ∈ Finset.range N,
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                  u n (circleMap 0 1 θ) * u N (circleMap 0 1 θ) := by
            simp_rw [Finset.sum_mul]
            exact intervalIntegral.integral_finsetSum fun n _ ↦
              ((hu_circ_cont n).mul (hu_circ_cont N)).intervalIntegrable _ _
          rw [hsum_int, Finset.mul_sum]
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          have hne : n ≠ N := (Finset.mem_range.mp hn).ne
          have h0 := horth hne
          rwa [Real.circleAverage_def, smul_eq_mul] at h0
        have hexpand : circleAverage (fun z ↦ (∑ n ∈ Finset.range (N + 1), u n z) ^ 2) 0 1 =
            circleAverage (fun z ↦ (∑ n ∈ Finset.range N, u n z) ^ 2) 0 1 +
              2 * circleAverage (fun z ↦ (∑ n ∈ Finset.range N, u n z) * u N z) 0 1 +
              circleAverage (fun z ↦ u N z * u N z) 0 1 := by
          rw [Real.circleAverage_def, Real.circleAverage_def, Real.circleAverage_def,
            Real.circleAverage_def]
          simp only [smul_eq_mul]
          have hS_cont : Continuous fun θ : ℝ ↦ ∑ n ∈ Finset.range N, u n (circleMap 0 1 θ) :=
            continuous_finsetSum _ fun n _ ↦ hu_circ_cont n
          have hiA : IntervalIntegrable
              (fun θ : ℝ ↦ (∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) ^ 2)
              volume 0 (2 * Real.pi) := (hS_cont.pow 2).intervalIntegrable _ _
          have hiB : IntervalIntegrable
              (fun θ : ℝ ↦ 2 * ((∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) *
                u N (circleMap 0 1 θ)))
              volume 0 (2 * Real.pi) :=
            (continuous_const.mul (hS_cont.mul (hu_circ_cont N))).intervalIntegrable _ _
          have hiC : IntervalIntegrable
              (fun θ : ℝ ↦ u N (circleMap 0 1 θ) * u N (circleMap 0 1 θ))
              volume 0 (2 * Real.pi) := ((hu_circ_cont N).mul (hu_circ_cont N)).intervalIntegrable _ _
          have hpt : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (∑ n ∈ Finset.range (N + 1), u n (circleMap 0 1 θ)) ^ 2) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (((∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) ^ 2 +
                  2 * ((∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) *
                    u N (circleMap 0 1 θ))) +
                  u N (circleMap 0 1 θ) * u N (circleMap 0 1 θ)) :=
            intervalIntegral.integral_congr fun θ _ ↦ by rw [Finset.sum_range_succ]; ring
          rw [hpt, intervalIntegral.integral_add (hiA.add hiB) hiC,
            intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul]
          ring
        rw [Finset.sum_range_succ, hexpand, hcross, hdiag N]
        linarith
  -- Uniform convergence of `-∑_{n < N} u n z` to `Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖` on `‖z‖ = 1`
  have hu_bound : ∀ (n : ℕ) {z : ℂ}, ‖z‖ = 1 → |u n z| ≤ ‖γ‖ ^ (n + 1) := by
    intro n z hz
    dsimp [u, c]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_pow, hΘ_norm z hz, one_pow, mul_one]
    have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn]
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hn1).trans (by rw [div_one])
  have hlog_eq : ∀ {z : ℂ}, ‖z‖ = 1 →
      HasSum (fun n : ℕ ↦ u n z) (-(Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)) := by
    intro z hz
    have hQz : Q.eval z ≠ 0 := hQ_ne z hz.le
    have hG_fac : G.eval z = Q.eval z * (1 + γ * Θ z) := by
      dsimp [G, Θ, m]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      field_simp [hQz]
    have hγΘ : ‖-γ * Θ z‖ < 1 := by
      rw [norm_mul, norm_neg, hΘ_norm z hz, mul_one]; exact hγ
    have h1_ne : 1 + γ * Θ z ≠ 0 := by
      intro h0
      have h1 : γ * Θ z = -1 := eq_neg_of_add_eq_zero_right h0
      have hn : ‖γ * Θ z‖ = 1 := by rw [h1, norm_neg, norm_one]
      rw [norm_mul, hΘ_norm z hz, mul_one] at hn
      linarith
    have hdiff_log : Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖ =
        Real.log ‖1 + γ * Θ z‖ := by
      rw [hG_fac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hQz) (norm_ne_zero_iff.mpr h1_ne)]
      ring
    rw [hdiff_log, ← Complex.log_re (1 + γ * Θ z)]
    have h1_rw : 1 + γ * Θ z = 1 - (-γ * Θ z) := by ring
    rw [h1_rw, ← Complex.neg_re]
    have hts := Complex.hasSum_taylorSeries_neg_log' hγΘ
    have hre := Complex.reCLM.hasSum hts
    refine hre.congr_fun fun n ↦ ?_
    dsimp [u, c, Complex.reCLM]
    congr 1
    rw [mul_pow, div_mul_eq_mul_div]
  let M₀ : ℝ := 1 / (1 - ‖γ‖)
  have h1γ_pos : 0 < 1 - ‖γ‖ := by linarith
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  have hgeom : Summable (fun n : ℕ ↦ ‖γ‖ ^ (n + 1)) := by
    have : (fun n : ℕ ↦ ‖γ‖ ^ (n + 1)) = fun n : ℕ ↦ ‖γ‖ * ‖γ‖ ^ n := by
      ext n; rw [pow_succ']
    rw [this]
    exact (summable_geometric_of_lt_one (norm_nonneg γ) hγ).mul_left _
  have hgeom_le : (∑' n : ℕ, ‖γ‖ ^ (n + 1)) ≤ M₀ := by
    have hrw : (∑' n : ℕ, ‖γ‖ ^ (n + 1)) = ‖γ‖ / (1 - ‖γ‖) := by
      have : (fun n : ℕ ↦ ‖γ‖ ^ (n + 1)) = fun n : ℕ ↦ ‖γ‖ * ‖γ‖ ^ n := by
        ext n; rw [pow_succ']
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg γ) hγ, ← div_eq_mul_inv]
    rw [hrw]
    dsimp [M₀]
    exact div_le_div_of_nonneg_right hγ.le h1γ_pos.le
  have htail_le : ∀ (N : ℕ) {z : ℂ}, ‖z‖ = 1 →
      |(-(Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)) - ∑ n ∈ Finset.range N, u n z| ≤
        M₀ * ‖γ‖ ^ N := by
    intro N z hz
    have htail_hs : HasSum (fun k : ℕ ↦ u (k + N) z)
        ((-(Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)) - ∑ n ∈ Finset.range N, u n z) :=
      (hasSum_nat_add_iff' N).mpr (hlog_eq hz)
    rw [← htail_hs.tsum_eq]
    have hdom_shift : Summable (fun k : ℕ ↦ ‖γ‖ ^ N * ‖γ‖ ^ (k + 1)) :=
      hgeom.mul_left _
    have hnorm_tail : Summable (fun k : ℕ ↦ ‖u (k + N) z‖) :=
      htail_hs.summable.norm
    calc
      |∑' k : ℕ, u (k + N) z|
        = ‖∑' k : ℕ, u (k + N) z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖u (k + N) z‖ := norm_tsum_le_tsum_norm hnorm_tail
      _ ≤ ∑' k : ℕ, ‖γ‖ ^ N * ‖γ‖ ^ (k + 1) := by
          refine hnorm_tail.tsum_le_tsum (fun k ↦ ?_) hdom_shift
          rw [Real.norm_eq_abs]
          have hb := hu_bound (k + N) hz
          have hpow : ‖γ‖ ^ (k + N + 1) = ‖γ‖ ^ N * ‖γ‖ ^ (k + 1) := by ring
          rwa [hpow] at hb
      _ = ‖γ‖ ^ N * (∑' k : ℕ, ‖γ‖ ^ (k + 1)) := tsum_mul_left
      _ ≤ ‖γ‖ ^ N * M₀ := mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg (norm_nonneg γ) N)
      _ = M₀ * ‖γ‖ ^ N := mul_comm _ _
  have hsq_diff : ∀ (N : ℕ) {z : ℂ}, ‖z‖ = 1 →
      |(Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖) ^ 2 -
          (∑ n ∈ Finset.range N, u n z) ^ 2| ≤
        2 * M₀ ^ 2 * ‖γ‖ ^ N := by
    intro N z hz
    set A := -(Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖)
    set B := ∑ n ∈ Finset.range N, u n z
    have hA_sq : (Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖) ^ 2 = A ^ 2 := by
      dsimp [A]; ring
    rw [hA_sq]
    have hA_le : |A| ≤ M₀ := by
      have h0 := htail_le 0 hz
      simpa [A] using h0
    have hB_le : |B| ≤ M₀ := by
      calc
        |B| ≤ ∑ n ∈ Finset.range N, |u n z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, ‖γ‖ ^ (n + 1) :=
            Finset.sum_le_sum fun n _ ↦ hu_bound n hz
        _ ≤ ∑' n : ℕ, ‖γ‖ ^ (n + 1) :=
            hgeom.sum_le_tsum (Finset.range N) fun n _ ↦ by positivity
        _ ≤ M₀ := hgeom_le
    have hfac : |A ^ 2 - B ^ 2| = |A + B| * |A - B| := by
      rw [← abs_mul]; congr 1; ring
    rw [hfac]
    have hsum_ab : |A + B| ≤ 2 * M₀ :=
      (abs_add_le A B).trans (by linarith)
    calc
      |A + B| * |A - B| ≤ (2 * M₀) * (M₀ * ‖γ‖ ^ N) :=
        mul_le_mul hsum_ab (htail_le N hz) (abs_nonneg _) (by positivity)
      _ = 2 * M₀ ^ 2 * ‖γ‖ ^ N := by ring
  set L : ℝ := 2 * circleAverage
      (fun z ↦ (Real.log ‖G.eval z‖ - Real.log ‖Q.eval z‖) ^ 2) 0 1
  have hG_ne : ∀ z : ℂ, ‖z‖ = 1 → G.eval z ≠ 0 := by
    intro z hz
    have hQz : Q.eval z ≠ 0 := hQ_ne z hz.le
    have hG_fac : G.eval z = Q.eval z * (1 + γ * Θ z) := by
      dsimp [G, Θ, m]; simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp [hQz]
    rw [hG_fac]
    refine mul_ne_zero hQz ?_
    intro h0
    have h1 : γ * Θ z = -1 := eq_neg_of_add_eq_zero_right h0
    have hn : ‖γ * Θ z‖ = 1 := by rw [h1, norm_neg, norm_one]
    rw [norm_mul, hΘ_norm z hz, mul_one] at hn
    linarith
  have hlog_cont : Continuous fun θ : ℝ ↦
      (Real.log ‖G.eval (circleMap 0 1 θ)‖ - Real.log ‖Q.eval (circleMap 0 1 θ)‖) ^ 2 := by
    have hcG : Continuous fun θ : ℝ ↦ Real.log ‖G.eval (circleMap 0 1 θ)‖ :=
      Real.continuousOn_log.comp_continuous (by fun_prop) fun θ ↦
        norm_ne_zero_iff.mpr (hG_ne _ (by simp [circleMap]))
    have hcQ : Continuous fun θ : ℝ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖ :=
      Real.continuousOn_log.comp_continuous (by fun_prop) fun θ ↦
        norm_ne_zero_iff.mpr (hQ_ne _ (by simp [circleMap]))
    exact (hcG.sub hcQ).pow 2
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (‖γ‖ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Tendsto (fun N : ℕ ↦ 4 * M₀ ^ 2 * ‖γ‖ ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg γ) hγ).const_mul (4 * M₀ ^ 2)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [← hpart_sq N, Real.dist_eq]
    have havg_diff :
        |L - 2 * circleAverage (fun z ↦ (∑ n ∈ Finset.range N, u n z) ^ 2) 0 1| ≤
          4 * M₀ ^ 2 * ‖γ‖ ^ N := by
      dsimp [L]
      rw [← mul_sub, abs_mul, abs_of_pos two_pos, Real.circleAverage_def,
        Real.circleAverage_def, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      have hS_cont : Continuous fun θ : ℝ ↦ (∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) ^ 2 :=
        ((continuous_finsetSum _ fun n _ ↦ hu_circ_cont n).pow 2)
      rw [← intervalIntegral.integral_sub (hlog_cont.intervalIntegrable _ _)
        (hS_cont.intervalIntegrable _ _)]
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 2 * Real.pi) (C := 2 * M₀ ^ 2 * ‖γ‖ ^ N)
        (f := fun θ : ℝ ↦
          (Real.log ‖G.eval (circleMap 0 1 θ)‖ - Real.log ‖Q.eval (circleMap 0 1 θ)‖) ^ 2 -
            (∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) ^ 2)
        fun θ _ ↦ (Real.norm_eq_abs _).trans_le (hsq_diff N (by simp [circleMap]))
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
      have hpi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      calc
        2 * ((2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((Real.log ‖G.eval (circleMap 0 1 θ)‖ - Real.log ‖Q.eval (circleMap 0 1 θ)‖) ^ 2 -
              (∑ n ∈ Finset.range N, u n (circleMap 0 1 θ)) ^ 2)|)
          ≤ 2 * ((2 * Real.pi)⁻¹ * ((2 * M₀ ^ 2 * ‖γ‖ ^ N) * (2 * Real.pi))) := by gcongr
        _ = 4 * M₀ ^ 2 * ‖γ‖ ^ N := by field_simp [hpi_ne]; ring
    have hlt_ε : 4 * M₀ ^ 2 * ‖γ‖ ^ N < ε := by
      have h := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    rw [abs_sub_comm]
    exact havg_diff.trans_lt hlt_ε
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (‖γ‖ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      atTop (𝓝 (realDilog (‖γ‖ ^ 2))) := by
    have habs : |‖γ‖ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (norm_nonneg γ) hγ.le
    exact (summable_realDilog_term habs).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-! ## Section 3: Polydisk minimization and the Translated Outer Dilogarithm Theorem -/

/-- The closed unit polydisk `{mu : Fin m → ℂ | ∀ i, ‖mu i‖ ≤ 1}`. -/
def polydisk (m : ℕ) : Set (Fin m → ℂ) :=
  {mu | ∀ i : Fin m, ‖mu i‖ ≤ 1}

private lemma isCompact_polydisk (m : ℕ) : IsCompact (polydisk m) := by
  have heq : polydisk m = Set.pi Set.univ (fun _ : Fin m ↦ Metric.closedBall (0 : ℂ) 1) := by
    ext mu
    simp [polydisk, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

private lemma continuousOn_translatedOuterEnergy {d : ℕ} (m : ℕ) {lam : Fin d → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    ContinuousOn (fun mu : Fin m → ℂ ↦ translatedOuterEnergy d m lam mu) (polydisk m) := by
  refine continuousOn_tsum
    (u := fun n : ℕ ↦ (((d : ℝ) + (m : ℝ)) ^ 2) / ((n + 1 : ℝ) ^ 2))
    (fun n ↦ ?_)
    (by
      have h1 := summable_inv_nat_succ_sq.mul_left (((d : ℝ) + (m : ℝ)) ^ 2)
      exact h1.congr fun n ↦ by ring)
    (fun n mu hmu ↦ ?_)
  · dsimp [powerSum]
    fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_powerSum_sub_le_of_le_one hlam hmu (n + 1)) 2)
      (sq_nonneg _)

private lemma exists_min_translatedOuterEnergy {d : ℕ} (m : ℕ) {lam : Fin d → ℂ}
    (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1) :
    ∃ mu0 ∈ polydisk m,
      ∀ mu ∈ polydisk m,
        translatedOuterEnergy d m lam mu0 ≤ translatedOuterEnergy d m lam mu :=
  (isCompact_polydisk m).exists_isMinOn
    ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
    (continuousOn_translatedOuterEnergy m hlam)

/-- Boundary exclusion for `translatedOuterEnergy d m lam` on `polydisk m` whenever
`1 ≤ d` and `∀ j, ‖lam j‖ < 1`: no global minimizer `mu0 ∈ polydisk m` can have `‖mu0 i‖ = 1`. -/
private lemma norm_lt_one_of_isMinOn_polydisk {d m : ℕ} (hd : 1 ≤ d)
    {lam : Fin d → ℂ} (hlam_lt1 : ∀ j : Fin d, ‖lam j‖ < 1)
    {mu0 : Fin m → ℂ} (hmem : mu0 ∈ polydisk m)
    (hmin : ∀ mu ∈ polydisk m,
      translatedOuterEnergy d m lam mu0 ≤ translatedOuterEnergy d m lam mu) :
    ∀ i : Fin m, ‖mu0 i‖ < 1 := by
  intro i1
  rcases lt_or_eq_of_le (hmem i1) with hlt | hω
  · exact hlt
  exfalso
  have hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ (hlam_lt1 j).le
  let j0 : Fin d := ⟨0, by omega⟩
  let rG : ℝ := Finset.univ.sup' ⟨j0, Finset.mem_univ j0⟩ (fun j : Fin d ↦ ‖lam j‖)
  have hrG_nonneg : 0 ≤ rG := (norm_nonneg (lam j0)).trans
    (Finset.le_sup' (fun j : Fin d ↦ ‖lam j‖) (Finset.mem_univ j0))
  have hrG_lt1 : rG < 1 :=
    (Finset.sup'_lt_iff ⟨j0, Finset.mem_univ j0⟩).mpr fun j _ ↦ hlam_lt1 j
  have hlam_rG : ∀ j : Fin d, ‖lam j‖ ≤ rG := fun j ↦
    Finset.le_sup' (fun j : Fin d ↦ ‖lam j‖) (Finset.mem_univ j)
  have hSG_bound : ∀ k : ℕ, ‖powerSum d lam (k + 1)‖ ≤ (d : ℝ) * rG ^ k := by
    intro k
    dsimp [powerSum]
    calc
      ‖∑ j : Fin d, (lam j) ^ (k + 1)‖
        ≤ ∑ j : Fin d, ‖(lam j) ^ (k + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, rG ^ k := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_pow, pow_succ]
          calc
            ‖lam j‖ ^ k * ‖lam j‖ ≤ rG ^ k * 1 :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hlam_rG j) k)
                (hlam_le1 j) (norm_nonneg _) (pow_nonneg hrG_nonneg k)
            _ = rG ^ k := mul_one _
      _ = (d : ℝ) * rG ^ k := by simp
  set ω : ℂ := mu0 i1
  let S_neq : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ mu0 i ≠ ω
  let C_abel : ℝ := ∑ i ∈ S_neq, (4 : ℝ) / ‖1 - starRingEnd ℂ ω * mu0 i‖
  let C_tot : ℝ := C_abel + 4 + (2 * (d : ℝ)) / (1 - rG)
  obtain ⟨N, hN_gt⟩ :=
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (C_tot + 1)).exists
  set t : ℝ := min 1 (1 / (N + 1 : ℝ))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_N : t ≤ 1 / (N + 1 : ℝ) := min_le_right _ _
  let mu_t : Fin m → ℂ :=
    fun i ↦ if i = i1 then ((Real.exp (-t) : ℝ) : ℂ) * ω else mu0 i
  have hmu_t_mem : mu_t ∈ polydisk m := by
    intro i
    dsimp [mu_t]
    split_ifs with hi
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hω, mul_one]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · exact hmem i
  let a : ℕ → ℝ := fun k ↦ 1 - Real.exp (-((k + 1 : ℝ) * t))
  have ha0 : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by
    dsimp [a]
    have : Real.exp (-((k + 1 : ℝ) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [(by positivity : (0 : ℝ) < (k + 1 : ℝ))])
    linarith
  have ha1 : ∀ k : ℕ, a k ≤ 1 := fun k ↦ by
    dsimp [a]; linarith [Real.exp_pos (-((k + 1 : ℝ) * t))]
  have ha_lin : ∀ k : ℕ, a k ≤ (k + 1 : ℝ) * t := fun k ↦ by
    dsimp [a]
    linarith [Real.add_one_le_exp (-((k + 1 : ℝ) * t))]
  have hps_t : ∀ k : ℕ,
      powerSum m mu_t (k + 1) = powerSum m mu0 (k + 1) - (a k : ℂ) * ω ^ (k + 1) := by
    intro k
    dsimp [powerSum, mu_t, a]
    have hsplit_t := (Finset.add_sum_erase Finset.univ
      (fun i : Fin m ↦ (if i = i1 then ((Real.exp (-t) : ℝ) : ℂ) * ω else mu0 i) ^ (k + 1))
      (Finset.mem_univ i1)).symm
    have hsplit_0 := (Finset.add_sum_erase Finset.univ
      (fun i : Fin m ↦ (mu0 i) ^ (k + 1))
      (Finset.mem_univ i1)).symm
    rw [hsplit_t, hsplit_0]
    have herase : ∑ i ∈ Finset.univ.erase i1,
        (if i = i1 then ((Real.exp (-t) : ℝ) : ℂ) * ω else mu0 i) ^ (k + 1) =
        ∑ i ∈ Finset.univ.erase i1, (mu0 i) ^ (k + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [herase]
    simp only [↓reduceIte, mul_pow]
    have hexp_pow : (((Real.exp (-t) : ℝ) : ℂ)) ^ (k + 1) =
        ((Real.exp (-((k + 1 : ℝ) * t)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hexp_pow, Complex.ofReal_sub, Complex.ofReal_one]
    dsimp [ω]; ring
  have hsum_t := summable_translatedOuterEnergy_term hlam_le1 hmu_t_mem
  have hsum_0 := summable_translatedOuterEnergy_term hlam_le1 hmem
  have hsum_cross : Summable (fun k : ℕ ↦
      -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
        (starRingEnd ℂ (ω ^ (k + 1)) * powerSum m mu0 (k + 1)).re) := by
    refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left (2 * (m : ℝ))) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (div_nonneg (ha0 k) (by positivity))]
    have hre_le : |(starRingEnd ℂ (ω ^ (k + 1)) * powerSum m mu0 (k + 1)).re| ≤ (m : ℝ) :=
      (Complex.abs_re_le_norm _).trans (by
        rw [norm_mul, RingHomIsometric.norm_map, norm_pow, hω, one_pow, one_mul]
        exact norm_powerSum_le_of_le_one hmem (k + 1))
    have ha_div : a k / ((k + 1 : ℝ) ^ 2) ≤ 1 / ((k + 1 : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right (ha1 k) (by positivity)
    calc
      2 * (a k / ((k + 1 : ℝ) ^ 2)) *
          |(starRingEnd ℂ (ω ^ (k + 1)) * powerSum m mu0 (k + 1)).re|
        ≤ 2 * (1 / ((k + 1 : ℝ) ^ 2)) * (m : ℝ) := by gcongr
      _ = (2 * (m : ℝ)) * (1 / ((k + 1 : ℝ) ^ 2)) := by ring
  have hsum_asq : Summable (fun k : ℕ ↦ a k ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
    refine Summable.of_norm_bounded summable_inv_nat_succ_sq fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (ha0 k) (ha1 k)) (by positivity)
  have hsum_G : Summable (fun k : ℕ ↦ (2 * (d : ℝ) * t) * rG ^ k) :=
    (summable_geometric_of_lt_one hrG_nonneg hrG_lt1).mul_left _
  have hterm : ∀ k : ℕ,
      ‖powerSum d lam (k + 1) - powerSum m mu_t (k + 1)‖ ^ 2 / ((k + 1 : ℝ) ^ 2) -
        ‖powerSum d lam (k + 1) - powerSum m mu0 (k + 1)‖ ^ 2 / ((k + 1 : ℝ) ^ 2) ≤
      -2 * (a k / ((k + 1 : ℝ) ^ 2)) *
          (starRingEnd ℂ (ω ^ (k + 1)) * powerSum m mu0 (k + 1)).re +
        a k ^ 2 / ((k + 1 : ℝ) ^ 2) +
        (2 * (d : ℝ) * t) * rG ^ k := by
    intro k
    set SG := powerSum d lam (k + 1)
    set SQ := powerSum m mu0 (k + 1)
    have hrw_sub : SG - powerSum m mu_t (k + 1) = (SG - SQ) + (a k : ℂ) * ω ^ (k + 1) := by
      rw [hps_t k]; ring
    rw [hrw_sub, complex_norm_add_sq]
    have hnorm_ak : ‖(a k : ℂ) * ω ^ (k + 1)‖ ^ 2 = a k ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 k),
        norm_pow, hω, one_pow, mul_one]
    rw [hnorm_ak]
    have hre_split : (starRingEnd ℂ (SG - SQ) * ((a k : ℂ) * ω ^ (k + 1))).re =
        -a k * (starRingEnd ℂ (ω ^ (k + 1)) * SQ).re +
          a k * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re := by
      have hc1 : (starRingEnd ℂ SQ * ω ^ (k + 1)).re =
          (starRingEnd ℂ (ω ^ (k + 1)) * SQ).re := by
        have := Complex.conj_re (starRingEnd ℂ SQ * ω ^ (k + 1))
        simpa [mul_comm] using this.symm
      have hc2 : (starRingEnd ℂ SG * ω ^ (k + 1)).re =
          (starRingEnd ℂ (ω ^ (k + 1)) * SG).re := by
        have := Complex.conj_re (starRingEnd ℂ SG * ω ^ (k + 1))
        simpa [mul_comm] using this.symm
      rw [map_sub]
      have halg : (starRingEnd ℂ SG - starRingEnd ℂ SQ) * ((a k : ℂ) * ω ^ (k + 1)) =
          (a k : ℂ) * (starRingEnd ℂ SG * ω ^ (k + 1)) -
            (a k : ℂ) * (starRingEnd ℂ SQ * ω ^ (k + 1)) := by ring
      rw [halg, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hc1, hc2]
      ring
    rw [hre_split]
    have hG_part : (2 * a k * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re) / ((k + 1 : ℝ) ^ 2) ≤
        (2 * (d : ℝ) * t) * rG ^ k := by
      have hre_SG : (starRingEnd ℂ (ω ^ (k + 1)) * SG).re ≤ (d : ℝ) * rG ^ k :=
        (Complex.re_le_norm _).trans (by
          rw [norm_mul, RingHomIsometric.norm_map, norm_pow, hω, one_pow, one_mul]
          exact hSG_bound k)
      have h1k : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      have ha_div : a k / ((k + 1 : ℝ) ^ 2) ≤ t := by
        calc
          a k / ((k + 1 : ℝ) ^ 2)
            ≤ ((k + 1 : ℝ) * t) / ((k + 1 : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right (ha_lin k) (by positivity)
          _ = t / (k + 1 : ℝ) := by field_simp [hne]
          _ ≤ t := div_le_self ht_pos.le h1k
      have ha_nonneg : 0 ≤ 2 * (a k / ((k + 1 : ℝ) ^ 2)) :=
        mul_nonneg zero_le_two (div_nonneg (ha0 k) (sq_nonneg _))
      calc
        (2 * a k * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re) / ((k + 1 : ℝ) ^ 2)
          = 2 * (a k / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re := by ring
        _ ≤ 2 * (a k / ((k + 1 : ℝ) ^ 2)) * ((d : ℝ) * rG ^ k) :=
            mul_le_mul_of_nonneg_left hre_SG ha_nonneg
        _ ≤ 2 * t * ((d : ℝ) * rG ^ k) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * (d : ℝ) * t) * rG ^ k := by ring
    have halg_div :
        (‖SG - SQ‖ ^ 2 +
            2 * (-a k * (starRingEnd ℂ (ω ^ (k + 1)) * SQ).re +
              a k * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re) + a k ^ 2) / ((k + 1 : ℝ) ^ 2) -
          ‖SG - SQ‖ ^ 2 / ((k + 1 : ℝ) ^ 2) =
        -2 * (a k / ((k + 1 : ℝ) ^ 2)) * (starRingEnd ℂ (ω ^ (k + 1)) * SQ).re +
          a k ^ 2 / ((k + 1 : ℝ) ^ 2) +
          (2 * a k * (starRingEnd ℂ (ω ^ (k + 1)) * SG).re) / ((k + 1 : ℝ) ^ 2) := by ring
    rw [halg_div]
    linarith
  have htsum_diff := (hsum_t.sub hsum_0).tsum_le_tsum hterm
    ((hsum_cross.add hsum_asq).add hsum_G)
  rw [hsum_t.tsum_sub hsum_0, (hsum_cross.add hsum_asq).tsum_add hsum_G,
    hsum_cross.tsum_add hsum_asq] at htsum_diff
  change translatedOuterEnergy d m lam mu_t - translatedOuterEnergy d m lam mu0 ≤ _ at htsum_diff
  have hpiece_cross := cross_tsum_boundaryPerturb_le hmem hω ht_pos ht_le_N
  have hpiece_asq : (∑' k : ℕ, a k ^ 2 / ((k + 1 : ℝ) ^ 2)) ≤ 4 * t := by
    linarith [tsum_sq_one_sub_exp_div_sq_le ht_pos ht_le1]
  have hpiece_G : (∑' k : ℕ, (2 * (d : ℝ) * t) * rG ^ k) =
      ((2 * (d : ℝ)) / (1 - rG)) * t := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hrG_nonneg hrG_lt1]
    ring
  have hcomb : translatedOuterEnergy d m lam mu_t - translatedOuterEnergy d m lam mu0 ≤
      t * (C_tot - ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) := by
    dsimp [C_tot]
    linarith [htsum_diff, hpiece_cross, hpiece_asq, hpiece_G]
  have hneg : t * (C_tot - ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg ht_pos (by linarith)
  exact absurd (hmin mu_t hmu_t_mem) (not_le_of_gt (by linarith))

/-! ## Binomial remainder, additive cyclotomic stationarity, and root multiplicity -/

private lemma nat_choose_le_succ_pow : ∀ (n k : ℕ), n.choose k ≤ (n + 1) ^ k
  | _, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, k + 1 => by
      rw [Nat.choose_succ_succ]
      have ih1 := nat_choose_le_succ_pow n k
      have ih2 := nat_choose_le_succ_pow n (k + 1)
      have hmono : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      calc
        n.choose k + n.choose (k + 1)
          ≤ (n + 1) ^ k + (n + 1) ^ (k + 1) := Nat.add_le_add ih1 ih2
        _ = (n + 1) ^ k * (n + 2) := by rw [pow_succ]; ring
        _ ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_right (n + 2) hmono
        _ = (n + 2) ^ (k + 1) := (pow_succ _ _).symm

private lemma nat_choose_add_le_succ_pow_mul (k : ℕ) :
    ∀ (n j : ℕ), j + k ≤ n → n.choose (j + k) ≤ (n + 1) ^ k * (n - k).choose j
  | 0, j, hjk => by
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0; simp
  | n + 1, 0, _ => by
      simp [nat_choose_le_succ_pow (n + 1) k]
  | n + 1, j + 1, hjk => by
      rcases eq_or_lt_of_le hjk with heq | hlt
      · have hsub : n + 1 - k = j + 1 := by omega
        rw [heq, hsub, Nat.choose_self, Nat.choose_self, mul_one]
        exact Nat.one_le_pow _ _ (by omega)
      · have hle_n : j + 1 + k ≤ n := by omega
        have hj_le_n : j + k ≤ n := by omega
        have hk_le_n : k ≤ n := by omega
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        have hrw : j + 1 + k = (j + k) + 1 := by omega
        rw [hrw, Nat.choose_succ_succ, hsub, Nat.choose_succ_succ, mul_add]
        have ih1 := nat_choose_add_le_succ_pow_mul k n j hj_le_n
        have ih2 := nat_choose_add_le_succ_pow_mul k n (j + 1) hle_n
        have hmono : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        calc
          n.choose (j + k) + n.choose (j + k + 1)
            ≤ (n + 1) ^ k * (n - k).choose j + (n + 1) ^ k * (n - k).choose (j + 1) := by
              rw [show j + k + 1 = j + 1 + k by omega]
              exact Nat.add_le_add ih1 ih2
          _ ≤ (n + 2) ^ k * (n - k).choose j + (n + 2) ^ k * (n - k).choose (j + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ hmono) (Nat.mul_le_mul_right _ hmono)

private lemma norm_add_pow_sub_sum_range_le (ν u : ℂ) (n k : ℕ) :
    ‖(ν + u) ^ n - ∑ s ∈ Finset.range k, (n.choose s : ℂ) * ν ^ (n - s) * u ^ s‖ ≤
      ((n + 1 : ℝ) ^ k) * ‖u‖ ^ k * (‖ν‖ + ‖u‖) ^ (n - k) := by
  have hbinom : (ν + u) ^ n =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℂ) * ν ^ (n - s) * u ^ s := by
    rw [add_comm ν u, add_pow]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  by_cases hnk : n < k
  · have hsub : Finset.range (n + 1) ⊆ Finset.range k :=
      Finset.range_mono (by omega)
    have heq : ∑ s ∈ Finset.range k, (n.choose s : ℂ) * ν ^ (n - s) * u ^ s =
        ∑ s ∈ Finset.range (n + 1), (n.choose s : ℂ) * ν ^ (n - s) * u ^ s := by
      refine (Finset.sum_subset hsub fun s _ hs_not ↦ ?_).symm
      have hgt : n < s := by
        simp only [Finset.mem_range, not_lt] at hs_not
        omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul]
    rw [hbinom, heq, sub_self, norm_zero]
    positivity
  · push Not at hnk
    have hsplit_len : n + 1 = k + (n - k + 1) := by omega
    rw [hbinom, hsplit_len, Finset.sum_range_add, add_sub_cancel_left]
    calc
      ‖∑ j ∈ Finset.range (n - k + 1),
          (n.choose (k + j) : ℂ) * ν ^ (n - (k + j)) * u ^ (k + j)‖
        ≤ ∑ j ∈ Finset.range (n - k + 1),
            ‖(n.choose (k + j) : ℂ) * ν ^ (n - (k + j)) * u ^ (k + j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n - k + 1),
            (((n + 1 : ℝ) ^ k) * ‖u‖ ^ k) *
              (((n - k).choose j : ℝ) * ‖u‖ ^ j * ‖ν‖ ^ ((n - k) - j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
            show n - (k + j) = (n - k) - j by omega, pow_add]
          have hch : (n.choose (k + j) : ℝ) ≤ (n + 1 : ℝ) ^ k * ((n - k).choose j : ℝ) := by
            rw [add_comm k j]
            exact_mod_cast nat_choose_add_le_succ_pow_mul k n j (by omega)
          calc
            (n.choose (k + j) : ℝ) * ‖ν‖ ^ (n - k - j) * (‖u‖ ^ k * ‖u‖ ^ j)
              ≤ ((n + 1 : ℝ) ^ k * ((n - k).choose j : ℝ)) *
                  ‖ν‖ ^ (n - k - j) * (‖u‖ ^ k * ‖u‖ ^ j) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity)
            _ = (((n + 1 : ℝ) ^ k) * ‖u‖ ^ k) *
                  (((n - k).choose j : ℝ) * ‖u‖ ^ j * ‖ν‖ ^ (n - k - j)) := by ring
      _ = (((n + 1 : ℝ) ^ k) * ‖u‖ ^ k) *
            ∑ j ∈ Finset.range (n - k + 1),
              ‖u‖ ^ j * ‖ν‖ ^ ((n - k) - j) * ((n - k).choose j : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = ((n + 1 : ℝ) ^ k) * ‖u‖ ^ k * (‖ν‖ + ‖u‖) ^ (n - k) := by
          rw [← add_pow, add_comm ‖u‖ ‖ν‖, mul_assoc]

private lemma succ_mul_choose_succ_eq :
    ∀ (n s : ℕ), (s + 1) * (n + 1).choose (s + 1) = (n + 1) * n.choose s
  | 0, 0 => by simp
  | 0, s + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < s + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 < s + 1)]
      simp
  | n + 1, 0 => by simp
  | n + 1, s + 1 => by
      have h1 : (n + 2).choose (s + 2) = (n + 1).choose (s + 1) + (n + 1).choose (s + 2) :=
        Nat.choose_succ_succ (n + 1) (s + 1)
      have h2 : (n + 1).choose (s + 1) = n.choose s + n.choose (s + 1) :=
        Nat.choose_succ_succ n s
      have ih1 := succ_mul_choose_succ_eq n s
      have ih2 := succ_mul_choose_succ_eq n (s + 1)
      calc
        (s + 2) * (n + 2).choose (s + 2)
          = ((s + 1) * (n + 1).choose (s + 1) + (n + 1).choose (s + 1)) +
              (s + 2) * (n + 1).choose (s + 2) := by rw [h1]; ring
        _ = ((n + 1) * n.choose s + (n + 1).choose (s + 1)) +
              (n + 1) * n.choose (s + 1) := by rw [ih1, ih2]
        _ = (n + 1) * (n.choose s + n.choose (s + 1)) + (n + 1).choose (s + 1) := by ring
        _ = (n + 2) * (n + 1).choose (s + 1) := by rw [← h2]; ring

private lemma sum_fin_primRoot_pow_ge_one {r : ℕ} (hr : 1 ≤ r) {s : ℕ}
    (hs1 : 1 ≤ s) (hsr : s ≤ r) :
    (∑ a : Fin r, ((primRoot r) ^ (a : ℕ)) ^ s) = if s = r then (r : ℂ) else 0 := by
  rcases eq_or_lt_of_le hr with hr1 | hr2
  · subst hr1
    have hs_eq : s = 1 := by omega
    subst hs_eq
    simp
  · exact sum_fin_primRoot_pow (by omega) hs1 hsr

private noncomputable def addCycloPerturb {r m : ℕ} (mu0 : Fin m → ℂ)
    (e : Fin r → Fin m) (w : ℂ) (i : Fin m) : ℂ :=
  mu0 i + ∑ a : Fin r, if e a = i then w * (primRoot r) ^ (a : ℕ) else 0

private lemma addCycloPerturb_apply_eq {r m : ℕ} (mu0 : Fin m → ℂ)
    {e : Fin r → Fin m} (he : Function.Injective e) (w : ℂ) (a : Fin r) :
    addCycloPerturb mu0 e w (e a) = mu0 (e a) + w * (primRoot r) ^ (a : ℕ) := by
  dsimp [addCycloPerturb]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    have hne : e b ≠ e a := fun h ↦ hb (he h)
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

private lemma addCycloPerturb_apply_notMem {r m : ℕ} (mu0 : Fin m → ℂ)
    (e : Fin r → Fin m) (w : ℂ) {i : Fin m} (hi : i ∉ Finset.univ.image e) :
    addCycloPerturb mu0 e w i = mu0 i := by
  dsimp [addCycloPerturb]
  have hz : (∑ a : Fin r, if e a = i then w * (primRoot r) ^ (a : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : e a ≠ i := fun h ↦ hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h⟩)
    simp [hne]
  rw [hz, add_zero]

private lemma addCycloPerturb_mem_polydisk {r m : ℕ}
    {mu0 : Fin m → ℂ} (hmem : mu0 ∈ polydisk m)
    {e : Fin r → Fin m} (he : Function.Injective e)
    {ν : ℂ} (hν : ∀ a : Fin r, mu0 (e a) = ν)
    {w : ℂ} (hw : ‖ν‖ + ‖w‖ ≤ 1) :
    addCycloPerturb mu0 e w ∈ polydisk m := by
  intro i
  by_cases hi : i ∈ Finset.univ.image e
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    rw [addCycloPerturb_apply_eq mu0 he w a, hν a]
    calc
      ‖ν + w * (primRoot r) ^ (a : ℕ)‖
        ≤ ‖ν‖ + ‖w * (primRoot r) ^ (a : ℕ)‖ := norm_add_le _ _
      _ = ‖ν‖ + ‖w‖ := by rw [norm_mul, norm_pow, norm_primRoot, one_pow, mul_one]
      _ ≤ 1 := hw
  · rw [addCycloPerturb_apply_notMem mu0 e w hi]
    exact hmem i

private lemma powerSum_addCycloPerturb {r m : ℕ} (mu0 : Fin m → ℂ)
    {e : Fin r → Fin m} (he : Function.Injective e)
    {ν : ℂ} (hν : ∀ a : Fin r, mu0 (e a) = ν) (w : ℂ) (n : ℕ) :
    powerSum m (addCycloPerturb mu0 e w) (n + 1) =
      powerSum m mu0 (n + 1) +
        ∑ a : Fin r, ((ν + w * (primRoot r) ^ (a : ℕ)) ^ (n + 1) - ν ^ (n + 1)) := by
  suffices hdiff :
      powerSum m (addCycloPerturb mu0 e w) (n + 1) - powerSum m mu0 (n + 1) =
        ∑ a : Fin r, ((ν + w * (primRoot r) ^ (a : ℕ)) ^ (n + 1) - ν ^ (n + 1)) by
    linear_combination hdiff
  dsimp [powerSum]
  rw [← Finset.sum_sub_distrib]
  have hsub : (Finset.univ.image e) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun a _ b _ hab ↦ he hab]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [addCycloPerturb_apply_eq mu0 he w a, hν a]
  · intro i _ hi_not
    rw [addCycloPerturb_apply_notMem mu0 e w hi_not, sub_self]

private lemma sum_addCyclo_pow_sub_lead_norm_le {r : ℕ} (hr : 1 ≤ r)
    {ν : ℂ} {r1 : ℝ} (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    {w : ℂ} (hw_r1 : ‖ν‖ + ‖w‖ ≤ r1) (n : ℕ) :
    ‖(∑ a : Fin r, ((ν + w * (primRoot r) ^ (a : ℕ)) ^ (n + 1) - ν ^ (n + 1))) -
        (r : ℂ) * ((n + 1).choose r : ℂ) * ν ^ (n + 1 - r) * w ^ r‖ ≤
      (r : ℝ) * (r1 ^ (r + 1))⁻¹ * ((n + 2 : ℝ) ^ (r + 1)) * r1 ^ (n + 1) *
        ‖w‖ ^ (r + 1) := by
  let u : Fin r → ℂ := fun a ↦ w * (primRoot r) ^ (a : ℕ)
  have hu_norm : ∀ a : Fin r, ‖u a‖ = ‖w‖ := fun a ↦ by
    dsimp [u]; rw [norm_mul, norm_pow, norm_primRoot, one_pow, mul_one]
  have hpoly_sum :
      (∑ a : Fin r,
        (∑ s ∈ Finset.range (r + 1),
          ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s - ν ^ (n + 1))) =
        (r : ℂ) * ((n + 1).choose r : ℂ) * ν ^ (n + 1 - r) * w ^ r := by
    have hsplit0 : ∀ a : Fin r,
        (∑ s ∈ Finset.range (r + 1),
            ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s) - ν ^ (n + 1) =
          ∑ j ∈ Finset.range r,
            ((n + 1).choose (j + 1) : ℂ) * ν ^ (n + 1 - (j + 1)) * (u a) ^ (j + 1) := by
      intro a
      rw [Finset.sum_range_succ']
      simp
    simp_rw [hsplit0]
    rw [Finset.sum_comm]
    have hlast : Finset.range r = Finset.range ((r - 1) + 1) :=
      congr_arg Finset.range (by omega)
    rw [hlast, Finset.sum_range_succ]
    have hlow0 : (∑ x ∈ Finset.range (r - 1), ∑ y : Fin r,
        ((n + 1).choose (x + 1) : ℂ) * ν ^ (n + 1 - (x + 1)) * (u y) ^ (x + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_lt : x + 1 < r := by
        have := Finset.mem_range.mp hx
        omega
      have hfactor : (∑ y : Fin r,
          ((n + 1).choose (x + 1) : ℂ) * ν ^ (n + 1 - (x + 1)) * (u y) ^ (x + 1)) =
          (((n + 1).choose (x + 1) : ℂ) * ν ^ (n + 1 - (x + 1)) * w ^ (x + 1)) *
            ∑ y : Fin r, ((primRoot r) ^ (y : ℕ)) ^ (x + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp [u]; rw [mul_pow]; ring
      rw [hfactor, sum_fin_primRoot_pow_ge_one (by omega) (by omega) hx_lt.le]
      simp [hx_lt.ne]
    rw [hlow0, zero_add]
    have hsub_r : (r - 1) + 1 = r := by omega
    have htop : (∑ y : Fin r,
        ((n + 1).choose ((r - 1) + 1) : ℂ) * ν ^ (n + 1 - ((r - 1) + 1)) *
          (u y) ^ ((r - 1) + 1)) =
        (((n + 1).choose r : ℂ) * ν ^ (n + 1 - r) * w ^ r) *
          ∑ y : Fin r, ((primRoot r) ^ (y : ℕ)) ^ r := by
      rw [hsub_r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [u]; rw [mul_pow]; ring
    rw [htop, sum_fin_primRoot_pow_ge_one (by omega) (by omega) (le_refl r)]
    simp only [↓reduceIte]
    ring
  rw [← hpoly_sum, ← Finset.sum_sub_distrib]
  have hr1_shift : (‖ν‖ + ‖w‖) ^ (n + 1 - (r + 1)) ≤ (r1 ^ (r + 1))⁻¹ * r1 ^ (n + 1) := by
    have h1 : (‖ν‖ + ‖w‖) ^ (n + 1 - (r + 1)) ≤ r1 ^ (n + 1 - (r + 1)) :=
      pow_le_pow_left₀ (by positivity) hw_r1 _
    have h2' : r1 ^ ((n + 1 - (r + 1)) + (r + 1)) ≤ r1 ^ (n + 1) :=
      pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le (by omega)
    rw [pow_add] at h2'
    have hdiv : r1 ^ (n + 1 - (r + 1)) ≤ (r1 ^ (r + 1))⁻¹ * r1 ^ (n + 1) := by
      have hpos : 0 < r1 ^ (r + 1) := pow_pos hr1_pos (r + 1)
      calc
        r1 ^ (n + 1 - (r + 1))
          = (r1 ^ (r + 1))⁻¹ * (r1 ^ (n + 1 - (r + 1)) * r1 ^ (r + 1)) := by
              field_simp [hpos.ne']
        _ ≤ (r1 ^ (r + 1))⁻¹ * r1 ^ (n + 1) :=
              mul_le_mul_of_nonneg_left h2' (inv_pos.mpr hpos).le
    exact h1.trans hdiv
  calc
    ‖∑ a : Fin r, (((ν + u a) ^ (n + 1) - ν ^ (n + 1)) -
        (∑ s ∈ Finset.range (r + 1),
          ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s - ν ^ (n + 1)))‖
      ≤ ∑ a : Fin r,
          ‖(ν + u a) ^ (n + 1) -
            ∑ s ∈ Finset.range (r + 1),
              ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        have hsub : ((ν + u a) ^ (n + 1) - ν ^ (n + 1)) -
            (∑ s ∈ Finset.range (r + 1),
              ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s - ν ^ (n + 1)) =
            (ν + u a) ^ (n + 1) -
              ∑ s ∈ Finset.range (r + 1),
                ((n + 1).choose s : ℂ) * ν ^ (n + 1 - s) * (u a) ^ s := by ring
        rw [hsub]
    _ ≤ ∑ _a : Fin r,
          ((n + 2 : ℝ) ^ (r + 1)) * ‖w‖ ^ (r + 1) *
            ((r1 ^ (r + 1))⁻¹ * r1 ^ (n + 1)) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hrem := norm_add_pow_sub_sum_range_le ν (u a) (n + 1) (r + 1)
        have hcast_n : ((n + 1 : ℕ) + 1 : ℝ) = (n + 2 : ℝ) := by push_cast; ring
        rw [hu_norm a, hcast_n] at hrem
        exact hrem.trans (mul_le_mul_of_nonneg_left hr1_shift (by positivity))
    _ = (r : ℝ) * (r1 ^ (r + 1))⁻¹ * ((n + 2 : ℝ) ^ (r + 1)) * r1 ^ (n + 1) *
          ‖w‖ ^ (r + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma summable_nat_add_two_pow_mul_geom (k : ℕ) {r1 : ℝ}
    (hr1_0 : 0 ≤ r1) (hr1_1 : r1 < 1) :
    Summable (fun n : ℕ ↦ ((n + 2 : ℝ) ^ k) * r1 ^ (n + 1)) := by
  have h1 := (summable_nat_add_iff 1).mpr (summable_nat_succ_pow_mul_geom k hr1_0 hr1_1)
  have h2 : Summable (fun n : ℕ ↦ r1⁻¹ * (((n + 2 : ℝ) ^ k) * r1 ^ (n + 2))) := by
    refine (h1.mul_left r1⁻¹).congr fun n ↦ ?_
    congr 2; push_cast; ring
  by_cases hr0 : r1 = 0
  · subst hr0
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact summable_zero
  · refine h2.congr fun n ↦ ?_
    rw [pow_succ r1 (n + 1)]
    field_simp [hr0]

private lemma taylorMoment_eq_zero_of_isMinOn_polydisk {d m : ℕ}
    {lam : Fin d → ℂ} (hlam_lt1 : ∀ j : Fin d, ‖lam j‖ < 1)
    {mu0 : Fin m → ℂ} (hmem : mu0 ∈ polydisk m)
    (hmin : ∀ mu ∈ polydisk m,
      translatedOuterEnergy d m lam mu0 ≤ translatedOuterEnergy d m lam mu)
    {ν : ℂ} (hν_lt1 : ‖ν‖ < 1)
    {s : ℕ} (hs : s < (Finset.univ.filter fun i : Fin m ↦ mu0 i = ν).card) :
    (∑' n : ℕ,
      (starRingEnd ℂ (powerSum d lam (n + 1) - powerSum m mu0 (n + 1)) / (n + 1 : ℂ)) *
        (n.choose s : ℂ) * ν ^ (n - s)) = 0 := by
  have hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ (hlam_lt1 j).le
  set r : ℕ := s + 1
  have hr1_ge : 1 ≤ r := by omega
  let S_ν : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ mu0 i = ν
  change s < S_ν.card at hs
  have hrm : r ≤ S_ν.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrm
  have hcard_coe : Fintype.card T = r := (Fintype.card_coe T).trans hT_card
  let eqv : T ≃ Fin r := Fintype.equivFinOfCardEq hcard_coe
  let e : Fin r → Fin m := fun a ↦ (eqv.symm a : Fin m)
  have he : Function.Injective e := fun a1 a2 h ↦ eqv.symm.injective (Subtype.ext h)
  have he_ν : ∀ a : Fin r, mu0 (e a) = ν := fun a ↦
    (Finset.mem_filter.mp (hT_sub (eqv.symm a).2)).2
  let r0 : ℝ := max ‖ν‖ ((1 : ℝ) / 2)
  have hr0_pos : 0 < r0 := lt_max_of_lt_right (by norm_num)
  have hr0_lt1 : r0 < 1 := max_lt hν_lt1 (by norm_num)
  let r1 : ℝ := (r0 + 1) / 2
  have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
  have hr1_lt1 : r1 < 1 := by dsimp [r1]; linarith
  have hν_r0 : ‖ν‖ ≤ r0 := le_max_left ‖ν‖ ((1 : ℝ) / 2)
  have hν_r1 : ‖ν‖ ≤ r1 := by dsimp [r1]; linarith
  let δ : ℝ := min 1 ((1 - r0) / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith)
  set D_max : ℝ := (d : ℝ) + (m : ℝ)
  let K₁ : ℝ := (r : ℝ) * (r1 ^ (r + 1))⁻¹
  let K₂ : ℝ := (r : ℝ) + K₁
  let g1 : ℕ → ℝ := fun n ↦ ((n + 2 : ℝ) ^ (r + 1)) * r1 ^ (n + 1)
  let g2 : ℕ → ℝ := fun n ↦ ((n + 2 : ℝ) ^ (2 * r + 2)) * r1 ^ (n + 1)
  have hg1_sum : Summable g1 := summable_nat_add_two_pow_mul_geom (r + 1) hr1_pos.le hr1_lt1
  have hg2_sum : Summable g2 := summable_nat_add_two_pow_mul_geom (2 * r + 2) hr1_pos.le hr1_lt1
  let C_err : ℝ := 2 * D_max * K₁ * (∑' n : ℕ, g1 n) +
      (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * (∑' n : ℕ, g2 n)
  let c : ℕ → ℂ := fun n ↦
    starRingEnd ℂ (powerSum d lam (n + 1) - powerSum m mu0 (n + 1)) / (n + 1 : ℂ)
  let M_s : ℂ := ∑' n : ℕ, c n * (n.choose s : ℂ) * ν ^ (n - s)
  have hMs_sum : Summable (fun n : ℕ ↦ c n * (n.choose s : ℂ) * ν ^ (n - s)) := by
    have hdom := (summable_nat_succ_pow_mul_geom s hr1_pos.le hr1_lt1).mul_left
      (D_max * (r1 ^ (s + 1))⁻¹)
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hcn : ‖c n‖ ≤ D_max := by
      dsimp [c]
      rw [norm_div, RingHomIsometric.norm_map]
      have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
      rw [hn]
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hn1).trans
        (by rw [div_one]; exact norm_powerSum_sub_le_of_le_one hlam_le1 hmem (n + 1))
    have hch : (n.choose s : ℝ) ≤ (n + 1 : ℝ) ^ s := by
      exact_mod_cast nat_choose_le_succ_pow n s
    have hpow_ν : ‖ν‖ ^ (n - s) ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) := by
      have h1 : ‖ν‖ ^ (n - s) ≤ r1 ^ (n - s) := pow_le_pow_left₀ (norm_nonneg ν) hν_r1 _
      have h2 : r1 ^ ((n - s) + (s + 1)) ≤ r1 ^ (n + 1) :=
        pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le (by omega)
      rw [pow_add] at h2
      have hpos : 0 < r1 ^ (s + 1) := pow_pos hr1_pos (s + 1)
      have h3 : r1 ^ (n - s) ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) := by
        calc
          r1 ^ (n - s) = (r1 ^ (s + 1))⁻¹ * (r1 ^ (n - s) * r1 ^ (s + 1)) := by
            field_simp [hpos.ne']
          _ ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
      exact h1.trans h3
    calc
      ‖c n‖ * (n.choose s : ℝ) * ‖ν‖ ^ (n - s)
        ≤ D_max * ((n + 1 : ℝ) ^ s) * ((r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1)) :=
          mul_le_mul (mul_le_mul hcn hch (Nat.cast_nonneg _) (by dsimp [D_max]; positivity))
            hpow_ν (pow_nonneg (norm_nonneg ν) _) (by dsimp [D_max]; positivity)
      _ = D_max * (r1 ^ (s + 1))⁻¹ * ((n + 1 : ℝ) ^ s * r1 ^ (n + 1)) := by ring
  have hneg_Ms0 : -M_s = 0 := by
    refine eq_zero_of_re_mul_pow_add_pow_nonneg hr1_ge (C := C_err) hδ_pos ?_
    intro w _ hw_lt
    have hw_le1 : ‖w‖ ≤ 1 := hw_lt.le.trans (min_le_left _ _)
    have hw_r0 : ‖w‖ ≤ (1 - r0) / 2 := hw_lt.le.trans (min_le_right _ _)
    have hw_r1 : ‖ν‖ + ‖w‖ ≤ r1 := by
      dsimp [r1]; linarith
    let mu_w := addCycloPerturb mu0 e w
    have hmem_w : mu_w ∈ polydisk m :=
      addCycloPerturb_mem_polydisk hmem he he_ν (hw_r1.trans hr1_lt1.le)
    have h0_le : 0 ≤ translatedOuterEnergy d m lam mu_w - translatedOuterEnergy d m lam mu0 :=
      sub_nonneg.mpr (hmin mu_w hmem_w)
    have hsum_w := summable_translatedOuterEnergy_term hlam_le1 hmem_w
    have hsum_0 := summable_translatedOuterEnergy_term hlam_le1 hmem
    have hlead_c : Summable (fun n : ℕ ↦ w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s)))) :=
      (hMs_sum.neg).mul_left (w ^ r)
    have hlead_re : Summable (fun n : ℕ ↦
        2 * (w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s)))).re) :=
      (Complex.reCLM.summable hlead_c).mul_left 2
    have herr_sum : Summable (fun n : ℕ ↦
        (2 * D_max * K₁ * g1 n + (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n) * ‖w‖ ^ (r + 1)) :=
      ((hg1_sum.mul_left (2 * D_max * K₁)).add
        (hg2_sum.mul_left (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹))).mul_right (‖w‖ ^ (r + 1))
    have hterm : ∀ n : ℕ,
        ‖powerSum d lam (n + 1) - powerSum m mu_w (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) -
          ‖powerSum d lam (n + 1) - powerSum m mu0 (n + 1)‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
        2 * (w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s)))).re +
          (2 * D_max * K₁ * g1 n + (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n) * ‖w‖ ^ (r + 1) := by
      intro n
      set SG := powerSum d lam (n + 1)
      set SQ := powerSum m mu0 (n + 1)
      set Δ := SG - SQ
      have hΔ_le : ‖Δ‖ ≤ D_max := norm_powerSum_sub_le_of_le_one hlam_le1 hmem (n + 1)
      set δ_n := ∑ a : Fin r, ((ν + w * (primRoot r) ^ (a : ℕ)) ^ (n + 1) - ν ^ (n + 1))
      set L_n := (r : ℂ) * ((n + 1).choose r : ℂ) * ν ^ (n + 1 - r) * w ^ r
      set R_n := δ_n - L_n
      have hR_le : ‖R_n‖ ≤ K₁ * g1 n * ‖w‖ ^ (r + 1) := by
        have hb := sum_addCyclo_pow_sub_lead_norm_le hr1_ge hr1_pos hr1_lt1 hw_r1 n
        dsimp [R_n, δ_n, L_n, K₁, g1] at hb ⊢
        linarith
      have hL_id : (starRingEnd ℂ Δ * (-L_n)) / (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) =
          w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s))) := by
        have hch_id : ((s + 1 : ℕ) : ℂ) * ((n + 1).choose (s + 1) : ℂ) =
            ((n + 1 : ℕ) : ℂ) * (n.choose s : ℂ) := by
          exact_mod_cast succ_mul_choose_succ_eq n s
        have hr_eq : r = s + 1 := rfl
        have hsub_exp : n + 1 - r = n - s := by omega
        have hn_ne : ((n + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (n + 1 : ℝ) ≠ 0)
        have hn_nat : ((n + 1 : ℕ) : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
        dsimp [L_n, c, Δ]
        rw [hr_eq, hsub_exp]
        calc
          starRingEnd ℂ (SG - SQ) *
              (-(((s + 1 : ℕ) : ℂ) * ((n + 1).choose (s + 1) : ℂ) * ν ^ (n - s) * w ^ (s + 1))) /
              (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ)
            = -(starRingEnd ℂ (SG - SQ) *
                (((s + 1 : ℕ) : ℂ) * ((n + 1).choose (s + 1) : ℂ)) * ν ^ (n - s) * w ^ (s + 1)) /
                (((n + 1 : ℝ) : ℂ) ^ 2) := by push_cast; ring
          _ = -(starRingEnd ℂ (SG - SQ) *
                (((n + 1 : ℕ) : ℂ) * (n.choose s : ℂ)) * ν ^ (n - s) * w ^ (s + 1)) /
                (((n + 1 : ℝ) : ℂ) ^ 2) := by rw [hch_id]
          _ = w ^ (s + 1) *
                (-(starRingEnd ℂ (SG - SQ) / (n + 1 : ℂ) * (n.choose s : ℂ) * ν ^ (n - s))) := by
                rw [hn_nat]
                have hn_c : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
                rw [hn_c]
                field_simp [hn_ne]
      have hps_eq : SG - powerSum m mu_w (n + 1) = Δ - δ_n := by
        dsimp [Δ, SQ, δ_n, mu_w]
        rw [powerSum_addCycloPerturb mu0 he he_ν w n]
        ring
      rw [hps_eq]
      have hsub_add : Δ - δ_n = Δ + (-L_n - R_n) := by dsimp [R_n]; ring
      rw [hsub_add, complex_norm_add_sq]
      have h1k : (1 : ℝ) ≤ ((n + 1 : ℝ) ^ 2) := by
        have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      have hre_div : (2 * (starRingEnd ℂ Δ * (-L_n - R_n)).re) / ((n + 1 : ℝ) ^ 2) ≤
          2 * (w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s)))).re +
            (2 * D_max * K₁ * g1 n) * ‖w‖ ^ (r + 1) := by
        have hsplit_c : (starRingEnd ℂ Δ * (-L_n - R_n)).re / ((n + 1 : ℝ) ^ 2) =
            ((starRingEnd ℂ Δ * (-L_n)) / (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ)).re -
              (starRingEnd ℂ Δ * R_n).re / ((n + 1 : ℝ) ^ 2) := by
          have hdiv_re : ∀ z : ℂ, (z / (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ)).re =
              z.re / ((n + 1 : ℝ) ^ 2) := fun z ↦ by
            rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm, ← div_eq_mul_inv]
          rw [← hdiv_re, mul_sub, sub_div, Complex.sub_re, hdiv_re (starRingEnd ℂ Δ * R_n)]
        have hR_re : -(starRingEnd ℂ Δ * R_n).re / ((n + 1 : ℝ) ^ 2) ≤
            D_max * K₁ * g1 n * ‖w‖ ^ (r + 1) := by
          have habs : -(starRingEnd ℂ Δ * R_n).re ≤ ‖starRingEnd ℂ Δ * R_n‖ :=
            (neg_le_abs _).trans (Complex.abs_re_le_norm _)
          rw [norm_mul, RingHomIsometric.norm_map] at habs
          have hprod : ‖Δ‖ * ‖R_n‖ ≤ D_max * (K₁ * g1 n * ‖w‖ ^ (r + 1)) :=
            mul_le_mul hΔ_le hR_le (norm_nonneg _) (by dsimp [D_max]; positivity)
          calc
            -(starRingEnd ℂ Δ * R_n).re / ((n + 1 : ℝ) ^ 2)
              ≤ (D_max * (K₁ * g1 n * ‖w‖ ^ (r + 1))) / ((n + 1 : ℝ) ^ 2) :=
                div_le_div_of_nonneg_right (habs.trans hprod) (by positivity)
            _ ≤ (D_max * (K₁ * g1 n * ‖w‖ ^ (r + 1))) / 1 :=
                div_le_div_of_nonneg_left (by dsimp [D_max, K₁, g1]; positivity) zero_lt_one h1k
            _ = D_max * K₁ * g1 n * ‖w‖ ^ (r + 1) := by ring
        rw [neg_div] at hR_re
        rw [mul_div_assoc, hsplit_c, hL_id]
        linarith
      have hδ_sq_div : ‖-L_n - R_n‖ ^ 2 / ((n + 1 : ℝ) ^ 2) ≤
          ((K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n) * ‖w‖ ^ (r + 1) := by
        have hL_le : ‖L_n‖ ≤ (r : ℝ) * (r1 ^ r)⁻¹ * g1 n * ‖w‖ ^ r := by
          dsimp [L_n, g1]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
            norm_pow, norm_pow]
          have hch : ((n + 1).choose r : ℝ) ≤ (n + 2 : ℝ) ^ (r + 1) := by
            have h1 : ((n + 1).choose r : ℝ) ≤ (n + 2 : ℝ) ^ r := by
              have := nat_choose_le_succ_pow (n + 1) r
              have hcast : (((n + 1 + 1 : ℕ) ^ r : ℕ) : ℝ) = (n + 2 : ℝ) ^ r := by
                push_cast; ring
              exact (Nat.cast_le.mpr this).trans_eq hcast
            have h2 : (n + 2 : ℝ) ^ r ≤ (n + 2 : ℝ) ^ (r + 1) := by
              rw [pow_succ]
              have hn2 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
              exact le_mul_of_one_le_right (by positivity) hn2
            exact h1.trans h2
          have hpow_ν : ‖ν‖ ^ (n + 1 - r) ≤ (r1 ^ r)⁻¹ * r1 ^ (n + 1) := by
            have h1 : ‖ν‖ ^ (n + 1 - r) ≤ r1 ^ (n + 1 - r) :=
              pow_le_pow_left₀ (norm_nonneg ν) hν_r1 _
            have h2 : r1 ^ ((n + 1 - r) + r) ≤ r1 ^ (n + 1) :=
              pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le (by omega)
            rw [pow_add] at h2
            have hpos : 0 < r1 ^ r := pow_pos hr1_pos r
            have h3 : r1 ^ (n + 1 - r) ≤ (r1 ^ r)⁻¹ * r1 ^ (n + 1) := by
              calc
                r1 ^ (n + 1 - r) = (r1 ^ r)⁻¹ * (r1 ^ (n + 1 - r) * r1 ^ r) := by
                  field_simp [hpos.ne']
                _ ≤ (r1 ^ r)⁻¹ * r1 ^ (n + 1) :=
                  mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
            exact h1.trans h3
          calc
            (r : ℝ) * ((n + 1).choose r : ℝ) * ‖ν‖ ^ (n + 1 - r) * ‖w‖ ^ r
              ≤ (r : ℝ) * ((n + 2 : ℝ) ^ (r + 1)) *
                  ((r1 ^ r)⁻¹ * r1 ^ (n + 1)) * ‖w‖ ^ r :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg r))
                    hpow_ν (pow_nonneg (norm_nonneg ν) _) (by positivity))
                  (pow_nonneg (norm_nonneg w) r)
            _ = (r : ℝ) * (r1 ^ r)⁻¹ * ((n + 2 : ℝ) ^ (r + 1) * r1 ^ (n + 1)) * ‖w‖ ^ r := by ring
        have htri : ‖-L_n - R_n‖ ≤ K₂ * (r1 ^ r)⁻¹ * g1 n * ‖w‖ ^ r := by
          have h1 : ‖-L_n - R_n‖ ≤ ‖L_n‖ + ‖R_n‖ := by
            have : -L_n - R_n = -(L_n + R_n) := by ring
            rw [this, norm_neg]; exact norm_add_le _ _
          have hR_le' : K₁ * g1 n * ‖w‖ ^ (r + 1) ≤ K₁ * (r1 ^ r)⁻¹ * g1 n * ‖w‖ ^ r := by
            have hinv1 : (1 : ℝ) ≤ (r1 ^ r)⁻¹ :=
              one_le_inv₀ (pow_pos hr1_pos r) |>.mpr (pow_le_one₀ hr1_pos.le hr1_lt1.le)
            have hw1 : ‖w‖ ^ (r + 1) ≤ ‖w‖ ^ r := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg w) r) hw_le1
            calc
              K₁ * g1 n * ‖w‖ ^ (r + 1)
                ≤ K₁ * g1 n * ‖w‖ ^ r :=
                  mul_le_mul_of_nonneg_left hw1 (by dsimp [K₁, g1]; positivity)
              _ = K₁ * 1 * g1 n * ‖w‖ ^ r := by ring
              _ ≤ K₁ * (r1 ^ r)⁻¹ * g1 n * ‖w‖ ^ r :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hinv1 (by dsimp [K₁]; positivity))
                      (by dsimp [g1]; positivity))
                    (pow_nonneg (norm_nonneg w) r)
          dsimp [K₂]
          linarith
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hg1_sq : (g1 n) ^ 2 ≤ g2 n := by
          dsimp [g1, g2]
          rw [mul_pow, ← pow_mul, show (r + 1) * 2 = 2 * r + 2 by omega]
          have hr1p : (r1 ^ (n + 1)) ^ 2 ≤ r1 ^ (n + 1) := by
            rw [sq]; exact mul_le_of_le_one_right (pow_nonneg hr1_pos.le _)
              (pow_le_one₀ hr1_pos.le hr1_lt1.le)
          exact mul_le_mul_of_nonneg_left hr1p (by positivity)
        have hw_2r : (‖w‖ ^ r) ^ 2 ≤ ‖w‖ ^ (r + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (by omega)
        have hnum : ‖-L_n - R_n‖ ^ 2 ≤ (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n * ‖w‖ ^ (r + 1) := by
          have hr_inv_sq : ((r1 ^ r)⁻¹) ^ 2 = (r1 ^ (2 * r))⁻¹ := by
            rw [inv_pow, ← pow_mul, mul_comm r 2]
          calc
            ‖-L_n - R_n‖ ^ 2
              ≤ K₂ ^ 2 * ((r1 ^ r)⁻¹) ^ 2 * (g1 n) ^ 2 * (‖w‖ ^ r) ^ 2 := by
                  linarith [show (K₂ * (r1 ^ r)⁻¹ * g1 n * ‖w‖ ^ r) ^ 2 =
                    K₂ ^ 2 * ((r1 ^ r)⁻¹) ^ 2 * (g1 n) ^ 2 * (‖w‖ ^ r) ^ 2 by ring]
            _ = (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * ((g1 n) ^ 2 * (‖w‖ ^ r) ^ 2) := by
                  rw [hr_inv_sq]; ring
            _ ≤ (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * (g2 n * ‖w‖ ^ (r + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hg1_sq hw_2r (sq_nonneg _) (by dsimp [g2]; positivity))
                    (by positivity)
            _ = (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n * ‖w‖ ^ (r + 1) := by ring
        calc
          ‖-L_n - R_n‖ ^ 2 / ((n + 1 : ℝ) ^ 2)
            ≤ ‖-L_n - R_n‖ ^ 2 / 1 :=
              div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one h1k
          _ = ‖-L_n - R_n‖ ^ 2 := div_one _
          _ ≤ ((K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n) * ‖w‖ ^ (r + 1) := hnum
      have halg : (‖Δ‖ ^ 2 + 2 * (starRingEnd ℂ Δ * (-L_n - R_n)).re + ‖-L_n - R_n‖ ^ 2) /
            ((n + 1 : ℝ) ^ 2) - ‖Δ‖ ^ 2 / ((n + 1 : ℝ) ^ 2) =
          (2 * (starRingEnd ℂ Δ * (-L_n - R_n)).re) / ((n + 1 : ℝ) ^ 2) +
            ‖-L_n - R_n‖ ^ 2 / ((n + 1 : ℝ) ^ 2) := by ring
      rw [halg]
      linarith
    have htsum_le := (hsum_w.sub hsum_0).tsum_le_tsum hterm (hlead_re.add herr_sum)
    rw [hsum_w.tsum_sub hsum_0, hlead_re.tsum_add herr_sum] at htsum_le
    change translatedOuterEnergy d m lam mu_w - translatedOuterEnergy d m lam mu0 ≤ _ at htsum_le
    have hlead_tsum : (∑' n : ℕ,
        2 * (w ^ r * (-(c n * (n.choose s : ℂ) * ν ^ (n - s)))).re) =
        2 * (w ^ r * (-M_s)).re := by
      rw [tsum_mul_left, ← Complex.re_tsum hlead_c, tsum_mul_left, tsum_neg]
    have herr_tsum : (∑' n : ℕ,
        (2 * D_max * K₁ * g1 n + (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹) * g2 n) * ‖w‖ ^ (r + 1)) =
        C_err * ‖w‖ ^ (r + 1) := by
      rw [tsum_mul_right,
        (hg1_sum.mul_left (2 * D_max * K₁)).tsum_add
          (hg2_sum.mul_left (K₂ ^ 2 * (r1 ^ (2 * r))⁻¹)),
        tsum_mul_left, tsum_mul_left]
    rw [hlead_tsum, herr_tsum] at htsum_le
    linarith
  exact neg_eq_zero.mp hneg_Ms0

/-- If a nonzero polynomial `P : ℂ[X]` satisfies `‖P.eval (ν + t)‖ ≤ C * t ^ k` for all `0 < t < δ`
at any `ν : ℂ` (including `ν = 0`), then `k ≤ P.rootMultiplicity ν`. -/
private lemma le_rootMultiplicity_of_eval_add_bound {P : ℂ[X]} (hP : P ≠ 0) (ν : ℂ)
    {k : ℕ} {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → ‖P.eval (ν + (t : ℂ))‖ ≤ C * t ^ k) :
    k ≤ P.rootMultiplicity ν := by
  by_contra hlt_not
  have hlt : P.rootMultiplicity ν < k := Nat.lt_of_not_ge hlt_not
  set q := P.rootMultiplicity ν
  have hqk : q + 1 ≤ k := Nat.succ_le_of_lt hlt
  obtain ⟨R, hPR, hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP ν
  have hR_ne : R.eval ν ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hR_pos : 0 < ‖R.eval ν‖ := norm_pos_iff.mpr hR_ne
  let g : ℝ → ℝ := fun t ↦ ‖R.eval (ν + (t : ℂ))‖
  have hcont : Continuous g :=
    continuous_norm.comp (R.continuous.comp (continuous_const.add Complex.continuous_ofReal))
  have hg0 : g 0 = ‖R.eval ν‖ := by simp [g]
  obtain ⟨δ1, hδ1_pos, hδ1⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (‖R.eval ν‖ / 2) (by positivity)
  let C_pos : ℝ := max C 0 + 1
  have hC_pos : 0 < C_pos := by positivity
  let A : ℝ := ‖R.eval ν‖ / 2
  have hA_pos : 0 < A := by positivity
  let t_cap : ℝ := min (min (min δ δ1) 1) (A / C_pos)
  have ht_cap_pos : 0 < t_cap :=
    lt_min (lt_min (lt_min hδ hδ1_pos) zero_lt_one) (div_pos hA_pos hC_pos)
  let t : ℝ := t_cap / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_cap : t < t_cap := by dsimp [t]; linarith
  have ht_lt_δ : t < δ :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have ht_lt_δ1 : t < δ1 :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have ht_lt1 : t < 1 :=
    ht_lt_cap.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt_AC : t < A / C_pos := ht_lt_cap.trans_le (min_le_right _ _)
  have hR_half : A ≤ ‖R.eval (ν + (t : ℂ))‖ := by
    have hdist : dist t 0 < δ1 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt_δ1
    have hgt := hδ1 hdist
    rw [Real.dist_eq, hg0] at hgt
    have hlow := (abs_lt.mp hgt).1
    dsimp [g, A] at hlow ⊢
    linarith
  have hP_eval : ‖P.eval (ν + (t : ℂ))‖ = t ^ q * ‖R.eval (ν + (t : ℂ))‖ := by
    have hPR' : P = (X - Polynomial.C ν) ^ q * R := hPR
    rw [hPR', eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
  have hlow_P : t ^ q * A ≤ ‖P.eval (ν + (t : ℂ))‖ := by
    rw [hP_eval]
    exact mul_le_mul_of_nonneg_left hR_half (pow_nonneg ht_pos.le q)
  have hhigh_P : ‖P.eval (ν + (t : ℂ))‖ ≤ t ^ q * (C_pos * t) := by
    have hb := hbound t ht_pos ht_lt_δ
    have hC_le : C * t ^ k ≤ C_pos * t ^ k :=
      mul_le_mul_of_nonneg_right (by dsimp [C_pos]; linarith [le_max_left C 0]) (by positivity)
    have htk_le : t ^ k ≤ t ^ (q + 1) := pow_le_pow_of_le_one ht_pos.le ht_lt1.le hqk
    calc
      ‖P.eval (ν + (t : ℂ))‖ ≤ C * t ^ k := hb
      _ ≤ C_pos * t ^ k := hC_le
      _ ≤ C_pos * t ^ (q + 1) := mul_le_mul_of_nonneg_left htk_le hC_pos.le
      _ = t ^ q * (C_pos * t) := by rw [pow_succ]; ring
  have hA_le : A ≤ C_pos * t :=
    le_of_mul_le_mul_left (hlow_P.trans hhigh_P) (pow_pos ht_pos q)
  have hCt_lt : C_pos * t < A := (lt_div_iff₀' hC_pos).mp ht_lt_AC
  linarith

private lemma logPotential_diff_quot_norm_le {d m k : ℕ}
    {lam : Fin d → ℂ} (hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    {mu0 : Fin m → ℂ} (hmu_le1 : ∀ i : Fin m, ‖mu0 i‖ ≤ 1)
    {ν : ℂ} (_hν_lt1 : ‖ν‖ < 1)
    {r1 : ℝ} (hr1_pos : 0 < r1) (hr1_lt1 : r1 < 1)
    (hmom : ∀ s : ℕ, s < k →
      (∑' n : ℕ,
        (starRingEnd ℂ (powerSum d lam (n + 1) - powerSum m mu0 (n + 1)) / (n + 1 : ℂ)) *
          (n.choose s : ℂ) * ν ^ (n - s)) = 0)
    {t : ℝ} (ht_pos : 0 < t) (hνt : ‖ν‖ + t ≤ r1) :
    ‖logPotential d lam (ν + (t : ℂ)) - logPotential m mu0 (ν + (t : ℂ))‖ ≤
      ‖ν + (t : ℂ)‖ *
        ((((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r1 ^ (n + 1)) * t ^ k) := by
  set z : ℂ := ν + (t : ℂ)
  have hz_lt1 : ‖z‖ < 1 :=
    (norm_add_le ν (t : ℂ)).trans_lt
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]; exact hνt.trans_lt hr1_lt1)
  have hsumG := summable_logPotential_term hlam_le1 hz_lt1
  have hsumQ := summable_logPotential_term hmu_le1 hz_lt1
  let c : ℕ → ℂ := fun n ↦
    starRingEnd ℂ (powerSum d lam (n + 1) - powerSum m mu0 (n + 1)) / (n + 1 : ℂ)
  have hcn_le : ∀ n : ℕ, ‖c n‖ ≤ (d : ℝ) + (m : ℝ) := fun n ↦ by
    dsimp [c]
    rw [norm_div, RingHomIsometric.norm_map]
    have hn : ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]; push_cast; rfl
    rw [hn]
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hn1).trans
      (by rw [div_one]; exact norm_powerSum_sub_le_of_le_one hlam_le1 hmu_le1 (n + 1))
  have hdiff_eq : logPotential d lam z - logPotential m mu0 z =
      z * ∑' n : ℕ, c n * z ^ n := by
    dsimp [logPotential]
    rw [← hsumG.tsum_sub hsumQ]
    have hcongr : (fun n : ℕ ↦
        (starRingEnd ℂ (powerSum d lam (n + 1)) / (n + 1 : ℂ)) * z ^ (n + 1) -
          (starRingEnd ℂ (powerSum m mu0 (n + 1)) / (n + 1 : ℂ)) * z ^ (n + 1)) =
        fun n : ℕ ↦ z * (c n * z ^ n) := by
      ext n; dsimp [c]; rw [map_sub, pow_succ]; ring
    rw [hcongr, tsum_mul_left]
  rw [hdiff_eq, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  let polyTerm : ℕ → ℕ → ℂ := fun s n ↦
    (t : ℂ) ^ s * (c n * (n.choose s : ℂ) * ν ^ (n - s))
  let remTerm : ℕ → ℂ := fun n ↦
    c n * (z ^ n - ∑ s ∈ Finset.range k, (n.choose s : ℂ) * ν ^ (n - s) * (t : ℂ) ^ s)
  have hpoly_sum : ∀ s ∈ Finset.range k, Summable (polyTerm s) := by
    intro s _
    have hν_r1 : ‖ν‖ ≤ r1 := by linarith
    have hdom := (summable_nat_succ_pow_mul_geom s hr1_pos.le hr1_lt1).mul_left
      (((d : ℝ) + (m : ℝ)) * (r1 ^ (s + 1))⁻¹)
    have hbase : Summable (fun n : ℕ ↦ c n * (n.choose s : ℂ) * ν ^ (n - s)) := by
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hch : (n.choose s : ℝ) ≤ (n + 1 : ℝ) ^ s := by
        exact_mod_cast nat_choose_le_succ_pow n s
      have hpow_ν : ‖ν‖ ^ (n - s) ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) := by
        have h1 : ‖ν‖ ^ (n - s) ≤ r1 ^ (n - s) := pow_le_pow_left₀ (norm_nonneg ν) hν_r1 _
        have h2 : r1 ^ ((n - s) + (s + 1)) ≤ r1 ^ (n + 1) :=
          pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le (by omega)
        rw [pow_add] at h2
        have hpos : 0 < r1 ^ (s + 1) := pow_pos hr1_pos (s + 1)
        have h3 : r1 ^ (n - s) ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) := by
          calc
            r1 ^ (n - s) = (r1 ^ (s + 1))⁻¹ * (r1 ^ (n - s) * r1 ^ (s + 1)) := by
              field_simp [hpos.ne']
            _ ≤ (r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1) :=
              mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
        exact h1.trans h3
      calc
        ‖c n‖ * (n.choose s : ℝ) * ‖ν‖ ^ (n - s)
          ≤ ((d : ℝ) + (m : ℝ)) * ((n + 1 : ℝ) ^ s) *
              ((r1 ^ (s + 1))⁻¹ * r1 ^ (n + 1)) :=
            mul_le_mul (mul_le_mul (hcn_le n) hch (Nat.cast_nonneg _) (by positivity))
              hpow_ν (pow_nonneg (norm_nonneg ν) _) (by positivity)
        _ = ((d : ℝ) + (m : ℝ)) * (r1 ^ (s + 1))⁻¹ *
              ((n + 1 : ℝ) ^ s * r1 ^ (n + 1)) := by ring
    exact hbase.mul_left _
  have hrem_bound : ∀ n : ℕ,
      ‖remTerm n‖ ≤
        (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
          (((n + 1 : ℝ) ^ k) * r1 ^ (n + 1))) * t ^ k := by
    intro n
    dsimp [remTerm, z]
    rw [norm_mul]
    have hrem := norm_add_pow_sub_sum_range_le ν (t : ℂ) n k
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at hrem
    have hr1_shift : (‖ν‖ + t) ^ (n - k) ≤ (r1 ^ (k + 1))⁻¹ * r1 ^ (n + 1) := by
      have h1 : (‖ν‖ + t) ^ (n - k) ≤ r1 ^ (n - k) :=
        pow_le_pow_left₀ (by positivity) hνt _
      have h2 : r1 ^ ((n - k) + (k + 1)) ≤ r1 ^ (n + 1) :=
        pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le (by omega)
      rw [pow_add] at h2
      have hpos : 0 < r1 ^ (k + 1) := pow_pos hr1_pos (k + 1)
      have h3 : r1 ^ (n - k) ≤ (r1 ^ (k + 1))⁻¹ * r1 ^ (n + 1) := by
        calc
          r1 ^ (n - k) = (r1 ^ (k + 1))⁻¹ * (r1 ^ (n - k) * r1 ^ (k + 1)) := by
            field_simp [hpos.ne']
          _ ≤ (r1 ^ (k + 1))⁻¹ * r1 ^ (n + 1) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hpos).le
      exact h1.trans h3
    calc
      ‖c n‖ * ‖(ν + (t : ℂ)) ^ n -
          ∑ s ∈ Finset.range k, (n.choose s : ℂ) * ν ^ (n - s) * (t : ℂ) ^ s‖
        ≤ ((d : ℝ) + (m : ℝ)) *
            (((n + 1 : ℝ) ^ k) * t ^ k * ((r1 ^ (k + 1))⁻¹ * r1 ^ (n + 1))) :=
          mul_le_mul (hcn_le n)
            (hrem.trans (mul_le_mul_of_nonneg_left hr1_shift (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
            (((n + 1 : ℝ) ^ k) * r1 ^ (n + 1))) * t ^ k := by ring
  have hdom_rem : Summable (fun n : ℕ ↦
      (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
        (((n + 1 : ℝ) ^ k) * r1 ^ (n + 1))) * t ^ k) :=
    ((summable_nat_succ_pow_mul_geom k hr1_pos.le hr1_lt1).mul_left
      (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹)).mul_right (t ^ k)
  have hrem_sum : Summable remTerm := Summable.of_norm_bounded hdom_rem hrem_bound
  have hterm_eq : (fun n : ℕ ↦ c n * z ^ n) =
      fun n : ℕ ↦ (∑ s ∈ Finset.range k, polyTerm s n) + remTerm n := by
    ext n
    dsimp [polyTerm, remTerm]
    have hsum_eq : ∑ s ∈ Finset.range k, (t : ℂ) ^ s * (c n * (n.choose s : ℂ) * ν ^ (n - s)) =
        c n * ∑ s ∈ Finset.range k, (n.choose s : ℂ) * ν ^ (n - s) * (t : ℂ) ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_eq]
    ring
  rw [hterm_eq, (summable_sum hpoly_sum).tsum_add hrem_sum, Summable.tsum_finsetSum hpoly_sum]
  have hpoly0 : (∑ s ∈ Finset.range k, ∑' n : ℕ, polyTerm s n) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    dsimp [polyTerm]
    rw [tsum_mul_left, hmom s (Finset.mem_range.mp hs), mul_zero]
  rw [hpoly0, zero_add]
  calc
    ‖∑' n : ℕ, remTerm n‖
      ≤ ∑' n : ℕ, ‖remTerm n‖ := norm_tsum_le_tsum_norm hrem_sum.norm
    _ ≤ ∑' n : ℕ,
          (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
            (((n + 1 : ℝ) ^ k) * r1 ^ (n + 1))) * t ^ k :=
        hrem_sum.norm.tsum_le_tsum hrem_bound hdom_rem
    _ = (((d : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r1 ^ (n + 1)) * t ^ k := by
        rw [tsum_mul_right, tsum_mul_left]

private lemma norm_eval_conjOuterPoly_le_two_pow {m : ℕ} {mu : Fin m → ℂ}
    (hmu : ∀ i : Fin m, ‖mu i‖ ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(conjOuterPoly m mu).eval z‖ ≤ (2 : ℝ) ^ m := by
  dsimp [conjOuterPoly, outerPoly]
  rw [Polynomial.eval_prod, norm_prod]
  calc
    ∏ i : Fin m, ‖(1 - C (starRingEnd ℂ (mu i)) * X).eval z‖
      ≤ ∏ _i : Fin m, (2 : ℝ) := by
        gcongr with i
        simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
        calc
          ‖(1 : ℂ) - starRingEnd ℂ (mu i) * z‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (mu i) * z‖ := norm_sub_le _ _
          _ = 1 + ‖mu i‖ * ‖z‖ := by
              rw [norm_one, norm_mul, RingHomIsometric.norm_map]
          _ ≤ 1 + 1 * 1 := by
              linarith [mul_le_mul (hmu i) hz (norm_nonneg z) zero_le_one]
          _ = 2 := by norm_num
    _ = (2 : ℝ) ^ m := by simp

/-- Interior polydisk minimizer characterization: if `1 ≤ d`, `0 < ∏ j, ‖lam j‖`, and
`∀ j, ‖lam j‖ < 1`, then every global minimizer `mu0 ∈ polydisk (d - 1)` of
`translatedOuterEnergy d (d - 1) lam` satisfies `∀ i, ‖mu0 i‖ < 1` and
`conjOuterPoly d lam = conjOuterPoly (d - 1) mu0 +
  C ((conjOuterPoly d lam).coeff d) * X * conjReflect (d - 1) (conjOuterPoly (d - 1) mu0)`. -/
private lemma minimizer_polydisk_schurLift_eq {m : ℕ}
    {lam : Fin (m + 1) → ℂ} (hρ_pos : 0 < ∏ j : Fin (m + 1), ‖lam j‖)
    (hlam_lt1 : ∀ j : Fin (m + 1), ‖lam j‖ < 1)
    {mu0 : Fin m → ℂ} (hmem : mu0 ∈ polydisk m)
    (hmin : ∀ mu ∈ polydisk m,
      translatedOuterEnergy (m + 1) m lam mu0 ≤ translatedOuterEnergy (m + 1) m lam mu) :
    (∀ i : Fin m, ‖mu0 i‖ < 1) ∧
      conjOuterPoly (m + 1) lam =
        conjOuterPoly m mu0 +
          C ((conjOuterPoly (m + 1) lam).coeff (m + 1)) * X *
            conjReflect m (conjOuterPoly m mu0) := by
  have hmu_lt1 : ∀ i : Fin m, ‖mu0 i‖ < 1 :=
    norm_lt_one_of_isMinOn_polydisk (by omega : 1 ≤ m + 1) hlam_lt1 hmem hmin
  refine ⟨hmu_lt1, ?_⟩
  have hlam_le1 : ∀ j : Fin (m + 1), ‖lam j‖ ≤ 1 := fun j ↦ (hlam_lt1 j).le
  set G := conjOuterPoly (m + 1) lam
  set Q₀ := conjOuterPoly m mu0
  have hG_deg : G.natDegree ≤ m + 1 := by
    dsimp [G, conjOuterPoly]; exact natDegree_outerPoly_le (m + 1) _
  have hQ_deg : Q₀.natDegree ≤ m := by
    dsimp [Q₀, conjOuterPoly]; exact natDegree_outerPoly_le m _
  have hQd : Q₀.coeff (m + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg.trans_lt (by omega))
  have hGd_norm : ‖G.coeff (m + 1)‖ = ∏ j : Fin (m + 1), ‖lam j‖ := by
    dsimp [G]; rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
  have hP_ne : G - Q₀ ≠ 0 := by
    intro h0
    have hc := congr_arg (fun p : ℂ[X] ↦ p.coeff (m + 1)) h0
    simp only [Polynomial.coeff_sub, hQd, sub_zero, Polynomial.coeff_zero] at hc
    have hn := congr_arg norm hc
    rw [hGd_norm, norm_zero] at hn
    linarith
  let mu_ext : Fin (m + 1) → ℂ := Fin.cons 0 mu0
  have hdvd : reflectedRootPoly (m + 1) mu_ext ∣ (G - Q₀) := by
    refine reflectedRootPoly_dvd_of_rootMultiplicity_ge (m + 1) mu_ext fun ν ↦ ?_
    let S_ext : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦ mu_ext j = ν
    let S_mu : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ mu0 i = ν
    by_cases hν0 : ν = 0
    · subst hν0
      have hcard_ext : S_ext.card = S_mu.card + 1 := by
        have hbij : S_ext = insert 0 (S_mu.map ⟨Fin.succ, Fin.succ_injective m⟩) := by
          dsimp [S_ext, S_mu]
          rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
          simp only [mu_ext, Fin.cons_zero, ↓reduceIte, Finset.filter_map, Function.comp_def]
          rfl
        rw [hbij, Finset.card_insert_of_notMem (by simp), Finset.card_map]
      rw [hcard_ext]
      set k : ℕ := S_mu.card
      let r1 : ℝ := (1 : ℝ) / 2
      have hr1_pos : 0 < r1 := by norm_num
      have hr1_lt1 : r1 < 1 := by norm_num
      have hmom : ∀ s : ℕ, s < k →
          (∑' n : ℕ,
            (starRingEnd ℂ (powerSum (m + 1) lam (n + 1) - powerSum m mu0 (n + 1)) / (n + 1 : ℂ)) *
              (n.choose s : ℂ) * (0 : ℂ) ^ (n - s)) = 0 :=
        fun s hs ↦ taylorMoment_eq_zero_of_isMinOn_polydisk hlam_lt1 hmem hmin
          (by simp) hs
      let C₁ : ℝ := (((m + 1 : ℕ) : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r1 ^ (n + 1)
      have hC₁_nonneg : 0 ≤ C₁ :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (tsum_nonneg fun _ ↦ by positivity)
      let δ : ℝ := min r1 (1 / (C₁ + 1))
      have hδ_pos : 0 < δ := lt_min hr1_pos (by positivity)
      refine le_rootMultiplicity_of_eval_add_bound hP_ne 0
        (C := (2 : ℝ) ^ m * C₁ * Real.exp 1) hδ_pos fun t ht_pos ht_lt ↦ ?_
      have ht_r1 : t ≤ r1 := ht_lt.le.trans (min_le_left _ _)
      have ht_le1 : t ≤ 1 := ht_r1.trans hr1_lt1.le
      have ht_C : t ≤ 1 / (C₁ + 1) := ht_lt.le.trans (min_le_right _ _)
      have h0t : ‖(0 : ℂ)‖ + t ≤ r1 := by simpa using ht_r1
      have hψ := logPotential_diff_quot_norm_le hlam_le1 hmem (by simp)
        hr1_pos hr1_lt1 hmom ht_pos h0t
      rw [zero_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos] at hψ
      have hψ' : ‖logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ)‖ ≤
          C₁ * t ^ (k + 1) := by
        dsimp [C₁] at hψ ⊢
        calc
          ‖logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ)‖
            ≤ t * (C₁ * t ^ k) := hψ
          _ = C₁ * t ^ (k + 1) := by rw [pow_succ]; ring
      have hz_lt1 : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
        exact ht_r1.trans_lt hr1_lt1
      have hshift_le1 :
          ‖-(logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ))‖ ≤ 1 := by
        rw [norm_neg]
        have htk_le_t : t ^ (k + 1) ≤ t := by
          simpa using pow_le_pow_of_le_one ht_pos.le ht_le1 (by omega : 1 ≤ k + 1)
        have hCt_le1 : C₁ * t ≤ 1 := by
          have h1 : (C₁ + 1) * t ≤ 1 := (le_div_iff₀' (by positivity : 0 < C₁ + 1)).mp ht_C
          nlinarith
        exact hψ'.trans ((mul_le_mul_of_nonneg_left htk_le_t hC₁_nonneg).trans hCt_le1)
      have hPQ_id : (G - Q₀).eval (t : ℂ) =
          Q₀.eval (t : ℂ) *
            (Complex.exp
              (-(logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ))) - 1) := by
        rw [eval_sub, eval_conjOuterPoly_eq_exp_neg_logPotential hlam_le1 hz_lt1,
          eval_conjOuterPoly_eq_exp_neg_logPotential hmem hz_lt1, mul_sub, mul_one,
          ← Complex.exp_add]
        congr 1; congr 1; ring
      rw [zero_add, hPQ_id, norm_mul]
      have hexp_b := norm_exp_sub_one_le
        (-(logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ)))
      have hexp_e1 :
          Real.exp ‖-(logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ))‖ ≤
            Real.exp 1 :=
        Real.exp_le_exp.mpr hshift_le1
      rw [norm_neg] at hexp_b hexp_e1
      have hQ_b := norm_eval_conjOuterPoly_le_two_pow hmem hz_lt1.le
      calc
        ‖Q₀.eval (t : ℂ)‖ *
            ‖Complex.exp
              (-(logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ))) - 1‖
          ≤ (2 : ℝ) ^ m *
              (‖logPotential (m + 1) lam (t : ℂ) - logPotential m mu0 (t : ℂ)‖ * Real.exp 1) :=
            mul_le_mul hQ_b
              (hexp_b.trans (mul_le_mul_of_nonneg_left hexp_e1 (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ m * ((C₁ * t ^ (k + 1)) * Real.exp 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hψ' (Real.exp_pos 1).le) (by positivity)
        _ = ((2 : ℝ) ^ m * C₁ * Real.exp 1) * t ^ (k + 1) := by ring
    · have hcard_ext : S_ext.card = S_mu.card := by
        have hbij : S_ext = S_mu.map ⟨Fin.succ, Fin.succ_injective m⟩ := by
          dsimp [S_ext, S_mu]
          rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert]
          simp only [mu_ext, Fin.cons_zero, Ne.symm hν0, ↓reduceIte, Finset.filter_map,
            Function.comp_def]
          rfl
        rw [hbij, Finset.card_map]
      rw [hcard_ext]
      rcases Nat.eq_zero_or_pos S_mu.card with hk0 | hk_pos
      · rw [hk0]; exact Nat.zero_le _
      set k : ℕ := S_mu.card
      have hk1 : 1 ≤ k := hk_pos
      obtain ⟨i_ν, hi_ν⟩ := Finset.card_pos.mp hk_pos
      have hν_lt1 : ‖ν‖ < 1 := by
        rw [← (Finset.mem_filter.mp hi_ν).2]; exact hmu_lt1 i_ν
      let r0 : ℝ := max ‖ν‖ ((1 : ℝ) / 2)
      have hr0_lt1 : r0 < 1 := max_lt hν_lt1 (by norm_num)
      let r1 : ℝ := (r0 + 1) / 2
      have hr1_pos : 0 < r1 := by
        have : 0 < r0 := lt_max_of_lt_right (by norm_num)
        dsimp [r1]; linarith
      have hr1_lt1 : r1 < 1 := by dsimp [r1]; linarith
      have hν_r0 : ‖ν‖ ≤ r0 := le_max_left ‖ν‖ ((1 : ℝ) / 2)
      have hmom : ∀ s : ℕ, s < k →
          (∑' n : ℕ,
            (starRingEnd ℂ (powerSum (m + 1) lam (n + 1) - powerSum m mu0 (n + 1)) /
              (n + 1 : ℂ)) * (n.choose s : ℂ) * ν ^ (n - s)) = 0 :=
        fun s hs ↦ taylorMoment_eq_zero_of_isMinOn_polydisk hlam_lt1 hmem hmin hν_lt1 hs
      let C₁ : ℝ := (((m + 1 : ℕ) : ℝ) + (m : ℝ)) * (r1 ^ (k + 1))⁻¹ *
          ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r1 ^ (n + 1)
      have hC₁_nonneg : 0 ≤ C₁ :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (tsum_nonneg fun _ ↦ by positivity)
      let δ : ℝ := min ((1 - r0) / 2) (min 1 (1 / (C₁ + 1)))
      have hδ_pos : 0 < δ :=
        lt_min (by linarith) (lt_min zero_lt_one (by positivity))
      refine le_rootMultiplicity_of_eval_add_bound hP_ne ν
        (C := (2 : ℝ) ^ m * C₁ * Real.exp 1) hδ_pos fun t ht_pos ht_lt ↦ ?_
      have ht_r0 : t ≤ (1 - r0) / 2 := ht_lt.le.trans (min_le_left _ _)
      have ht_le1 : t ≤ 1 := ht_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have ht_C : t ≤ 1 / (C₁ + 1) :=
        ht_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hνt : ‖ν‖ + t ≤ r1 := by
        dsimp [r1]; linarith
      set z : ℂ := ν + (t : ℂ)
      have hz_lt1 : ‖z‖ < 1 :=
        (norm_add_le ν (t : ℂ)).trans_lt
          (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
              exact hνt.trans_lt hr1_lt1)
      have hψ := logPotential_diff_quot_norm_le hlam_le1 hmem hν_lt1
        hr1_pos hr1_lt1 hmom ht_pos hνt
      have hψ' : ‖logPotential (m + 1) lam z - logPotential m mu0 z‖ ≤ C₁ * t ^ k := by
        calc
          ‖logPotential (m + 1) lam z - logPotential m mu0 z‖
            ≤ ‖z‖ * (C₁ * t ^ k) := hψ
          _ ≤ 1 * (C₁ * t ^ k) :=
              mul_le_mul_of_nonneg_right hz_lt1.le (mul_nonneg hC₁_nonneg (by positivity))
          _ = C₁ * t ^ k := one_mul _
      have hshift_le1 : ‖-(logPotential (m + 1) lam z - logPotential m mu0 z)‖ ≤ 1 := by
        rw [norm_neg]
        have htk_le_t : t ^ k ≤ t := by
          simpa using pow_le_pow_of_le_one ht_pos.le ht_le1 hk1
        have hCt_le1 : C₁ * t ≤ 1 := by
          have h1 : (C₁ + 1) * t ≤ 1 := (le_div_iff₀' (by positivity : 0 < C₁ + 1)).mp ht_C
          nlinarith
        exact hψ'.trans ((mul_le_mul_of_nonneg_left htk_le_t hC₁_nonneg).trans hCt_le1)
      have hPQ_id : (G - Q₀).eval z =
          Q₀.eval z *
            (Complex.exp (-(logPotential (m + 1) lam z - logPotential m mu0 z)) - 1) := by
        rw [eval_sub, eval_conjOuterPoly_eq_exp_neg_logPotential hlam_le1 hz_lt1,
          eval_conjOuterPoly_eq_exp_neg_logPotential hmem hz_lt1, mul_sub, mul_one,
          ← Complex.exp_add]
        congr 1; congr 1; ring
      rw [hPQ_id, norm_mul]
      have hexp_b := norm_exp_sub_one_le (-(logPotential (m + 1) lam z - logPotential m mu0 z))
      have hexp_e1 :
          Real.exp ‖-(logPotential (m + 1) lam z - logPotential m mu0 z)‖ ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr hshift_le1
      rw [norm_neg] at hexp_b hexp_e1
      have hQ_b := norm_eval_conjOuterPoly_le_two_pow hmem hz_lt1.le
      calc
        ‖Q₀.eval z‖ *
            ‖Complex.exp (-(logPotential (m + 1) lam z - logPotential m mu0 z)) - 1‖
          ≤ (2 : ℝ) ^ m *
              (‖logPotential (m + 1) lam z - logPotential m mu0 z‖ * Real.exp 1) :=
            mul_le_mul hQ_b
              (hexp_b.trans (mul_le_mul_of_nonneg_left hexp_e1 (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ ≤ (2 : ℝ) ^ m * ((C₁ * t ^ k) * Real.exp 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hψ' (Real.exp_pos 1).le) (by positivity)
        _ = ((2 : ℝ) ^ m * C₁ * Real.exp 1) * t ^ k := by ring
  obtain ⟨R, hR⟩ := hdvd
  have hH_ext : reflectedRootPoly (m + 1) mu_ext = X * conjReflect m Q₀ := by
    dsimp [reflectedRootPoly, mu_ext]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, map_zero, sub_zero, Fin.cons_succ]
    change X * reflectedRootPoly m mu0 = X * conjReflect m Q₀
    rw [← conjReflect_conjOuterPoly_eq_reflectedRootPoly m mu0]
  have hH_monic : (reflectedRootPoly (m + 1) mu_ext).Monic :=
    reflectedRootPoly_monic (m + 1) mu_ext
  have hH_ne : reflectedRootPoly (m + 1) mu_ext ≠ 0 := hH_monic.ne_zero
  have hR_ne : R ≠ 0 := fun h0 ↦ by simp [h0] at hR; exact hP_ne hR
  have hdiff_deg : (G - Q₀).natDegree ≤ m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hG_deg (hQ_deg.trans (by omega)))
  have hR_deg0 : R.natDegree = 0 := by
    have hdeg_add : (G - Q₀).natDegree =
        (reflectedRootPoly (m + 1) mu_ext).natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul hH_ne hR_ne]
    rw [reflectedRootPoly_natDegree] at hdeg_add
    omega
  obtain ⟨κ, rfl⟩ : ∃ κ : ℂ, R = C κ :=
    ⟨R.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hR_deg0⟩
  have hκ : κ = G.coeff (m + 1) := by
    have h1 := congr_arg (fun p : ℂ[X] ↦ p.coeff (m + 1)) hR
    have hlc : (reflectedRootPoly (m + 1) mu_ext).coeff (m + 1) = 1 := by
      have hm := hH_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, reflectedRootPoly_natDegree] at hm
    rw [Polynomial.coeff_mul_C, hlc, one_mul, Polynomial.coeff_sub, hQd, sub_zero] at h1
    exact h1.symm
  rw [hH_ext, hκ] at hR
  have hmul : (X * conjReflect m Q₀) * C (G.coeff (m + 1)) =
      C (G.coeff (m + 1)) * X * conjReflect m Q₀ := by ring
  rw [hmul] at hR
  linear_combination hR

/-- **Translated Outer Dilogarithm Theorem (power-sum form)**: for every `1 ≤ d`,
`lam : Fin d → ℂ` with `∀ j, ‖lam j‖ ≤ 1`, and `mu : Fin (d - 1) → ℂ` with `∀ i, ‖mu i‖ ≤ 1`,
`realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ≤ translatedOuterEnergy d (d - 1) lam mu`. -/
theorem translatedOuterEnergy_ge_realDilog {d : ℕ} (hd : 1 ≤ d)
    {lam : Fin d → ℂ} (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    {mu : Fin (d - 1) → ℂ} (hmu : ∀ i : Fin (d - 1), ‖mu i‖ ≤ 1) :
    realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ≤ translatedOuterEnergy d (d - 1) lam mu := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  set ρ : ℝ := ∏ j : Fin (m + 1), ‖lam j‖
  have hρ_nonneg : 0 ≤ ρ := Finset.prod_nonneg fun j _ ↦ norm_nonneg (lam j)
  rcases eq_or_lt_of_le hρ_nonneg with h0 | hρ_pos
  · rw [← h0, zero_pow two_ne_zero, realDilog_zero]
    exact tsum_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hρ_le1 : ρ ≤ 1 := by
    dsimp [ρ]
    calc
      ∏ j : Fin (m + 1), ‖lam j‖ ≤ ∏ _j : Fin (m + 1), (1 : ℝ) := by
        gcongr with j; exact hlam j
      _ = 1 := by simp
  -- Interior approximation `lam_r j = r * lam j` (`0 < r < 1`)
  have h_interior : ∀ {lam' : Fin (m + 1) → ℂ},
      0 < (∏ j : Fin (m + 1), ‖lam' j‖) →
      (∀ j : Fin (m + 1), ‖lam' j‖ < 1) →
      realDilog ((∏ j : Fin (m + 1), ‖lam' j‖) ^ 2) ≤
        translatedOuterEnergy (m + 1) m lam' mu := by
    intro lam' hρ'_pos hlam'_lt1
    have hlam'_le1 : ∀ j : Fin (m + 1), ‖lam' j‖ ≤ 1 := fun j ↦ (hlam'_lt1 j).le
    obtain ⟨mu0, hmem0, hmin0⟩ := exists_min_translatedOuterEnergy m hlam'_le1
    obtain ⟨hmu0_lt1, hlift⟩ :=
      minimizer_polydisk_schurLift_eq hρ'_pos hlam'_lt1 hmem0 hmin0
    set G' := conjOuterPoly (m + 1) lam'
    set Q₀ := conjOuterPoly m mu0
    have hGd'_norm : ‖G'.coeff (m + 1)‖ = ∏ j : Fin (m + 1), ‖lam' j‖ := by
      dsimp [G']; rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
    have hGd'_lt1 : ‖G'.coeff (m + 1)‖ < 1 := by
      rw [hGd'_norm]
      let j0 : Fin (m + 1) := 0
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin (m + 1) ↦ ‖lam' j‖)
        (Finset.mem_univ j0)]
      have hrest : (∏ j ∈ Finset.univ.erase j0, ‖lam' j‖) ≤ 1 := by
        calc
          ∏ j ∈ Finset.univ.erase j0, ‖lam' j‖
            ≤ ∏ _j ∈ Finset.univ.erase j0, (1 : ℝ) := by
              gcongr with j; exact (hlam'_lt1 j).le
          _ = 1 := by simp
      calc
        ‖lam' j0‖ * ∏ j ∈ Finset.univ.erase j0, ‖lam' j‖
          ≤ ‖lam' j0‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlam'_lt1 j0
    have hQ₀_deg : Q₀.natDegree ≤ (m + 1) - 1 := by
      dsimp [Q₀, conjOuterPoly]; exact natDegree_outerPoly_le m _
    have hQ₀_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → Q₀.eval z ≠ 0 := by
      intro z hz
      dsimp [Q₀, conjOuterPoly, outerPoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      intro h0
      have heq : starRingEnd ℂ (mu0 i) * z = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖starRingEnd ℂ (mu0 i) * z‖ = 1 := by rw [heq, norm_one]
      rw [norm_mul, RingHomIsometric.norm_map] at hn
      have hlt : ‖mu0 i‖ * ‖z‖ < 1 :=
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hmu0_lt1 i)
      linarith
    have hparseval :=
      two_mul_circleAverage_log_norm_sub_sq_eq_translatedOuterEnergy hlam'_le1 hmem0
    have hschur : 2 * circleAverage
        (fun z ↦ (Real.log ‖(Q₀ + C (G'.coeff (m + 1)) * X * conjReflect m Q₀).eval z‖ -
          Real.log ‖Q₀.eval z‖) ^ 2) 0 1 = realDilog (‖G'.coeff (m + 1)‖ ^ 2) :=
      two_mul_circleAverage_log_norm_schurLift_sub_sq_eq_realDilog hd hGd'_lt1 hQ₀_deg hQ₀_ne
    rw [← hlift] at hschur
    have heq0 : translatedOuterEnergy (m + 1) m lam' mu0 =
        realDilog ((∏ j : Fin (m + 1), ‖lam' j‖) ^ 2) := by
      rw [← hparseval, hschur, hGd'_norm]
    exact heq0.symm.le.trans (hmin0 mu hmu)
  -- Pass to `r → 1⁻` for general `∀ j, ‖lam j‖ ≤ 1`
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have hne : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_refl 1⟩)
  have hcont_lhs : Continuous
      (fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ((r ^ (m + 1) * ρ) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
    fun_prop
  have htend_lhs : Tendsto
      (fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ((r ^ (m + 1) * ρ) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ))
      (𝓝 (∑ n ∈ Finset.range N, (ρ ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2))) := by
    have h1 := hcont_lhs.continuousAt (x := (1 : ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo (0 : ℝ) 1))
    simpa using h1
  have hcont_rhs : ContinuousOn
      (fun r : ℝ ↦ translatedOuterEnergy (m + 1) m (fun j ↦ (r : ℂ) * lam j) mu)
      (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_tsum
      (u := fun n : ℕ ↦ ((((m + 1 : ℕ) : ℝ) + (m : ℝ)) ^ 2) / ((n + 1 : ℝ) ^ 2))
      (fun n ↦ ?_)
      (by
        have h1 := summable_inv_nat_succ_sq.mul_left ((((m + 1 : ℕ) : ℝ) + (m : ℝ)) ^ 2)
        exact h1.congr fun n ↦ by ring)
      (fun n r hr ↦ ?_)
    · dsimp [powerSum]; fun_prop
    · have hlam_r : ∀ j : Fin (m + 1), ‖(r : ℂ) * lam j‖ ≤ 1 := fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
        exact (mul_le_mul hr.2 (hlam j) (norm_nonneg _) zero_le_one).trans (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_powerSum_sub_le_of_le_one hlam_r hmu (n + 1)) 2)
        (sq_nonneg _)
  have htend_rhs : Tendsto
      (fun r : ℝ ↦ translatedOuterEnergy (m + 1) m (fun j ↦ (r : ℂ) * lam j) mu)
      (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ))
      (𝓝 (translatedOuterEnergy (m + 1) m lam mu)) := by
    have h1 := (hcont_rhs.continuousWithinAt ⟨zero_le_one, le_refl 1⟩).tendsto.mono_left
      (nhdsWithin_mono (1 : ℝ) Set.Ioo_subset_Icc_self)
    simpa using h1
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  let lam_r : Fin (m + 1) → ℂ := fun j ↦ (r : ℂ) * lam j
  have hlam_r_lt1 : ∀ j : Fin (m + 1), ‖lam_r j‖ < 1 := fun j ↦ by
    dsimp [lam_r]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (mul_le_mul_of_nonneg_left (hlam j) hr0.le).trans_lt (by linarith)
  have hprod_r : (∏ j : Fin (m + 1), ‖lam_r j‖) = r ^ (m + 1) * ρ := by
    dsimp [lam_r, ρ]
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    rw [Finset.prod_mul_distrib]
    simp
  have hρ_r_pos : 0 < ∏ j : Fin (m + 1), ‖lam_r j‖ := by
    rw [hprod_r]; exact mul_pos (pow_pos hr0 (m + 1)) hρ_pos
  have hρ_r_le1 : (r ^ (m + 1) * ρ) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity)
      ((mul_le_mul (pow_le_one₀ hr0.le hr1.le) hρ_le1 hρ_nonneg zero_le_one).trans (by norm_num))
  have hstep1 :
      (∑ n ∈ Finset.range N, ((r ^ (m + 1) * ρ) ^ 2) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) ≤
        realDilog ((r ^ (m + 1) * ρ) ^ 2) :=
    sum_range_le_realDilog (sq_nonneg _) hρ_r_le1 N
  have hstep2 : realDilog ((r ^ (m + 1) * ρ) ^ 2) ≤
      translatedOuterEnergy (m + 1) m lam_r mu := by
    rw [← hprod_r]
    exact h_interior hρ_r_pos hlam_r_lt1
  exact hstep1.trans hstep2

/-- **Translated Outer Dilogarithm Theorem (circle-average form for `conjOuterPoly`)**:
for every `1 ≤ d`, `lam : Fin d → ℂ` with `∀ j, ‖lam j‖ ≤ 1`, and `mu : Fin (d - 1) → ℂ` with
`∀ i, ‖mu i‖ ≤ 1`,
`realDilog ((∏ j, ‖lam j‖)^2) ≤
  2 * circleAverage ((log ‖(conjOuterPoly d lam).eval z‖ - log ‖(conjOuterPoly (d - 1) mu).eval z‖)^2) 0 1`. -/
theorem realDilog_le_two_mul_circleAverage_log_norm_conjOuterPoly_sub_sq
    {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ} (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    {mu : Fin (d - 1) → ℂ} (hmu : ∀ i : Fin (d - 1), ‖mu i‖ ≤ 1) :
    realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ≤
      2 * circleAverage
        (fun z ↦
          (Real.log ‖(conjOuterPoly d lam).eval z‖ -
            Real.log ‖(conjOuterPoly (d - 1) mu).eval z‖) ^ 2) 0 1 := by
  rw [two_mul_circleAverage_log_norm_sub_sq_eq_translatedOuterEnergy hlam hmu]
  exact translatedOuterEnergy_ge_realDilog hd hlam hmu

/-- **Translated Outer Dilogarithm Theorem (arbitrary outer polynomial `Q` of degree `≤ d - 1`)**:
for every `1 ≤ d`, `lam : Fin d → ℂ` with `∀ j, ‖lam j‖ ≤ 1`, and any polynomial `Q : ℂ[X]` with
`Q.natDegree ≤ d - 1`, `Q.coeff 0 = 1`, and `∀ z, ‖z‖ < 1 → Q.eval z ≠ 0`,
`realDilog ((∏ j, ‖lam j‖)^2) ≤
  2 * circleAverage ((log ‖(conjOuterPoly d lam).eval z‖ - log ‖Q.eval z‖)^2) 0 1`. -/
theorem realDilog_le_two_mul_circleAverage_log_norm_sub_sq_of_eval_ne_zero
    {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ} (hlam : ∀ j : Fin d, ‖lam j‖ ≤ 1)
    {Q : ℂ[X]} (hQ_deg : Q.natDegree ≤ d - 1) (hQ0 : Q.coeff 0 = 1)
    (hQ_ne : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) :
    realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) ≤
      2 * circleAverage
        (fun z ↦
          (Real.log ‖(conjOuterPoly d lam).eval z‖ - Real.log ‖Q.eval z‖) ^ 2) 0 1 := by
  obtain ⟨mu, hmu, rfl⟩ := exists_conjOuterPoly_of_eval_ne_zero_on_unitDisk hQ_deg hQ0 hQ_ne
  exact realDilog_le_two_mul_circleAverage_log_norm_conjOuterPoly_sub_sq hd hlam hmu

/-- **Exact Schur–deflation equality in the Translated Outer Dilogarithm Theorem**:
whenever `1 ≤ d` and `∀ j : Fin d, ‖lam j‖ < 1`, setting `G := conjOuterPoly d lam` and
`Q₀ := schurDeflate d G` gives exact equality
`2 * circleAverage ((Real.log ‖G.eval z‖ - Real.log ‖Q₀.eval z‖)^2) 0 1 =
  realDilog ((∏ j : Fin d, ‖lam j‖)^2)`. -/
theorem two_mul_circleAverage_log_norm_schurDeflate_sub_sq_eq_realDilog
    {d : ℕ} (hd : 1 ≤ d) {lam : Fin d → ℂ} (hlam_lt1 : ∀ j : Fin d, ‖lam j‖ < 1) :
    let G := conjOuterPoly d lam
    2 * circleAverage
        (fun z ↦ (Real.log ‖G.eval z‖ - Real.log ‖(schurDeflate d G).eval z‖) ^ 2) 0 1 =
      realDilog ((∏ j : Fin d, ‖lam j‖) ^ 2) := by
  intro G
  have hlam_le1 : ∀ j : Fin d, ‖lam j‖ ≤ 1 := fun j ↦ (hlam_lt1 j).le
  have hG_deg : G.natDegree ≤ d := by
    dsimp [G, conjOuterPoly]; exact natDegree_outerPoly_le d _
  have hG0 : G.coeff 0 = 1 := by
    dsimp [G]; rw [conjOuterPoly_coeff, outerPoly_coeff_zero, map_one]
  have hGd_norm : ‖G.coeff d‖ = ∏ j : Fin d, ‖lam j‖ := by
    dsimp [G]; rw [conjOuterPoly_coeff, RingHomIsometric.norm_map, norm_outerPoly_coeff_d]
  have hGd_lt1 : ‖G.coeff d‖ < 1 := by
    rw [hGd_norm]
    let j0 : Fin d := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ ‖lam j‖) (Finset.mem_univ j0)]
    have hrest : (∏ j ∈ Finset.univ.erase j0, ‖lam j‖) ≤ 1 := by
      calc
        ∏ j ∈ Finset.univ.erase j0, ‖lam j‖
          ≤ ∏ _j ∈ Finset.univ.erase j0, (1 : ℝ) := by
            gcongr with j; exact (hlam_lt1 j).le
        _ = 1 := by simp
    calc
      ‖lam j0‖ * ∏ j ∈ Finset.univ.erase j0, ‖lam j‖
        ≤ ‖lam j0‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlam_lt1 j0
  have hQ_deg : (schurDeflate d G).natDegree ≤ d - 1 :=
    natDegree_schurDeflate_le hd hG_deg hG0
  have hQ_ne : ∀ z : ℂ, ‖z‖ ≤ 1 → (schurDeflate d G).eval z ≠ 0 := by
    intro z hz
    have hG_ne : G.eval z ≠ 0 := by
      dsimp [G, conjOuterPoly, outerPoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
      intro h0
      have heq : starRingEnd ℂ (lam j) * z = 1 := (sub_eq_zero.mp h0).symm
      have hn : ‖starRingEnd ℂ (lam j) * z‖ = 1 := by rw [heq, norm_one]
      rw [norm_mul, RingHomIsometric.norm_map] at hn
      have hlt : ‖lam j‖ * ‖z‖ < 1 :=
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by rw [mul_one]; exact hlam_lt1 j)
      linarith
    have hpos : 0 < (1 + ‖G.coeff d‖)⁻¹ * ‖G.eval z‖ :=
      mul_pos (inv_pos.mpr (by linarith [norm_nonneg (G.coeff d)])) (norm_pos_iff.mpr hG_ne)
    exact norm_pos_iff.mp (hpos.trans_le (norm_eval_schurDeflate_ge_on_closedUnitDisk hlam_le1 hGd_lt1 hz))
  have hdecomp := (eq_schurDeflate_add_C_mul_X_mul_conjReflect hd hG_deg hG0 hGd_lt1).1
  have hschur : 2 * circleAverage
      (fun z ↦ (Real.log ‖(schurDeflate d G +
          C (G.coeff d) * X * conjReflect (d - 1) (schurDeflate d G)).eval z‖ -
        Real.log ‖(schurDeflate d G).eval z‖) ^ 2) 0 1 = realDilog (‖G.coeff d‖ ^ 2) :=
    two_mul_circleAverage_log_norm_schurLift_sub_sq_eq_realDilog hd hGd_lt1 hQ_deg hQ_ne
  rw [← hdecomp, hGd_norm] at hschur
  exact hschur

end TruthMines.HigherMahlerMeasure
