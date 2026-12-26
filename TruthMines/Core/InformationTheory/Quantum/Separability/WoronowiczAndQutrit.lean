module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TruthMines.Core.InformationTheory.Quantum.Separability.TwoQubit

/-!
# Woronowicz (`2 ⊗ 3` / `3 ⊗ 2`) and Yang–Leung–Tang (`3 ⊗ 3`) Decomposability & PPT Separability

Proves unconditionally from first principles:

1. **Woronowicz (1976) / Horodecki–Horodecki–Horodecki (1996)** (`2 ⊗ 3` and `3 ⊗ 2`):
   * `isSeparable_of_isPPT_twoByThree` and `isSeparable_of_isPPT_threeByTwo`: every
     positive-partial-transpose (`IsPPT`) operator on `ℂ² ⊗ ℂ³` or `ℂ³ ⊗ ℂ²` is separable.
   * `isDecomposableMap_of_isPositive_fin2_fin3` and `isDecomposableMap_of_isPositive_fin3_fin2`
     (bridged to `ChoiKraus.IsPositiveMap`), together with their `IsKPositive 1` counterparts
     `isDecomposableMap_of_isOnePositive_fin2_fin3` and
     `isDecomposableMap_of_isOnePositive_fin3_fin2`: every positive linear map
     `M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` or `M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable.
2. **Yang–Leung–Tang (2016, Theorem 3.2 and Corollary 3.6 / Remark 3.7)** (`3 ⊗ 3`, resolving
   the **Sanpera–Bruß–Lewenstein (2001)** conjecture):
   * `isDecomposableMap_of_isTwoPositive_fin3_fin3`: every `2`-positive linear map
     `M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable.
   * `inSchmidtCone_two_of_isPPT_fin3_fin3`: every two-qutrit (`ℂ³ ⊗ ℂ³`) `IsPPT` operator lies in
     `InSchmidtCone 2` (has Schmidt number at most `2`).
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Matrix BigOperators Kronecker

namespace TruthMines.Core.InformationTheory.Quantum

/-! ### Section 1: Discrete grid-plaquette winding-number root theorem over `ℂ` -/

/-- Right-half-plane argument `arctan(w.im / w.re) ∈ (-π/2, π/2)` for `w : ℂ` with `0 < w.re`. -/
private noncomputable def rArg (w : ℂ) : ℝ :=
  Real.arctan (w.im / w.re)

private theorem abs_rArg_lt (w : ℂ) : |rArg w| < Real.pi / 2 := by
  rw [abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

private theorem rArg_star (w : ℂ) : rArg (star w) = -rArg w := by
  dsimp [rArg]
  rw [neg_div, Real.arctan_neg]

private theorem rArg_of_im_zero {w : ℂ} (him : w.im = 0) : rArg w = 0 := by
  dsimp [rArg]
  rw [him, zero_div, Real.arctan_zero]

private theorem norm_mul_exp_rArg {w : ℂ} (hw : 0 < w.re) :
    (Real.sqrt (Complex.normSq w) : ℂ) * Complex.exp ((rArg w : ℂ) * Complex.I) = w := by
  let t : ℝ := w.im / w.re
  have hsq : Complex.normSq w = w.re ^ 2 * (1 + t ^ 2) := by
    dsimp [t]
    rw [Complex.normSq_apply]
    field_simp [ne_of_gt hw]
  have hr_eq : Real.sqrt (Complex.normSq w) = w.re * Real.sqrt (1 + t ^ 2) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hw)]
  have hden_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos : Real.cos (rArg w) = 1 / Real.sqrt (1 + t ^ 2) := Real.cos_arctan t
  have hsin : Real.sin (rArg w) = t / Real.sqrt (1 + t ^ 2) := Real.sin_arctan t
  have hexp : Complex.exp ((rArg w : ℂ) * Complex.I) =
      (Real.cos (rArg w) : ℂ) + (Real.sin (rArg w) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, hcos, hsin, hr_eq]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.add_re]
    field_simp [ne_of_gt hden_pos]
  · simp [Complex.mul_im, Complex.add_im, t]
    field_simp [ne_of_gt hden_pos, ne_of_gt hw]

private theorem rArg_plaquette_eq_zero {z₀ z₁ z₂ z₃ : ℂ}
    (h₀ : 0 < (star z₀ * z₁).re)
    (h₁ : 0 < (star z₁ * z₂).re)
    (h₂ : 0 < (star z₂ * z₃).re)
    (h₃ : 0 < (star z₃ * z₀).re) :
    rArg (star z₀ * z₁) + rArg (star z₁ * z₂) +
      rArg (star z₂ * z₃) + rArg (star z₃ * z₀) = 0 := by
  let w₀ := star z₀ * z₁
  let w₁ := star z₁ * z₂
  let w₂ := star z₂ * z₃
  let w₃ := star z₃ * z₀
  let S : ℝ := rArg w₀ + rArg w₁ + rArg w₂ + rArg w₃
  have hS_lt : |S| < 2 * Real.pi := by
    have b₀ := abs_rArg_lt w₀
    have b₁ := abs_rArg_lt w₁
    have b₂ := abs_rArg_lt w₂
    have b₃ := abs_rArg_lt w₃
    rw [abs_lt] at b₀ b₁ b₂ b₃ ⊢
    constructor <;> dsimp [S] <;> linarith
  have hw_pos : ∀ {w : ℂ}, 0 < w.re → 0 < Real.sqrt (Complex.normSq w) := by
    intro w hw
    exact Real.sqrt_pos.mpr (by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg w.im])
  let r₀ := Real.sqrt (Complex.normSq w₀)
  let r₁ := Real.sqrt (Complex.normSq w₁)
  let r₂ := Real.sqrt (Complex.normSq w₂)
  let r₃ := Real.sqrt (Complex.normSq w₃)
  have hr_pos : 0 < r₀ * r₁ * r₂ * r₃ :=
    mul_pos (mul_pos (mul_pos (hw_pos h₀) (hw_pos h₁)) (hw_pos h₂)) (hw_pos h₃)
  have hprod_eq : w₀ * w₁ * w₂ * w₃ =
      ((Complex.normSq z₀ * Complex.normSq z₁ *
        Complex.normSq z₂ * Complex.normSq z₃ : ℝ) : ℂ) := by
    have hns : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj]
    calc
      w₀ * w₁ * w₂ * w₃ = (z₀ * star z₀) * (z₁ * star z₁) * (z₂ * star z₂) * (z₃ * star z₃) := by
        dsimp [w₀, w₁, w₂, w₃]; ring
      _ = _ := by rw [hns z₀, hns z₁, hns z₂, hns z₃]; push_cast; ring
  have hr_prod : r₀ * r₁ * r₂ * r₃ =
      Complex.normSq z₀ * Complex.normSq z₁ * Complex.normSq z₂ * Complex.normSq z₃ := by
    have hsq : (r₀ * r₁ * r₂ * r₃) ^ 2 =
        (Complex.normSq z₀ * Complex.normSq z₁ * Complex.normSq z₂ * Complex.normSq z₃) ^ 2 := by
      have h0 : r₀ ^ 2 = Complex.normSq z₀ * Complex.normSq z₁ := by
        dsimp [r₀, w₀]
        rw [Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_mul, Complex.normSq_conj]
      have h1 : r₁ ^ 2 = Complex.normSq z₁ * Complex.normSq z₂ := by
        dsimp [r₁, w₁]
        rw [Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_mul, Complex.normSq_conj]
      have h2 : r₂ ^ 2 = Complex.normSq z₂ * Complex.normSq z₃ := by
        dsimp [r₂, w₂]
        rw [Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_mul, Complex.normSq_conj]
      have h3 : r₃ ^ 2 = Complex.normSq z₃ * Complex.normSq z₀ := by
        dsimp [r₃, w₃]
        rw [Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_mul, Complex.normSq_conj]
      calc
        (r₀ * r₁ * r₂ * r₃) ^ 2 = r₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 * r₃ ^ 2 := by ring
        _ = _ := by rw [h0, h1, h2, h3]; ring
    have hnn_rhs : 0 ≤
        Complex.normSq z₀ * Complex.normSq z₁ * Complex.normSq z₂ * Complex.normSq z₃ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)
    nlinarith [le_of_lt hr_pos]
  have hexp_one : Complex.exp ((S : ℂ) * Complex.I) = 1 := by
    have he₀ := norm_mul_exp_rArg h₀
    have he₁ := norm_mul_exp_rArg h₁
    have he₂ := norm_mul_exp_rArg h₂
    have he₃ := norm_mul_exp_rArg h₃
    have hexp_sum : Complex.exp ((S : ℂ) * Complex.I) =
        Complex.exp ((rArg w₀ : ℂ) * Complex.I) * Complex.exp ((rArg w₁ : ℂ) * Complex.I) *
          Complex.exp ((rArg w₂ : ℂ) * Complex.I) * Complex.exp ((rArg w₃ : ℂ) * Complex.I) := by
      dsimp [S]
      push_cast
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hmul : ((r₀ * r₁ * r₂ * r₃ : ℝ) : ℂ) * Complex.exp ((S : ℂ) * Complex.I) =
        ((r₀ * r₁ * r₂ * r₃ : ℝ) : ℂ) * 1 := by
      calc
        ((r₀ * r₁ * r₂ * r₃ : ℝ) : ℂ) * Complex.exp ((S : ℂ) * Complex.I)
            = ((r₀ : ℂ) * Complex.exp ((rArg w₀ : ℂ) * Complex.I)) *
              ((r₁ : ℂ) * Complex.exp ((rArg w₁ : ℂ) * Complex.I)) *
              ((r₂ : ℂ) * Complex.exp ((rArg w₂ : ℂ) * Complex.I)) *
              ((r₃ : ℂ) * Complex.exp ((rArg w₃ : ℂ) * Complex.I)) := by
              rw [hexp_sum]; push_cast; ring
        _ = w₀ * w₁ * w₂ * w₃ := by rw [he₀, he₁, he₂, he₃]
        _ = ((r₀ * r₁ * r₂ * r₃ : ℝ) : ℂ) * 1 := by rw [hprod_eq, ← hr_prod, mul_one]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) hmul
  have hcos_one : Real.cos S = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp_one
    have hre := congrArg Complex.re hexp_one
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one, sub_self, add_zero] at hre
    exact hre
  have hsin_half : Real.sin (S / 2) = 0 := by
    have h1 : Real.cos S = 1 - 2 * Real.sin (S / 2) ^ 2 := by
      have h2 : S = 2 * (S / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul]
      have hsq := Real.sin_sq_add_cos_sq (S / 2)
      linarith
    have hsq0 : Real.sin (S / 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq0
  have hhalf_lt : |S / 2| < Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  by_contra hSne
  have hhalf_ne : S / 2 ≠ 0 := div_ne_zero hSne two_ne_zero
  rcases lt_or_gt_of_ne hhalf_ne with hneg | hpos
  · have hp : 0 < -(S / 2) := by linarith
    have hlt : -(S / 2) < Real.pi := (abs_lt.mp hhalf_lt).1 |> fun h => by linarith
    have hsp := Real.sin_pos_of_pos_of_lt_pi hp hlt
    rw [Real.sin_neg, hsin_half, neg_zero] at hsp
    exact lt_irrefl 0 hsp
  · have hlt : S / 2 < Real.pi := (abs_lt.mp hhalf_lt).2
    have hsp := Real.sin_pos_of_pos_of_lt_pi hpos hlt
    rw [hsin_half] at hsp
    exact lt_irrefl 0 hsp

/-- **Discrete Grid-Plaquette Winding-Number Root Theorem**:
if `f : ℂ → ℂ` is continuous and on some circle `|z| = R` (`R > 0`) aligns in the open right
half-plane with `e^{i m θ}` for a nonzero integer `m ≠ 0`, then `f` has a zero in `ℂ`. -/
private theorem exists_orthog_single_fin3 (u : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ star v ⬝ᵥ u = 0 := by
  by_cases h01 : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
    simp [dotProduct, Fin.sum_univ_three, h01.1]
  · refine ⟨![-star (u 1), star (u 0), 0], ?_, ?_⟩
    · intro h
      apply h01
      have h1 : u 1 = 0 := star_eq_zero.mp (neg_eq_zero.mp (congrFun h 0))
      have h0 : u 0 = 0 := star_eq_zero.mp (congrFun h 1)
      exact ⟨h0, h1⟩
    · simp [dotProduct, Fin.sum_univ_three]
      ring

private theorem exists_orthog_fin3_of_two (u₁ u₂ : Fin 3 → ℂ) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ star v ⬝ᵥ u₁ = 0 ∧ star v ⬝ᵥ u₂ = 0 := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  let c : Fin 3 → ℂ :=
    ![star (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1),
      star (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2),
      star (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0)]
  by_cases hc : c ≠ 0
  · refine ⟨c, hc, ?_, ?_⟩
    · simp [c, dotProduct, Fin.sum_univ_three]
      ring
    · simp [c, dotProduct, Fin.sum_univ_three]
      ring
  · have hc0 : c = 0 := not_not.mp hc
    have hm0 : u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1 = 0 := star_eq_zero.mp (congrFun hc0 0)
    have hm1 : u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2 = 0 := star_eq_zero.mp (congrFun hc0 1)
    have hm2 : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := star_eq_zero.mp (congrFun hc0 2)
    by_cases hu₁ : u₁ = 0
    · obtain ⟨v, hv_ne, hv₂⟩ := exists_orthog_single_fin3 u₂
      refine ⟨v, hv_ne, ?_, hv₂⟩
      rw [hu₁, dotProduct_zero]
    · obtain ⟨v, hv_ne, hv₁⟩ := exists_orthog_single_fin3 u₁
      refine ⟨v, hv_ne, hv₁, ?_⟩
      have hex : ∃ k : Fin 3, u₁ k ≠ 0 := by
        by_contra hall; apply hu₁; ext k; by_contra hk; exact hall ⟨k, hk⟩
      rcases hex with ⟨k, hk⟩
      have hmul : u₁ k * (star v ⬝ᵥ u₂) = 0 := by
        have hv₁_exp : star (v 0) * u₁ 0 + star (v 1) * u₁ 1 + star (v 2) * u₁ 2 = 0 := by
          simpa [dotProduct, Fin.sum_univ_three] using hv₁
        simp only [dotProduct, Fin.sum_univ_three]
        rcases hfin3 k with rfl | rfl | rfl
        · linear_combination u₂ 0 * hv₁_exp + star (v 1) * hm2 - star (v 2) * hm1
        · linear_combination u₂ 1 * hv₁_exp - star (v 0) * hm2 + star (v 2) * hm0
        · linear_combination u₂ 2 * hv₁_exp + star (v 0) * hm1 - star (v 1) * hm0
      exact (mul_eq_zero.mp hmul).resolve_left hk

private theorem exists_zero_of_winding_asymptotic
    {f : ℂ → ℂ} (hf : Continuous f) {R : ℝ} (hR : 0 < R) {m : ℤ} (hm : m ≠ 0)
    (halign : ∀ θ : ℝ,
      0 < (star (Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I)) *
        f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) :
    ∃ z : ℂ, f z = 0 := by
  by_contra hno
  have hne : ∀ z : ℂ, f z ≠ 0 := fun z hz => hno ⟨z, hz⟩
  let g : ℝ × ℝ → ℂ := fun p => f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hg_cont : Continuous g := by
    refine hf.comp (Continuous.mul ?_ ?_)
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact Complex.continuous_exp.comp
        (Continuous.mul (Complex.continuous_ofReal.comp continuous_snd) continuous_const)
  let K : Set (ℝ × ℝ) := Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(0, 0), ⟨Set.left_mem_Icc.mpr (le_of_lt hR), Set.left_mem_Icc.mpr (by positivity)⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_norm.comp hg_cont).continuousOn
  let μ : ℝ := ‖g p₀‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr (hne _)
  have hμ_le : ∀ p ∈ K, μ ≤ ‖g p‖ := fun p hp => hp₀_min hp
  obtain ⟨δ, hδ_pos, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn) (μ / 2) (half_pos hμ_pos)
  have hstep_re : ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → 0 < (star (g p) * g q).re := by
    intro p hp q hq hdist
    have hd : ‖g q - g p‖ < μ / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hδ_uc p hp q hq hdist
    have hgp_ge : μ ≤ ‖g p‖ := hμ_le p hp
    have hsplit : star (g p) * g q = star (g p) * g p + star (g p) * (g q - g p) := by ring
    have h1 : (star (g p) * g p).re = ‖g p‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have h2 : |(star (g p) * (g q - g p)).re| ≤ ‖g p‖ * (μ / 2) := by
      calc
        |(star (g p) * (g q - g p)).re| ≤ ‖star (g p) * (g q - g p)‖ := Complex.abs_re_le_norm _
        _ = ‖g p‖ * ‖g q - g p‖ := by rw [norm_mul, norm_star]
        _ ≤ ‖g p‖ * (μ / 2) :=
          mul_le_mul_of_nonneg_left (le_of_lt hd) (norm_nonneg _)
    have h2' := (abs_le.mp h2).1
    rw [hsplit, Complex.add_re, h1]
    nlinarith
  let B_max : ℝ :=
    max (R / δ) (max ((2 * Real.pi) / δ) ((|(m : ℝ)| * (2 * Real.pi)) / (Real.pi / 3)))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 B_max)
  have hN_pos : 0 < N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left 1 B_max) hN_gt
    exact_mod_cast lt_trans zero_lt_one h1
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hB_lt : B_max < (N : ℝ) := lt_of_le_of_lt (le_max_right 1 B_max) hN_gt
  have hR_step : R / (N : ℝ) < δ := by
    have h1 : R / δ < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB_lt
    exact (div_lt_iff₀ hN_pos_r).mpr ((div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith)
  have hθ_step : (2 * Real.pi) / (N : ℝ) < δ := by
    have h1 : (2 * Real.pi) / δ < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hB_lt
    exact (div_lt_iff₀ hN_pos_r).mpr ((div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith)
  have hm_step : |(m : ℝ)| * ((2 * Real.pi) / (N : ℝ)) < Real.pi / 3 := by
    have hpi3 : (0 : ℝ) < Real.pi / 3 := by linarith [Real.pi_pos]
    have h1 : (|(m : ℝ)| * (2 * Real.pi)) / (Real.pi / 3) < (N : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hB_lt
    have h2 : |(m : ℝ)| * (2 * Real.pi) < (N : ℝ) * (Real.pi / 3) :=
      (div_lt_iff₀ hpi3).mp h1
    rw [mul_comm (N : ℝ)] at h2
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hN_pos_r).mpr h2
  let rg : ℕ → ℝ := fun i => R * (i : ℝ) / (N : ℝ)
  let θg : ℕ → ℝ := fun j => (2 * Real.pi) * (j : ℝ) / (N : ℝ)
  have hmem_grid : ∀ {i j : ℕ}, i ≤ N → j ≤ N → (rg i, θg j) ∈ K := by
    intro i j hi hj
    have hi_r : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
    have hj_r : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
    refine ⟨⟨by dsimp [rg]; positivity, ?_⟩, ⟨by dsimp [θg]; positivity, ?_⟩⟩
    · dsimp [rg]
      rw [div_le_iff₀ hN_pos_r]
      nlinarith
    · dsimp [θg]
      rw [div_le_iff₀ hN_pos_r]
      nlinarith [Real.pi_pos]
  have hdist_h : ∀ i j : ℕ, dist (rg i, θg j) (rg i, θg (j + 1)) < δ := by
    intro i j
    rw [Prod.dist_eq, dist_self, max_eq_right_iff.mpr (dist_nonneg)]
    have hdiff : θg (j + 1) - θg j = (2 * Real.pi) / (N : ℝ) := by
      dsimp [θg]; push_cast; ring
    rw [Real.dist_eq, ← neg_sub, abs_neg, hdiff,
      abs_of_pos (div_pos (by linarith [Real.pi_pos]) hN_pos_r)]
    exact hθ_step
  have hdist_v : ∀ i j : ℕ, dist (rg i, θg j) (rg (i + 1), θg j) < δ := by
    intro i j
    rw [Prod.dist_eq, dist_self, max_eq_left_iff.mpr (dist_nonneg)]
    have hdiff : rg (i + 1) - rg i = R / (N : ℝ) := by
      dsimp [rg]; push_cast; ring
    rw [Real.dist_eq, ← neg_sub, abs_neg, hdiff, abs_of_pos (div_pos hR hN_pos_r)]
    exact hR_step
  have hg_per : ∀ i : ℕ, g (rg i, θg N) = g (rg i, θg 0) := by
    intro i
    dsimp [g, θg]
    have hN1 : (2 * Real.pi) * (N : ℝ) / (N : ℝ) = 2 * Real.pi :=
      mul_div_cancel_right₀ _ (ne_of_gt hN_pos_r)
    have h0 : (2 * Real.pi) * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    rw [hN1, h0]
    congr 2
    have hexp2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast
      exact Complex.exp_two_pi_mul_I
    rw [hexp2pi, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  let rowSum : ℕ → ℝ := fun i =>
    ∑ j ∈ Finset.range N, rArg (star (g (rg i, θg j)) * g (rg i, θg (j + 1)))
  have hrow_step : ∀ {i : ℕ}, i < N → rowSum (i + 1) = rowSum i := by
    intro i hi
    let vert : ℕ → ℝ := fun j => rArg (star (g (rg i, θg j)) * g (rg (i + 1), θg j))
    have hcell : ∀ j ∈ Finset.range N,
        rArg (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1))) -
          rArg (star (g (rg i, θg j)) * g (rg i, θg (j + 1))) =
        vert (j + 1) - vert j := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hp00 := hmem_grid (Nat.le_of_lt hi) (Nat.le_of_lt hj_lt)
      have hp01 := hmem_grid (Nat.le_of_lt hi) hj_lt
      have hp10 := hmem_grid hi (Nat.le_of_lt hj_lt)
      have hp11 := hmem_grid hi hj_lt
      have he0 : 0 < (star (g (rg i, θg j)) * g (rg i, θg (j + 1))).re :=
        hstep_re _ hp00 _ hp01 (hdist_h i j)
      have he1 : 0 < (star (g (rg i, θg (j + 1))) * g (rg (i + 1), θg (j + 1))).re :=
        hstep_re _ hp01 _ hp11 (hdist_v i (j + 1))
      have he2_rev : 0 < (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1))).re :=
        hstep_re _ hp10 _ hp11 (hdist_h (i + 1) j)
      have he2 : 0 < (star (g (rg (i + 1), θg (j + 1))) * g (rg (i + 1), θg j)).re := by
        have hst : star (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1))) =
            star (g (rg (i + 1), θg (j + 1))) * g (rg (i + 1), θg j) := by
          simp [mul_comm]
        rw [← hst]; simpa using he2_rev
      have he3_rev : 0 < (star (g (rg i, θg j)) * g (rg (i + 1), θg j)).re :=
        hstep_re _ hp00 _ hp10 (hdist_v i j)
      have he3 : 0 < (star (g (rg (i + 1), θg j)) * g (rg i, θg j)).re := by
        have hst : star (star (g (rg i, θg j)) * g (rg (i + 1), θg j)) =
            star (g (rg (i + 1), θg j)) * g (rg i, θg j) := by
          simp [mul_comm]
        rw [← hst]; simpa using he3_rev
      have hplaq := rArg_plaquette_eq_zero he0 he1 he2 he3
      have hr1 : rArg (star (g (rg i, θg (j + 1))) * g (rg (i + 1), θg (j + 1))) =
          vert (j + 1) := rfl
      have hr2 : rArg (star (g (rg (i + 1), θg (j + 1))) * g (rg (i + 1), θg j)) =
          -rArg (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1))) := by
        have hst : star (g (rg (i + 1), θg (j + 1))) * g (rg (i + 1), θg j) =
            star (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1))) := by
          simp [mul_comm]
        rw [hst, rArg_star]
      have hr3 : rArg (star (g (rg (i + 1), θg j)) * g (rg i, θg j)) = -vert j := by
        have hst : star (g (rg (i + 1), θg j)) * g (rg i, θg j) =
            star (star (g (rg i, θg j)) * g (rg (i + 1), θg j)) := by
          simp [mul_comm]
        rw [hst, rArg_star]
      rw [hr1, hr2, hr3] at hplaq
      linarith
    have hdiff : rowSum (i + 1) - rowSum i = vert N - vert 0 := by
      change (∑ j ∈ Finset.range N,
          rArg (star (g (rg (i + 1), θg j)) * g (rg (i + 1), θg (j + 1)))) -
        (∑ j ∈ Finset.range N,
          rArg (star (g (rg i, θg j)) * g (rg i, θg (j + 1)))) = vert N - vert 0
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hcell, Finset.sum_range_sub]
    have hvert_per : vert N = vert 0 := by
      change rArg (star (g (rg i, θg N)) * g (rg (i + 1), θg N)) =
        rArg (star (g (rg i, θg 0)) * g (rg (i + 1), θg 0))
      rw [hg_per i, hg_per (i + 1)]
    linarith
  have hrow_all : ∀ k : ℕ, k ≤ N → rowSum k = rowSum 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [hrow_step (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk)]
  have hrow0 : rowSum 0 = 0 := by
    change ∑ j ∈ Finset.range N,
      rArg (star (g (rg 0, θg j)) * g (rg 0, θg (j + 1))) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have hg0 : ∀ t : ℕ, g (rg 0, θg t) = f 0 := fun t => by simp [g, rg]
    rw [hg0 j, hg0 (j + 1)]
    apply rArg_of_im_zero
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
  have hrowN : rowSum N = (m : ℝ) * (2 * Real.pi) := by
    let u : ℕ → ℂ := fun j => Complex.exp ((m : ℂ) * (θg j : ℂ) * Complex.I)
    have hrgN : rg N = R := by
      dsimp [rg]; exact mul_div_cancel_right₀ R (ne_of_gt hN_pos_r)
    let ang : ℝ := (m : ℝ) * ((2 * Real.pi) / (N : ℝ))
    have hang_abs : |ang| < Real.pi / 2 := by
      have h1 : |ang| = |(m : ℝ)| * ((2 * Real.pi) / (N : ℝ)) := by
        dsimp [ang]
        rw [abs_mul, abs_of_pos (div_pos (by linarith [Real.pi_pos]) hN_pos_r)]
      linarith [hm_step, Real.pi_pos]
    have hu_step : ∀ j : ℕ, star (u j) * u (j + 1) = Complex.exp ((ang : ℂ) * Complex.I) := by
      intro j
      have hst : star (u j) = Complex.exp (-((m : ℂ) * (θg j : ℂ) * Complex.I)) := by
        change (starRingEnd ℂ) (Complex.exp ((m : ℂ) * (θg j : ℂ) * Complex.I)) = _
        rw [← Complex.exp_conj]
        congr 1
        simp [Complex.conj_ofReal]
      rw [hst]
      change Complex.exp (-((m : ℂ) * (θg j : ℂ) * Complex.I)) *
        Complex.exp ((m : ℂ) * (θg (j + 1) : ℂ) * Complex.I) = _
      rw [← Complex.exp_add]
      congr 1
      have hθd : (θg (j + 1) : ℂ) - (θg j : ℂ) = (((2 * Real.pi) / (N : ℝ) : ℝ) : ℂ) := by
        have hr : θg (j + 1) - θg j = (2 * Real.pi) / (N : ℝ) := by
          dsimp [θg]; push_cast; ring
        exact_mod_cast hr
      dsimp [ang]
      push_cast
      have hm_cast : ((m : ℤ) : ℂ) = (((m : ℤ) : ℝ) : ℂ) := by norm_cast
      calc
        -((m : ℂ) * (θg j : ℂ) * Complex.I) + (m : ℂ) * (θg (j + 1) : ℂ) * Complex.I
            = (m : ℂ) * ((θg (j + 1) : ℂ) - (θg j : ℂ)) * Complex.I := by ring
        _ = _ := by rw [hθd, hm_cast]; push_cast; ring
    have hexp_ang : Complex.exp ((ang : ℂ) * Complex.I) =
        (Real.cos ang : ℂ) + (Real.sin ang : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hu_re : 0 < (Complex.exp ((ang : ℂ) * Complex.I)).re := by
      rw [hexp_ang]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hang_abs).1, (abs_lt.mp hang_abs).2⟩
    have hu_rArg : rArg (Complex.exp ((ang : ℂ) * Complex.I)) = ang := by
      rw [hexp_ang]
      dsimp [rArg]
      simp only [Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add]
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.arctan_tan (abs_lt.mp hang_abs).1 (abs_lt.mp hang_abs).2
    let bnd : ℕ → ℝ := fun j => rArg (star (u j) * g (rg N, θg j))
    have htop_cell : ∀ j ∈ Finset.range N,
        rArg (star (g (rg N, θg j)) * g (rg N, θg (j + 1))) =
          ang + (bnd (j + 1) - bnd j) := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have he0 : 0 < (star (u j) * u (j + 1)).re := by rw [hu_step j]; exact hu_re
      have he1 : 0 < (star (u (j + 1)) * g (rg N, θg (j + 1))).re := by
        change 0 < (star (Complex.exp ((m : ℂ) * (θg (j + 1) : ℂ) * Complex.I)) *
          f ((rg N : ℂ) * Complex.exp ((θg (j + 1) : ℂ) * Complex.I))).re
        rw [hrgN]; exact halign (θg (j + 1))
      have he2_rev : 0 < (star (g (rg N, θg j)) * g (rg N, θg (j + 1))).re :=
        hstep_re _ (hmem_grid (le_refl N) (Nat.le_of_lt hj_lt))
          _ (hmem_grid (le_refl N) hj_lt) (hdist_h N j)
      have he2 : 0 < (star (g (rg N, θg (j + 1))) * g (rg N, θg j)).re := by
        have hst : star (star (g (rg N, θg j)) * g (rg N, θg (j + 1))) =
            star (g (rg N, θg (j + 1))) * g (rg N, θg j) := by simp [mul_comm]
        rw [← hst]; simpa using he2_rev
      have he3_rev : 0 < (star (u j) * g (rg N, θg j)).re := by
        change 0 < (star (Complex.exp ((m : ℂ) * (θg j : ℂ) * Complex.I)) *
          f ((rg N : ℂ) * Complex.exp ((θg j : ℂ) * Complex.I))).re
        rw [hrgN]; exact halign (θg j)
      have he3 : 0 < (star (g (rg N, θg j)) * u j).re := by
        have hst : star (star (u j) * g (rg N, θg j)) = star (g (rg N, θg j)) * u j := by
          simp [mul_comm]
        rw [← hst]; simpa using he3_rev
      have hplaq := rArg_plaquette_eq_zero he0 he1 he2 he3
      have hr0 : rArg (star (u j) * u (j + 1)) = ang := by rw [hu_step j, hu_rArg]
      have hr1 : rArg (star (u (j + 1)) * g (rg N, θg (j + 1))) = bnd (j + 1) := rfl
      have hr2 : rArg (star (g (rg N, θg (j + 1))) * g (rg N, θg j)) =
          -rArg (star (g (rg N, θg j)) * g (rg N, θg (j + 1))) := by
        have hst : star (g (rg N, θg (j + 1))) * g (rg N, θg j) =
            star (star (g (rg N, θg j)) * g (rg N, θg (j + 1))) := by simp [mul_comm]
        rw [hst, rArg_star]
      have hr3 : rArg (star (g (rg N, θg j)) * u j) = -bnd j := by
        have hst : star (g (rg N, θg j)) * u j = star (star (u j) * g (rg N, θg j)) := by
          simp [mul_comm]
        rw [hst, rArg_star]
      rw [hr0, hr1, hr2, hr3] at hplaq
      linarith
    have hu_per : u N = u 0 := by
      dsimp [u, θg]
      have hN1 : (2 * Real.pi) * (N : ℝ) / (N : ℝ) = 2 * Real.pi :=
        mul_div_cancel_right₀ _ (ne_of_gt hN_pos_r)
      have h0 : (2 * Real.pi) * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
      rw [hN1, h0, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
      push_cast
      have hmul : (m : ℂ) * (2 * ↑Real.pi) * Complex.I = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    have hbnd_per : bnd N = bnd 0 := by
      change rArg (star (u N) * g (rg N, θg N)) = rArg (star (u 0) * g (rg N, θg 0))
      rw [hu_per, hg_per N]
    change ∑ j ∈ Finset.range N,
      rArg (star (g (rg N, θg j)) * g (rg N, θg (j + 1))) = (m : ℝ) * (2 * Real.pi)
    rw [Finset.sum_congr rfl htop_cell, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub, hbnd_per, sub_self, add_zero]
    dsimp [ang]
    field_simp [ne_of_gt hN_pos_r]
  have heq : (m : ℝ) * (2 * Real.pi) = 0 := by
    rw [← hrowN, hrow_all N (le_refl N), hrow0]
  have hm_r : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  exact mul_ne_zero hm_r (by linarith [Real.pi_pos]) heq

/-- Every monic cubic polynomial `z³ + a₂ z² + a₁ z + a₀` over `ℂ` has a complex root (`m = 3`). -/
private theorem exists_root_cubic_complex (a₂ a₁ a₀ : ℂ) :
    ∃ z : ℂ, z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0 := by
  let R : ℝ := 1 + ‖a₂‖ + ‖a₁‖ + ‖a₀‖
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]; linarith [norm_nonneg a₂, norm_nonneg a₁, norm_nonneg a₀]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hf_cont : Continuous (fun z : ℂ => z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) := by fun_prop
  refine exists_zero_of_winding_asymptotic hf_cont hR_pos (by decide : (3 : ℤ) ≠ 0) (fun θ => ?_)
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let se : ℂ := star e
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hse_norm : ‖se‖ = 1 := by change ‖star e‖ = 1; rw [norm_star, he_norm]
  have he_st : se * e = 1 := by
    change (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp ((θ : ℂ) * Complex.I) = 1
    rw [← Complex.exp_conj]
    have hc : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
      simp [Complex.conj_ofReal]
    rw [hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hst3 : star (Complex.exp (((3 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = se ^ 3 := by
    have h3 : ((3 : ℤ) : ℂ) * (θ : ℂ) * Complex.I = ((3 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h3, Complex.exp_nat_mul]
    exact star_pow e 3
  let z : ℂ := (R : ℂ) * e
  let rem : ℂ := a₂ * ((R ^ 2 : ℝ) : ℂ) * se + a₁ * (R : ℂ) * se ^ 2 + a₀ * se ^ 3
  have hprod : star (Complex.exp (((3 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
      (z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀) =
      ((R ^ 3 : ℝ) : ℂ) + rem := by
    rw [hst3]
    change se ^ 3 * (((R : ℂ) * e) ^ 3 + a₂ * ((R : ℂ) * e) ^ 2 + a₁ * ((R : ℂ) * e) + a₀) =
      ((R ^ 3 : ℝ) : ℂ) +
        (a₂ * ((R ^ 2 : ℝ) : ℂ) * se + a₁ * (R : ℂ) * se ^ 2 + a₀ * se ^ 3)
    push_cast
    calc
      se ^ 3 * (((R : ℂ) * e) ^ 3 + a₂ * ((R : ℂ) * e) ^ 2 + a₁ * ((R : ℂ) * e) + a₀)
          = (R : ℂ) ^ 3 * (se * e) ^ 3 +
            a₂ * (R : ℂ) ^ 2 * (se * e) ^ 2 * se +
            a₁ * (R : ℂ) * (se * e) * se ^ 2 +
            a₀ * se ^ 3 := by ring
      _ = _ := by rw [he_st]; ring
  have hrem_norm : ‖rem‖ ≤ (R - 1) * R ^ 2 := by
    have hR_n : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    have hR2_n : ‖((R ^ 2 : ℝ) : ℂ)‖ = R ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n1 : ‖a₂ * ((R ^ 2 : ℝ) : ℂ) * se‖ = ‖a₂‖ * R ^ 2 := by
      rw [norm_mul, norm_mul, hR2_n, hse_norm, mul_one]
    have n2 : ‖a₁ * (R : ℂ) * se ^ 2‖ = ‖a₁‖ * R := by
      rw [norm_mul, norm_mul, hR_n, norm_pow, hse_norm, one_pow, mul_one]
    have n3 : ‖a₀ * se ^ 3‖ = ‖a₀‖ := by
      rw [norm_mul, norm_pow, hse_norm, one_pow, mul_one]
    have t1 : ‖rem‖ ≤ ‖a₂ * ((R ^ 2 : ℝ) : ℂ) * se + a₁ * (R : ℂ) * se ^ 2‖ +
        ‖a₀ * se ^ 3‖ := norm_add_le _ _
    have t2 := norm_add_le (a₂ * ((R ^ 2 : ℝ) : ℂ) * se) (a₁ * (R : ℂ) * se ^ 2)
    have htri : ‖rem‖ ≤ ‖a₂‖ * R ^ 2 + ‖a₁‖ * R + ‖a₀‖ := by linarith
    have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
    have h1_le_R2 : 1 ≤ R ^ 2 := by nlinarith
    calc
      ‖rem‖ ≤ ‖a₂‖ * R ^ 2 + ‖a₁‖ * R + ‖a₀‖ := htri
      _ ≤ ‖a₂‖ * R ^ 2 + ‖a₁‖ * R ^ 2 + ‖a₀‖ * R ^ 2 := by
          nlinarith [norm_nonneg a₁, norm_nonneg a₀]
      _ = (R - 1) * R ^ 2 := by dsimp [R]; ring
  have hrem_re : -(R - 1) * R ^ 2 ≤ rem.re := by
    have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm rem) hrem_norm)).1
    linarith
  change 0 < (star (Complex.exp (((3 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
    (z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀)).re
  rw [hprod, Complex.add_re, Complex.ofReal_re]
  nlinarith

/-- Every mixed degree-`(2, 1)` polynomial `star z * (z² + p₁ z + p₀) + (q₂ z² + q₁ z + q₀)` over
`ℂ` has a complex root (`m = 1`). -/
private theorem exists_root_deg_two_one_complex (p₁ p₀ q₂ q₁ q₀ : ℂ) :
    ∃ z : ℂ, star z * (z ^ 2 + p₁ * z + p₀) + (q₂ * z ^ 2 + q₁ * z + q₀) = 0 := by
  let R : ℝ := 1 + ‖p₁‖ + ‖p₀‖ + ‖q₂‖ + ‖q₁‖ + ‖q₀‖
  have hR_ge1 : 1 ≤ R := by
    dsimp [R]
    linarith [norm_nonneg p₁, norm_nonneg p₀, norm_nonneg q₂, norm_nonneg q₁, norm_nonneg q₀]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  have hf_cont : Continuous (fun z : ℂ =>
      star z * (z ^ 2 + p₁ * z + p₀) + (q₂ * z ^ 2 + q₁ * z + q₀)) := by fun_prop
  refine exists_zero_of_winding_asymptotic hf_cont hR_pos (by decide : (1 : ℤ) ≠ 0) (fun θ => ?_)
  let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let se : ℂ := star e
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hse_norm : ‖se‖ = 1 := by change ‖star e‖ = 1; rw [norm_star, he_norm]
  have he_st : se * e = 1 := by
    change (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) *
      Complex.exp ((θ : ℂ) * Complex.I) = 1
    rw [← Complex.exp_conj]
    have hc : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
      simp [Complex.conj_ofReal]
    rw [hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hst1 : star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = se := by
    change star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = star e
    dsimp [e]; simp
  let z : ℂ := (R : ℂ) * e
  have hsz : star z = (R : ℂ) * se := by
    change star ((R : ℂ) * e) = (R : ℂ) * star e
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  let rem : ℂ := p₁ * ((R ^ 2 : ℝ) : ℂ) * se + p₀ * (R : ℂ) * se ^ 2 +
    q₂ * ((R ^ 2 : ℝ) : ℂ) * e + q₁ * (R : ℂ) + q₀ * se
  have hprod : star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
      (star z * (z ^ 2 + p₁ * z + p₀) + (q₂ * z ^ 2 + q₁ * z + q₀)) =
      ((R ^ 3 : ℝ) : ℂ) + rem := by
    rw [hst1, hsz]
    change se * ((R : ℂ) * se * (((R : ℂ) * e) ^ 2 + p₁ * ((R : ℂ) * e) + p₀) +
        (q₂ * ((R : ℂ) * e) ^ 2 + q₁ * ((R : ℂ) * e) + q₀)) =
      ((R ^ 3 : ℝ) : ℂ) + (p₁ * ((R ^ 2 : ℝ) : ℂ) * se + p₀ * (R : ℂ) * se ^ 2 +
        q₂ * ((R ^ 2 : ℝ) : ℂ) * e + q₁ * (R : ℂ) + q₀ * se)
    push_cast
    calc
      se * ((R : ℂ) * se * (((R : ℂ) * e) ^ 2 + p₁ * ((R : ℂ) * e) + p₀) +
          (q₂ * ((R : ℂ) * e) ^ 2 + q₁ * ((R : ℂ) * e) + q₀))
          = (R : ℂ) ^ 3 * (se * e) ^ 2 +
            p₁ * (R : ℂ) ^ 2 * (se * e) * se +
            p₀ * (R : ℂ) * se ^ 2 +
            q₂ * (R : ℂ) ^ 2 * (se * e) * e +
            q₁ * (R : ℂ) * (se * e) +
            q₀ * se := by ring
      _ = _ := by rw [he_st]; ring
  have hrem_norm : ‖rem‖ ≤ (R - 1) * R ^ 2 := by
    have hR_n : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos)]
    have hR2_n : ‖((R ^ 2 : ℝ) : ℂ)‖ = R ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have n1 : ‖p₁ * ((R ^ 2 : ℝ) : ℂ) * se‖ = ‖p₁‖ * R ^ 2 := by
      rw [norm_mul, norm_mul, hR2_n, hse_norm, mul_one]
    have n2 : ‖p₀ * (R : ℂ) * se ^ 2‖ = ‖p₀‖ * R := by
      rw [norm_mul, norm_mul, hR_n, norm_pow, hse_norm, one_pow, mul_one]
    have n3 : ‖q₂ * ((R ^ 2 : ℝ) : ℂ) * e‖ = ‖q₂‖ * R ^ 2 := by
      rw [norm_mul, norm_mul, hR2_n, he_norm, mul_one]
    have n4 : ‖q₁ * (R : ℂ)‖ = ‖q₁‖ * R := by rw [norm_mul, hR_n]
    have n5 : ‖q₀ * se‖ = ‖q₀‖ := by rw [norm_mul, hse_norm, mul_one]
    have t1 : ‖rem‖ ≤ ‖p₁ * ((R ^ 2 : ℝ) : ℂ) * se + p₀ * (R : ℂ) * se ^ 2 +
        q₂ * ((R ^ 2 : ℝ) : ℂ) * e + q₁ * (R : ℂ)‖ + ‖q₀ * se‖ := norm_add_le _ _
    have t2 := norm_add_le (p₁ * ((R ^ 2 : ℝ) : ℂ) * se + p₀ * (R : ℂ) * se ^ 2 +
      q₂ * ((R ^ 2 : ℝ) : ℂ) * e) (q₁ * (R : ℂ))
    have t3 := norm_add_le (p₁ * ((R ^ 2 : ℝ) : ℂ) * se + p₀ * (R : ℂ) * se ^ 2)
      (q₂ * ((R ^ 2 : ℝ) : ℂ) * e)
    have t4 := norm_add_le (p₁ * ((R ^ 2 : ℝ) : ℂ) * se) (p₀ * (R : ℂ) * se ^ 2)
    have htri : ‖rem‖ ≤ ‖p₁‖ * R ^ 2 + ‖p₀‖ * R + ‖q₂‖ * R ^ 2 + ‖q₁‖ * R + ‖q₀‖ := by linarith
    have hR_le_R2 : R ≤ R ^ 2 := by
      calc R = R * 1 := (mul_one R).symm
        _ ≤ R * R := mul_le_mul_of_nonneg_left hR_ge1 (le_of_lt hR_pos)
        _ = R ^ 2 := (sq R).symm
    have h1_le_R2 : 1 ≤ R ^ 2 := le_trans hR_ge1 hR_le_R2
    have hm1 : ‖p₀‖ * R ≤ ‖p₀‖ * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_R2 (norm_nonneg p₀)
    have hm2 : ‖q₁‖ * R ≤ ‖q₁‖ * R ^ 2 := mul_le_mul_of_nonneg_left hR_le_R2 (norm_nonneg q₁)
    have hm3 : ‖q₀‖ ≤ ‖q₀‖ * R ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left h1_le_R2 (norm_nonneg q₀)
    have hsum_R : (‖p₁‖ + ‖p₀‖ + ‖q₂‖ + ‖q₁‖ + ‖q₀‖) * R ^ 2 = (R - 1) * R ^ 2 := by
      dsimp [R]; ring
    linarith
  have hrem_re : -(R - 1) * R ^ 2 ≤ rem.re := by
    have h := (abs_le.mp (le_trans (Complex.abs_re_le_norm rem) hrem_norm)).1
    linarith
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  have hid : R ^ 3 - (R - 1) * R ^ 2 = R ^ 2 := by ring
  change 0 < (star (Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
    (star z * (z ^ 2 + p₁ * z + p₀) + (q₂ * z ^ 2 + q₁ * z + q₀))).re
  rw [hprod, Complex.add_re, Complex.ofReal_re]
  linarith

/-! ### Section 2: Segre cubic (`dim ker ≥ 3`), Gram–Schmidt kernel trichotomy, and biranks `≠ (4, 4)` -/

private theorem dotProduct_self_ne_zero_of_ne_zero {α : Type*} [Fintype α]
    {v : α → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ v ≠ 0 := by
  obtain ⟨a₀, ha₀⟩ : ∃ a : α, v a ≠ 0 := by
    by_contra h; apply hv; ext a; by_contra ha; exact h ⟨a, ha⟩
  intro h0
  have hre := congrArg Complex.re h0
  simp only [dotProduct, Pi.star_apply, Complex.zero_re, Complex.re_sum] at hre
  have hsum : (∑ a : α, (star (v a) * v a).re) = ∑ a : α, Complex.normSq (v a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  rw [hsum] at hre
  have ha_zero := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Complex.normSq_nonneg _).mp hre
    a₀ (Finset.mem_univ a₀)
  exact ha₀ (Complex.normSq_eq_zero.mp ha_zero)

/-- Any `3 × 3` complex matrix `A` with `A.det = 0` has a nonzero kernel vector `c ≠ 0` with
`A.mulVec c = 0`. -/
private theorem exists_ker_fin3_of_det_zero {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hdet : A.det = 0) :
    ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ A.mulVec c = 0 := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  let v₀₁ : Fin 3 → ℂ :=
    ![A 0 1 * A 1 2 - A 0 2 * A 1 1,
      A 0 2 * A 1 0 - A 0 0 * A 1 2,
      A 0 0 * A 1 1 - A 0 1 * A 1 0]
  by_cases hv : v₀₁ ≠ 0
  · refine ⟨v₀₁, hv, ?_⟩
    have hdet3 : A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
        A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
        A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) = 0 := by
      rw [Matrix.det_fin_three] at hdet
      linear_combination hdet
    ext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
    rcases hfin3 i with rfl | rfl | rfl
    · dsimp [v₀₁]; ring
    · dsimp [v₀₁]; ring
    · dsimp [v₀₁]; linear_combination hdet3
  · have hv0 : v₀₁ = 0 := not_not.mp hv
    have hm0 : A 0 1 * A 1 2 - A 0 2 * A 1 1 = 0 := congrFun hv0 0
    have hm1 : A 0 2 * A 1 0 - A 0 0 * A 1 2 = 0 := congrFun hv0 1
    have hm2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := congrFun hv0 2
    by_cases hr0 : ∀ j : Fin 3, A 0 j = 0
    · obtain ⟨c, hc_ne, hc1, hc2⟩ :=
        exists_orthog_fin3_of_two (fun j => star (A 1 j)) (fun j => star (A 2 j))
      refine ⟨c, hc_ne, ?_⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
      rcases hfin3 i with rfl | rfl | rfl
      · simp [hr0 0, hr0 1, hr0 2]
      · have h := congrArg star hc1
        simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
          star_star, star_zero] at h
        linear_combination h
      · have h := congrArg star hc2
        simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
          star_star, star_zero] at h
        linear_combination h
    · push Not at hr0
      rcases hr0 with ⟨k, hk⟩
      obtain ⟨c, hc_ne, hc0, hc2⟩ :=
        exists_orthog_fin3_of_two (fun j => star (A 0 j)) (fun j => star (A 2 j))
      have heq0 : A 0 0 * c 0 + A 0 1 * c 1 + A 0 2 * c 2 = 0 := by
        have h := congrArg star hc0
        simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
          star_star, star_zero] at h
        linear_combination h
      have heq2 : A 2 0 * c 0 + A 2 1 * c 1 + A 2 2 * c 2 = 0 := by
        have h := congrArg star hc2
        simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
          star_star, star_zero] at h
        linear_combination h
      have hmul1 : A 0 k * (A 1 0 * c 0 + A 1 1 * c 1 + A 1 2 * c 2) = 0 := by
        rcases hfin3 k with rfl | rfl | rfl
        · linear_combination A 1 0 * heq0 + c 1 * hm2 - c 2 * hm1
        · linear_combination A 1 1 * heq0 - c 0 * hm2 + c 2 * hm0
        · linear_combination A 1 2 * heq0 + c 0 * hm1 - c 1 * hm0
      have heq1 : A 1 0 * c 0 + A 1 1 * c 1 + A 1 2 * c 2 = 0 :=
        (mul_eq_zero.mp hmul1).resolve_left hk
      refine ⟨c, hc_ne, ?_⟩
      ext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply]
      rcases hfin3 i with rfl | rfl | rfl
      · exact heq0
      · exact heq1
      · exact heq2

/-- **Segre Product Vector in Any `3`-Dimensional Subspace of `ℂ² ⊗ ℂ³`**:
given three pairwise-orthogonal nonzero vectors `φ₀, φ₁, φ₂ : Fin 2 × Fin 3 → ℂ`, their complex
span contains a nonzero product vector `vecTensor u w` (`u ≠ 0`, `w ≠ 0`). -/
private theorem exists_product_of_three_orthog_twoByThree
    {φ₀ φ₁ φ₂ : Fin 2 × Fin 3 → ℂ}
    (hφ₀ : φ₀ ≠ 0) (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ ≠ 0)
    (h01 : star φ₀ ⬝ᵥ φ₁ = 0) (h02 : star φ₀ ⬝ᵥ φ₂ = 0) (h12 : star φ₁ ⬝ᵥ φ₂ = 0) :
    ∃ (c₀ c₁ c₂ : ℂ) (u : Fin 2 → ℂ) (w : Fin 3 → ℂ),
      u ≠ 0 ∧ w ≠ 0 ∧ c₀ • φ₀ + c₁ • φ₁ + c₂ • φ₂ = vecTensor u w := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  let Φ : Fin 3 → Fin 2 × Fin 3 → ℂ := ![φ₀, φ₁, φ₂]
  let M : ℂ → ℂ → Matrix (Fin 3) (Fin 3) ℂ := fun s₀ s₁ =>
    Matrix.of fun j k => s₀ * Φ k (1, j) - s₁ * Φ k (0, j)
  have hcomb_ne : ∀ c : Fin 3 → ℂ, c ≠ 0 → c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂ ≠ 0 := by
    intro c hc hzero
    have h10 : star φ₁ ⬝ᵥ φ₀ = 0 := by
      have h := congrArg star h01
      simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
        mul_comm] using h
    have h20 : star φ₂ ⬝ᵥ φ₀ = 0 := by
      have h := congrArg star h02
      simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
        mul_comm] using h
    have h21 : star φ₂ ⬝ᵥ φ₁ = 0 := by
      have h := congrArg star h12
      simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
        mul_comm] using h
    have hc0 : c 0 = 0 := by
      have hd : star φ₀ ⬝ᵥ (c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂) = 0 := by
        rw [hzero, dotProduct_zero]
      simp only [dotProduct_add, dotProduct_smul, h01, h02, smul_eq_mul, mul_zero, add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right (dotProduct_self_ne_zero_of_ne_zero hφ₀)
    have hc1 : c 1 = 0 := by
      have hd : star φ₁ ⬝ᵥ (c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂) = 0 := by
        rw [hzero, dotProduct_zero]
      simp only [dotProduct_add, dotProduct_smul, h10, h12, smul_eq_mul, mul_zero, zero_add,
        add_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right (dotProduct_self_ne_zero_of_ne_zero hφ₁)
    have hc2 : c 2 = 0 := by
      have hd : star φ₂ ⬝ᵥ (c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂) = 0 := by
        rw [hzero, dotProduct_zero]
      simp only [dotProduct_add, dotProduct_smul, h20, h21, smul_eq_mul, mul_zero, zero_add] at hd
      exact (mul_eq_zero.mp hd).resolve_right (dotProduct_self_ne_zero_of_ne_zero hφ₂)
    apply hc; ext k; rcases hfin3 k with rfl | rfl | rfl <;> assumption
  by_cases hd3 : (M 0 1).det = 0
  · obtain ⟨c, hc_ne, hMc⟩ := exists_ker_fin3_of_det_zero hd3
    let φ : Fin 2 × Fin 3 → ℂ := c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂
    have hφ_ne : φ ≠ 0 := hcomb_ne c hc_ne
    have hrow0 : ∀ j : Fin 3, φ (0, j) = 0 := by
      intro j
      have hj := congrFun hMc j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hj
      dsimp [M, Φ, φ] at hj ⊢
      linear_combination -hj
    let u : Fin 2 → ℂ := ![0, 1]
    let w : Fin 3 → ℂ := fun j => φ (1, j)
    have hu_ne : u ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have heq : φ = vecTensor u w := by
      ext ⟨i, j⟩
      rcases hfin2 i with rfl | rfl
      · change φ (0, j) = u 0 * w j
        rw [hrow0 j]; dsimp [u]; ring
      · change φ (1, j) = u 1 * w j
        dsimp [u, w]; ring
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hφ_ne
      ext ⟨i, j⟩
      have h1 : φ (i, j) = vecTensor u w (i, j) := congrFun heq (i, j)
      have h2 : w j = 0 := congrFun hw0 j
      change φ (i, j) = 0
      rw [h1, vecTensor_apply, h2, mul_zero]
    exact ⟨c 0, c 1, c 2, u, w, hu_ne, hw_ne, heq⟩
  · let d₃ : ℂ := (M 0 1).det
    let A : Fin 3 → Fin 3 → ℂ := fun j k => Φ k (0, j)
    let B : Fin 3 → Fin 3 → ℂ := fun j k => Φ k (1, j)
    let b₂ : ℂ :=
      (B 0 0 * A 1 1 * A 2 2 + A 0 0 * B 1 1 * A 2 2 + A 0 0 * A 1 1 * B 2 2) -
      (B 0 0 * A 1 2 * A 2 1 + A 0 0 * B 1 2 * A 2 1 + A 0 0 * A 1 2 * B 2 1) -
      (B 0 1 * A 1 0 * A 2 2 + A 0 1 * B 1 0 * A 2 2 + A 0 1 * A 1 0 * B 2 2) +
      (B 0 1 * A 1 2 * A 2 0 + A 0 1 * B 1 2 * A 2 0 + A 0 1 * A 1 2 * B 2 0) +
      (B 0 2 * A 1 0 * A 2 1 + A 0 2 * B 1 0 * A 2 1 + A 0 2 * A 1 0 * B 2 1) -
      (B 0 2 * A 1 1 * A 2 0 + A 0 2 * B 1 1 * A 2 0 + A 0 2 * A 1 1 * B 2 0)
    let b₁ : ℂ :=
      -(A 0 0 * B 1 1 * B 2 2 + B 0 0 * A 1 1 * B 2 2 + B 0 0 * B 1 1 * A 2 2) +
      (A 0 0 * B 1 2 * B 2 1 + B 0 0 * A 1 2 * B 2 1 + B 0 0 * B 1 2 * A 2 1) +
      (A 0 1 * B 1 0 * B 2 2 + B 0 1 * A 1 0 * B 2 2 + B 0 1 * B 1 0 * A 2 2) -
      (A 0 1 * B 1 2 * B 2 0 + B 0 1 * A 1 2 * B 2 0 + B 0 1 * B 1 2 * A 2 0) -
      (A 0 2 * B 1 0 * B 2 1 + B 0 2 * A 1 0 * B 2 1 + B 0 2 * B 1 0 * A 2 1) +
      (A 0 2 * B 1 1 * B 2 0 + B 0 2 * A 1 1 * B 2 0 + B 0 2 * B 1 1 * A 2 0)
    let b₀ : ℂ := (M 1 0).det
    have hpoly : ∀ z : ℂ, (M 1 z).det = d₃ * z ^ 3 + b₂ * z ^ 2 + b₁ * z + b₀ := by
      intro z
      dsimp [d₃, b₀, b₁, b₂, M, A, B]
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      ring
    obtain ⟨z, hz⟩ := exists_root_cubic_complex (d₃⁻¹ * b₂) (d₃⁻¹ * b₁) (d₃⁻¹ * b₀)
    have hdet_z : (M 1 z).det = 0 := by
      rw [hpoly z]
      have hmul : d₃ * (z ^ 3 + (d₃⁻¹ * b₂) * z ^ 2 + (d₃⁻¹ * b₁) * z + (d₃⁻¹ * b₀)) =
          d₃ * z ^ 3 + b₂ * z ^ 2 + b₁ * z + b₀ := by
        calc
          d₃ * (z ^ 3 + (d₃⁻¹ * b₂) * z ^ 2 + (d₃⁻¹ * b₁) * z + (d₃⁻¹ * b₀))
              = d₃ * z ^ 3 + (d₃ * d₃⁻¹) * b₂ * z ^ 2 +
                  (d₃ * d₃⁻¹) * b₁ * z + (d₃ * d₃⁻¹) * b₀ := by ring
          _ = _ := by rw [mul_inv_cancel₀ hd3]; ring
      rw [← hmul, hz, mul_zero]
    obtain ⟨c, hc_ne, hMc⟩ := exists_ker_fin3_of_det_zero hdet_z
    let φ : Fin 2 × Fin 3 → ℂ := c 0 • φ₀ + c 1 • φ₁ + c 2 • φ₂
    have hφ_ne : φ ≠ 0 := hcomb_ne c hc_ne
    have hrow1 : ∀ j : Fin 3, φ (1, j) = z * φ (0, j) := by
      intro j
      have hj := congrFun hMc j
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hj
      dsimp [M, Φ, φ] at hj ⊢
      linear_combination hj
    let u : Fin 2 → ℂ := ![1, z]
    let w : Fin 3 → ℂ := fun j => φ (0, j)
    have hu_ne : u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have heq : φ = vecTensor u w := by
      ext ⟨i, j⟩
      rcases hfin2 i with rfl | rfl
      · change φ (0, j) = u 0 * w j
        dsimp [u, w]; ring
      · change φ (1, j) = u 1 * w j
        rw [hrow1 j]; dsimp [u, w]
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hφ_ne
      ext ⟨i, j⟩
      have h1 : φ (i, j) = vecTensor u w (i, j) := congrFun heq (i, j)
      have h2 : w j = 0 := congrFun hw0 j
      change φ (i, j) = 0
      rw [h1, vecTensor_apply, h2, mul_zero]
    exact ⟨c 0, c 1, c 2, u, w, hu_ne, hw_ne, heq⟩

private theorem isSeparable_twoByThree_of_three_orthog_ker
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hPPT : IsPPT ρ)
    {φ₀ φ₁ φ₂ : Fin 2 × Fin 3 → ℂ}
    (hφ₀ : φ₀ ≠ 0) (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ ≠ 0)
    (h01 : star φ₀ ⬝ᵥ φ₁ = 0) (h02 : star φ₀ ⬝ᵥ φ₂ = 0) (h12 : star φ₁ ⬝ᵥ φ₂ = 0)
    (hker : (ρ.mulVec φ₀ = 0 ∧ ρ.mulVec φ₁ = 0 ∧ ρ.mulVec φ₂ = 0) ∨
      ((partialTransposeB ρ).mulVec φ₀ = 0 ∧ (partialTransposeB ρ).mulVec φ₁ = 0 ∧
        (partialTransposeB ρ).mulVec φ₂ = 0)) :
    IsSeparable ρ := by
  obtain ⟨c₀, c₁, c₂, u, w, hu, hw, hcomb⟩ :=
    exists_product_of_three_orthog_twoByThree hφ₀ hφ₁ hφ₂ h01 h02 h12
  rcases hker with ⟨hk₀, hk₁, hk₂⟩ | ⟨hk₀, hk₁, hk₂⟩
  · refine isSeparable_twoByThree_of_product_kernel hPPT hu hw (Or.inl ?_)
    rw [← hcomb]; simp [Matrix.mulVec_add, Matrix.mulVec_smul, hk₀, hk₁, hk₂]
  · refine isSeparable_twoByThree_of_product_kernel hPPT hu hw (Or.inr ?_)
    rw [← hcomb]; simp [Matrix.mulVec_add, Matrix.mulVec_smul, hk₀, hk₁, hk₂]

/-- **Gram–Schmidt Kernel Trichotomy (`dim ≤ 1` vs. `dim = 2` vs. `dim ≥ 3`)**:
for any complex square matrix `A`, either `ker A` is spanned by a single vector (covering
`dim ∈ {0, 1}`), or `ker A` has a `2`-element orthogonal basis `{φ₁, φ₂}`, or `ker A` contains
three pairwise-orthogonal nonzero vectors `{φ₀, φ₁, φ₂}`. -/
private theorem ker_gram_schmidt_trichotomy {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) :
    (∃ φ₁ : α → ℂ, ∀ z : α → ℂ, A.mulVec z = 0 → ∃ c₁ : ℂ, z = c₁ • φ₁) ∨
    (∃ φ₁ φ₂ : α → ℂ,
      φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ star φ₁ ⬝ᵥ φ₂ = 0 ∧
      A.mulVec φ₁ = 0 ∧ A.mulVec φ₂ = 0 ∧
      ∀ z : α → ℂ, A.mulVec z = 0 → ∃ c₁ c₂ : ℂ, z = c₁ • φ₁ + c₂ • φ₂) ∨
    (∃ φ₀ φ₁ φ₂ : α → ℂ,
      φ₀ ≠ 0 ∧ φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧
      star φ₀ ⬝ᵥ φ₁ = 0 ∧ star φ₀ ⬝ᵥ φ₂ = 0 ∧ star φ₁ ⬝ᵥ φ₂ = 0 ∧
      A.mulVec φ₀ = 0 ∧ A.mulVec φ₁ = 0 ∧ A.mulVec φ₂ = 0) := by
  by_cases h0 : ∀ z : α → ℂ, A.mulVec z = 0 → z = 0
  · exact Or.inl ⟨0, fun z hz => ⟨0, by rw [h0 z hz, zero_smul]⟩⟩
  · push Not at h0
    rcases h0 with ⟨φ₀, hk₀, hφ₀_ne⟩
    have hn₀ : star φ₀ ⬝ᵥ φ₀ ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hφ₀_ne
    let c₀ : (α → ℂ) → ℂ := fun z => (star φ₀ ⬝ᵥ z) * (star φ₀ ⬝ᵥ φ₀)⁻¹
    let proj₁ : (α → ℂ) → (α → ℂ) := fun z => z - c₀ z • φ₀
    have hproj₁_ker : ∀ z : α → ℂ, A.mulVec z = 0 → A.mulVec (proj₁ z) = 0 := by
      intro z hz
      dsimp [proj₁]
      rw [Matrix.mulVec_sub, hz, Matrix.mulVec_smul, hk₀, smul_zero, sub_zero]
    have hproj₁_orth : ∀ z : α → ℂ, star φ₀ ⬝ᵥ proj₁ z = 0 := by
      intro z
      dsimp [proj₁, c₀]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, inv_mul_cancel_right₀ hn₀, sub_self]
    by_cases h1 : ∀ z : α → ℂ, A.mulVec z = 0 → proj₁ z = 0
    · refine Or.inl ⟨φ₀, fun z hz => ⟨c₀ z, ?_⟩⟩
      exact sub_eq_zero.mp (h1 z hz)
    · push Not at h1
      rcases h1 with ⟨w₁, hkw₁, hφ₁_ne⟩
      let φ₁ : α → ℂ := proj₁ w₁
      have hk₁ : A.mulVec φ₁ = 0 := hproj₁_ker w₁ hkw₁
      have h01 : star φ₀ ⬝ᵥ φ₁ = 0 := hproj₁_orth w₁
      have h10 : star φ₁ ⬝ᵥ φ₀ = 0 := by
        have h := congrArg star h01
        simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
          mul_comm] using h
      have hn₁ : star φ₁ ⬝ᵥ φ₁ ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hφ₁_ne
      let c₁ : (α → ℂ) → ℂ := fun z => (star φ₁ ⬝ᵥ z) * (star φ₁ ⬝ᵥ φ₁)⁻¹
      let proj₂ : (α → ℂ) → (α → ℂ) := fun z => z - c₀ z • φ₀ - c₁ z • φ₁
      have hproj₂_ker : ∀ z : α → ℂ, A.mulVec z = 0 → A.mulVec (proj₂ z) = 0 := by
        intro z hz
        dsimp [proj₂]
        simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hz, hk₀, hk₁]
      have hproj₂_orth₀ : ∀ z : α → ℂ, star φ₀ ⬝ᵥ proj₂ z = 0 := by
        intro z
        change star φ₀ ⬝ᵥ (proj₁ z - c₁ z • φ₁) = 0
        rw [dotProduct_sub, hproj₁_orth z, dotProduct_smul, h01, smul_zero, sub_zero]
      have hproj₂_orth₁ : ∀ z : α → ℂ, star φ₁ ⬝ᵥ proj₂ z = 0 := by
        intro z
        dsimp [proj₂, c₁]
        rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h10, smul_zero,
          sub_zero, smul_eq_mul, inv_mul_cancel_right₀ hn₁, sub_self]
      by_cases h2 : ∀ z : α → ℂ, A.mulVec z = 0 → proj₂ z = 0
      · refine Or.inr (Or.inl ⟨φ₀, φ₁, hφ₀_ne, hφ₁_ne, h01, hk₀, hk₁, fun z hz =>
          ⟨c₀ z, c₁ z, ?_⟩⟩)
        have hz0 := h2 z hz
        dsimp [proj₂] at hz0
        rw [sub_sub] at hz0
        exact sub_eq_zero.mp hz0
      · push Not at h2
        rcases h2 with ⟨w₂, hkw₂, hφ₂_ne⟩
        exact Or.inr (Or.inr ⟨φ₀, φ₁, proj₂ w₂, hφ₀_ne, hφ₁_ne, hφ₂_ne,
          h01, hproj₂_orth₀ w₂, hproj₂_orth₁ w₂, hk₀, hk₁, hproj₂_ker w₂ hkw₂⟩)

/-- **Product Orthogonality Lemma for `dim ker ρ ≤ 2` and `dim ker ρ^{T_B} ≤ 1`**:
whenever `ker ρ ⊆ span{φ₁, φ₂}` and `ker ρ^{T_B} ⊆ span{ψ₁}` on `ℂ² ⊗ ℂ³`, there exist nonzero
local vectors `u : Fin 2 → ℂ` and `w : Fin 3 → ℂ` with `u ⊗ w ⊥ ker ρ` and
`u ⊗ star w ⊥ ker ρ^{T_B}` (solved via `exists_root_deg_two_one_complex`). -/
private theorem exists_product_orthog_ker_twoByThree_two_le1
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (φ₁ φ₂ ψ₁ : Fin 2 × Fin 3 → ℂ)
    (hspan₁ : ∀ z : Fin 2 × Fin 3 → ℂ, ρ.mulVec z = 0 → ∃ c₁ c₂ : ℂ, z = c₁ • φ₁ + c₂ • φ₂)
    (hspan₂ : ∀ z : Fin 2 × Fin 3 → ℂ, (partialTransposeB ρ).mulVec z = 0 →
      ∃ c : ℂ, z = c • ψ₁) :
    ∃ (u : Fin 2 → ℂ) (w : Fin 3 → ℂ),
      u ≠ 0 ∧ w ≠ 0 ∧
      (∀ z : Fin 2 × Fin 3 → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u w = 0) ∧
      (∀ z : Fin 2 × Fin 3 → ℂ, (partialTransposeB ρ).mulVec z = 0 →
        star z ⬝ᵥ vecTensor u (star w) = 0) := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  let L₁ : (Fin 2 → ℂ) → Fin 3 → ℂ := fun u j =>
    star (φ₁ (0, j)) * u 0 + star (φ₁ (1, j)) * u 1
  let L₂ : (Fin 2 → ℂ) → Fin 3 → ℂ := fun u j =>
    star (φ₂ (0, j)) * u 0 + star (φ₂ (1, j)) * u 1
  let R₁ : (Fin 2 → ℂ) → Fin 3 → ℂ := fun u j =>
    ψ₁ (0, j) * star (u 0) + ψ₁ (1, j) * star (u 1)
  let wc : (Fin 2 → ℂ) → Fin 3 → ℂ := fun u =>
    ![L₁ u 1 * L₂ u 2 - L₁ u 2 * L₂ u 1,
      L₁ u 2 * L₂ u 0 - L₁ u 0 * L₂ u 2,
      L₁ u 0 * L₂ u 1 - L₁ u 1 * L₂ u 0]
  let F : (Fin 2 → ℂ) → ℂ := fun u =>
    R₁ u 0 * wc u 0 + R₁ u 1 * wc u 1 + R₁ u 2 * wc u 2
  have hexists_u : ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ F u = 0 := by
    by_cases hF0 : F ![1, 0] = 0
    · exact ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), hF0⟩
    · let c_lead : ℂ := F ![1, 0]
      let α₁ : Fin 3 → ℂ := L₁ ![1, 0]
      let β₁ : Fin 3 → ℂ := L₁ ![0, 1]
      let α₂ : Fin 3 → ℂ := L₂ ![1, 0]
      let β₂ : Fin 3 → ℂ := L₂ ![0, 1]
      let γ : Fin 3 → ℂ := R₁ ![1, 0]
      let δ : Fin 3 → ℂ := R₁ ![0, 1]
      let w₂ : Fin 3 → ℂ := wc ![1, 0]
      let w₁ : Fin 3 → ℂ :=
        ![(α₁ 1 * β₂ 2 + β₁ 1 * α₂ 2) - (α₁ 2 * β₂ 1 + β₁ 2 * α₂ 1),
          (α₁ 2 * β₂ 0 + β₁ 2 * α₂ 0) - (α₁ 0 * β₂ 2 + β₁ 0 * α₂ 2),
          (α₁ 0 * β₂ 1 + β₁ 0 * α₂ 1) - (α₁ 1 * β₂ 0 + β₁ 1 * α₂ 0)]
      let w₀ : Fin 3 → ℂ := wc ![0, 1]
      let P₁ : ℂ := γ 0 * w₁ 0 + γ 1 * w₁ 1 + γ 2 * w₁ 2
      let P₀ : ℂ := γ 0 * w₀ 0 + γ 1 * w₀ 1 + γ 2 * w₀ 2
      let Q₂ : ℂ := δ 0 * w₂ 0 + δ 1 * w₂ 1 + δ 2 * w₂ 2
      let Q₁ : ℂ := δ 0 * w₁ 0 + δ 1 * w₁ 1 + δ 2 * w₁ 2
      let Q₀ : ℂ := δ 0 * w₀ 0 + δ 1 * w₀ 1 + δ 2 * w₀ 2
      have hFz : ∀ z : ℂ, F ![z, 1] =
          star z * (c_lead * z ^ 2 + P₁ * z + P₀) + (Q₂ * z ^ 2 + Q₁ * z + Q₀) := by
        intro z
        have hL₁ : ∀ j : Fin 3, L₁ ![z, 1] j = α₁ j * z + β₁ j := fun j => by
          simp [L₁, α₁, β₁]
        have hL₂ : ∀ j : Fin 3, L₂ ![z, 1] j = α₂ j * z + β₂ j := fun j => by
          simp [L₂, α₂, β₂]
        have hR₁ : ∀ j : Fin 3, R₁ ![z, 1] j = γ j * star z + δ j := fun j => by
          simp [R₁, γ, δ]
        have hwc0 : wc ![z, 1] 0 = w₂ 0 * z ^ 2 + w₁ 0 * z + w₀ 0 := by
          dsimp [wc, w₂, w₁, w₀]; rw [hL₁ 1, hL₁ 2, hL₂ 1, hL₂ 2]
          simp [α₁, β₁, α₂, β₂, L₁, L₂]; ring
        have hwc1 : wc ![z, 1] 1 = w₂ 1 * z ^ 2 + w₁ 1 * z + w₀ 1 := by
          dsimp [wc, w₂, w₁, w₀]; rw [hL₁ 2, hL₁ 0, hL₂ 2, hL₂ 0]
          simp [α₁, β₁, α₂, β₂, L₁, L₂]; ring
        have hwc2 : wc ![z, 1] 2 = w₂ 2 * z ^ 2 + w₁ 2 * z + w₀ 2 := by
          dsimp [wc, w₂, w₁, w₀]; rw [hL₁ 0, hL₁ 1, hL₂ 0, hL₂ 1]
          simp [α₁, β₁, α₂, β₂, L₁, L₂]; ring
        have hclead : c_lead = γ 0 * w₂ 0 + γ 1 * w₂ 1 + γ 2 * w₂ 2 := rfl
        change R₁ ![z, 1] 0 * wc ![z, 1] 0 + R₁ ![z, 1] 1 * wc ![z, 1] 1 +
            R₁ ![z, 1] 2 * wc ![z, 1] 2 =
          star z * (c_lead * z ^ 2 + P₁ * z + P₀) + (Q₂ * z ^ 2 + Q₁ * z + Q₀)
        rw [hR₁ 0, hR₁ 1, hR₁ 2, hwc0, hwc1, hwc2, hclead]
        dsimp [P₁, P₀, Q₂, Q₁, Q₀]
        ring
      obtain ⟨z, hz⟩ := exists_root_deg_two_one_complex
        (c_lead⁻¹ * P₁) (c_lead⁻¹ * P₀)
        (c_lead⁻¹ * Q₂) (c_lead⁻¹ * Q₁) (c_lead⁻¹ * Q₀)
      refine ⟨![z, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
      rw [hFz z]
      have hmul : c_lead *
          (star z * (z ^ 2 + (c_lead⁻¹ * P₁) * z + (c_lead⁻¹ * P₀)) +
            ((c_lead⁻¹ * Q₂) * z ^ 2 + (c_lead⁻¹ * Q₁) * z + (c_lead⁻¹ * Q₀))) =
          star z * (c_lead * z ^ 2 + P₁ * z + P₀) + (Q₂ * z ^ 2 + Q₁ * z + Q₀) := by
        calc
          c_lead *
              (star z * (z ^ 2 + (c_lead⁻¹ * P₁) * z + (c_lead⁻¹ * P₀)) +
                ((c_lead⁻¹ * Q₂) * z ^ 2 + (c_lead⁻¹ * Q₁) * z + (c_lead⁻¹ * Q₀)))
              = star z * (c_lead * z ^ 2 + (c_lead * c_lead⁻¹) * P₁ * z +
                  (c_lead * c_lead⁻¹) * P₀) +
                ((c_lead * c_lead⁻¹) * Q₂ * z ^ 2 + (c_lead * c_lead⁻¹) * Q₁ * z +
                  (c_lead * c_lead⁻¹) * Q₀) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hF0]; ring
      rw [← hmul, hz, mul_zero]
  obtain ⟨u, hu_ne, hFu⟩ := hexists_u
  have hexists_w : ∃ w : Fin 3 → ℂ, w ≠ 0 ∧
      (L₁ u 0 * w 0 + L₁ u 1 * w 1 + L₁ u 2 * w 2 = 0) ∧
      (L₂ u 0 * w 0 + L₂ u 1 * w 1 + L₂ u 2 * w 2 = 0) ∧
      (R₁ u 0 * w 0 + R₁ u 1 * w 1 + R₁ u 2 * w 2 = 0) := by
    by_cases hwc : wc u ≠ 0
    · refine ⟨wc u, hwc, ?_, ?_, hFu⟩
      · dsimp [wc]; ring
      · dsimp [wc]; ring
    · have hwc0 : wc u = 0 := not_not.mp hwc
      have hm0 : L₁ u 1 * L₂ u 2 - L₁ u 2 * L₂ u 1 = 0 := congrFun hwc0 0
      have hm1 : L₁ u 2 * L₂ u 0 - L₁ u 0 * L₂ u 2 = 0 := congrFun hwc0 1
      have hm2 : L₁ u 0 * L₂ u 1 - L₁ u 1 * L₂ u 0 = 0 := congrFun hwc0 2
      by_cases hL₁0 : ∀ j : Fin 3, L₁ u j = 0
      · obtain ⟨c, hc_ne, hc2, hc3⟩ :=
          exists_orthog_fin3_of_two (fun j => star (L₂ u j)) (fun j => star (R₁ u j))
        refine ⟨c, hc_ne, ?_, ?_, ?_⟩
        · simp [hL₁0 0, hL₁0 1, hL₁0 2]
        · have h := congrArg star hc2
          simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
            star_star, star_zero] at h
          linear_combination h
        · have h := congrArg star hc3
          simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
            star_star, star_zero] at h
          linear_combination h
      · push Not at hL₁0
        rcases hL₁0 with ⟨k, hk⟩
        obtain ⟨c, hc_ne, hc1, hc3⟩ :=
          exists_orthog_fin3_of_two (fun j => star (L₁ u j)) (fun j => star (R₁ u j))
        have heq1 : L₁ u 0 * c 0 + L₁ u 1 * c 1 + L₁ u 2 * c 2 = 0 := by
          have h := congrArg star hc1
          simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
            star_star, star_zero] at h
          linear_combination h
        have heq3 : R₁ u 0 * c 0 + R₁ u 1 * c 1 + R₁ u 2 * c 2 = 0 := by
          have h := congrArg star hc3
          simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul',
            star_star, star_zero] at h
          linear_combination h
        have hmul2 : L₁ u k * (L₂ u 0 * c 0 + L₂ u 1 * c 1 + L₂ u 2 * c 2) = 0 := by
          rcases hfin3 k with rfl | rfl | rfl
          · linear_combination L₂ u 0 * heq1 + c 1 * hm2 - c 2 * hm1
          · linear_combination L₂ u 1 * heq1 - c 0 * hm2 + c 2 * hm0
          · linear_combination L₂ u 2 * heq1 + c 0 * hm1 - c 1 * hm0
        refine ⟨c, hc_ne, heq1, (mul_eq_zero.mp hmul2).resolve_left hk, heq3⟩
  obtain ⟨w, hw_ne, hw1, hw2, hw3⟩ := hexists_w
  have hφ₁_orth : star φ₁ ⬝ᵥ vecTensor u w = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, Pi.star_apply, vecTensor_apply]
    dsimp [L₁] at hw1
    simp only [Complex.star_def] at hw1 ⊢
    linear_combination hw1
  have hφ₂_orth : star φ₂ ⬝ᵥ vecTensor u w = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, Pi.star_apply, vecTensor_apply]
    dsimp [L₂] at hw2
    simp only [Complex.star_def] at hw2 ⊢
    linear_combination hw2
  have hψ₁_orth : star ψ₁ ⬝ᵥ vecTensor u (star w) = 0 := by
    apply star_eq_zero.mp
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_three, Pi.star_apply, vecTensor_apply, star_add, star_mul', star_star]
    dsimp [R₁] at hw3
    simp only [Complex.star_def] at hw3 ⊢
    linear_combination hw3
  refine ⟨u, w, hu_ne, hw_ne, ?_, ?_⟩
  · intro z hz
    obtain ⟨c₁, c₂, rfl⟩ := hspan₁ z hz
    simp [star_add, add_dotProduct, star_smul, smul_dotProduct, hφ₁_orth, hφ₂_orth]
  · intro z hz
    obtain ⟨c, rfl⟩ := hspan₂ z hz
    simp [star_smul, smul_dotProduct, hψ₁_orth]

/-! ### Section 3: Birank `(4, 4)` `4 × 4` Bordered Normal Dilation, Unconditional Woronowicz (`2 ⊗ 3`), and Yang–Leung–Tang (`3 ⊗ 3`) -/

/-- Every complex normal square matrix `N` (`Nᴴ * N = N * Nᴴ`) on a nonempty finite index type `α`
has a nonzero simultaneous eigenvector `W ≠ 0` satisfying `N.mulVec W = μ • W` and
`Nᴴ.mulVec W = star μ • W`. -/
private theorem exists_simul_eigenvector_of_normal
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {N : Matrix α α ℂ} (hN : Nᴴ * N = N * Nᴴ) :
    ∃ (W : α → ℂ) (μ : ℂ),
      W ≠ 0 ∧ N.mulVec W = μ • W ∧ Nᴴ.mulVec W = star μ • W := by
  let H₁ : Matrix α α ℂ := N + Nᴴ
  let H₂ : Matrix α α ℂ := Complex.I • (Nᴴ - N)
  have hH₁ : H₁.IsHermitian := by
    ext i j
    simp [H₁, Matrix.conjTranspose_apply, add_comm]
  have hH₂ : H₂.IsHermitian := by
    ext i j
    simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, star_star]
    have hI : star Complex.I = -Complex.I := by simp
    rw [hI]; ring
  have hcomm : H₁ * H₂ = H₂ * H₁ := by
    have hNN : N * Nᴴ = Nᴴ * N := hN.symm
    calc
      H₁ * H₂ = Complex.I • ((N + Nᴴ) * (Nᴴ - N)) := by
        dsimp [H₁, H₂]; rw [Matrix.mul_smul]
      _ = Complex.I • (N * Nᴴ - N * N + Nᴴ * Nᴴ - Nᴴ * N) := by
        congr 1
        simp only [Matrix.add_mul, Matrix.mul_sub]
        abel
      _ = Complex.I • (Nᴴ * Nᴴ - N * N) := by
        rw [hNN]; congr 1; abel
      _ = Complex.I • (Nᴴ * N + Nᴴ * Nᴴ - N * N - N * Nᴴ) := by
        rw [hNN]; congr 1; abel
      _ = Complex.I • ((Nᴴ - N) * (N + Nᴴ)) := by
        congr 1
        simp only [Matrix.sub_mul, Matrix.mul_add]
        abel
      _ = H₂ * H₁ := by
        dsimp [H₁, H₂]; rw [Matrix.smul_mul]
  let U₁ : Matrix α α ℂ := (hH₁.eigenvectorUnitary : Matrix α α ℂ)
  have hU₁R : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH₁.eigenvectorUnitary.2
  have hU₁L : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hH₁.eigenvectorUnitary.2
  let D₁ : Matrix α α ℂ := Matrix.diagonal (fun a => (hH₁.eigenvalues a : ℂ))
  have hH₁_spec : H₁ = U₁ * D₁ * U₁ᴴ := hH₁.spectral_theorem
  have hU₁_diag : U₁ᴴ * H₁ * U₁ = D₁ := by
    calc
      U₁ᴴ * H₁ * U₁ = U₁ᴴ * (U₁ * D₁ * U₁ᴴ) * U₁ := congrArg (fun Q => U₁ᴴ * Q * U₁) hH₁_spec
      _ = (U₁ᴴ * U₁) * D₁ * (U₁ᴴ * U₁) := by simp only [Matrix.mul_assoc]
      _ = D₁ := by rw [hU₁L, Matrix.one_mul, Matrix.mul_one]
  let H₂' : Matrix α α ℂ := U₁ᴴ * H₂ * U₁
  have hH₂'_herm : H₂'.IsHermitian := by
    change (U₁ᴴ * H₂ * U₁)ᴴ = U₁ᴴ * H₂ * U₁
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH₂.eq, Matrix.mul_assoc]
  have hcomm' : D₁ * H₂' = H₂' * D₁ := by
    calc
      D₁ * H₂' = (U₁ᴴ * H₁ * U₁) * (U₁ᴴ * H₂ * U₁) := by rw [hU₁_diag]
      _ = U₁ᴴ * H₁ * (U₁ * U₁ᴴ) * H₂ * U₁ := by simp only [Matrix.mul_assoc]
      _ = U₁ᴴ * (H₁ * H₂) * U₁ := by rw [hU₁R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U₁ᴴ * (H₂ * H₁) * U₁ := by rw [hcomm]
      _ = U₁ᴴ * H₂ * (U₁ * U₁ᴴ) * H₁ * U₁ := by rw [hU₁R, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U₁ᴴ * H₂ * U₁) * (U₁ᴴ * H₁ * U₁) := by simp only [Matrix.mul_assoc]
      _ = H₂' * D₁ := by rw [hU₁_diag]
  let a₀ : α := Classical.arbitrary α
  let ev₁ : ℝ := hH₁.eigenvalues a₀
  let P : Matrix α α ℂ := Matrix.diagonal (fun a => if hH₁.eigenvalues a = ev₁ then 1 else 0)
  have hP_herm : Pᴴ = P := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases h : hH₁.eigenvalues i = ev₁ <;> simp [P, h]
    · simp [P, hij, Ne.symm hij]
  have hP_idem : P * P = P := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext a; by_cases h : hH₁.eigenvalues a = ev₁ <;> simp [h]
  have hD₁P : D₁ * P = (ev₁ : ℂ) • P := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h : hH₁.eigenvalues i = ev₁
      · simp [D₁, P, h]
      · simp [D₁, P, h]
    · simp [D₁, P, hij]
  have hPH₂' : P * H₂' = H₂' * P := by
    ext i j
    have hc := congrFun (congrFun hcomm' i) j
    simp only [D₁, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : hH₁.eigenvalues i = ev₁ <;> by_cases hj : hH₁.eigenvalues j = ev₁
    · simp [hi, hj]
    · have hne : (hH₁.eigenvalues i : ℂ) - (hH₁.eigenvalues j : ℂ) ≠ 0 := by
        rw [hi]
        intro h0
        apply hj
        exact_mod_cast (sub_eq_zero.mp h0).symm
      have hzero : ((hH₁.eigenvalues i : ℂ) - (hH₁.eigenvalues j : ℂ)) * H₂' i j = 0 := by
        linear_combination hc
      have hij0 : H₂' i j = 0 := (mul_eq_zero.mp hzero).resolve_left hne
      simp [hi, hj, hij0]
    · have hne : (hH₁.eigenvalues i : ℂ) - (hH₁.eigenvalues j : ℂ) ≠ 0 := by
        rw [hj]
        intro h0
        apply hi
        exact_mod_cast sub_eq_zero.mp h0
      have hzero : ((hH₁.eigenvalues i : ℂ) - (hH₁.eigenvalues j : ℂ)) * H₂' i j = 0 := by
        linear_combination hc
      have hij0 : H₂' i j = 0 := (mul_eq_zero.mp hzero).resolve_left hne
      simp [hi, hj, hij0]
    · simp [hi, hj]
  let S : Matrix α α ℂ := P * H₂' * P
  have hS_herm : S.IsHermitian := by
    change (P * H₂' * P)ᴴ = P * H₂' * P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hH₂'_herm.eq, ← Matrix.mul_assoc]
  have hS_eq : S = H₂' * P := by
    change P * H₂' * P = H₂' * P
    rw [Matrix.mul_assoc, ← hPH₂', ← Matrix.mul_assoc, hP_idem, hPH₂']
  have hPS : P * S = S := by
    change P * (P * H₂' * P) = P * H₂' * P
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_idem]
  let U₂ : Matrix α α ℂ := (hS_herm.eigenvectorUnitary : Matrix α α ℂ)
  have hU₂R : U₂ * U₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.2
  have hS_spec : S = U₂ * Matrix.diagonal (fun b => (hS_herm.eigenvalues b : ℂ)) * U₂ᴴ :=
    hS_herm.spectral_theorem
  have hex_b : ∃ b : α, P.mulVec (U₂.mulVec (Pi.single b 1)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hPU₂ : P * U₂ = 0 := by
      ext i b
      have hb := congrFun (hall b) i
      rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single b] at hb
      · simpa using hb
      · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
      · intro h; exact absurd (Finset.mem_univ b) h
    have hP0 : P = 0 := by
      calc
        P = P * (U₂ * U₂ᴴ) := by rw [hU₂R, Matrix.mul_one]
        _ = (P * U₂) * U₂ᴴ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hPU₂, Matrix.zero_mul]
    have ha₀ : P a₀ a₀ = 1 := by simp [P, ev₁]
    rw [hP0] at ha₀
    exact one_ne_zero ha₀.symm
  rcases hex_b with ⟨b₀, hb₀⟩
  let u_b : α → ℂ := U₂.mulVec (Pi.single b₀ 1)
  let z' : α → ℂ := P.mulVec u_b
  let ev₂ : ℝ := hS_herm.eigenvalues b₀
  have hSu_b : S.mulVec u_b = (ev₂ : ℂ) • u_b := by
    have hU₂L : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.2
    let D₂ : Matrix α α ℂ := Matrix.diagonal (fun b => (hS_herm.eigenvalues b : ℂ))
    have hspec' : S = U₂ * D₂ * U₂ᴴ := hS_spec
    have h1 : (U₂ * D₂ * U₂ᴴ).mulVec (U₂.mulVec (Pi.single b₀ (1 : ℂ))) =
        U₂.mulVec (D₂.mulVec ((U₂ᴴ * U₂).mulVec (Pi.single b₀ 1))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hdiag_s : D₂.mulVec (Pi.single b₀ 1) = (ev₂ : ℂ) • Pi.single b₀ 1 := by
      ext b
      by_cases hb : b = b₀
      · subst hb; simp [D₂, Matrix.mulVec_diagonal, ev₂]
      · simp [D₂, Matrix.mulVec_diagonal, hb]
    calc
      S.mulVec u_b = (U₂ * D₂ * U₂ᴴ).mulVec (U₂.mulVec (Pi.single b₀ 1)) := by rw [← hspec']
      _ = U₂.mulVec (D₂.mulVec ((U₂ᴴ * U₂).mulVec (Pi.single b₀ 1))) := h1
      _ = U₂.mulVec (D₂.mulVec (Pi.single b₀ 1)) := by rw [hU₂L, Matrix.one_mulVec]
      _ = U₂.mulVec ((ev₂ : ℂ) • Pi.single b₀ 1) := by rw [hdiag_s]
      _ = (ev₂ : ℂ) • u_b := Matrix.mulVec_smul U₂ (ev₂ : ℂ) (Pi.single b₀ 1)
  have hD₁z' : D₁.mulVec z' = (ev₁ : ℂ) • z' := by
    calc
      D₁.mulVec z' = (D₁ * P).mulVec u_b := Matrix.mulVec_mulVec u_b D₁ P
      _ = ((ev₁ : ℂ) • P).mulVec u_b := by rw [hD₁P]
      _ = (ev₁ : ℂ) • z' := Matrix.smul_mulVec (ev₁ : ℂ) P u_b
  have hH₂'z' : H₂'.mulVec z' = (ev₂ : ℂ) • z' := by
    calc
      H₂'.mulVec z' = (H₂' * P).mulVec u_b := Matrix.mulVec_mulVec u_b H₂' P
      _ = S.mulVec u_b := by rw [← hS_eq]
      _ = (P * S).mulVec u_b := by rw [hPS]
      _ = P.mulVec (S.mulVec u_b) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = P.mulVec ((ev₂ : ℂ) • u_b) := by rw [hSu_b]
      _ = (ev₂ : ℂ) • z' := Matrix.mulVec_smul P (ev₂ : ℂ) u_b
  let W : α → ℂ := U₁.mulVec z'
  have hW_ne : W ≠ 0 := by
    intro h0; apply hb₀
    have h1 : U₁ᴴ.mulVec W = z' := by
      change U₁ᴴ.mulVec (U₁.mulVec z') = z'
      rw [Matrix.mulVec_mulVec, hU₁L, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hH₁W : H₁.mulVec W = (ev₁ : ℂ) • W := by
    have hass : (U₁ * D₁ * U₁ᴴ).mulVec (U₁.mulVec z') =
        U₁.mulVec (D₁.mulVec ((U₁ᴴ * U₁).mulVec z')) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    calc
      H₁.mulVec W = (U₁ * D₁ * U₁ᴴ).mulVec (U₁.mulVec z') := by rw [← hH₁_spec]
      _ = U₁.mulVec (D₁.mulVec ((U₁ᴴ * U₁).mulVec z')) := hass
      _ = U₁.mulVec (D₁.mulVec z') := by rw [hU₁L, Matrix.one_mulVec]
      _ = U₁.mulVec ((ev₁ : ℂ) • z') := by rw [hD₁z']
      _ = (ev₁ : ℂ) • W := Matrix.mulVec_smul U₁ (ev₁ : ℂ) z'
  have hH₂W : H₂.mulVec W = (ev₂ : ℂ) • W := by
    have hH₂_back : U₁ * H₂' = H₂ * U₁ := by
      dsimp [H₂']
      calc
        U₁ * (U₁ᴴ * H₂ * U₁) = (U₁ * U₁ᴴ) * H₂ * U₁ := by simp only [Matrix.mul_assoc]
        _ = H₂ * U₁ := by rw [hU₁R, Matrix.one_mul]
    calc
      H₂.mulVec W = (H₂ * U₁).mulVec z' := by dsimp [W]; rw [Matrix.mulVec_mulVec]
      _ = (U₁ * H₂').mulVec z' := by rw [← hH₂_back]
      _ = U₁.mulVec (H₂'.mulVec z') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (ev₂ : ℂ) • W := by rw [hH₂'z', Matrix.mulVec_smul]
  let μ : ℂ := (2 : ℂ)⁻¹ * ((ev₁ : ℂ) + Complex.I * (ev₂ : ℂ))
  have hN_lin : N = (2 : ℂ)⁻¹ • (H₁ + Complex.I • H₂) := by
    ext i j
    simp only [H₁, H₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      N i j = (2 : ℂ)⁻¹ * (2 * N i j) := by field_simp [two_ne_zero]
      _ = (2 : ℂ)⁻¹ * (N i j + Nᴴ i j + (Complex.I * Complex.I) * (Nᴴ i j - N i j)) := by
            rw [hI2]; ring
      _ = _ := by ring
  have hNh_lin : Nᴴ = (2 : ℂ)⁻¹ • (H₁ - Complex.I • H₂) := by
    ext i j
    simp only [H₁, H₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      Nᴴ i j = (2 : ℂ)⁻¹ * (2 * Nᴴ i j) := by field_simp [two_ne_zero]
      _ = (2 : ℂ)⁻¹ * (N i j + Nᴴ i j - (Complex.I * Complex.I) * (Nᴴ i j - N i j)) := by
            rw [hI2]; ring
      _ = _ := by ring
  refine ⟨W, μ, hW_ne, ?_, ?_⟩
  · conv_lhs => rw [hN_lin]
    rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hH₁W, hH₂W]
    ext i
    simp only [μ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · conv_lhs => rw [hNh_lin]
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hH₁W, hH₂W]
    have hst_μ : star μ = (2 : ℂ)⁻¹ * ((ev₁ : ℂ) - Complex.I * (ev₂ : ℂ)) := by
      change star ((2 : ℂ)⁻¹ * ((ev₁ : ℂ) + Complex.I * (ev₂ : ℂ))) = _
      rw [star_mul', star_inv₀, star_add, star_mul']
      have h2 : star (2 : ℂ) = 2 := by simp
      have hI : star Complex.I = -Complex.I := by simp
      have he1 : star (ev₁ : ℂ) = (ev₁ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have he2 : star (ev₂ : ℂ) = (ev₂ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      rw [h2, hI, he1, he2]; ring
    rw [hst_μ]
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- Any `3 × 3` positive-semidefinite matrix `S` whose kernel has a `2`-element linearly
independent spanning set `{x₁, x₂}` has rank `1`, i.e., `S = pureProj v` for some `v ≠ 0`. -/
private theorem psd_fin3_eq_pureProj_of_two_indep_ker
    {S : Matrix (Fin 3) (Fin 3) ℂ} (hS : S.PosSemidef)
    {x₁ x₂ : Fin 3 → ℂ}
    (hk₁ : S.mulVec x₁ = 0) (hk₂ : S.mulVec x₂ = 0)
    (hindep : ∀ c₁ c₂ : ℂ, c₁ • x₁ + c₂ • x₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hspan : ∀ x : Fin 3 → ℂ, S.mulVec x = 0 → ∃ c₁ c₂ : ℂ, x = c₁ • x₁ + c₂ • x₂) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ S = pureProj v := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have h : (1 : ℂ) • x₁ + (0 : ℂ) • x₂ = 0 := by simp [h0]
    exact one_ne_zero (hindep 1 0 h).1
  have hn₁ : star x₁ ⬝ᵥ x₁ ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hx₁_ne
  let μ₁₂ : ℂ := (star x₁ ⬝ᵥ x₂) * (star x₁ ⬝ᵥ x₁)⁻¹
  let y₂ : Fin 3 → ℂ := x₂ - μ₁₂ • x₁
  have hy₂_ne : y₂ ≠ 0 := by
    intro h0
    have h : (-μ₁₂) • x₁ + (1 : ℂ) • x₂ = 0 := by
      ext j; have hj := congrFun h0 j
      dsimp [y₂] at hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
      linear_combination hj
    exact one_ne_zero (hindep (-μ₁₂) 1 h).2
  have hn₂ : star y₂ ⬝ᵥ y₂ ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hy₂_ne
  have hky₂ : S.mulVec y₂ = 0 := by
    dsimp [y₂]; simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hk₁, hk₂]
  have h12 : star x₁ ⬝ᵥ y₂ = 0 := by
    dsimp [y₂, μ₁₂]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, inv_mul_cancel_right₀ hn₁, sub_self]
  have h21 : star y₂ ⬝ᵥ x₁ = 0 := by
    have h := congrArg star h12
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using h
  obtain ⟨q, hq_ne, hqx₁, hqy₂⟩ := exists_orthog_fin3_of_two x₁ y₂
  have hnq : star q ⬝ᵥ q ≠ 0 := dotProduct_self_ne_zero_of_ne_zero hq_ne
  have hx₁q : star x₁ ⬝ᵥ q = 0 := by
    have h := congrArg star hqx₁
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using h
  have hy₂q : star y₂ ⬝ᵥ q = 0 := by
    have h := congrArg star hqy₂
    simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
      mul_comm] using h
  have hqx₂ : star q ⬝ᵥ x₂ = 0 := by
    have h : x₂ = y₂ + μ₁₂ • x₁ := by dsimp [y₂]; abel
    rw [h, dotProduct_add, hqy₂, dotProduct_smul, hqx₁, smul_zero, add_zero]
  have horth3_zero : ∀ r : Fin 3 → ℂ,
      star x₁ ⬝ᵥ r = 0 → star y₂ ⬝ᵥ r = 0 → star q ⬝ᵥ r = 0 → r = 0 := by
    intro r hr1 hr2 hr3
    by_contra hr_ne
    let V : Fin 3 → Fin 3 → ℂ := ![x₁, y₂, q]
    let B₃ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => star (V i j)
    have hB₃_r : B₃.mulVec r = 0 := by
      ext i
      rw [Matrix.mulVec, Pi.zero_apply]
      rcases hfin3 i with rfl | rfl | rfl
      · exact hr1
      · exact hr2
      · exact hr3
    let C₃ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k => V k j
    have hBC_det : (B₃ * C₃).det ≠ 0 := by
      have hBC : B₃ * C₃ = Matrix.diagonal ![star x₁ ⬝ᵥ x₁, star y₂ ⬝ᵥ y₂, star q ⬝ᵥ q] := by
        ext a b
        rw [Matrix.mul_apply]
        rcases hfin3 a with rfl | rfl | rfl <;> rcases hfin3 b with rfl | rfl | rfl
        · simp [B₃, C₃, V, dotProduct]
        · simpa [B₃, C₃, V, dotProduct] using h12
        · simpa [B₃, C₃, V, dotProduct] using hx₁q
        · simpa [B₃, C₃, V, dotProduct] using h21
        · simp [B₃, C₃, V, dotProduct]
        · simpa [B₃, C₃, V, dotProduct] using hy₂q
        · simpa [B₃, C₃, V, dotProduct] using hqx₁
        · simpa [B₃, C₃, V, dotProduct] using hqy₂
        · simp [B₃, C₃, V, dotProduct]
      rw [hBC, Matrix.det_diagonal, Fin.prod_univ_three]
      exact mul_ne_zero (mul_ne_zero hn₁ hn₂) hnq
    have hdetB : B₃.det ≠ 0 := fun h0 => hBC_det (by rw [Matrix.det_mul, h0, zero_mul])
    have hadj : (B₃.adjugate * B₃).mulVec r = 0 := by
      rw [← Matrix.mulVec_mulVec, hB₃_r, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    exact hr_ne ((smul_eq_zero.mp hadj).resolve_left hdetB)
  have hdecomp : ∀ x : Fin 3 → ℂ,
      x = ((star x₁ ⬝ᵥ x) * (star x₁ ⬝ᵥ x₁)⁻¹) • x₁ +
          ((star y₂ ⬝ᵥ x) * (star y₂ ⬝ᵥ y₂)⁻¹) • y₂ +
          ((star q ⬝ᵥ x) * (star q ⬝ᵥ q)⁻¹) • q := by
    intro x
    let r : Fin 3 → ℂ :=
      x - (((star x₁ ⬝ᵥ x) * (star x₁ ⬝ᵥ x₁)⁻¹) • x₁ +
        ((star y₂ ⬝ᵥ x) * (star y₂ ⬝ᵥ y₂)⁻¹) • y₂ +
        ((star q ⬝ᵥ x) * (star q ⬝ᵥ q)⁻¹) • q)
    have hr0 : r = 0 := by
      refine horth3_zero r ?_ ?_ ?_
      · dsimp [r]
        simp [dotProduct_sub, dotProduct_add, dotProduct_smul, h12, hx₁q,
          inv_mul_cancel_right₀ hn₁]
      · dsimp [r]
        simp [dotProduct_sub, dotProduct_add, dotProduct_smul, h21, hy₂q,
          inv_mul_cancel_right₀ hn₂]
      · dsimp [r]
        simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hqx₁, hqy₂,
          inv_mul_cancel_right₀ hnq]
    exact sub_eq_zero.mp hr0
  -- `S.mulVec q` is orthogonal to `x₁` and `y₂`, hence proportional to `q`.
  have hsym : ∀ a b : Fin 3 → ℂ, star a ⬝ᵥ S.mulVec b = star (S.mulVec a) ⬝ᵥ b := by
    intro a b
    have hSh := hS.1.eq
    have h1 : star (S.mulVec a) ⬝ᵥ b = star a ⬝ᵥ Sᴴ.mulVec b := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, hSh]
  have hSq_x₁ : star x₁ ⬝ᵥ S.mulVec q = 0 := by rw [hsym, hk₁, star_zero, zero_dotProduct]
  have hSq_y₂ : star y₂ ⬝ᵥ S.mulVec q = 0 := by rw [hsym, hky₂, star_zero, zero_dotProduct]
  have hSq_ne : S.mulVec q ≠ 0 := by
    intro h0
    obtain ⟨c₁, c₂, hq_eq⟩ := hspan q h0
    have hqq0 : star q ⬝ᵥ q = 0 := by
      calc
        star q ⬝ᵥ q = star q ⬝ᵥ (c₁ • x₁ + c₂ • x₂) := by rw [← hq_eq]
        _ = 0 := by simp [dotProduct_add, dotProduct_smul, hqx₁, hqx₂]
    exact hnq hqq0
  have hquad_ne : star q ⬝ᵥ S.mulVec q ≠ 0 := fun h0 =>
    hSq_ne (hS.dotProduct_mulVec_zero_iff.mp h0)
  have hquad_nn := Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg q)
  let γ : ℝ := (star q ⬝ᵥ S.mulVec q).re
  have hquad_eq : star q ⬝ᵥ S.mulVec q = (γ : ℂ) := Complex.ext rfl hquad_nn.2.symm
  have hγ_pos : 0 < γ := lt_of_le_of_ne hquad_nn.1 fun h =>
    hquad_ne (by rw [hquad_eq, ← h, Complex.ofReal_zero])
  let nq : ℝ := (star q ⬝ᵥ q).re
  have hnq_eq : star q ⬝ᵥ q = (nq : ℂ) := by
    refine Complex.ext rfl ?_
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_im, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
  have hnq_pos : 0 < nq := by
    have hnn : 0 ≤ nq := by
      dsimp [nq]
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    exact lt_of_le_of_ne hnn fun h => hnq (by rw [hnq_eq, ← h, Complex.ofReal_zero])
  have hSq_eq : S.mulVec q = ((γ : ℂ) * (nq : ℂ)⁻¹) • q := by
    have hd := hdecomp (S.mulVec q)
    simp only [hSq_x₁, hSq_y₂, zero_mul, zero_smul, add_zero, zero_add, hquad_eq, hnq_eq] at hd
    exact hd
  let α_v : ℝ := Real.sqrt γ / nq
  let v : Fin 3 → ℂ := (α_v : ℂ) • q
  have hv_ne : v ≠ 0 := by
    have hα_pos : 0 < α_v := div_pos (Real.sqrt_pos.mpr hγ_pos) hnq_pos
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)) hq_ne
  refine ⟨v, hv_ne, ?_⟩
  have hmul_all : ∀ x : Fin 3 → ℂ, S.mulVec x = (pureProj v).mulVec x := by
    intro x
    conv_lhs => rw [hdecomp x]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hk₁, hky₂, smul_zero, add_zero, zero_add]
    rw [hSq_eq, smul_smul, pureProj_mulVec]
    change (star q ⬝ᵥ x * (star q ⬝ᵥ q)⁻¹ * ((γ : ℂ) * (nq : ℂ)⁻¹)) • q =
      (star ((α_v : ℂ) • q) ⬝ᵥ x) • ((α_v : ℂ) • q)
    rw [star_smul, smul_dotProduct, smul_eq_mul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      hnq_eq]
    congr 1
    dsimp [α_v]
    have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt (le_of_lt hγ_pos)
    have hnq_ne : (nq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnq_pos)
    push_cast
    calc
      star q ⬝ᵥ x * (nq : ℂ)⁻¹ * ((γ : ℂ) * (nq : ℂ)⁻¹)
          = (γ : ℂ) * ((nq : ℂ)⁻¹ * (nq : ℂ)⁻¹) * (star q ⬝ᵥ x) := by ring
      _ = ((Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) * ((nq : ℂ)⁻¹ * (nq : ℂ)⁻¹) *
            (star q ⬝ᵥ x) := by
            have hsq_c : (Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ) = (γ : ℂ) := by exact_mod_cast hsq
            rw [hsq_c]
      _ = _ := by field_simp [hnq_ne]
  ext i j
  have hj := congrFun (hmul_all (Pi.single j 1)) i
  have hcol : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, M.mulVec (Pi.single j 1) i = M i j := by
    intro M
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rwa [hcol S, hcol (pureProj v)] at hj

/-- For any nonzero vectors `y, v : Fin 3 → ℂ` with `star y ⬝ᵥ y = star v ⬝ᵥ v` and
`pureProj y - pureProj v ≠ 0`, there exist a `3 × 3` unitary `U` and `t > 0` such that
`(Uᴴ.mulVec y) 2 = 0`, `(Uᴴ.mulVec v) 2 = 0`, and
`Uᴴ * (pureProj y - pureProj v) * U = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0]`. -/
private theorem exists_diag_unitary_of_rank2_traceless_diff
    {y v : Fin 3 → ℂ} (htr : star y ⬝ᵥ y = star v ⬝ᵥ v)
    (hne : pureProj y - pureProj v ≠ 0) :
    ∃ (U : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ),
      0 < t ∧ U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (Uᴴ.mulVec y) 2 = 0 ∧ (Uᴴ.mulVec v) 2 = 0 ∧
      Uᴴ * (pureProj y - pureProj v) * U = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0] := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  obtain ⟨q₁, hq₁_ne, hq₁y, hq₁v⟩ := exists_orthog_fin3_of_two y v
  obtain ⟨V₁, nq₁, hnq₁_pos, hV₁R, hV₁L, hV₁_last, _⟩ :=
    exists_unitary_mulVec_single_last hq₁_ne
  let y₁ : Fin 3 → ℂ := V₁ᴴ.mulVec y
  let v₁ : Fin 3 → ℂ := V₁ᴴ.mulVec v
  have hy₁_2 : y₁ 2 = 0 := by
    have h1 : y₁ (Fin.last 2) = star (V₁.mulVec (Pi.single (Fin.last 2) 1)) ⬝ᵥ y := by
      simp only [y₁, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (Fin.last 2)]
      · simp
      · intro l _ hl
        have hl' : l ≠ 2 := hl
        simp [Fin.last, Pi.single_eq_of_ne hl']
      · intro h; exact absurd (Finset.mem_univ (Fin.last 2)) h
    change y₁ (Fin.last 2) = 0
    rw [h1, hV₁_last, star_smul, smul_dotProduct, hq₁y, smul_zero]
  have hv₁_2 : v₁ 2 = 0 := by
    have h1 : v₁ (Fin.last 2) = star (V₁.mulVec (Pi.single (Fin.last 2) 1)) ⬝ᵥ v := by
      simp only [v₁, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (Fin.last 2)]
      · simp
      · intro l _ hl
        have hl' : l ≠ 2 := hl
        simp [Fin.last, Pi.single_eq_of_ne hl']
      · intro h; exact absurd (Finset.mem_univ (Fin.last 2)) h
    change v₁ (Fin.last 2) = 0
    rw [h1, hV₁_last, star_smul, smul_dotProduct, hq₁v, smul_zero]
  let K₁ : Matrix (Fin 3) (Fin 3) ℂ := pureProj y₁ - pureProj v₁
  have hK₁_eq : V₁ᴴ * (pureProj y - pureProj v) * V₁ = K₁ := by
    dsimp [K₁, y₁, v₁]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have hp : ∀ x : Fin 3 → ℂ, V₁ᴴ * pureProj x * V₁ = pureProj (V₁ᴴ.mulVec x) := by
      intro x
      have h := mul_pureProj_mul_conjTranspose V₁ᴴ x
      rwa [Matrix.conjTranspose_conjTranspose] at h
    rw [hp y, hp v]
  have hK₁_ne : K₁ ≠ 0 := by
    intro h0; apply hne
    calc
      pureProj y - pureProj v = (V₁ * V₁ᴴ) * (pureProj y - pureProj v) * (V₁ * V₁ᴴ) := by
        rw [hV₁R, Matrix.one_mul, Matrix.mul_one]
      _ = V₁ * (V₁ᴴ * (pureProj y - pureProj v) * V₁) * V₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hK₁_eq, h0, Matrix.mul_zero, Matrix.zero_mul]
  let K₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun a b => K₁ a.castSucc b.castSucc
  have hK₂_herm : K₂.IsHermitian := by
    ext a b
    simp only [K₂, K₁, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.sub_apply,
      pureProj_apply, star_sub, star_mul', star_star]
    ring
  have hK₁_row2 : ∀ j : Fin 3, K₁ 2 j = 0 := by
    intro j; simp [K₁, pureProj_apply, hy₁_2, hv₁_2]
  have hK₁_col2 : ∀ i : Fin 3, K₁ i 2 = 0 := by
    intro i; simp [K₁, pureProj_apply, hy₁_2, hv₁_2]
  have hK₂_ne : K₂ ≠ 0 := by
    intro h0; apply hK₁_ne
    ext i j
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact congrFun (congrFun h0 0) 0
    · exact congrFun (congrFun h0 0) 1
    · exact hK₁_col2 0
    · exact congrFun (congrFun h0 1) 0
    · exact congrFun (congrFun h0 1) 1
    · exact hK₁_col2 1
    · exact hK₁_row2 0
    · exact hK₁_row2 1
    · exact hK₁_row2 2
  have hK₂_tr : K₂ 0 0 + K₂ 1 1 = 0 := by
    have htr₁ : K₁.trace = 0 := by
      calc
        K₁.trace = (V₁ᴴ * (pureProj y - pureProj v) * V₁).trace := by rw [hK₁_eq]
        _ = ((pureProj y - pureProj v) * (V₁ * V₁ᴴ)).trace := by
          rw [Matrix.mul_assoc V₁ᴴ, Matrix.trace_mul_comm V₁ᴴ]
          simp only [Matrix.mul_assoc]
        _ = (pureProj y - pureProj v).trace := by rw [hV₁R, Matrix.mul_one]
        _ = star y ⬝ᵥ y - star v ⬝ᵥ v := by
          simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, pureProj_apply, dotProduct,
            Fin.sum_univ_three, Pi.star_apply]
          ring
        _ = 0 := sub_eq_zero.mpr htr
    have htr_exp : K₁.trace = K₂ 0 0 + K₂ 1 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hK₁_row2 2, add_zero]
      rfl
    rw [← htr_exp, htr₁]
  let W₂ : Matrix (Fin 2) (Fin 2) ℂ := (hK₂_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hW₂R : W₂ * W₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hK₂_herm.eigenvectorUnitary.2
  have hW₂L : W₂ᴴ * W₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hK₂_herm.eigenvectorUnitary.2
  let ev : Fin 2 → ℝ := hK₂_herm.eigenvalues
  have hK₂_spec : K₂ = W₂ * Matrix.diagonal (fun a => (ev a : ℂ)) * W₂ᴴ :=
    hK₂_herm.spectral_theorem
  have hW₂_diag : W₂ᴴ * K₂ * W₂ = Matrix.diagonal (fun a => (ev a : ℂ)) := by
    calc
      W₂ᴴ * K₂ * W₂ = W₂ᴴ * (W₂ * Matrix.diagonal (fun a => (ev a : ℂ)) * W₂ᴴ) * W₂ :=
        congrArg (fun Q => W₂ᴴ * Q * W₂) hK₂_spec
      _ = (W₂ᴴ * W₂) * Matrix.diagonal (fun a => (ev a : ℂ)) * (W₂ᴴ * W₂) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hW₂L, Matrix.one_mul, Matrix.mul_one]
  have hev_sum : ev 0 + ev 1 = 0 := by
    have htr_d : (W₂ᴴ * K₂ * W₂).trace = ((ev 0 + ev 1 : ℝ) : ℂ) := by
      rw [hW₂_diag]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have htr_0 : (W₂ᴴ * K₂ * W₂).trace = 0 := by
      calc
        (W₂ᴴ * K₂ * W₂).trace = (K₂ * (W₂ * W₂ᴴ)).trace := by
          rw [Matrix.mul_assoc W₂ᴴ, Matrix.trace_mul_comm W₂ᴴ]
          simp only [Matrix.mul_assoc]
        _ = K₂.trace := by rw [hW₂R, Matrix.mul_one]
        _ = K₂ 0 0 + K₂ 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        _ = 0 := hK₂_tr
    rw [htr_0] at htr_d
    exact_mod_cast htr_d.symm
  have hev0_ne : ev 0 ≠ 0 := by
    intro h0
    have h1 : ev 1 = 0 := by linarith
    have hd0 : Matrix.diagonal (fun a => (ev a : ℂ)) = 0 := by
      ext a b; rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [h0, h1]
    apply hK₂_ne
    rw [hK₂_spec, hd0, Matrix.mul_zero, Matrix.zero_mul]
  have hex_U₂ : ∃ (U₂ : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ),
      0 < t ∧ U₂ * U₂ᴴ = 1 ∧ U₂ᴴ * U₂ = 1 ∧
      U₂ᴴ * K₂ * U₂ = Matrix.diagonal ![(t : ℂ), -(t : ℂ)] := by
    rcases lt_or_gt_of_ne hev0_ne with hneg | hpos
    · let J₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
      have hJ₂_herm : J₂ᴴ = J₂ := by
        ext a b; rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [J₂]
      have hJ₂_sq : J₂ * J₂ = 1 := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
        rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [J₂]
      let U₂ : Matrix (Fin 2) (Fin 2) ℂ := W₂ * J₂
      let t : ℝ := -ev 0
      have ht_pos : 0 < t := by dsimp [t]; linarith
      have hev1 : ev 1 = t := by dsimp [t]; linarith
      refine ⟨U₂, t, ht_pos, ?_, ?_, ?_⟩
      · dsimp [U₂]
        rw [Matrix.conjTranspose_mul, hJ₂_herm]
        calc
          W₂ * J₂ * (J₂ * W₂ᴴ) = W₂ * (J₂ * J₂) * W₂ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hJ₂_sq, Matrix.mul_one, hW₂R]
      · dsimp [U₂]
        rw [Matrix.conjTranspose_mul, hJ₂_herm]
        calc
          J₂ * W₂ᴴ * (W₂ * J₂) = J₂ * (W₂ᴴ * W₂) * J₂ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hW₂L, Matrix.mul_one, hJ₂_sq]
      · dsimp [U₂]
        rw [Matrix.conjTranspose_mul, hJ₂_herm]
        have hstep : J₂ * W₂ᴴ * K₂ * (W₂ * J₂) = J₂ * (W₂ᴴ * K₂ * W₂) * J₂ := by
          simp only [Matrix.mul_assoc]
        rw [hstep, hW₂_diag]
        ext a b
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
        · simp [J₂, Matrix.mul_apply, Fin.sum_univ_two, hev1]
        · simp [J₂, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [J₂, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [J₂, Matrix.mul_apply, Fin.sum_univ_two, t]
    · have hev1 : ev 1 = -ev 0 := by linarith
      refine ⟨W₂, ev 0, hpos, hW₂R, hW₂L, ?_⟩
      rw [hW₂_diag]
      ext a b
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;> simp [hev1]
  obtain ⟨U₂, t, ht_pos, hU₂R, hU₂L, hU₂_diag⟩ := hex_U₂
  let B_U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then U₂ ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j = 2 then 1 else 0
  have hBU_R : B_U * B_Uᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · have h := congrFun (congrFun hU₂R 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · have h := congrFun (congrFun hU₂R 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · simp [B_U]
    · have h := congrFun (congrFun hU₂R 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · have h := congrFun (congrFun hU₂R 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · simp [B_U]
    · simp [B_U]
    · simp [B_U]
    · simp [B_U]
  have hBU_L : B_Uᴴ * B_U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · have h := congrFun (congrFun hU₂L 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · have h := congrFun (congrFun hU₂L 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · simp [B_U]
    · have h := congrFun (congrFun hU₂L 1) 0
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · have h := congrFun (congrFun hU₂L 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h
      simpa [B_U] using h
    · simp [B_U]
    · simp [B_U]
    · simp [B_U]
    · simp [B_U]
  let U : Matrix (Fin 3) (Fin 3) ℂ := V₁ * B_U
  refine ⟨U, t, ht_pos, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [U]
    rw [Matrix.conjTranspose_mul]
    calc
      V₁ * B_U * (B_Uᴴ * V₁ᴴ) = V₁ * (B_U * B_Uᴴ) * V₁ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBU_R, Matrix.mul_one, hV₁R]
  · dsimp [U]
    rw [Matrix.conjTranspose_mul]
    calc
      B_Uᴴ * V₁ᴴ * (V₁ * B_U) = B_Uᴴ * (V₁ᴴ * V₁) * B_U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV₁L, Matrix.mul_one, hBU_L]
  · dsimp [U]
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
    change (B_Uᴴ.mulVec y₁) 2 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B_U, hy₁_2]
  · dsimp [U]
    rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
    change (B_Uᴴ.mulVec v₁) 2 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B_U, hv₁_2]
  · dsimp [U]
    rw [Matrix.conjTranspose_mul]
    have hass : B_Uᴴ * V₁ᴴ * (pureProj y - pureProj v) * (V₁ * B_U) =
        B_Uᴴ * (V₁ᴴ * (pureProj y - pureProj v) * V₁) * B_U := by
      simp only [Matrix.mul_assoc]
    rw [hass, hK₁_eq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · have h := congrFun (congrFun hU₂_diag 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, K₂,
        Matrix.of_apply] at h
      simpa [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2] using h
    · have h := congrFun (congrFun hU₂_diag 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, K₂,
        Matrix.of_apply] at h
      simpa [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2] using h
    · simp [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2]
    · have h := congrFun (congrFun hU₂_diag 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, K₂,
        Matrix.of_apply] at h
      simpa [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2] using h
    · have h := congrFun (congrFun hU₂_diag 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, K₂,
        Matrix.of_apply] at h
      simpa [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2] using h
    · simp [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2]
    · simp [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2]
    · simp [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2]
    · simp [B_U, Matrix.mul_apply, Fin.sum_univ_three, hK₁_row2, hK₁_col2]

/-- **Eigenbasis Bordered Normal Dilation Parameters (`K' = diag(t, -t, 0)`)**:
given `M : Matrix (Fin 3) (Fin 3) ℂ` with `M 0 0 = 0`, `y', v' : Fin 3 → ℂ` with
`y' 2 = v' 2 = 0`, `t > 0`, and
`Mᴴ * M - M * Mᴴ = pureProj y' - pureProj v' = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0]`,
there exist `φ, γ₀ : ℂ` with `star φ * φ = 1` and
`Mᴴ.mulVec y' - φ • (M.mulVec v') = star γ₀ • y' - (φ * γ₀) • v'`. -/
private theorem exists_bordered_normal_params_in_eigenbasis
    {M : Matrix (Fin 3) (Fin 3) ℂ} (hM00 : M 0 0 = 0)
    {y' v' : Fin 3 → ℂ} (hy2 : y' 2 = 0) (hv2 : v' 2 = 0)
    {t : ℝ} (ht_pos : 0 < t)
    (hMK : Mᴴ * M - M * Mᴴ = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0])
    (hPK : pureProj y' - pureProj v' = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0]) :
    ∃ (φ γ₀ : ℂ),
      star φ * φ = 1 ∧
      Mᴴ.mulVec y' - φ • (M.mulVec v') = star γ₀ • y' - (φ * γ₀) • v' := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have ht_cne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
  -- Step 1: Structure of `(y', v')` from `pureProj y' - pureProj v' = diag(t, -t, 0)`.
  have hns_eq : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have hp00 : Complex.normSq (y' 0) - Complex.normSq (v' 0) = t := by
    have h := congrFun (congrFun hPK 0) 0
    simp only [Matrix.sub_apply, pureProj_apply, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.cons_val_zero, hns_eq] at h
    exact_mod_cast h
  have hp11 : Complex.normSq (y' 1) - Complex.normSq (v' 1) = -t := by
    have h := congrFun (congrFun hPK 1) 1
    simp only [Matrix.sub_apply, pureProj_apply, Matrix.diagonal_apply, ↓reduceIte,
      Matrix.cons_val_one, Matrix.cons_val_zero, hns_eq] at h
    exact_mod_cast h
  have hp01 : y' 0 * star (y' 1) = v' 0 * star (v' 1) := by
    have h := congrFun (congrFun hPK 0) 1
    simp only [Matrix.sub_apply, pureProj_apply, Matrix.diagonal_apply, Fin.isValue,
      zero_ne_one, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hprod_ns : Complex.normSq (y' 0) * Complex.normSq (y' 1) =
      Complex.normSq (v' 0) * Complex.normSq (v' 1) := by
    have h := congrArg Complex.normSq hp01
    simpa only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] using h
  have hns_y1_v0 : Complex.normSq (y' 1) = Complex.normSq (v' 0) := by
    have h1 : Complex.normSq (y' 0) = Complex.normSq (v' 0) + t := by linarith
    have h2 : Complex.normSq (v' 1) = Complex.normSq (y' 1) + t := by linarith
    rw [h1, h2] at hprod_ns
    have h3 : t * (Complex.normSq (y' 1) - Complex.normSq (v' 0)) = 0 := by
      linear_combination hprod_ns
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ht_ne)
  have hns_y0_v1 : Complex.normSq (y' 0) = Complex.normSq (v' 1) := by linarith
  have hv1_pos : 0 < Complex.normSq (v' 1) := by
    have hnn := Complex.normSq_nonneg (y' 1)
    linarith
  have hv1_ne : v' 1 ≠ 0 := fun h0 => ne_of_gt hv1_pos (by simp [h0])
  have hsv1_ne : star (v' 1) ≠ 0 := star_ne_zero.mpr hv1_ne
  let ω : ℂ := y' 0 * (star (v' 1))⁻¹
  have hω_normSq : Complex.normSq ω = 1 := by
    dsimp [ω]
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_conj, hns_y0_v1]
    exact mul_inv_cancel₀ (ne_of_gt hv1_pos)
  have hω_unit : star ω * ω = 1 := by
    rw [mul_comm, hns_eq, hω_normSq, Complex.ofReal_one]
  have hy0_eq : y' 0 = ω * star (v' 1) := by
    change y' 0 = (y' 0 * (star (v' 1))⁻¹) * star (v' 1)
    rw [inv_mul_cancel_right₀ hsv1_ne]
  have hy1_eq : y' 1 = ω * star (v' 0) := by
    have h1 : ω * star (y' 1) = v' 0 := by
      have h2 : (ω * star (y' 1)) * star (v' 1) = v' 0 * star (v' 1) := by
        calc
          (ω * star (y' 1)) * star (v' 1) = (ω * star (v' 1)) * star (y' 1) := by ring
          _ = v' 0 * star (v' 1) := by rw [← hy0_eq, hp01]
      exact mul_right_cancel₀ hsv1_ne h2
    have h2 : star ω * v' 0 = star (y' 1) := by
      rw [← h1, ← mul_assoc, hω_unit, one_mul]
    have h3 := congrArg star h2
    simpa only [star_mul', star_star] using h3.symm
  have hdet_yv : y' 0 * v' 1 - v' 0 * y' 1 = ω * (t : ℂ) := by
    rw [hy0_eq, hy1_eq]
    have hdiff_c : v' 1 * star (v' 1) - v' 0 * star (v' 0) = (t : ℂ) := by
      rw [hns_eq (v' 1), hns_eq (v' 0)]
      have hr : Complex.normSq (v' 1) - Complex.normSq (v' 0) = t := by linarith
      exact_mod_cast hr
    calc
      ω * star (v' 1) * v' 1 - v' 0 * (ω * star (v' 0))
          = ω * (v' 1 * star (v' 1) - v' 0 * star (v' 0)) := by ring
      _ = ω * (t : ℂ) := by rw [hdiff_c]
  have hω_ne : ω ≠ 0 := fun h0 => by
    have h := hω_unit; rw [h0, mul_zero] at h; exact one_ne_zero h.symm
  have hωt_ne : ω * (t : ℂ) ≠ 0 := mul_ne_zero hω_ne ht_cne
  -- Step 2: Structure of `M` from `M 0 0 = 0` and `Mᴴ * M - M * Mᴴ = diag(t, -t, 0)`.
  have hM11 : M 1 1 = 0 := by
    have htr1 : (M * (Mᴴ * M - M * Mᴴ)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
      have hcomm : (M * (Mᴴ * M)).trace = (M * (M * Mᴴ)).trace := by
        rw [← Matrix.mul_assoc M Mᴴ M, Matrix.trace_mul_comm (M * Mᴴ) M]
      exact sub_eq_zero.mpr hcomm
    rw [hMK] at htr1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Fin.sum_univ_three] at htr1
    dsimp at htr1
    rw [hM00] at htr1
    have h2 : (t : ℂ) * M 1 1 = 0 := by linear_combination -htr1
    exact (mul_eq_zero.mp h2).resolve_left ht_cne
  have hM_prod : M 0 2 * M 2 0 = M 1 2 * M 2 1 := by
    have htr2 : ((M * M) * (Mᴴ * M - M * Mᴴ)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
      have hcomm : ((M * M) * (Mᴴ * M)).trace = ((M * M) * (M * Mᴴ)).trace := by
        have hL : (M * M) * (Mᴴ * M) = (M * M * Mᴴ) * M := by simp only [Matrix.mul_assoc]
        have hR : (M * M) * (M * Mᴴ) = M * (M * M * Mᴴ) := by simp only [Matrix.mul_assoc]
        rw [hL, hR, Matrix.trace_mul_comm]
      exact sub_eq_zero.mpr hcomm
    rw [hMK] at htr2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at htr2
    have h0_rhs : (![(t : ℂ), -(t : ℂ), 0] : Fin 3 → ℂ) 2 = 0 := rfl
    rw [h0_rhs] at htr2
    dsimp at htr2
    rw [hM00, hM11] at htr2
    have h2 : (t : ℂ) * (M 0 2 * M 2 0 - M 1 2 * M 2 1) = 0 := by linear_combination htr2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht_cne)
  have hMK_01 : star (M 2 0) * M 2 1 = M 0 2 * star (M 1 2) := by
    have h := congrFun (congrFun hMK 0) 1
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
      hM00, hM11, star_zero, mul_zero, zero_mul, zero_add, add_zero] at h
    exact sub_eq_zero.mp h
  have hMK_22 : Complex.normSq (M 0 2) + Complex.normSq (M 1 2) =
      Complex.normSq (M 2 0) + Complex.normSq (M 2 1) := by
    have h := congrFun (congrFun hMK 2) 2
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte] at h
    have h0_rhs : (![(t : ℂ), -(t : ℂ), 0] : Fin 3 → ℂ) 2 = 0 := rfl
    rw [h0_rhs] at h
    have hre := congrArg Complex.re h
    have hsc : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, hns_eq, Complex.ofReal_re]
    have hcs : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      rw [hns_eq, Complex.ofReal_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.zero_re, hsc, hcs] at hre
    linarith
  have hns_02_21 : Complex.normSq (M 0 2) = Complex.normSq (M 2 1) := by
    have hprod : Complex.normSq (M 2 0) * Complex.normSq (M 2 1) =
        Complex.normSq (M 0 2) * Complex.normSq (M 1 2) := by
      have h := congrArg Complex.normSq hMK_01
      simpa only [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] using h
    have hprod_M : Complex.normSq (M 0 2) * Complex.normSq (M 2 0) =
        Complex.normSq (M 1 2) * Complex.normSq (M 2 1) := by
      have h := congrArg Complex.normSq hM_prod
      simpa only [Complex.normSq_mul] using h
    by_cases hsum0 : Complex.normSq (M 2 0) + Complex.normSq (M 1 2) = 0
    · have h20 : Complex.normSq (M 2 0) = 0 := by
        linarith [Complex.normSq_nonneg (M 2 0), Complex.normSq_nonneg (M 1 2)]
      have h12 : Complex.normSq (M 1 2) = 0 := by
        linarith [Complex.normSq_nonneg (M 2 0), Complex.normSq_nonneg (M 1 2)]
      linarith
    · have hid : (Complex.normSq (M 0 2) - Complex.normSq (M 2 1)) *
          (Complex.normSq (M 2 0) + Complex.normSq (M 1 2)) = 0 := by
        linear_combination hprod_M - hprod
      exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_right hsum0)
  have hns_12_20 : Complex.normSq (M 1 2) = Complex.normSq (M 2 0) := by linarith
  have hcross_M : star (M 0 2) * M 1 2 = M 2 0 * star (M 2 1) := by
    by_cases h02 : M 0 2 = 0
    · have h21_0 : M 2 1 = 0 :=
        Complex.normSq_eq_zero.mp (by rw [← hns_02_21, h02, Complex.normSq_zero])
      simp [h02, h21_0]
    · apply mul_left_cancel₀ h02
      have hsq_eq : M 0 2 * star (M 0 2) = M 2 1 * star (M 2 1) := by
        rw [hns_eq (M 0 2), hns_eq (M 2 1), hns_02_21]
      calc
        M 0 2 * (star (M 0 2) * M 1 2) = (M 0 2 * star (M 0 2)) * M 1 2 := by ring
        _ = (M 2 1 * star (M 2 1)) * M 1 2 := by rw [hsq_eq]
        _ = (M 1 2 * M 2 1) * star (M 2 1) := by ring
        _ = (M 0 2 * M 2 0) * star (M 2 1) := by rw [← hM_prod]
        _ = M 0 2 * (M 2 0 * star (M 2 1)) := by ring
  -- Step 3: Equal norms at row 2 give `φ` (`|φ|² = 1`) with `(Mᴴ y') 2 = φ * (M v') 2`.
  let a₂ : ℂ := (Mᴴ.mulVec y') 2
  let b₂ : ℂ := (M.mulVec v') 2
  have ha₂_exp : a₂ = ω * (star (M 0 2) * star (v' 1) + star (M 1 2) * star (v' 0)) := by
    change (Mᴴ.mulVec y') 2 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [Matrix.conjTranspose_apply, hy2, mul_zero, add_zero, hy0_eq, hy1_eq]
    ring
  have hb₂_exp : b₂ = M 2 0 * v' 0 + M 2 1 * v' 1 := by
    change (M.mulVec v') 2 = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [hv2, mul_zero, add_zero]
  have hns_a₂_b₂ : Complex.normSq a₂ = Complex.normSq b₂ := by
    have hc_eq : a₂ * star a₂ = b₂ * star b₂ := by
      rw [ha₂_exp, hb₂_exp]
      simp only [star_mul', star_add, star_star]
      have hω1 : ω * star ω = 1 := by rw [mul_comm]; exact hω_unit
      have h1 : M 0 2 * star (M 0 2) = M 2 1 * star (M 2 1) := by
        rw [hns_eq (M 0 2), hns_eq (M 2 1), hns_02_21]
      have h2 : M 1 2 * star (M 1 2) = M 2 0 * star (M 2 0) := by
        rw [hns_eq (M 1 2), hns_eq (M 2 0), hns_12_20]
      have hcross_conj : M 0 2 * star (M 1 2) = star (M 2 0) * M 2 1 := hMK_01.symm
      calc
        ω * (star (M 0 2) * star (v' 1) + star (M 1 2) * star (v' 0)) *
            (star ω * (M 0 2 * v' 1 + M 1 2 * v' 0))
            = (ω * star ω) *
                ((M 0 2 * star (M 0 2)) * (v' 1 * star (v' 1)) +
                 (M 1 2 * star (M 1 2)) * (v' 0 * star (v' 0)) +
                 (star (M 0 2) * M 1 2) * (v' 0 * star (v' 1)) +
                 (M 0 2 * star (M 1 2)) * (star (v' 0) * v' 1)) := by ring
        _ = (M 2 1 * star (M 2 1)) * (v' 1 * star (v' 1)) +
              (M 2 0 * star (M 2 0)) * (v' 0 * star (v' 0)) +
              (M 2 0 * star (M 2 1)) * (v' 0 * star (v' 1)) +
              (star (M 2 0) * M 2 1) * (star (v' 0) * v' 1) := by
                rw [hω1, one_mul, h1, h2, hcross_M, hcross_conj]
        _ = (M 2 0 * v' 0 + M 2 1 * v' 1) * (star (M 2 0) * star (v' 0) + star (M 2 1) * star (v' 1)) := by
              ring
    rw [hns_eq a₂, hns_eq b₂] at hc_eq
    exact_mod_cast hc_eq
  have hex_φ : ∃ φ : ℂ, star φ * φ = 1 ∧ a₂ = φ * b₂ := by
    by_cases hb0 : b₂ = 0
    · have ha0 : a₂ = 0 :=
        Complex.normSq_eq_zero.mp (by rw [hns_a₂_b₂, hb0, Complex.normSq_zero])
      exact ⟨1, by simp, by simp [ha0, hb0]⟩
    · refine ⟨a₂ * b₂⁻¹, ?_, by rw [inv_mul_cancel_right₀ hb0]⟩
      have hnb_ne : Complex.normSq b₂ ≠ 0 := fun h => hb0 (Complex.normSq_eq_zero.mp h)
      have hnb_cne : ((Complex.normSq b₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb_ne
      calc
        star (a₂ * b₂⁻¹) * (a₂ * b₂⁻¹)
            = (a₂ * star a₂) * (b₂ * star b₂)⁻¹ := by
                rw [star_mul', star_inv₀, mul_inv]; ring
        _ = 1 := by
                rw [hns_eq a₂, hns_eq b₂, hns_a₂_b₂, mul_inv_cancel₀ hnb_cne]
  obtain ⟨φ, hφ_unit, ha₂_φ⟩ := hex_φ
  -- Step 4: Cramer formula for `γ₀` solving rows `0` and `1` simultaneously.
  let r₀ : ℂ := star (M 1 0) * y' 1 - φ * M 0 1 * v' 1
  let r₁ : ℂ := star (M 0 1) * y' 0 - φ * M 1 0 * v' 0
  let ξ : ℂ := (ω * (t : ℂ))⁻¹ * (v' 1 * r₀ - v' 0 * r₁)
  let γ₀ : ℂ := star ξ
  have hst_γ₀ : star γ₀ = ξ := star_star ξ
  have hη_eq : -(φ * γ₀) = (ω * (t : ℂ))⁻¹ * (y' 0 * r₁ - y' 1 * r₀) := by
    apply mul_left_cancel₀ hωt_ne
    rw [mul_inv_cancel_left₀ hωt_ne]
    have hωt_ξ : (ω * (t : ℂ)) * ξ = v' 1 * r₀ - v' 0 * r₁ :=
      mul_inv_cancel_left₀ hωt_ne _
    have ht_ξ : (t : ℂ) * ξ =
        (v' 1 * star (v' 0) * star (M 1 0) - v' 0 * star (v' 1) * star (M 0 1)) +
        φ * star ω * (M 1 0 * v' 0 ^ 2 - M 0 1 * v' 1 ^ 2) := by
      apply mul_left_cancel₀ hω_ne
      have hL : ω * ((t : ℂ) * ξ) = (ω * (t : ℂ)) * ξ := by ring
      rw [hL, hωt_ξ]
      dsimp [r₀, r₁]
      rw [hy0_eq, hy1_eq]
      have hω1 : ω * (φ * star ω * (M 1 0 * v' 0 ^ 2 - M 0 1 * v' 1 ^ 2)) =
          φ * (ω * star ω) * (M 1 0 * v' 0 ^ 2 - M 0 1 * v' 1 ^ 2) := by ring
      have hω_r : ω * star ω = 1 := by rw [mul_comm]; exact hω_unit
      calc
        v' 1 * (star (M 1 0) * (ω * star (v' 0)) - φ * M 0 1 * v' 1) -
            v' 0 * (star (M 0 1) * (ω * star (v' 1)) - φ * M 1 0 * v' 0)
            = ω * (v' 1 * star (v' 0) * star (M 1 0) - v' 0 * star (v' 1) * star (M 0 1)) +
                φ * 1 * (M 1 0 * v' 0 ^ 2 - M 0 1 * v' 1 ^ 2) := by ring
        _ = ω * ((v' 1 * star (v' 0) * star (M 1 0) - v' 0 * star (v' 1) * star (M 0 1)) +
              φ * star ω * (M 1 0 * v' 0 ^ 2 - M 0 1 * v' 1 ^ 2)) := by
              rw [← hω_r]; ring
    have ht_γ₀ : (t : ℂ) * γ₀ =
        (star (v' 1) * v' 0 * M 1 0 - star (v' 0) * v' 1 * M 0 1) +
        star φ * ω * (star (M 1 0) * (star (v' 0)) ^ 2 - star (M 0 1) * (star (v' 1)) ^ 2) := by
      have hst := congrArg star ht_ξ
      have hst_t : star (t : ℂ) = (t : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have hst_sq : ∀ z : ℂ, star (z ^ 2) = (star z) ^ 2 := fun z => star_pow z 2
      simp only [star_mul', star_add, star_sub, star_star, hst_t, hst_sq] at hst
      change (t : ℂ) * star ξ = _
      linear_combination hst
    have hφ1 : φ * star φ = 1 := by rw [mul_comm]; exact hφ_unit
    have hr₀_def : r₀ = star (M 1 0) * y' 1 - φ * M 0 1 * v' 1 := rfl
    have hr₁_def : r₁ = star (M 0 1) * y' 0 - φ * M 1 0 * v' 0 := rfl
    calc
      (ω * (t : ℂ)) * (-(φ * γ₀)) = -ω * φ * ((t : ℂ) * γ₀) := by ring
      _ = -ω * φ * ((star (v' 1) * v' 0 * M 1 0 - star (v' 0) * v' 1 * M 0 1) +
            star φ * ω * (star (M 1 0) * (star (v' 0)) ^ 2 -
              star (M 0 1) * (star (v' 1)) ^ 2)) := by rw [ht_γ₀]
      _ = ω * φ * (v' 1 * star (v' 0) * M 0 1 - v' 0 * star (v' 1) * M 1 0) +
            (φ * star φ) * ω ^ 2 * (star (M 0 1) * (star (v' 1)) ^ 2 -
              star (M 1 0) * (star (v' 0)) ^ 2) := by ring
      _ = ω * φ * (v' 1 * star (v' 0) * M 0 1 - v' 0 * star (v' 1) * M 1 0) +
            1 * ω ^ 2 * (star (M 0 1) * (star (v' 1)) ^ 2 -
              star (M 1 0) * (star (v' 0)) ^ 2) := by rw [hφ1]
      _ = y' 0 * r₁ - y' 1 * r₀ := by
            rw [hr₀_def, hr₁_def, hy0_eq, hy1_eq]; ring
  refine ⟨φ, γ₀, hφ_unit, ?_⟩
  ext i
  rcases hfin3 i with rfl | rfl | rfl
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hst_γ₀]
    have hLHS : (Mᴴ.mulVec y') 0 - φ * (M.mulVec v') 0 = r₀ := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Matrix.conjTranspose_apply, hM00, hy2, hv2, star_zero, zero_mul, mul_zero,
        zero_add, add_zero, r₀]
      ring
    have hRHS : ξ * y' 0 - (φ * γ₀) * v' 0 = r₀ := by
      have h1 : ξ * y' 0 - (φ * γ₀) * v' 0 = ξ * y' 0 + (-(φ * γ₀)) * v' 0 := by ring
      rw [h1, hη_eq]
      dsimp [ξ]
      have h2 : (ω * (t : ℂ))⁻¹ * (v' 1 * r₀ - v' 0 * r₁) * y' 0 +
          (ω * (t : ℂ))⁻¹ * (y' 0 * r₁ - y' 1 * r₀) * v' 0 =
          (ω * (t : ℂ))⁻¹ * ((y' 0 * v' 1 - v' 0 * y' 1) * r₀) := by ring
      rw [h2, hdet_yv, inv_mul_cancel_left₀ hωt_ne]
    rw [hLHS, hRHS]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hst_γ₀]
    have hLHS : (Mᴴ.mulVec y') 1 - φ * (M.mulVec v') 1 = r₁ := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Matrix.conjTranspose_apply, hM11, hy2, hv2, star_zero, zero_mul, mul_zero,
        add_zero, r₁]
      ring
    have hRHS : ξ * y' 1 - (φ * γ₀) * v' 1 = r₁ := by
      have h1 : ξ * y' 1 - (φ * γ₀) * v' 1 = ξ * y' 1 + (-(φ * γ₀)) * v' 1 := by ring
      rw [h1, hη_eq]
      dsimp [ξ]
      have h2 : (ω * (t : ℂ))⁻¹ * (v' 1 * r₀ - v' 0 * r₁) * y' 1 +
          (ω * (t : ℂ))⁻¹ * (y' 0 * r₁ - y' 1 * r₀) * v' 1 =
          (ω * (t : ℂ))⁻¹ * ((y' 0 * v' 1 - v' 0 * y' 1) * r₁) := by ring
      rw [h2, hdet_yv, inv_mul_cancel_left₀ hωt_ne]
    rw [hLHS, hRHS]
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy2, hv2, mul_zero, sub_zero]
    exact sub_eq_zero.mpr ha₂_φ

/-- **`4 × 4` Bordered Normal Dilation Theorem for Birank `(4, 4)`**:
whenever `B : Matrix (Fin 3) (Fin 3) ℂ` and nonzero `y, v : Fin 3 → ℂ` satisfy
`Bᴴ * B - B * Bᴴ = pureProj y - pureProj v`, there exist `ζ : ℂ`, `w : Fin 3 → ℂ` (`w ≠ 0`),
and `α, β : ℂ` such that `(Bᴴ - ζ • 1).mulVec w = α • v` and
`(B - star ζ • 1).mulVec w = β • y`. -/
private theorem exists_bordered_normal_eigenvector_fin3
    {B : Matrix (Fin 3) (Fin 3) ℂ} {y v : Fin 3 → ℂ}
    (hy_ne : y ≠ 0)
    (hcomm : Bᴴ * B - B * Bᴴ = pureProj y - pureProj v) :
    ∃ (ζ : ℂ) (w : Fin 3 → ℂ) (α β : ℂ),
      w ≠ 0 ∧
      (Bᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w = α • v ∧
      (B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w = β • y := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have hfin4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
  by_cases hK0 : pureProj y - pureProj v = 0
  · have hBN : Bᴴ * B = B * Bᴴ := sub_eq_zero.mp (hcomm.trans hK0)
    obtain ⟨w, μ, hw_ne, hBw, hBhw⟩ := exists_simul_eigenvector_of_normal hBN
    refine ⟨star μ, w, 0, 0, hw_ne, ?_, ?_⟩
    · rw [Matrix.sub_mulVec, hBhw, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, zero_smul]
    · rw [Matrix.sub_mulVec, star_star, hBw, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self, zero_smul]
  · have htr_yv : star y ⬝ᵥ y = star v ⬝ᵥ v := by
      have htrL : (Bᴴ * B - B * Bᴴ).trace = 0 := by
        rw [Matrix.trace_sub, Matrix.trace_mul_comm Bᴴ B, sub_self]
      rw [hcomm] at htrL
      have htrR : (pureProj y - pureProj v).trace = star y ⬝ᵥ y - star v ⬝ᵥ v := by
        simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, pureProj_apply, dotProduct,
          Fin.sum_univ_three, Pi.star_apply]
        ring
      exact sub_eq_zero.mp (htrR ▸ htrL)
    obtain ⟨U, t, ht_pos, hUR, hUL, hy2, hv2, hUK⟩ :=
      exists_diag_unitary_of_rank2_traceless_diff htr_yv hK0
    let y' : Fin 3 → ℂ := Uᴴ.mulVec y
    let v' : Fin 3 → ℂ := Uᴴ.mulVec v
    have hy'_ne : y' ≠ 0 := by
      intro h0; apply hy_ne
      calc
        y = (U * Uᴴ).mulVec y := by rw [hUR, Matrix.one_mulVec]
        _ = U.mulVec y' := (Matrix.mulVec_mulVec y U Uᴴ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hPK : pureProj y' - pureProj v' = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0] := by
      rw [← hUK]
      dsimp [y', v']
      rw [Matrix.mul_sub, Matrix.sub_mul]
      have hp : ∀ x : Fin 3 → ℂ, Uᴴ * pureProj x * U = pureProj (Uᴴ.mulVec x) := by
        intro x
        have h := mul_pureProj_mul_conjTranspose Uᴴ x
        rwa [Matrix.conjTranspose_conjTranspose] at h
      rw [hp y, hp v]
    let B' : Matrix (Fin 3) (Fin 3) ℂ := Uᴴ * B * U
    let c₀ : ℂ := B' 0 0
    let M : Matrix (Fin 3) (Fin 3) ℂ := B' - c₀ • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    have hM00 : M 0 0 = 0 := by simp [M, c₀]
    have hB'K : B'ᴴ * B' - B' * B'ᴴ = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0] := by
      rw [← hUK, ← hcomm]
      have hB'h : B'ᴴ = Uᴴ * Bᴴ * U := by
        dsimp [B']
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hB'h]
      have h1 : (Uᴴ * Bᴴ * U) * (Uᴴ * B * U) = Uᴴ * (Bᴴ * B) * U := by
        calc
          (Uᴴ * Bᴴ * U) * (Uᴴ * B * U) = Uᴴ * Bᴴ * (U * Uᴴ) * B * U := by
            simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Bᴴ * B) * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h2 : (Uᴴ * B * U) * (Uᴴ * Bᴴ * U) = Uᴴ * (B * Bᴴ) * U := by
        calc
          (Uᴴ * B * U) * (Uᴴ * Bᴴ * U) = Uᴴ * B * (U * Uᴴ) * Bᴴ * U := by
            simp only [Matrix.mul_assoc]
          _ = Uᴴ * (B * Bᴴ) * U := by rw [hUR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul]
    have hMK : Mᴴ * M - M * Mᴴ = Matrix.diagonal ![(t : ℂ), -(t : ℂ), 0] := by
      rw [← hB'K]
      ext i j
      simp only [M, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_three, smul_eq_mul,
        star_sub, star_mul']
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
        simp <;> ring
    obtain ⟨φ, γ₀, hφ_unit, hvec_eq⟩ :=
      exists_bordered_normal_params_in_eigenbasis hM00 hy2 hv2 ht_pos hMK hPK
    -- Build the `4 × 4` normal dilation `N₄` of `M`.
    let to3 : Fin 4 → Fin 3 := fun i => if i = 0 then 0 else if i = 1 then 1 else 2
    let N₄ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j =>
      if i = 3 then
        if j = 3 then γ₀ else star φ * star (v' (to3 j))
      else
        if j = 3 then y' (to3 i) else M (to3 i) (to3 j)
    have hto3_0 : to3 0 = 0 := rfl
    have hto3_1 : to3 1 = 1 := rfl
    have hto3_2 : to3 2 = 2 := rfl
    have htr_y'v' : star y' ⬝ᵥ y' = star v' ⬝ᵥ v' := by
      have h0 : (pureProj y' - pureProj v').trace = 0 := by
        rw [hPK]
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      have h1 : (pureProj y' - pureProj v').trace = star y' ⬝ᵥ y' - star v' ⬝ᵥ v' := by
        simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, pureProj_apply, dotProduct,
          Fin.sum_univ_three, Pi.star_apply]
        ring
      exact sub_eq_zero.mp (h1 ▸ h0)
    have hN₄_normal : N₄ᴴ * N₄ = N₄ * N₄ᴴ := by
      have hMK_eq : Mᴴ * M - M * Mᴴ = pureProj y' - pureProj v' := hMK.trans hPK.symm
      have hBlock_tl : ∀ a b : Fin 3,
          (Mᴴ * M) a b + v' a * star (v' b) = (M * Mᴴ) a b + y' a * star (y' b) := by
        intro a b
        have h := congrFun (congrFun hMK_eq a) b
        simp only [Matrix.sub_apply, pureProj_apply] at h
        linear_combination h
      have hBlock_tr : ∀ a : Fin 3,
          (Mᴴ.mulVec y') a + φ * γ₀ * v' a = φ * (M.mulVec v') a + star γ₀ * y' a := by
        intro a
        have h := congrFun hvec_eq a
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
        linear_combination h
      have hφ_r : φ * star φ = 1 := by rw [mul_comm]; exact hφ_unit
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
      · have h := hBlock_tl 0 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 0 * star (v' 0)) * hφ_r
      · have h := hBlock_tl 0 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 0 * star (v' 1)) * hφ_r
      · have h := hBlock_tl 0 2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 0 * star (v' 2)) * hφ_r
      · have h := hBlock_tr 0
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h
      · have h := hBlock_tl 1 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 1 * star (v' 0)) * hφ_r
      · have h := hBlock_tl 1 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 1 * star (v' 1)) * hφ_r
      · have h := hBlock_tl 1 2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 1 * star (v' 2)) * hφ_r
      · have h := hBlock_tr 1
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h
      · have h := hBlock_tl 2 0
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 2 * star (v' 0)) * hφ_r
      · have h := hBlock_tl 2 1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 2 * star (v' 1)) * hφ_r
      · have h := hBlock_tl 2 2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h + (v' 2 * star (v' 2)) * hφ_r
      · have h := hBlock_tr 2
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination h
      · have h := congrArg star (hBlock_tr 0)
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          star_add, star_mul', star_star] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        linear_combination h
      · have h := congrArg star (hBlock_tr 1)
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          star_add, star_mul', star_star] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        linear_combination h
      · have h := congrArg star (hBlock_tr 2)
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          star_add, star_mul', star_star] at h
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        linear_combination h
      · simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply] at htr_y'v'
        simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star]
        linear_combination htr_y'v' -
          (star (v' 0) * v' 0 + star (v' 1) * v' 1 + star (v' 2) * v' 2) * hφ_unit
    obtain ⟨W, μ₀, hW_ne, hNW, hNhW⟩ := exists_simul_eigenvector_of_normal hN₄_normal
    let w' : Fin 3 → ℂ := fun j => W j.castSucc
    let s : ℂ := W 3
    have hMw' : M.mulVec w' + s • y' = μ₀ • w' := by
      ext j
      have hj := congrFun hNW j.castSucc
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hj
      rcases hfin3 j with rfl | rfl | rfl <;>
      · simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.of_apply, Fin.isValue,
          show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl, Pi.smul_apply, smul_eq_mul] at hj
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, w', s, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl]
        linear_combination hj
    have hMhw' : Mᴴ.mulVec w' + (φ * s) • v' = star μ₀ • w' := by
      ext j
      have hj := congrFun hNhW j.castSucc
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hj
      rcases hfin3 j with rfl | rfl | rfl <;>
      · simp only [N₄, hto3_0, hto3_1, hto3_2, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.isValue, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, star_mul', star_star,
          Fin.castSucc_zero, Fin.castSucc_one, show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl,
          Pi.smul_apply, smul_eq_mul] at hj
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_three,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, w', s, Fin.castSucc_zero, Fin.castSucc_one,
          show (2 : Fin 3).castSucc = (2 : Fin 4) by rfl]
        linear_combination hj
    have hw'_ne : w' ≠ 0 := by
      intro hw0
      have hs_ne : s ≠ 0 := by
        intro hs0; apply hW_ne
        ext k
        rcases hfin4 k with rfl | rfl | rfl | rfl
        · exact congrFun hw0 0
        · exact congrFun hw0 1
        · exact congrFun hw0 2
        · exact hs0
      have hsy : s • y' = 0 := by
        have h := hMw'
        rw [hw0, Matrix.mulVec_zero, zero_add, smul_zero] at h
        exact h
      exact hy'_ne ((smul_eq_zero.mp hsy).resolve_left hs_ne)
    let ζ : ℂ := star (μ₀ + c₀)
    let w : Fin 3 → ℂ := U.mulVec w'
    have hw_ne : w ≠ 0 := by
      intro hw0; apply hw'_ne
      calc
        w' = (Uᴴ * U).mulVec w' := by rw [hUL, Matrix.one_mulVec]
        _ = Uᴴ.mulVec w := (Matrix.mulVec_mulVec w' Uᴴ U).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    have hUw' : Uᴴ.mulVec w = w' := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hUL, Matrix.one_mulVec]
    have hUy' : U.mulVec y' = y := by
      dsimp [y']; rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
    have hUv' : U.mulVec v' = v := by
      dsimp [v']; rw [Matrix.mulVec_mulVec, hUR, Matrix.one_mulVec]
    have hB'w' : (B' - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w' = (-s) • y' := by
      have hB'eq : B' - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          M - μ₀ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have hst : star ζ = μ₀ + c₀ := star_star (μ₀ + c₀)
        rw [hst]; dsimp [M]; ext a b; simp [Matrix.sub_apply, Matrix.smul_apply]; ring
      rw [hB'eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext j
      have hj := congrFun hMw' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hj ⊢
      linear_combination hj
    have hB'hw' : (B'ᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w' = (-(φ * s)) • v' := by
      have hB'heq : B'ᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          Mᴴ - star μ₀ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
        have hζ : ζ = star μ₀ + star c₀ := star_add μ₀ c₀
        rw [hζ]; dsimp [M]
        ext a b
        by_cases hab : a = b
        · subst hab; simp; ring
        · simp [hab]
      rw [hB'heq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext j
      have hj := congrFun hMhw' j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul] at hj ⊢
      linear_combination hj
    refine ⟨ζ, w, -(φ * s), -s, hw_ne, ?_, ?_⟩
    · have hrel : U * (B'ᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
          (Bᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * U := by
        have hB'h : B'ᴴ = Uᴴ * Bᴴ * U := by
          dsimp [B']
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, hB'h]
        have h1 : U * (Uᴴ * Bᴴ * U) = (U * Uᴴ) * Bᴴ * U := by simp only [Matrix.mul_assoc]
        rw [h1, hUR, Matrix.one_mul]
      calc
        (Bᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w
            = ((Bᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * U).mulVec w' := by
                dsimp [w]; rw [Matrix.mulVec_mulVec]
        _ = (U * (B'ᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ))).mulVec w' := by rw [← hrel]
        _ = U.mulVec ((B'ᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w') :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = U.mulVec ((-(φ * s)) • v') := by rw [hB'hw']
        _ = (-(φ * s)) • v := by rw [Matrix.mulVec_smul, hUv']
    · have hrel : U * (B' - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
          (B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * U := by
        dsimp [B']
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul]
        have h1 : U * (Uᴴ * B * U) = (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
        rw [h1, hUR, Matrix.one_mul]
      calc
        (B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w
            = ((B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * U).mulVec w' := by
                dsimp [w]; rw [Matrix.mulVec_mulVec]
        _ = (U * (B' - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ))).mulVec w' := by rw [← hrel]
        _ = U.mulVec ((B' - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w') :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = U.mulVec ((-s) • y') := by rw [hB'w']
        _ = (-s) • y := by rw [Matrix.mulVec_smul, hUy']

/-- **Normalized `2 ⊗ 3` Block Schur Rank-`1` Lemma**:
if a `2 ⊗ 3` positive-semidefinite matrix `τ` has top-left `3 × 3` block `I_3` and its kernel has a
`2`-element linearly independent spanning set `{η₁, η₂}`, then its Schur complement
`C - Bᴴ * B` equals `pureProj v` for some `v ≠ 0`, and every `z ∈ ker τ` satisfies
`z₀ = -B z₁` and `⟨v, z₁⟩ = 0`. -/
private theorem normalized_block_schur_pureProj
    {τ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hτ : τ.PosSemidef)
    (h00 : ∀ i j : Fin 3, τ (0, i) (0, j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
    {η₁ η₂ : Fin 2 × Fin 3 → ℂ}
    (hk₁ : τ.mulVec η₁ = 0) (hk₂ : τ.mulVec η₂ = 0)
    (hindep : ∀ c₁ c₂ : ℂ, c₁ • η₁ + c₂ • η₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hspan : ∀ z : Fin 2 × Fin 3 → ℂ, τ.mulVec z = 0 → ∃ c₁ c₂ : ℂ, z = c₁ • η₁ + c₂ • η₂) :
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => τ (0, i) (1, j)
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => τ (1, i) (1, j)
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ C - Bᴴ * B = pureProj v ∧
      ∀ z : Fin 2 × Fin 3 → ℂ, τ.mulVec z = 0 →
        (fun j => z (0, j)) = -B.mulVec (fun j => z (1, j)) ∧
        star v ⬝ᵥ (fun j => z (1, j)) = 0 := by
  intro B C
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k => by fin_cases k <;> simp
  have h10 : ∀ i j : Fin 3, τ (1, i) (0, j) = Bᴴ i j := by
    intro i j
    have h := congrFun (congrFun hτ.1.eq (1, i)) (0, j)
    simpa [B, Matrix.conjTranspose_apply] using h.symm
  let S : Matrix (Fin 3) (Fin 3) ℂ := C - Bᴴ * B
  have hrow0 : ∀ (z : Fin 2 × Fin 3 → ℂ) (i : Fin 3),
      (τ.mulVec z) (0, i) = z (0, i) + (B.mulVec (fun j => z (1, j))) i := by
    intro z i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [h00, Matrix.one_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrow1 : ∀ (z : Fin 2 × Fin 3 → ℂ) (i : Fin 3),
      (τ.mulVec z) (1, i) =
        (Bᴴ.mulVec (fun j => z (0, j))) i + (C.mulVec (fun j => z (1, j))) i := by
    intro z i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [h10, Matrix.mulVec, dotProduct, C, Matrix.of_apply]
  let liftKer : (Fin 3 → ℂ) → (Fin 2 × Fin 3 → ℂ) := fun x p =>
    if p.1 = 0 then -(B.mulVec x) p.2 else x p.2
  have hlift0 : ∀ x : Fin 3 → ℂ, (fun j => liftKer x (0, j)) = -B.mulVec x := fun x => by
    ext j; simp [liftKer]
  have hlift1 : ∀ x : Fin 3 → ℂ, (fun j => liftKer x (1, j)) = x := fun x => by
    ext j; simp [liftKer]
  have hτ_lift0 : ∀ (x : Fin 3 → ℂ) (i : Fin 3), (τ.mulVec (liftKer x)) (0, i) = 0 := by
    intro x i
    rw [hrow0, hlift1]
    simp [liftKer]
  have hτ_lift1 : ∀ (x : Fin 3 → ℂ) (i : Fin 3),
      (τ.mulVec (liftKer x)) (1, i) = (S.mulVec x) i := by
    intro x i
    rw [hrow1, hlift0, hlift1, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    dsimp [S]
    rw [Matrix.sub_mulVec]
    simp only [Pi.sub_apply]
    ring
  have hS_psd : S.PosSemidef := by
    refine posSemidef_of_dotProduct_mulVec_nonneg fun x => ?_
    have hnn := hτ.dotProduct_mulVec_nonneg (liftKer x)
    have heq : star (liftKer x) ⬝ᵥ τ.mulVec (liftKer x) = star x ⬝ᵥ S.mulVec x := by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [hτ_lift0, hτ_lift1, mul_zero, Finset.sum_const_zero, zero_add]
      rfl
    rwa [heq] at hnn
  have hker_iff : ∀ z : Fin 2 × Fin 3 → ℂ,
      τ.mulVec z = 0 ↔
        (fun j => z (0, j)) = -B.mulVec (fun j => z (1, j)) ∧
        S.mulVec (fun j => z (1, j)) = 0 := by
    intro z
    constructor
    · intro hz
      have hz0 : (fun j => z (0, j)) = -B.mulVec (fun j => z (1, j)) := by
        ext i
        have h0i : (τ.mulVec z) (0, i) = 0 := congrFun hz (0, i)
        rw [hrow0] at h0i
        simp only [Pi.neg_apply]
        linear_combination h0i
      have hzeq : z = liftKer (fun j => z (1, j)) := by
        ext ⟨k, j⟩
        rcases hfin2 k with rfl | rfl
        · simpa [liftKer] using congrFun hz0 j
        · simp [liftKer]
      refine ⟨hz0, ?_⟩
      ext i
      have h1i : (τ.mulVec z) (1, i) = 0 := congrFun hz (1, i)
      rw [hzeq, hτ_lift1] at h1i
      exact h1i
    · rintro ⟨hz0, hSz1⟩
      have hzeq : z = liftKer (fun j => z (1, j)) := by
        ext ⟨k, j⟩
        rcases hfin2 k with rfl | rfl
        · simpa [liftKer] using congrFun hz0 j
        · simp [liftKer]
      rw [hzeq]
      ext ⟨k, i⟩
      rcases hfin2 k with rfl | rfl
      · exact hτ_lift0 _ i
      · rw [hτ_lift1]; exact congrFun hSz1 i
  let x₁ : Fin 3 → ℂ := fun j => η₁ (1, j)
  let x₂ : Fin 3 → ℂ := fun j => η₂ (1, j)
  have hSx₁ : S.mulVec x₁ = 0 := ((hker_iff η₁).mp hk₁).2
  have hSx₂ : S.mulVec x₂ = 0 := ((hker_iff η₂).mp hk₂).2
  have hindep_x : ∀ c₁ c₂ : ℂ, c₁ • x₁ + c₂ • x₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hcx
    let η : Fin 2 × Fin 3 → ℂ := c₁ • η₁ + c₂ • η₂
    have hη_ker : τ.mulVec η = 0 := by
      dsimp [η]; simp [Matrix.mulVec_add, Matrix.mulVec_smul, hk₁, hk₂]
    have hη1 : (fun j => η (1, j)) = 0 := hcx
    have hη0 : (fun j => η (0, j)) = 0 := by
      rw [((hker_iff η).mp hη_ker).1, hη1, Matrix.mulVec_zero, neg_zero]
    have hη_zero : η = 0 := by
      ext ⟨k, j⟩
      rcases hfin2 k with rfl | rfl
      · exact congrFun hη0 j
      · exact congrFun hη1 j
    exact hindep c₁ c₂ hη_zero
  have hspan_x : ∀ x : Fin 3 → ℂ, S.mulVec x = 0 → ∃ c₁ c₂ : ℂ, x = c₁ • x₁ + c₂ • x₂ := by
    intro x hSx
    have hlk : τ.mulVec (liftKer x) = 0 :=
      (hker_iff (liftKer x)).mpr ⟨by rw [hlift0, hlift1], by rwa [hlift1]⟩
    obtain ⟨c₁, c₂, hcomb⟩ := hspan (liftKer x) hlk
    refine ⟨c₁, c₂, ?_⟩
    ext j
    simpa [liftKer, x₁, x₂] using congrFun hcomb (1, j)
  obtain ⟨v, hv_ne, hS_eq⟩ :=
    psd_fin3_eq_pureProj_of_two_indep_ker hS_psd hSx₁ hSx₂ hindep_x hspan_x
  refine ⟨v, hv_ne, hS_eq, fun z hz => ?_⟩
  obtain ⟨hz0, hSz1⟩ := (hker_iff z).mp hz
  refine ⟨hz0, ?_⟩
  rw [hS_eq, pureProj_mulVec] at hSz1
  exact (smul_eq_zero.mp hSz1).resolve_right hv_ne
private theorem indep_of_orthog_nonzero {α : Type*} [Fintype α]
    {φ₁ φ₂ : α → ℂ} (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ ≠ 0) (horth : star φ₁ ⬝ᵥ φ₂ = 0) :
    ∀ c₁ c₂ : ℂ, c₁ • φ₁ + c₂ • φ₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
  intro c₁ c₂ hzero
  have hc₁ : c₁ = 0 := by
    have hd : star φ₁ ⬝ᵥ (c₁ • φ₁ + c₂ • φ₂) = 0 := by rw [hzero, dotProduct_zero]
    simp only [dotProduct_add, dotProduct_smul, horth, smul_eq_mul, mul_zero, add_zero] at hd
    exact (mul_eq_zero.mp hd).resolve_right (dotProduct_self_ne_zero_of_ne_zero hφ₁)
  subst hc₁
  rw [zero_smul, zero_add] at hzero
  exact ⟨rfl, (smul_eq_zero.mp hzero).resolve_right hφ₂⟩

private theorem localCongruence_one_left_ker_transfer
    {Q Q_inv : Matrix (Fin 3) (Fin 3) ℂ}
    (hQQ : Q * Q_inv = 1) (hQinvQ : Q_inv * Q = 1)
    {τ₀ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    {φ₁ φ₂ : Fin 2 × Fin 3 → ℂ}
    (hk₁ : τ₀.mulVec φ₁ = 0) (hk₂ : τ₀.mulVec φ₂ = 0)
    (hindep : ∀ c₁ c₂ : ℂ, c₁ • φ₁ + c₂ • φ₂ = 0 → c₁ = 0 ∧ c₂ = 0)
    (hspan : ∀ z : Fin 2 × Fin 3 → ℂ, τ₀.mulVec z = 0 → ∃ c₁ c₂ : ℂ, z = c₁ • φ₁ + c₂ • φ₂) :
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let τ := localCongruence I₂ Q τ₀
    let M := (I₂ ⊗ₖ Q_invᴴ)
    let η₁ := M.mulVec φ₁
    let η₂ := M.mulVec φ₂
    τ.mulVec η₁ = 0 ∧
      τ.mulVec η₂ = 0 ∧
      (∀ c₁ c₂ : ℂ, c₁ • η₁ + c₂ • η₂ = 0 → c₁ = 0 ∧ c₂ = 0) ∧
      (∀ z' : Fin 2 × Fin 3 → ℂ, τ.mulVec z' = 0 → ∃ c₁ c₂ : ℂ, z' = c₁ • η₁ + c₂ • η₂) ∧
      (∀ (z : Fin 2 × Fin 3 → ℂ) (u : Fin 2 → ℂ) (x : Fin 3 → ℂ),
        τ₀.mulVec z = 0 →
        τ.mulVec (M.mulVec z) = 0 ∧
          star z ⬝ᵥ vecTensor u x = star (M.mulVec z) ⬝ᵥ vecTensor u (Q.mulVec x)) := by
  intro I₂ τ M η₁ η₂
  let K : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := (I₂ ⊗ₖ Q)
  let K_inv : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := (I₂ ⊗ₖ Q_inv)
  have hKinvK : K_inv * K = 1 := by
    dsimp [K_inv, K, I₂]
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, hQinvQ, Matrix.one_kronecker_one]
  have hKhM : Kᴴ * M = 1 := by
    dsimp [K, M, I₂]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.conjTranspose_mul, hQinvQ, Matrix.conjTranspose_one, Matrix.one_kronecker_one]
  have hMKh : M * Kᴴ = 1 := by
    dsimp [K, M, I₂]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.conjTranspose_mul, hQQ, Matrix.conjTranspose_one, Matrix.one_kronecker_one]
  have hmap_ker : ∀ z : Fin 2 × Fin 3 → ℂ, τ₀.mulVec z = 0 → τ.mulVec (M.mulVec z) = 0 := by
    intro z hz
    change (K * τ₀ * Kᴴ).mulVec (M.mulVec z) = 0
    have h1 : Kᴴ.mulVec (M.mulVec z) = z := by
      rw [Matrix.mulVec_mulVec, hKhM, Matrix.one_mulVec]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, hz,
      Matrix.mulVec_zero]
  refine ⟨hmap_ker φ₁ hk₁, hmap_ker φ₂ hk₂, ?_, ?_, ?_⟩
  · intro c₁ c₂ hc
    have h1 : Kᴴ.mulVec (c₁ • η₁ + c₂ • η₂) = 0 := by rw [hc, Matrix.mulVec_zero]
    dsimp [η₁, η₂] at h1
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hKhM, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact hindep c₁ c₂ h1
  · intro z' hz'
    have hz₀ : τ₀.mulVec (Kᴴ.mulVec z') = 0 := by
      have h0 : K_inv.mulVec (τ.mulVec z') = 0 := by rw [hz', Matrix.mulVec_zero]
      change K_inv.mulVec ((K * τ₀ * Kᴴ).mulVec z') = 0 at h0
      have h1 : K_inv * (K * τ₀ * Kᴴ) = τ₀ * Kᴴ := by
        calc
          K_inv * (K * τ₀ * Kᴴ) = (K_inv * K) * (τ₀ * Kᴴ) := by simp only [Matrix.mul_assoc]
          _ = τ₀ * Kᴴ := by rw [hKinvK, Matrix.one_mul]
      rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec] at h0
      exact h0
    obtain ⟨c₁, c₂, hcomb⟩ := hspan (Kᴴ.mulVec z') hz₀
    refine ⟨c₁, c₂, ?_⟩
    have h2 : M.mulVec (Kᴴ.mulVec z') = z' := by
      rw [Matrix.mulVec_mulVec, hMKh, Matrix.one_mulVec]
    rw [← h2, hcomb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  · intro z u x hz
    refine ⟨hmap_ker z hz, ?_⟩
    have hz_back : z = Kᴴ.mulVec (M.mulVec z) := by
      rw [Matrix.mulVec_mulVec, hKhM, Matrix.one_mulVec]
    have hadj : ∀ a b : Fin 2 × Fin 3 → ℂ,
        star (Kᴴ.mulVec a) ⬝ᵥ b = star a ⬝ᵥ K.mulVec b := by
      intro a b
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hKv : K.mulVec (vecTensor u x) = vecTensor u (Q.mulVec x) := by
      dsimp [K, I₂]
      rw [kronecker_mulVec_vecTensor, Matrix.one_mulVec]
    conv_lhs => rw [hz_back]
    rw [hadj, hKv]
/-- **Birank-`(4, 4)` Product Orthogonality Lemma on `ℂ² ⊗ ℂ³`**:
if `ρ` is `IsPPT` and both `ker ρ` and `ker ρ^{T_B}` are `2`-dimensional (`rank ρ = rank ρ^{T_B} = 4`),
then either `ρ` is already separable (when its top-left `3 × 3` block is singular) or there exist
nonzero `u : Fin 2 → ℂ` and `w : Fin 3 → ℂ` with `u ⊗ w ⊥ ker ρ` and `u ⊗ star w ⊥ ker ρ^{T_B}`
(constructed via top-left block congruence to `I_3` and the `4 × 4` bordered normal dilation
`exists_bordered_normal_eigenvector_fin3`). -/
private theorem exists_product_orthog_ker_twoByThree_two_two
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hPPT : IsPPT ρ)
    {φ₁ φ₂ ψ₁ ψ₂ : Fin 2 × Fin 3 → ℂ}
    (hφ₁ : φ₁ ≠ 0) (hφ₂ : φ₂ ≠ 0) (horth₁ : star φ₁ ⬝ᵥ φ₂ = 0)
    (hkφ₁ : ρ.mulVec φ₁ = 0) (hkφ₂ : ρ.mulVec φ₂ = 0)
    (hspan₁ : ∀ z : Fin 2 × Fin 3 → ℂ, ρ.mulVec z = 0 → ∃ c₁ c₂ : ℂ, z = c₁ • φ₁ + c₂ • φ₂)
    (hψ₁ : ψ₁ ≠ 0) (hψ₂ : ψ₂ ≠ 0) (horth₂ : star ψ₁ ⬝ᵥ ψ₂ = 0)
    (hkψ₁ : (partialTransposeB ρ).mulVec ψ₁ = 0) (hkψ₂ : (partialTransposeB ρ).mulVec ψ₂ = 0)
    (hspan₂ : ∀ z : Fin 2 × Fin 3 → ℂ, (partialTransposeB ρ).mulVec z = 0 →
      ∃ c₁ c₂ : ℂ, z = c₁ • ψ₁ + c₂ • ψ₂) :
    IsSeparable ρ ∨
      ∃ (u : Fin 2 → ℂ) (w : Fin 3 → ℂ),
        u ≠ 0 ∧ w ≠ 0 ∧
        (∀ z : Fin 2 × Fin 3 → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u w = 0) ∧
        (∀ z : Fin 2 × Fin 3 → ℂ, (partialTransposeB ρ).mulVec z = 0 →
          star z ⬝ᵥ vecTensor u (star w) = 0) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => ρ (0, i) (0, j)
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have he₀ : e₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hA_quad : ∀ x : Fin 3 → ℂ,
      star (vecTensor e₀ x) ⬝ᵥ ρ.mulVec (vecTensor e₀ x) = star x ⬝ᵥ A.mulVec x := by
    intro x
    rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    have he₀1 : e₀ 1 = 0 := rfl
    have he₀0 : e₀ 0 = 1 := rfl
    simp only [vecTensor_apply, he₀0, he₀1, one_mul, zero_mul, Pi.star_apply, star_zero]
    rw [Finset.sum_const_zero, add_zero, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [vecTensor_apply, he₀0, he₀1, one_mul, zero_mul, mul_zero]
    rw [Finset.sum_const_zero, add_zero]
    simp [A, Matrix.mulVec, dotProduct]
  have hA : A.PosSemidef :=
    posSemidef_of_dotProduct_mulVec_nonneg fun x => by
      rw [← hA_quad x]; exact hPPT.1.dotProduct_mulVec_nonneg (vecTensor e₀ x)
  by_cases hkerA : ∃ w₀ : Fin 3 → ℂ, w₀ ≠ 0 ∧ A.mulVec w₀ = 0
  · rcases hkerA with ⟨w₀, hw₀_ne, hAw₀⟩
    have hq0 : star (vecTensor e₀ w₀) ⬝ᵥ ρ.mulVec (vecTensor e₀ w₀) = 0 := by
      rw [hA_quad, hAw₀, dotProduct_zero]
    have hρ0 : ρ.mulVec (vecTensor e₀ w₀) = 0 :=
      hPPT.1.dotProduct_mulVec_zero_iff.mp hq0
    exact Or.inl (isSeparable_twoByThree_of_product_kernel hPPT he₀ hw₀_ne (Or.inl hρ0))
  · have hA_triv : ∀ w₀ : Fin 3 → ℂ, A.mulVec w₀ = 0 → w₀ = 0 := by
      intro w₀ hw₀; by_contra hne; exact hkerA ⟨w₀, hne, hw₀⟩
    let U_A : Matrix (Fin 3) (Fin 3) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    have hUA_R : U_A * U_Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
    have hUA_L : U_Aᴴ * U_A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2
    let evA : Fin 3 → ℝ := hA.1.eigenvalues
    have hA_spec : A = U_A * Matrix.diagonal (fun a => (evA a : ℂ)) * U_Aᴴ :=
      hA.1.spectral_theorem
    have hevA_pos : ∀ a : Fin 3, 0 < evA a := by
      intro a
      refine lt_of_le_of_ne (hA.eigenvalues_nonneg a) fun h0 => ?_
      let ua : Fin 3 → ℂ := U_A.mulVec (Pi.single a 1)
      have hua_ne : ua ≠ 0 := by
        intro hua0
        have h1 : (U_Aᴴ * U_A).mulVec (Pi.single a (1 : ℂ)) = 0 := by
          rw [← Matrix.mulVec_mulVec]; dsimp [ua] at hua0; rw [hua0, Matrix.mulVec_zero]
        rw [hUA_L, Matrix.one_mulVec] at h1
        exact (one_ne_zero (α := ℂ)) (by simpa using congrFun h1 a)
      have hAua : A.mulVec ua = 0 := by
        let DA : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun b => (evA b : ℂ))
        have hspec' : A = U_A * DA * U_Aᴴ := hA_spec
        have hD0 : DA.mulVec (Pi.single a 1) = 0 := by
          ext b
          by_cases hb : b = a
          · subst hb; simp [DA, Matrix.mulVec_diagonal, ← h0]
          · simp [DA, Matrix.mulVec_diagonal, hb]
        dsimp [ua]
        rw [hspec', Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have h2 : U_Aᴴ.mulVec (U_A.mulVec (Pi.single a (1 : ℂ))) = Pi.single a 1 := by
          rw [Matrix.mulVec_mulVec, hUA_L, Matrix.one_mulVec]
        rw [h2, hD0, Matrix.mulVec_zero]
      exact hua_ne (hA_triv ua hAua)
    let d_pos : Fin 3 → ℝ := fun a => Real.sqrt (evA a)
    let d_inv : Fin 3 → ℝ := fun a => (Real.sqrt (evA a))⁻¹
    have hd_mul : ∀ a : Fin 3, (d_pos a : ℂ) * (d_inv a : ℂ) = 1 := fun a => by
      have hsq_ne : Real.sqrt (evA a) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hevA_pos a))
      exact_mod_cast mul_inv_cancel₀ hsq_ne
    have hd_inv_mul : ∀ a : Fin 3, (d_inv a : ℂ) * (d_pos a : ℂ) = 1 := fun a => by
      rw [mul_comm]; exact hd_mul a
    let D_inv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun a => (d_inv a : ℂ))
    let D_pos : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun a => (d_pos a : ℂ))
    have hD_inv_herm : D_invᴴ = D_inv := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D_inv, Complex.conj_ofReal]
      · simp [D_inv, hij, Ne.symm hij]
    let X_A : Matrix (Fin 3) (Fin 3) ℂ := U_A * D_inv
    let X_inv : Matrix (Fin 3) (Fin 3) ℂ := D_pos * U_Aᴴ
    have hX_inv_mul : X_inv * X_A = 1 := by
      calc
        (D_pos * U_Aᴴ) * (U_A * D_inv) = D_pos * (U_Aᴴ * U_A) * D_inv := by
          simp only [Matrix.mul_assoc]
        _ = D_pos * D_inv := by rw [hUA_L, Matrix.mul_one]
        _ = Matrix.diagonal (fun a => (d_pos a : ℂ) * (d_inv a : ℂ)) :=
          Matrix.diagonal_mul_diagonal _ _
        _ = 1 := by simp [hd_mul]
    have hX_mul_inv : X_A * X_inv = 1 := by
      have hDD : D_inv * D_pos = 1 := by
        calc
          D_inv * D_pos = Matrix.diagonal (fun a => (d_inv a : ℂ) * (d_pos a : ℂ)) :=
            Matrix.diagonal_mul_diagonal _ _
          _ = 1 := by simp [hd_inv_mul]
      calc
        (U_A * D_inv) * (D_pos * U_Aᴴ) = U_A * (D_inv * D_pos) * U_Aᴴ := by
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD, Matrix.mul_one, hUA_R]
    have hXA_A_XA : X_Aᴴ * A * X_A = 1 := by
      have hXAh : X_Aᴴ = D_inv * U_Aᴴ := by
        dsimp [X_A]; rw [Matrix.conjTranspose_mul, hD_inv_herm]
      have hspec' : A = U_A * Matrix.diagonal (fun a => (evA a : ℂ)) * U_Aᴴ := hA_spec
      rw [hXAh, hspec']
      calc
        (D_inv * U_Aᴴ) * (U_A * Matrix.diagonal (fun a => (evA a : ℂ)) * U_Aᴴ) * (U_A * D_inv)
            = D_inv * (U_Aᴴ * U_A) * Matrix.diagonal (fun a => (evA a : ℂ)) *
                (U_Aᴴ * U_A) * D_inv := by simp only [Matrix.mul_assoc]
        _ = D_inv * Matrix.diagonal (fun a => (evA a : ℂ)) * D_inv := by
              rw [hUA_L, Matrix.mul_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun a => (d_inv a : ℂ) * (evA a : ℂ) * (d_inv a : ℂ)) := by
              dsimp [D_inv]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        _ = 1 := by
              have hval : ∀ a : Fin 3, (d_inv a : ℂ) * (evA a : ℂ) * (d_inv a : ℂ) = 1 := fun a => by
                have hr : d_inv a * evA a * d_inv a = 1 := by
                  let r : ℝ := Real.sqrt (evA a)
                  have hsq : r * r = evA a := Real.mul_self_sqrt (le_of_lt (hevA_pos a))
                  have hsq_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hevA_pos a))
                  change r⁻¹ * evA a * r⁻¹ = 1
                  rw [← hsq]
                  calc
                    r⁻¹ * (r * r) * r⁻¹ = (r⁻¹ * r) * (r * r⁻¹) := by ring
                    _ = 1 * 1 := by rw [inv_mul_cancel₀ hsq_ne, mul_inv_cancel₀ hsq_ne]
                    _ = 1 := mul_one 1
                exact_mod_cast hr
              simp [hval]
    let I₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let σ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ := localCongruence I₂ X_Aᴴ ρ
    have hσ_PPT : IsPPT σ := isPPT_localCongruence I₂ X_Aᴴ hPPT
    have hσ_00 : ∀ i j : Fin 3, σ (0, i) (0, j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
      intro i j
      have hlc : σ (0, i) (0, j) = (X_Aᴴ * A * X_A) i j := by
        dsimp [σ, localCongruence, I₂]
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
        · have hR : ∀ b₂ : Fin 3,
              (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X_Aᴴ))ᴴ (0, b₂) (0, j) = X_A b₂ j := by
            intro b₂
            simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply]
          have hL : ∀ b₂ : Fin 3,
              (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X_Aᴴ) * ρ) (0, i) (0, b₂) =
                ∑ b₁ : Fin 3, X_Aᴴ i b₁ * A b₁ b₂ := by
            intro b₂
            rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 2)]
            · simp [Matrix.kroneckerMap_apply, A]
            · intro k₁ _ hk₁; simp [Matrix.kroneckerMap_apply, Ne.symm hk₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [hR, hL, Matrix.mul_apply]
        · intro k₂ _ hk₂
          have h0k : ¬ ((0 : Fin 2) = k₂) := Ne.symm hk₂
          simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, h0k]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlc, hXA_A_XA]
    have hPT_σ_eq : partialTransposeB σ = localCongruence I₂ X_Aᵀ (partialTransposeB ρ) := by
      dsimp [σ]
      rw [partialTransposeB_localCongruence, Matrix.conjTranspose_conjTranspose]
    have hPT_σ_00 : ∀ i j : Fin 3,
        (partialTransposeB σ) (0, i) (0, j) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
      intro i j
      change σ (0, j) (0, i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [hσ_00 j i]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hQ1_R : X_Aᴴ * X_invᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hX_inv_mul, Matrix.conjTranspose_one]
    have hQ1_L : X_invᴴ * X_Aᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hX_mul_inv, Matrix.conjTranspose_one]
    have hQ2_R : X_Aᵀ * X_invᵀ = 1 := by
      rw [← Matrix.transpose_mul, hX_inv_mul, Matrix.transpose_one]
    have hQ2_L : X_invᵀ * X_Aᵀ = 1 := by
      rw [← Matrix.transpose_mul, hX_mul_inv, Matrix.transpose_one]
    obtain ⟨hkσ₁, hkσ₂, hindσ, hspanσ, hpull₁⟩ :=
      localCongruence_one_left_ker_transfer hQ1_R hQ1_L hkφ₁ hkφ₂
        (indep_of_orthog_nonzero hφ₁ hφ₂ horth₁) hspan₁
    obtain ⟨hkpt₁, hkpt₂, hindpt, hspanpt, hpull₂⟩ :=
      localCongruence_one_left_ker_transfer hQ2_R hQ2_L hkψ₁ hkψ₂
        (indep_of_orthog_nonzero hψ₁ hψ₂ horth₂) hspan₂
    rw [← hPT_σ_eq] at hkpt₁ hkpt₂ hspanpt hpull₂
    let B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => σ (0, i) (1, j)
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => σ (1, i) (1, j)
    let B_pt : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (partialTransposeB σ) (0, i) (1, j)
    let C_pt : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => (partialTransposeB σ) (1, i) (1, j)
    obtain ⟨v, hv_ne, hSchur_v, hker_σ⟩ :=
      normalized_block_schur_pureProj hσ_PPT.1 hσ_00 hkσ₁ hkσ₂ hindσ hspanσ
    obtain ⟨y', hy'_ne, hSchur_y', hker_pt⟩ :=
      normalized_block_schur_pureProj hσ_PPT.2 hPT_σ_00 hkpt₁ hkpt₂ hindpt hspanpt
    let y : Fin 3 → ℂ := star y'
    have hy_ne : y ≠ 0 := star_ne_zero.mpr hy'_ne
    have hSchur_y : C - B * Bᴴ = pureProj y := by
      ext i j
      have h := congrFun (congrFun hSchur_y' j) i
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        C, partialTransposeB, Matrix.of_apply, pureProj_apply, y, Pi.star_apply,
        star_star] at h ⊢
      have hsum : (∑ x : Fin 3, star (σ (0, j) (1, x)) * σ (0, i) (1, x)) =
          ∑ x : Fin 3, B i x * star (B j x) :=
        Finset.sum_congr rfl fun x _ => by simp [B]; ring
      rw [hsum] at h
      linear_combination h
    have hcomm : Bᴴ * B - B * Bᴴ = pureProj y - pureProj v := by
      ext i j
      have h1 := congrFun (congrFun hSchur_v i) j
      have h2 := congrFun (congrFun hSchur_y i) j
      simp only [Matrix.sub_apply] at h1 h2 ⊢
      linear_combination h2 - h1
    obtain ⟨ζ, w', α, β, hw'_ne, hBhw', hBw'⟩ :=
      exists_bordered_normal_eigenvector_fin3 hy_ne hcomm
    let u : Fin 2 → ℂ := ![1, ζ]
    let w : Fin 3 → ℂ := X_invᴴ.mulVec w'
    have hu_ne : u ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hXAh_w : X_Aᴴ.mulVec w = w' := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, hQ1_R, Matrix.one_mulVec]
    have hw_ne : w ≠ 0 := fun hw0 => hw'_ne (by rw [← hXAh_w, hw0, Matrix.mulVec_zero])
    have hXAt_sw : X_Aᵀ.mulVec (star w) = star w' := by
      ext i
      have hi := congrArg star (congrFun hXAh_w i)
      simpa only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
        Pi.star_apply, star_sum, star_mul', star_star] using hi
    refine Or.inr ⟨u, w, hu_ne, hw_ne, ?_, ?_⟩
    · intro z hz
      obtain ⟨hz'_ker, hdot_eq⟩ := hpull₁ z u w hz
      rw [hdot_eq, hXAh_w]
      set z' := ((I₂ ⊗ₖ (X_invᴴ)ᴴ)).mulVec z
      obtain ⟨hz'0, hvh_z'1⟩ := hker_σ z' hz'_ker
      let z'₁ : Fin 3 → ℂ := fun j => z' (1, j)
      have hz'1_v : star z'₁ ⬝ᵥ v = 0 := by
        have h := congrArg star hvh_z'1
        simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
          mul_comm] using h
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = ζ := rfl
      have hz'0_apply : ∀ j : Fin 3, z' (0, j) = -(B.mulVec z'₁) j := fun j =>
        congrFun hz'0 j
      simp only [Pi.star_apply, vecTensor_apply, hu0, hu1, one_mul, hz'0_apply]
      have hcalc : (∑ j : Fin 3, star (-(B.mulVec z'₁) j) * w' j) +
          (∑ j : Fin 3, star (z'₁ j) * (ζ * w' j)) =
          -(star z'₁ ⬝ᵥ ((Bᴴ - ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w')) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Pi.star_apply,
          star_neg, star_add, star_mul', Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        ring
      change (∑ j : Fin 3, star (-(B.mulVec z'₁) j) * w' j) +
        (∑ j : Fin 3, star (z'₁ j) * (ζ * w' j)) = 0
      rw [hcalc, hBhw', dotProduct_smul, hz'1_v, smul_zero, neg_zero]
    · intro z hz
      obtain ⟨hz'_ker, hdot_eq⟩ := hpull₂ z u (star w) hz
      rw [hdot_eq, hXAt_sw]
      set z' := ((I₂ ⊗ₖ (X_invᵀ)ᴴ)).mulVec z
      obtain ⟨hz'0, hy'h_z'1⟩ := hker_pt z' hz'_ker
      let z'₁ : Fin 3 → ℂ := fun j => z' (1, j)
      have hz'1_y' : star z'₁ ⬝ᵥ y' = 0 := by
        have h := congrArg star hy'h_z'1
        simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
          mul_comm] using h
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hu0 : u 0 = 1 := rfl
      have hu1 : u 1 = ζ := rfl
      have hz'0_apply : ∀ j : Fin 3, z' (0, j) = -(B_pt.mulVec z'₁) j := fun j =>
        congrFun hz'0 j
      simp only [Pi.star_apply, vecTensor_apply, hu0, hu1, one_mul, hz'0_apply]
      have hB_pt_entry : ∀ i j : Fin 3, B_pt i j = B j i := fun i j => rfl
      have hcalc : (∑ j : Fin 3, star (-(B_pt.mulVec z'₁) j) * star (w' j)) +
          (∑ j : Fin 3, star (z'₁ j) * (ζ * star (w' j))) =
          -(star z'₁ ⬝ᵥ star ((B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w')) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, hB_pt_entry,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, Pi.star_apply,
          star_neg, star_add, star_sub, star_mul', star_star, star_one, star_zero,
          Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
        ring
      change (∑ j : Fin 3, star (-(B_pt.mulVec z'₁) j) * star (w' j)) +
        (∑ j : Fin 3, star (z'₁ j) * (ζ * star (w' j))) = 0
      have hstar_Bw' : star ((B - star ζ • (1 : Matrix (Fin 3) (Fin 3) ℂ)).mulVec w') =
          star β • y' := by
        rw [hBw', star_smul]
        have hsy : star y = y' := star_star y'
        rw [hsy]
      rw [hcalc, hstar_Bw', dotProduct_smul, hz'1_y', smul_zero, neg_zero]
/-- **Universal `2 ⊗ 3` PPT Product-Orthogonality Dichotomy**:
for every `2 ⊗ 3` `IsPPT` operator `ρ`, either `ρ` is already separable or there exist nonzero
local vectors `u : Fin 2 → ℂ` and `w : Fin 3 → ℂ` with `u ⊗ w ⊥ ker ρ` and
`u ⊗ star w ⊥ ker ρ^{T_B}`. -/
private theorem exists_product_orthog_ker_twoByThree
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    IsSeparable ρ ∨
      ∃ (u : Fin 2 → ℂ) (w : Fin 3 → ℂ),
        u ≠ 0 ∧ w ≠ 0 ∧
        (∀ z : Fin 2 × Fin 3 → ℂ, ρ.mulVec z = 0 → star z ⬝ᵥ vecTensor u w = 0) ∧
        (∀ z : Fin 2 × Fin 3 → ℂ, (partialTransposeB ρ).mulVec z = 0 →
          star z ⬝ᵥ vecTensor u (star w) = 0) := by
  rcases ker_gram_schmidt_trichotomy ρ with
    ⟨φ₁, hspan₁⟩ |
    ⟨φ₁, φ₂, hφ₁, hφ₂, horth₁, hkφ₁, hkφ₂, hspan₁⟩ |
    ⟨φ₀, φ₁, φ₂, hφ₀, hφ₁, hφ₂, h01, h02, h12, hk₀, hk₁, hk₂⟩
  · rcases ker_gram_schmidt_trichotomy (partialTransposeB ρ) with
      ⟨ψ₁, hspan₂⟩ |
      ⟨ψ₁, ψ₂, _, _, _, _, _, hspan₂⟩ |
      ⟨ψ₀, ψ₁, ψ₂, hψ₀, hψ₁, hψ₂, h01, h02, h12, hk₀, hk₁, hk₂⟩
    · refine Or.inr (exists_product_orthog_ker_twoByThree_two_le1 φ₁ 0 ψ₁ (fun z hz => ?_) hspan₂)
      obtain ⟨c, rfl⟩ := hspan₁ z hz
      exact ⟨c, 0, by simp⟩
    · have hspan₁_ptpt : ∀ z : Fin 2 × Fin 3 → ℂ,
          (partialTransposeB (partialTransposeB ρ)).mulVec z = 0 → ∃ c : ℂ, z = c • φ₁ := by
        rw [partialTransposeB_partialTransposeB]; exact hspan₁
      obtain ⟨u, w', hu_ne, hw'_ne, ho_pt, ho_ρ⟩ :=
        exists_product_orthog_ker_twoByThree_two_le1 ψ₁ ψ₂ φ₁ hspan₂ hspan₁_ptpt
      rw [partialTransposeB_partialTransposeB] at ho_ρ
      refine Or.inr ⟨u, star w', hu_ne, star_ne_zero.mpr hw'_ne, ho_ρ, ?_⟩
      rwa [star_star]
    · exact Or.inl
        (isSeparable_twoByThree_of_three_orthog_ker hPPT hψ₀ hψ₁ hψ₂ h01 h02 h12
          (Or.inr ⟨hk₀, hk₁, hk₂⟩))
  · rcases ker_gram_schmidt_trichotomy (partialTransposeB ρ) with
      ⟨ψ₁, hspan₂⟩ |
      ⟨ψ₁, ψ₂, hψ₁, hψ₂, horth₂, hkψ₁, hkψ₂, hspan₂⟩ |
      ⟨ψ₀, ψ₁, ψ₂, hψ₀, hψ₁, hψ₂, h01, h02, h12, hk₀, hk₁, hk₂⟩
    · exact Or.inr (exists_product_orthog_ker_twoByThree_two_le1 φ₁ φ₂ ψ₁ hspan₁ hspan₂)
    · exact exists_product_orthog_ker_twoByThree_two_two hPPT
        hφ₁ hφ₂ horth₁ hkφ₁ hkφ₂ hspan₁ hψ₁ hψ₂ horth₂ hkψ₁ hkψ₂ hspan₂
    · exact Or.inl
        (isSeparable_twoByThree_of_three_orthog_ker hPPT hψ₀ hψ₁ hψ₂ h01 h02 h12
          (Or.inr ⟨hk₀, hk₁, hk₂⟩))
  · exact Or.inl
      (isSeparable_twoByThree_of_three_orthog_ker hPPT hφ₀ hφ₁ hφ₂ h01 h02 h12
        (Or.inl ⟨hk₀, hk₁, hk₂⟩))

private def HasOrthogKerTwoByThree (k : ℕ)
    (A : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) : Prop :=
  ∃ v : Fin k → (Fin 2 × Fin 3 → ℂ),
    (∀ i : Fin k, v i ≠ 0) ∧
    (∀ i : Fin k, A.mulVec (v i) = 0) ∧
    (∀ i j : Fin k, i ≠ j → star (v i) ⬝ᵥ v j = 0)

private theorem hasOrthogKerTwoByThree_extend {k : ℕ}
    {A A' : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ}
    (hk : HasOrthogKerTwoByThree k A)
    (hpres : ∀ z : Fin 2 × Fin 3 → ℂ, A.mulVec z = 0 → A'.mulVec z = 0)
    {x : Fin 2 × Fin 3 → ℂ} (hx_ne : x ≠ 0) (hx_ker : A'.mulVec x = 0)
    (hx_orth : ∀ z : Fin 2 × Fin 3 → ℂ, A.mulVec z = 0 → star z ⬝ᵥ x = 0) :
    HasOrthogKerTwoByThree (k + 1) A' := by
  rcases hk with ⟨v, hv_ne, hv_ker, hv_orth⟩
  refine ⟨Fin.lastCases x v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa only [Fin.lastCases_last] using hx_ne
    · simpa only [Fin.lastCases_castSucc] using hv_ne i'
  · intro i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simpa only [Fin.lastCases_last] using hx_ker
    · simpa only [Fin.lastCases_castSucc] using hpres (v i') (hv_ker i')
  · intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact absurd rfl hij
      · intro _
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have h := congrArg star (hx_orth (v j') (hv_ker j'))
        simpa only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero,
          mul_comm] using h
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact hx_orth (v i') (hv_ker i')
      · intro hij
        simp only [Fin.lastCases_castSucc]
        exact hv_orth i' j' fun h => hij (by rw [h])

private theorem isSeparable_twoByThree_budget :
    ∀ (budget : ℕ) {k₁ k₂ : ℕ} {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ},
      IsPPT ρ →
      HasOrthogKerTwoByThree k₁ ρ →
      HasOrthogKerTwoByThree k₂ (partialTransposeB ρ) →
      5 ≤ k₁ + k₂ + budget →
      IsSeparable ρ
  | 0, k₁, k₂, ρ, hPPT, hk₁, hk₂, hbud => by
      by_cases h3 : 3 ≤ k₁
      · rcases hk₁ with ⟨v, hv_ne, hv_ker, hv_orth⟩
        let i₀ : Fin k₁ := ⟨0, by omega⟩
        let i₁ : Fin k₁ := ⟨1, by omega⟩
        let i₂ : Fin k₁ := ⟨2, by omega⟩
        exact isSeparable_twoByThree_of_three_orthog_ker hPPT
          (hv_ne i₀) (hv_ne i₁) (hv_ne i₂)
          (hv_orth i₀ i₁ (by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega))
          (hv_orth i₀ i₂ (by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega))
          (hv_orth i₁ i₂ (by intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega))
          (Or.inl ⟨hv_ker i₀, hv_ker i₁, hv_ker i₂⟩)
      · have h3' : 3 ≤ k₂ := by omega
        rcases hk₂ with ⟨v, hv_ne, hv_ker, hv_orth⟩
        let i₀ : Fin k₂ := ⟨0, by omega⟩
        let i₁ : Fin k₂ := ⟨1, by omega⟩
        let i₂ : Fin k₂ := ⟨2, by omega⟩
        exact isSeparable_twoByThree_of_three_orthog_ker hPPT
          (hv_ne i₀) (hv_ne i₁) (hv_ne i₂)
          (hv_orth i₀ i₁ (by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega))
          (hv_orth i₀ i₂ (by intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₂] at hv; omega))
          (hv_orth i₁ i₂ (by intro h; have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega))
          (Or.inr ⟨hv_ker i₀, hv_ker i₁, hv_ker i₂⟩)
  | b + 1, k₁, k₂, ρ, hPPT, hk₁, hk₂, hbud => by
      rcases exists_product_orthog_ker_twoByThree hPPT with
        hsep | ⟨u, w, hu_ne, hw_ne, horth₁, horth₂⟩
      · exact hsep
      · obtain ⟨ρ', hρ'_PPT, hsep_back, hpres₁, hpres₂, hnew⟩ :=
          ppt_product_rank_drop_step hPPT hu_ne hw_ne horth₁ horth₂
        apply hsep_back
        rcases hnew with ⟨x₁, hx₁_ne, hx₁_ker, hx₁_orth⟩ | ⟨x₂, hx₂_ne, hx₂_ker, hx₂_orth⟩
        · exact isSeparable_twoByThree_budget b hρ'_PPT
            (hasOrthogKerTwoByThree_extend hk₁ hpres₁ hx₁_ne hx₁_ker hx₁_orth)
            (let ⟨v, hv_ne, hv_ker, hv_orth⟩ := hk₂
             ⟨v, hv_ne, fun i => hpres₂ (v i) (hv_ker i), hv_orth⟩)
            (by omega)
        · exact isSeparable_twoByThree_budget b hρ'_PPT
            (let ⟨v, hv_ne, hv_ker, hv_orth⟩ := hk₁
             ⟨v, hv_ne, fun i => hpres₁ (v i) (hv_ker i), hv_orth⟩)
            (hasOrthogKerTwoByThree_extend hk₂ hpres₂ hx₂_ne hx₂_ker hx₂_orth)
            (by omega)

/-- **Woronowicz–Horodecki Qubit–Qutrit (`2 ⊗ 3`) PPT Separability Theorem (1976 / 1996)**:
every positive-partial-transpose (`IsPPT`) operator on `ℂ² ⊗ ℂ³` is separable (`IsSeparable ρ`). -/
theorem isSeparable_of_isPPT_twoByThree
    {ρ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    IsSeparable ρ :=
  isSeparable_twoByThree_budget 5 (k₁ := 0) (k₂ := 0) hPPT
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    (by decide)

/-- **Woronowicz (`M_2(ℂ) → M_3(ℂ)`) Positive-Map Decomposability Theorem (1976)**
(`IsKPositive 1` form): every `1`-positive linear map `Φ : M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable. -/
theorem isDecomposableMap_of_isOnePositive_fin2_fin3
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hΦ : IsKPositive 1 Φ) :
    IsDecomposableMap Φ :=
  (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (le_refl 1)).mpr
    (fun _ hPPT => isSeparable_of_isPPT_twoByThree hPPT) Φ hΦ

/-- **Woronowicz (`M_2(ℂ) → M_3(ℂ)`) Positive-Map Decomposability Theorem (1976)**
(bridged directly to `ChoiKraus.IsPositiveMap`): every positive linear map
`Φ : M_2(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable. -/
theorem isDecomposableMap_of_isPositive_fin2_fin3
    {Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hΦ : IsPositiveMap Φ) :
    IsDecomposableMap Φ :=
  isDecomposableMap_of_isOnePositive_fin2_fin3 ((isKPositive_one_iff_isPositiveMap Φ).mpr hΦ)

/-- **Woronowicz (`M_3(ℂ) → M_2(ℂ)`) Positive-Map Decomposability Theorem (1976)**
(`IsKPositive 1` form): every `1`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable. -/
theorem isDecomposableMap_of_isOnePositive_fin3_fin2
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : IsKPositive 1 Φ) :
    IsDecomposableMap Φ :=
  (isDecomposableMap_swapChoiMap_iff Φ).mp
    (isDecomposableMap_of_isOnePositive_fin2_fin3 ((isKPositive_swapChoiMap_iff 1 Φ).mpr hΦ))

/-- **Woronowicz (`M_3(ℂ) → M_2(ℂ)`) Positive-Map Decomposability Theorem (1976)**
(bridged directly to `ChoiKraus.IsPositiveMap`): every positive linear map
`Φ : M_3(ℂ) →ₗ[ℂ] M_2(ℂ)` is decomposable. -/
theorem isDecomposableMap_of_isPositive_fin3_fin2
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ}
    (hΦ : IsPositiveMap Φ) :
    IsDecomposableMap Φ :=
  isDecomposableMap_of_isOnePositive_fin3_fin2 ((isKPositive_one_iff_isPositiveMap Φ).mpr hΦ)

/-- **Woronowicz–Horodecki Qutrit–Qubit (`3 ⊗ 2`) PPT Separability Theorem (1976 / 1996)**:
every positive-partial-transpose (`IsPPT`) operator on `ℂ³ ⊗ ℂ²` is separable (`IsSeparable ρ`). -/
theorem isSeparable_of_isPPT_threeByTwo
    {ρ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ} (hPPT : IsPPT ρ) :
    IsSeparable ρ :=
  (forall_isKPositive_isDecomposableMap_iff_forall_isPPT_inSchmidtCone (le_refl 1)).mp
    (fun _ hΦ => isDecomposableMap_of_isOnePositive_fin3_fin2 hΦ) ρ hPPT

/-- **Yang–Leung–Tang Two-Qutrit (`M_3(ℂ) → M_3(ℂ)`) `2`-Positive Decomposability Theorem
(2016, Theorem 3.2)**: every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_3(ℂ)` is decomposable
(`IsDecomposableMap Φ`). -/
theorem isDecomposableMap_of_isTwoPositive_fin3_fin3
    {Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ}
    (hΦ : IsKPositive 2 Φ) :
    IsDecomposableMap Φ :=
  (twoPositive_decomposable_of_onePositive_decomposable
    (fun _ hκ => isDecomposableMap_of_isOnePositive_fin2_fin3 hκ)).1 Φ hΦ

/-- **Yang–Leung–Tang Two-Qutrit (`3 ⊗ 3`) PPT Schmidt-Number-`≤ 2` Theorem (2016,
Corollary 3.6 / Remark 3.7, resolving the Sanpera–Bruß–Lewenstein 2001 conjecture)**: every
positive-partial-transpose (`IsPPT`) operator on `ℂ³ ⊗ ℂ³` lies in `InSchmidtCone 2`. -/
theorem inSchmidtCone_two_of_isPPT_fin3_fin3
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hPPT : IsPPT ρ) :
    InSchmidtCone 2 ρ :=
  (twoPositive_decomposable_of_onePositive_decomposable
    (fun _ hκ => isDecomposableMap_of_isOnePositive_fin2_fin3 hκ)).2 ρ hPPT

end TruthMines.Core.InformationTheory.Quantum
