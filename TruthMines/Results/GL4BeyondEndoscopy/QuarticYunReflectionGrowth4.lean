-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunGrowth4
public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDecay4

/-! # Actual global functional equation and full horizontal-strip growth

Reflection across the critical line is valid for the entire continuation
even at zeros of archimedean denominators, by using the entire reciprocal
Gamma factors. This supplies a contour-height bound without postulating
growth of a selected continuation.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Set Filter Polynomial
open scoped Classical Topology BigOperators
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem phase_reflect4 (s : ℂ) (h : quarticHorizontalPhase4 s) :
    quarticHorizontalPhase4 (1-s) := by
  unfold quarticHorizontalPhase4 at *
  rw [Complex.sub_im,Complex.one_im,zero_sub,Complex.ofReal_neg,neg_mul,
    Complex.exp_neg,h]
  norm_num

private theorem real_pow_complex_differentiable4 (D : ℝ) (hD : 0<D) :
    Differentiable ℂ (fun s : ℂ=>(D:ℂ)^(-s/2)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne')]
  fun_prop

private theorem entire_law_from_completion4 (D : ℝ) (hD : 0<D) (r : ℕ)
    (L Λ : ℂ→ℂ) (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hcomp : ∀ s : ℂ, 0<s.re → Λ s=(D:ℂ)^(s/2)*quarticYunGamma r s*L s) :
    ∀ s : ℂ, L s=(D:ℂ)^(-s/2)*(quarticYunGamma r s)⁻¹*Λ s := by
  let F := fun s : ℂ=>(D:ℂ)^(-s/2)*(quarticYunGamma r s)⁻¹*Λ s
  have hF : Differentiable ℂ F :=
    ((real_pow_complex_differentiable4 D hD).mul (differentiable_quarticYunGamma_inv r)).mul hΛ
  have h₁ : AnalyticOnNhd ℂ L univ := fun z _=>hL.analyticAt z
  have h₂ : AnalyticOnNhd ℂ F univ := fun z _=>hF.analyticAt z
  have hpos (s : ℂ) (hs : 0<s.re) : L s=F s := by
    dsimp [F]
    rw [hcomp s hs]
    have hD0 : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have hΓ := quarticYunGamma_ne_zero_of_re_pos r hs
    rw [show -s/2=-(s/2) by ring,Complex.cpow_neg]
    field_simp [hΓ,Complex.cpow_ne_zero_iff.mpr (Or.inl hD0)]
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_univ
    (mem_univ (2:ℂ)) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (0:ℝ)<(2:ℂ).re by norm_num)] with z hz
      exact hpos z hz)
  exact fun s=>he (mem_univ s)

/-- Exact reflection expressed only through the entire L and reciprocal
Gamma on the lower half-plane. -/
theorem quarticYunL_reflect4 (D : ℝ) (hD : 0<D) (r : ℕ)
    (L Λ : ℂ→ℂ) (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hcomp : ∀ s : ℂ, 0<s.re → Λ s=(D:ℂ)^(s/2)*quarticYunGamma r s*L s)
    (href : ∀ s : ℂ, Λ s=Λ (1-s)) (s : ℂ) (hs : s.re<1) :
    L s=(D:ℂ)^((1-2*s)/2)*(quarticYunGamma r (1-s)/quarticYunGamma r s)*L (1-s) := by
  rw [entire_law_from_completion4 D hD r L Λ hL hΛ hcomp s,href s,hcomp (1-s) (by simp; linarith)]
  have he : (D:ℂ)^((1-2*s)/2)=(D:ℂ)^(-s/2)*(D:ℂ)^((1-s)/2) := by
    rw [←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hD.ne')]
    congr 1
    ring
  rw [he,div_eq_mul_inv]
  ring

private theorem exists_gammaRatio_horizontal_bound4 (r : ℕ) (hr : r≤3)
    (a b : ℝ) (ha : 0<a) :
    ∃ C : ℝ, 0<C ∧ ∀ u : ℂ, a≤u.re → u.re≤b →
      ‖quarticYunGamma r u / quarticYunGamma r (1-u)‖≤C*Real.exp ((3*Real.pi/2)*|u.im|) := by
  let G := fun x : ℝ=>(2*(2*Real.pi)^(-x)*Real.Gamma x)^3
  have hc : ContinuousOn G (Icc a b) := by
    intro x hx
    have hx₀ := ha.trans_le hx.1
    have hp : (0:ℝ)<2*Real.pi := by positivity
    have hc₁ : ContinuousAt (fun t : ℝ=>(2*Real.pi)^(-t)) x := by
      simp_rw [Real.rpow_def_of_pos hp]
      exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id.neg)
    have hc₂ : ContinuousAt Real.Gamma x :=
      (Real.differentiableAt_Gamma fun n=>by linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt
    exact (((continuousAt_const.mul hc₁).mul hc₂).pow 3).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun u hu₁ hu₂=>?_⟩
  apply (norm_quarticYunGamma_ratio_le_of_re_pos r hr (ha.trans_le hu₁)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  exact (le_abs_self (G u.re)).trans ((hB _ ⟨hu₁,hu₂⟩).trans (le_max_left _ _))

section Quartic
variable (a : Fin 3 → ℤ) (c : ℤ)
local notation "P" => steinbergCharPoly 4 a c
local notation "E₀" => monogenicRationalAlgebra4 P
variable [Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
local notation "D" => |quarticDiscPoly (fun i=>(a i:ℝ)) (c:ℝ)|
local notation "r" => quarticRealSignatureR2 (fun i=>(a i:ℝ)) (c:ℝ)

/-- Uniform exponential growth on arbitrary horizontal strips at the
explicit phase-avoiding sequence, for the genuine quartic ideal series
with its actual entire functional equation. -/
theorem quarticYun_fullHorizontal4 (L Λ : ℂ→ℂ)
    (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hcomp : ∀ s : ℂ, 0<s.re → Λ s=completedQuarticYunL a c L s)
    (href : ∀ s : ℂ, Λ s=Λ (1-s))
    (hD : ∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ=>(quarticReducedCoeffZ a c (m+1):ℂ)/
      ((m+1:ℕ):ℂ)^s) (L s)) (x y : ℝ) :
    ∃ C M : ℝ, 0<C ∧ 0≤M ∧ ∀ s : ℂ, x≤s.re → s.re≤y → quarticHorizontalPhase4 s →
      ‖L s‖≤C*Real.exp (M*|s.im|) := by
  let b := max (1/2:ℝ) (max y (1-x))
  have hb : (1/2:ℝ)≤b := le_max_left _ _
  have hy : y≤b := (le_max_left _ _).trans (le_max_right _ _)
  have hx : 1-x≤b := (le_max_right _ _).trans (le_max_right _ _)
  have hr : r≤3 := by unfold quarticRealSignatureR2; split_ifs <;> decide
  have hD₀ : 0<D := abs_pos.mpr (quarticFieldDiscriminant4_ne_zero a c)
  obtain ⟨C,M,hC,hM,hpos⟩ := quarticYun_positiveHorizontal4 a c L hL hD (1/2) b (by norm_num) hb
  obtain ⟨B,hB,hΓ⟩ := exists_gammaRatio_horizontal_bound4 r hr (1/2) b (by norm_num)
  let F := fun t : ℝ=>D^(1/2-t)
  have hFc : Continuous F := by
    simp_rw [F,Real.rpow_def_of_pos hD₀]
    fun_prop
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=x) (b:=y)).exists_bound_of_continuousOn hFc.continuousOn
  let A' := max A 1
  have hA' : 0<A' := zero_lt_one.trans_le (le_max_right _ _)
  let C' := max C (A'*B*C)
  let M' := M+3*Real.pi/2
  have hC' : 0<C' := hC.trans_le (le_max_left _ _)
  have hM' : M≤M' := by dsimp [M']; linarith [Real.pi_pos]
  refine ⟨C',M',hC',hM.trans hM',fun s hs₁ hs₂ hp=>?_⟩
  by_cases hs : (1/2:ℝ)≤s.re
  · exact (hpos s hs (hs₂.trans hy) hp).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM' (abs_nonneg _))) (by positivity) hC'.le)
  · have hu : (1/2:ℝ)≤(1-s).re := by simp; linarith
    have hu' : (1-s).re≤b := by simp; linarith
    rw [quarticYunL_reflect4 D hD₀ r L Λ hL hΛ hcomp href s (by linarith),norm_mul,norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hD₀]
    have hpow : ((1-2*s)/2).re=1/2-s.re := by simp; ring
    rw [hpow]
    have hA'' : D^(1/2-s.re)≤A' :=
      (le_abs_self (F s.re)).trans ((hA _ ⟨hs₁,hs₂⟩).trans (le_max_left _ _))
    have huIm : |(1-s).im|=|s.im| := by simp
    have hG := hΓ (1-s) hu hu'
    have hP := hpos (1-s) hu hu' (phase_reflect4 s hp)
    rw [huIm,sub_sub_cancel] at hG
    rw [huIm] at hP
    calc
      _ ≤ A'*(B*Real.exp ((3*Real.pi/2)*|s.im|))*(C*Real.exp (M*|s.im|)) :=
        mul_le_mul (mul_le_mul hA'' hG (norm_nonneg _) hA'.le) hP (norm_nonneg _) (by positivity)
      _ = A'*B*C*(Real.exp ((3*Real.pi/2)*|s.im|)*Real.exp (M*|s.im|)) := by ring
      _ = A'*B*C*Real.exp (M'*|s.im|) := by rw [←Real.exp_add]; congr 2; dsimp [M']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

end Quartic
end TruthMines.Results.GL4BeyondEndoscopy
