module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalTateMinimalRational

/-!
# Bounded local correction on any integral Weierstrass equation

Transport the exact correction from a Mathlib minimal model using
invariance of the actual local Néron height. The shift is integral and
minimality cannot increase discriminant depth. No minimalizing change
is an input to the finite-precision evaluation.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Classical

set_option autoImplicit false

variable {A : Type*} [Field A] [NumberField A] (v : FinPlace A)
local notation "K" => v.place.Completion
local notation "O" => integers K
local notation "I" => IsDiscreteValuationRing.maximalIdeal O

private theorem norm_le_one_of_dvr_valuation_le_one {x : K}
    (h : (I).valuation K x ≤ 1) : ‖x‖ ≤ 1 := by
  by_contra! hx
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hi : ‖x⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hx
  let X : O := ⟨x⁻¹,mem_integers.mpr hi.le⟩
  have hI : (I).valuation K (x⁻¹) < 1 :=
    (valuation_lt_one_iff_mem I X).mpr (mem_maximalIdeal_iff_norm.mpr hi)
  rw [map_inv₀] at hI
  have hp : 0 < (I).valuation K x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx₀)
  have hh := mul_lt_mul_of_pos_right hI hp
  rw [inv_mul_cancel₀ hp.ne', one_mul] at hh
  exact hh.not_ge h

private theorem minimalizing_scale_norm_le_one
    (W : WeierstrassCurve K) [W.IsElliptic] [W.IsIntegral O]
    (C : VariableChange K) [(C • W).IsMinimal O] : ‖(C.u : K)‖ ≤ 1 := by
  let V := C • W
  let z := (I).valuation K
  have hV : (C⁻¹ • V) = W := inv_smul_smul _ _
  have hInt : (C⁻¹ • V).IsIntegral O := hV ▸ inferInstance
  have hcmp : valuation_Δ_aux O W ≤ valuation_Δ_aux O V := by
    have hmax := IsMinimal.val_Δ_maximal (R := O) (W := V)
    by_contra! hn
    have hc := hmax.2 hInt (by simpa only [one_smul,hV] using hn.le)
    dsimp only at hc
    rw [one_smul,hV] at hc
    exact hn.not_ge hc
  have hval : z W.Δ ≤ z V.Δ := by
    have hc := (show (valuation_Δ_aux O W).val ≤ (valuation_Δ_aux O V).val from hcmp)
    rwa [valuation_Δ_aux_eq_of_isIntegral O W, valuation_Δ_aux_eq_of_isIntegral O V] at hc
  have hFormula : z V.Δ = (z (C.u : K))⁻¹ ^ 12 * z W.Δ := by
    change z (C • W).Δ = _
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, Valuation.map_mul, map_pow, map_inv₀]
  have hz : 0 < z W.Δ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr W.isUnit_Δ.ne_zero)
  refine norm_le_one_of_dvr_valuation_le_one v ?_
  change z (C.u : K) ≤ 1
  by_contra! h
  have hh := pow_lt_one₀ (inv_nonneg.mpr (zero_le_one.trans h.le))
    (inv_lt_one_of_one_lt₀ h) (by decide : 12 ≠ 0)
  have hf := mul_lt_mul_of_pos_right hh hz
  rw [← hFormula,one_mul] at hf
  exact hf.not_ge hval

private theorem integral_change_translation_norm_le_one
    (W : WeierstrassCurve K) [W.IsIntegral O] (C : VariableChange K) [(C • W).IsIntegral O]
    (hu : ‖(C.u : K)‖ ≤ 1) : ‖C.r‖ ≤ 1 := by
  let V := C • W
  let S : VariableChange K := ⟨C.u⁻¹,0,0,0⟩
  let T := S*C
  let u : O := ⟨(C.u : K),mem_integers.mpr hu⟩
  let U := V.integralModel O
  let B : WeierstrassCurve O := ⟨u*U.a₁,u^2*U.a₂,u^3*U.a₃,u^4*U.a₄,u^6*U.a₆⟩
  have hUV : U.map (algebraMap O K) = V := V.baseChange_integralModel_eq O
  have hB : B.map (algebraMap O K) = S • V := by
    ext <;>
      simp [B,S,u,variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
        variableChange_a₆,← hUV]
  let : (S • V).IsIntegral O := ⟨⟨B,hB.symm⟩⟩
  have hT : T • W = S • V := mul_smul _ _ _
  have huT : algebraMap O K ((1 : Oˣ) : O) = T.u := by
    simp [T,S,VariableChange.mul_def]
  obtain ⟨r,hr⟩ := r_integral_of_u_integral hT huT
  have hTr : T.r = C.r := by simp [T,S,VariableChange.mul_def]
  rw [hTr] at hr
  change (r : K) = C.r at hr
  exact hr ▸ r.property

private theorem tateDiscriminantOrder_variableChange (W : WeierstrassCurve K) [W.IsElliptic]
    (C : VariableChange K) :
    completionOrder v W.Δ =
      completionOrder v (C • W).Δ + 12 * completionOrder v (C.u : K) := by
  have hn := norm_ne_zero_iff.mpr W.isUnit_Δ.ne_zero
  have hu := norm_ne_zero_iff.mpr C.u.ne_zero
  have hL : 0 < Real.log v.step := Real.log_pos v.one_lt_step
  have hlog : Real.log ‖(C • W).Δ‖ =
      -12 * Real.log ‖(C.u : K)‖ + Real.log ‖W.Δ‖ := by
    rw [variableChange_Δ, Units.val_inv_eq_inv_val, norm_mul, norm_pow, norm_inv,
      Real.log_mul (pow_ne_zero _ (inv_ne_zero hu)) hn, Real.log_pow, Real.log_inv]
    ring
  rw [log_norm_eq_negative_completionOrder v (C • W).isUnit_Δ.ne_zero,
    log_norm_eq_negative_completionOrder v C.u.ne_zero,
    log_norm_eq_negative_completionOrder v W.isUnit_Δ.ne_zero] at hlog
  have he : (completionOrder v W.Δ : ℝ) =
      (completionOrder v (C • W).Δ : ℝ) + 12 * (completionOrder v (C.u : K) : ℝ) := by
    apply mul_right_cancel₀ hL.ne'
    linarith only [hlog]
  exact_mod_cast he

private theorem poleOrder_variableChange_le (C : VariableChange K) {x : K}
    (hu : ‖(C.u : K)‖ ≤ 1) (hr : ‖C.r‖ ≤ 1) :
    completionPoleOrder v (variableChangeX C x) ≤ completionPoleOrder v x := by
  have h1 : ‖(C.u : K)^2*x‖ ≤ ‖x‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)
  have h2 : max 1 ‖variableChangeX C x‖ ≤ max 1 ‖x‖ := by
    unfold variableChangeX
    exact max_le (le_max_left _ _)
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (h1.trans (le_max_right _ _)) (hr.trans (le_max_left _ _))))
  have h3 := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 _)) h2
  simp only [log_max_one_norm_eq_poleOrder] at h3
  have h4 := le_of_mul_le_mul_right h3 (Real.log_pos v.one_lt_step)
  exact_mod_cast h4

/-- Boundedness and rationality of the genuine local correction on every
integral model: `0 ≤ μ ≤ d/4` with denominator at most `max 1 d`.
This completes the model-independent assertions of Müller–Stoll, Lemma 4.3,
together with `discreteDuplicationLoss_bounds`. -/
theorem finiteTateCorrection_bounds_and_rational (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsIntegral O] (P : W.toAffine.Point) :
    let d := tateDiscriminantDepth v W
    let μ := finiteTateCorrection v W P
    (0 ≤ μ ∧ μ ≤ (d : ℝ)/4) ∧ ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 d ∧ μ = (a : ℝ)/b := by
  have hNonneg : 0 ≤ finiteTateCorrection v W P := by
    simpa [finiteTateCorrectionPartial] using (finiteTateCorrection_tail_interval v W P 0).1
  suffices h : (finiteTateCorrection v W P ≤ (tateDiscriminantDepth v W : ℝ)/4) ∧
      ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ b ≤ max 1 (tateDiscriminantDepth v W) ∧
        finiteTateCorrection v W P = (a : ℝ)/b by exact ⟨⟨hNonneg,h.1⟩,h.2⟩
  clear hNonneg
  obtain ⟨C,hC⟩ := W.exists_isMinimal O
  let V := C • W
  let : V.IsMinimal O := hC
  let e := variableChangePointEquiv C W
  obtain ⟨Q,rfl⟩ := e.surjective P
  let dW := tateDiscriminantDepth v W
  let dV := tateDiscriminantDepth v V
  let k := completionOrder v (C.u : K)
  have hu := minimalizing_scale_norm_le_one v W C
  have hr := integral_change_translation_norm_le_one v W C hu
  have hOrdOne : completionOrder v (1 : K) = 0 := by
    apply completionOrder_eq_of_norm_eq_step v
    simp
  have hk : 0 ≤ k := by
    rw [← hOrdOne]
    exact (completionOrder_le_iff_norm_le v one_ne_zero C.u.ne_zero).mpr (by simpa only [norm_one] using hu)
  have hdRel : (dW : ℤ) = (dV : ℤ) + 12*k := by
    rw [tateDiscriminantDepth_eq_order v W,tateDiscriminantDepth_eq_order v V]
    exact tateDiscriminantOrder_variableChange v W C
  have hdRelR : (dW : ℝ) = (dV : ℝ) + 12*(k : ℝ) := by exact_mod_cast hdRel
  have hd : dV ≤ dW := by exact_mod_cast (show (dV : ℤ) ≤ (dW : ℤ) by omega)
  obtain ⟨hBound,a,b,hb,hbD,hR⟩ := finiteTateCorrection_bounds_and_rational_of_isMinimal v V Q
  cases Q with
  | zero =>
    have hZero : e (Affine.Point.zero : V.toAffine.Point) = 0 := map_zero e
    rw [hZero,finiteTateCorrection_zero]
    exact ⟨by positivity,0,1,by decide,le_max_left _ _,by norm_num⟩
  | some x y hQ =>
    let x₀ := variableChangeX C x
    let y₀ := variableChangeY C x y
    have hP : W.toAffine.Nonsingular x₀ y₀ := (variableChange_nonsingular_iff C W x y).mp hQ
    let P₀ := Affine.Point.some x₀ y₀ hP
    have hEP : e (Affine.Point.some x y hQ) = P₀ := rfl
    rw [hEP]
    have hHeight := localNeronHeight_variableChange (NormedField.toAbsoluteValue K) C W
      ⟨Affine.Point.some x y hQ,by simp⟩
    have hPHeight : localNeronHeight (NormedField.toAbsoluteValue K) W ⟨P₀,by simp [P₀]⟩ =
        localNeronHeight (NormedField.toAbsoluteValue K) V ⟨Affine.Point.some x y hQ,by simp⟩ :=
      hHeight
    have hEqW := localNeronHeight_eq_of_finiteTateCorrection v W hP
    have hEqV := localNeronHeight_eq_of_finiteTateCorrection v V hQ
    have hL : 0 < Real.log v.step := Real.log_pos v.one_lt_step
    let mW := completionPoleOrder v x₀
    let mV := completionPoleOrder v x
    let j : ℤ := (mW : ℤ) - (mV : ℤ) + 2*k
    have hm : (mW : ℝ) ≤ (mV : ℝ) := by exact_mod_cast poleOrder_variableChange_le v C hu hr
    have hShift : finiteTateCorrection v W P₀ =
        finiteTateCorrection v V (Affine.Point.some x y hQ) + (j : ℝ) := by
      dsimp only at hEqW hEqV
      rw [hPHeight,hEqV] at hEqW
      rw [← tateDiscriminantDepth_eq_order v W,← tateDiscriminantDepth_eq_order v V,
        Int.cast_natCast,Int.cast_natCast,hdRelR] at hEqW
      apply mul_right_cancel₀ hL.ne'
      dsimp [j]
      push_cast
      linarith only [hEqW]
    constructor
    · rw [hShift]
      dsimp [j]
      push_cast
      have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [hdRelR,hBound,hm,hk']
    · rw [hShift,hR]
      refine ⟨a+j*b,b,hb,hbD.trans (max_le_max_left 1 hd),?_⟩
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
      push_cast
      field_simp [hb']

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
