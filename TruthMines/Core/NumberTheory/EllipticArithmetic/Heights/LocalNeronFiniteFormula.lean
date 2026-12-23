module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronMultiplicativeHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronAdditiveOrbit
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Explicit Néron local heights at all finite places

Silverman's exact formula for a minimal Weierstrass equation uses the
genuine smooth specialization and the additive or multiplicative
division-polynomial corrections. The output uses the existing
discriminant-normalized local height. The two additive branches
use a weak inequality on norms, including torsion and residue
characteristics two and three.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (integers residue_eq_zero_iff_norm)
open LocalReduction
open scoped Classical Padic

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)

local notation "K" => v.place.Completion
local notation "O" => integers K

/-- The integral cusp translation used in the singular additive formula,
retaining the centered discriminant and two division-polynomial values. -/
theorem finitePlace_localNeronHeight_singularAdditive_centered (W : WeierstrassCurve K)
    [W.IsElliptic] [W.HasAdditiveReduction O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hSing : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W) :
    ∃ V : WeierstrassCurve K, V.a₆ = 0 ∧ ‖V.a₁‖ < 1 ∧ ‖V.a₂‖ < 1 ∧
      ‖V.a₃‖ < 1 ∧ ‖V.a₄‖ < 1 ∧ V.Δ = W.Δ ∧
      V.a₃ = 2*y+W.a₁*x+W.a₃ ∧ V.b₈ = W.Ψ₃.eval x ∧ ‖x‖ ≤ 1 ∧
      localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
        -Real.log ‖V.Δ‖ / 12 +
          (if ‖V.b₈‖ ≤ ‖V.a₃‖^3 then Real.log ‖V.a₃‖ / 3 else Real.log ‖V.b₈‖ / 8) := by
  obtain ⟨X,Y,hx,hy,hEq,hSingR⟩ := exists_integral_singular_specialization v W h hSing
  let U := W.integralModel O
  let ρ := residue O
  let f := algebraMap O K
  have hU : U.map f = W := baseChange_integralModel_eq O W
  have hC₄ : ρ U.c₄ = 0 := by
    by_contra hn
    have hc : (IsDiscreteValuationRing.maximalIdeal O).valuation K W.c₄ < 1 :=
      HasAdditiveReduction.additiveReduction
    exact hc.ne ((integralModel_residue_c4_ne_zero_iff W).1 hn)
  obtain ⟨s,hr₁,hr₂,hr₃,hr₄,hr₆⟩ := exists_centering_additive_specialization U X Y hEq hSingR hC₄
  let T : VariableChange O := ⟨1,X,s,Y⟩
  let C := T.map f
  let V := C • W
  have hV : (T • U).map f = V := by rw [← map_variableChange,hU]
  have hVint : V.IsIntegral O := ⟨⟨T • U,hV.symm⟩⟩
  have hcU : (C.u : K) = 1 := by simp [C,T,VariableChange.map,f]
  have hVmin : V.IsMinimal O := isMinimal_of_unitScale_integralChange W C hcU
  have hV₁ : ‖V.a₁‖ < 1 := by
    rw [← hV,map_a₁]
    exact residue_eq_zero_iff_norm.mp hr₁
  have hV₂ : ‖V.a₂‖ < 1 := by
    rw [← hV,map_a₂]
    exact residue_eq_zero_iff_norm.mp hr₂
  have hV₃ : ‖V.a₃‖ < 1 := by
    rw [← hV,map_a₃]
    exact residue_eq_zero_iff_norm.mp hr₃
  have hV₄ : ‖V.a₄‖ < 1 := by
    rw [← hV,map_a₄]
    exact residue_eq_zero_iff_norm.mp hr₄
  have hV₆ : V.a₆ = 0 := by
    rw [← hV,map_a₆]
    change f ((T • U).a₆) = 0
    rw [hr₆,map_zero]
  have hX : variableChangeX C 0 = x := by simp [variableChangeX,C,T,VariableChange.map,f,hx]
  have hY : variableChangeY C 0 0 = y := by simp [variableChangeY,C,T,VariableChange.map,f,hy]
  have h' : V.toAffine.Nonsingular 0 0 :=
    (variableChange_nonsingular_iff C W 0 0).mpr (by rwa [hX,hY])
  have hP : variableChangePointEquiv C W (Affine.Point.some 0 0 h') =
      Affine.Point.some x y h := by
    change variableChangePointFun C W (Affine.Point.some 0 0 h') = _
    simp only [variableChangePointFun,hX,hY]
  have hΔ : V.Δ = W.Δ := by
    change (C • W).Δ = W.Δ
    rw [variableChange_Δ,Units.val_inv_eq_inv_val,hcU,inv_one,one_pow,one_mul]
  have hB : V.a₃ = 2*y+W.a₁*x+W.a₃ := by
    change (C • W).a₃ = _
    simp [variableChange_a₃,C,T,VariableChange.map,f,hx,hy]
    ring
  have hC : V.b₈ = W.Ψ₃.eval x := by
    change (C • W).b₈ = _
    simp [variableChange_b₈,WeierstrassCurve.Ψ₃,C,T,VariableChange.map,f,hx]
    ring
  have hTr := localNeronHeight_variableChange (NormedField.toAbsoluteValue K) C W
    ⟨Affine.Point.some 0 0 h',by simp⟩
  have hQ : (⟨variableChangePointEquiv C W (Affine.Point.some 0 0 h'),by rw [hP]; simp⟩ :
      {P : W.toAffine.Point // P ≠ 0}) = ⟨Affine.Point.some x y h,by simp⟩ := Subtype.ext hP
  rw [hQ] at hTr
  have hx₁ : ‖x‖ ≤ 1 := hx ▸ X.property
  exact ⟨V,hV₆,hV₁,hV₂,hV₃,hV₄,hΔ,hB,hC,hx₁,hTr.trans
    (localNeronHeight_eq_of_centeredAdditive V hV₁ hV₂ hV₃ hV₄ hV₆ h')⟩

/-- Silverman's additive local formula on the genuine minimal equation
at every finite completion. The branch condition is the weak inequality
between the third and the cube of the second division-polynomial norms. -/
theorem finitePlace_localNeronHeight_of_additiveReduction (W : WeierstrassCurve K)
    [W.IsElliptic] [W.HasAdditiveReduction O] {x y : K} (h : W.toAffine.Nonsingular x y) :
    let b := ‖2*y+W.a₁*x+W.a₃‖
    let c := ‖W.Ψ₃.eval x‖
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      if Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W then
        (1/2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12
      else -Real.log ‖W.Δ‖ / 12 + (if c ≤ b^3 then Real.log b / 3 else Real.log c / 8) := by
  dsimp only
  by_cases hs : Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W
  · rw [ite_eq_left hs]
    exact finitePlace_localNeronHeight_eq_of_smooth v W h hs
  · rw [ite_eq_right hs]
    obtain ⟨V,_,_,_,_,_,hD,hB,hC,_,hExact⟩ :=
      finitePlace_localNeronHeight_singularAdditive_centered v W h hs
    simpa only [hD,hB,hC] using hExact

/-- Silverman's coordinate expression for the normalized local height on a
minimal finite-place model. Its value at the identity is an evaluation
convention; the equality below is on nonidentity points. -/
def finitePlaceHeightCoordinateFormula (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] (P : W.toAffine.Point) : ℝ :=
  match P with
  | .zero => 0
  | .some x y h =>
    let M := -Real.log ‖W.Δ‖
    let b := ‖2*y+W.a₁*x+W.a₃‖
    let c := ‖W.Ψ₃.eval x‖
    if Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W then
      (1/2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12
    else if W.HasMultiplicativeReduction O then
      let n := -Real.log (max b (Real.sqrt ‖W.Δ‖))
      M / 12 - n * (M - n) / (2*M)
    else
      M / 12 + (if c ≤ b^3 then Real.log b / 3 else Real.log c / 8)

private theorem additiveReduction_of_not_smooth_not_multiplicative (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hSing : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W)
    (hm : ¬ W.HasMultiplicativeReduction O) : W.HasAdditiveReduction O := by
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction (R := O) (W := W) with
    hGood | hMult | hAdd
  · exact (hSing (some_mem_placeNativeSmoothReductionSubgroup_of_goodReduction v W hGood h)).elim
  · exact (hm hMult).elim
  · exact hAdd

/-- The complete finite-place coordinate formula for the genuine
local Néron height, including all reduction types and all residue
characteristics. -/
theorem finitePlace_localNeronHeight_eq_coordinates (W : WeierstrassCurve K)
    [W.IsElliptic] [W.IsMinimal O] {P : W.toAffine.Point} (hP : P ≠ 0) :
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨P,hP⟩ =
      finitePlaceHeightCoordinateFormula v W P := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h =>
    by_cases hs : Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W
    · simpa only [finitePlaceHeightCoordinateFormula,ite_eq_left hs] using
        finitePlace_localNeronHeight_eq_of_smooth v W h hs
    · by_cases hm : W.HasMultiplicativeReduction O
      · let := hm
        simpa only [finitePlaceHeightCoordinateFormula,ite_eq_right hs,ite_eq_left hm] using
          finitePlace_localNeronHeight_of_multiplicativeReduction v W h
      · let := additiveReduction_of_not_smooth_not_multiplicative v W h hs hm
        simpa only [finitePlaceHeightCoordinateFormula,ite_eq_right hs,ite_eq_right hm] using
          finitePlace_localNeronHeight_of_additiveReduction v W h

/-- Apply the complete coordinate formula to the actual finite term of a
global elliptic point after any admissible minimalizing change. -/
theorem numberField_localNeronHeight_finitePlace_eq_coordinates (W : WeierstrassCurve A)
    [W.IsElliptic] (C : VariableChange K) [(C • W.baseChange K).IsMinimal O]
    {P : W.toAffine.Point} (hP : P ≠ 0) :
    let Q := (variableChangePointEquiv C (W.baseChange K)).symm (baseChangePointHom K W P)
    localNeronHeight v.place.abv W ⟨P,hP⟩ =
      finitePlaceHeightCoordinateFormula v (C • W.baseChange K) Q := by
  obtain ⟨hQ, he⟩ := numberField_localNeronHeight_eq_of_finitePlace_variableChange v W C hP
  exact he.trans (finitePlace_localNeronHeight_eq_coordinates v (C • W.baseChange K) hQ)

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
