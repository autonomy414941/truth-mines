module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightFinitePlace
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronMultiplicativeOrbit
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.NodalCriticalTranslation
import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscFiniteIndex
import Mathlib.Tactic.Ring

/-!
# Explicit local Néron heights at multiplicative reduction

Silverman's coordinate formula (Computing Heights on Elliptic Curves,
Theorem 5.2, multiplicative reduction) is proved on the genuine finite
completions, for split and nonsplit reduction in every residue characteristic.
The discriminant normalization of the existing height adds
`-log |Δ| / 12` to the unnormalized coordinate formula.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
  (integers mem_integers residue_eq_zero_iff_norm)
open LocalReduction
open scoped Classical Padic

variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)

local notation "K" => v.place.Completion
local notation "O" => integers K

private theorem unit_integral_c4_of_multiplicative (W : WeierstrassCurve K)
    [W.HasMultiplicativeReduction O] : IsUnit (W.integralModel O).c₄ := by
  let I := IsDiscreteValuationRing.maximalIdeal O
  have h : I.valuation K (algebraMap O K (W.integralModel O).c₄) = 1 := by
    rw [integralModel_c₄_eq O W]
    exact HasMultiplicativeReduction.multiplicativeReduction
  have hm : algebraMap O K (W.integralModel O).c₄ ∈ MonoidHom.mker (I.valuation K) := h
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hm
  obtain ⟨c,hc,he⟩ := hm
  exact (IsFractionRing.injective O K he) ▸ hc

private theorem localNeronHeight_singularMultiplicative (W : WeierstrassCurve K)
    [W.IsElliptic] [W.HasMultiplicativeReduction O] {x y : K} (h : W.toAffine.Nonsingular x y)
    (hSing : Affine.Point.some x y h ∉ placeNativeSmoothReductionSubgroup v W) :
    let M := -Real.log ‖W.Δ‖
    let n := -Real.log (max ‖2*y+W.a₁*x+W.a₃‖ (Real.sqrt ‖W.Δ‖))
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      M / 12 - n * (M - n) / (2*M) := by
  rcases nativeAffine_nonintegral_to_infinity W (normIntegral_of_isIntegral W) h with
    ⟨hx,hy⟩ | hInf
  · let X : O := ⟨x,mem_integers.mpr hx⟩
    let Y : O := ⟨y,mem_integers.mpr hy⟩
    let U := W.integralModel O
    let ρ := residue O
    let f := algebraMap O K
    have hU : U.map f = W := baseChange_integralModel_eq O W
    have hEq : U.toAffine.Equation X Y := by
      apply (U.toAffine.map_equation (IsFractionRing.injective O K) X Y).mp
      change (U.map f).toAffine.Equation x y
      rw [hU]
      exact h.1
    have hEqR := hEq.map ρ
    have hSingR : ¬ (U.map ρ).toAffine.Nonsingular (ρ X) (ρ Y) := by
      intro hn
      apply hSing
      exact ⟨.some (ρ X) (ρ Y) hn, X,Y,rfl,rfl,rfl,rfl⟩
    have hUnit := unit_integral_c4_of_multiplicative v W
    obtain ⟨r,t,hr,ht,h₃,h₄,h₆⟩ :=
      exists_translation_centering_nodalReduction U X Y hEqR hSingR hUnit
    let T : VariableChange O := ⟨1,r,0,t⟩
    let C := T.map f
    let V := C • W
    have hV : (T • U).map f = V := by
      rw [← map_variableChange,hU]
    have hv3 : V.a₃ = 0 := by
      rw [← hV,map_a₃]
      change f ((T • U).a₃) = 0
      rw [h₃,map_zero]
    have hv4 : V.a₄ = 0 := by
      rw [← hV,map_a₄]
      change f ((T • U).a₄) = 0
      rw [h₄,map_zero]
    have hsmall : ‖V.a₆‖ < 1 := by
      rw [← hV,map_a₆]
      exact residue_eq_zero_iff_norm.mp h₆
    have hcu : (C.u : K) = 1 := by simp [C,T,VariableChange.map,f]
    have hvΔ : V.Δ = W.Δ := by
      change (C • W).Δ = W.Δ
      rw [variableChange_Δ,Units.val_inv_eq_inv_val,hcu,inv_one,one_pow,one_mul]
    have hvc4 : V.c₄ = W.c₄ := by
      change (C • W).c₄ = W.c₄
      rw [variableChange_c₄,Units.val_inv_eq_inv_val,hcu,inv_one,one_pow,one_mul]
    have hc4 : ‖W.c₄‖ = 1 := by
      rw [← integralModel_c₄_eq O W]
      exact (valuationInteger_norm_eq_one_iff_residue_ne_zero U.c₄).mpr
        ((residue_ne_zero_iff_isUnit U.c₄).mpr hUnit)
    have hc4_b₂ : V.c₄ = V.b₂^2 := by simp [WeierstrassCurve.c₄,WeierstrassCurve.b₄,hv3,hv4]
    have hnormsq : ‖V.b₂‖ ^ 2 = 1 := by rw [← norm_pow,← hc4_b₂,hvc4,hc4]
    have hb : ‖V.b₂‖ = 1 := le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hnormsq,one_pow]))
      ((sq_le_sq₀ zero_le_one (norm_nonneg _)).1 (by rw [hnormsq,one_pow]))
    let x' := x - (r : K)
    let y' := y - (t : K)
    have hx' : ‖x'‖ < 1 := by
      change ‖((X-r : O) : K)‖ < 1
      exact (residue_eq_zero_iff_norm (x := X-r)).mp (by rw [map_sub,hr,sub_self])
    have hX : variableChangeX C x' = x := by simp [variableChangeX,C,T,VariableChange.map,f,x']
    have hY : variableChangeY C x' y' = y := by
      simp [variableChangeY,C,T,VariableChange.map,f,y']
    have h' : V.toAffine.Nonsingular x' y' :=
      (variableChange_nonsingular_iff C W x' y').mpr (by rwa [hX,hY])
    have hP : variableChangePointEquiv C W (Affine.Point.some x' y' h') =
        Affine.Point.some x y h := by
      change variableChangePointFun C W (Affine.Point.some x' y' h') = _
      simp only [variableChangePointFun,hX,hY]
    have hB : 2*y'+V.a₁*x'+V.a₃ = 2*y+W.a₁*x+W.a₃ := by
      change 2*y'+(C • W).a₁*x'+(C • W).a₃ = _
      simp [variableChange_a₁,variableChange_a₃,C,T,VariableChange.map,f,x',y']
      ring
    have hTr := localNeronHeight_variableChange (NormedField.toAbsoluteValue K) C W
      ⟨Affine.Point.some x' y' h',by simp⟩
    dsimp only
    have hQ : (⟨variableChangePointEquiv C W (Affine.Point.some x' y' h'),
        by rw [hP]; simp⟩ : {P : W.toAffine.Point // P ≠ 0}) =
          ⟨Affine.Point.some x y h,by simp⟩ := Subtype.ext hP
    rw [hQ] at hTr
    refine hTr.trans ?_
    simpa only [hvΔ,hB] using
      localNeronHeight_eq_of_centeredMultiplicative V hv3 hv4 hb hsmall h' hx'
  · exact (hSing ⟨0,hInf⟩).elim

/-- The exact local height on a minimal equation of multiplicative
reduction at a finite number-field completion. This combines the existing
smooth-reduction formula with Silverman's coordinate formula on the
singular branch. No splitting or residue-characteristic assumption is needed. -/
theorem finitePlace_localNeronHeight_of_multiplicativeReduction (W : WeierstrassCurve K)
    [W.IsElliptic] [W.HasMultiplicativeReduction O] {x y : K} (h : W.toAffine.Nonsingular x y) :
    let M := -Real.log ‖W.Δ‖
    let n := -Real.log (max ‖2*y+W.a₁*x+W.a₃‖ (Real.sqrt ‖W.Δ‖))
    localNeronHeight (NormedField.toAbsoluteValue K) W ⟨Affine.Point.some x y h, by simp⟩ =
      if Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W then
        (1/2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12
      else M / 12 - n * (M - n) / (2*M) := by
  dsimp only
  by_cases hs : Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W
  · rw [ite_eq_left hs]
    exact finitePlace_localNeronHeight_eq_of_smooth v W h hs
  · rw [ite_eq_right hs]
    exact localNeronHeight_singularMultiplicative v W h hs

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
