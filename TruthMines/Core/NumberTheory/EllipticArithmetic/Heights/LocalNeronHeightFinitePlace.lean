module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.LocalNeronHeightSmooth
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.NumberFieldSmoothReduction

/-!
# Smooth-reduction Néron heights at finite places

Silverman's Appendix C.18, Theorem 18.3(b), is applied to the genuine
smooth-reduction subgroup at every finite completion of every number field.
Core's place norm and the existing base-change theorem identify this with
the corresponding finite term in the global Néron–Tate height decomposition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
open TruthMines.Core.NumberTheory.Arith.Local (integers)
open scoped Padic Classical

section FinitePlace
variable {A : Type*} [Field A] [NumberField A] {p : ℕ} [Fact p.Prime] (v : PPlace A p)
local notation "Kᵥ" => v.place.Completion

/-- Silverman C.18.3(b) on every finite number-field completion, including
nonsingular specializations at bad reduction. -/
theorem finitePlace_localNeronHeight_eq_of_smooth (W : WeierstrassCurve Kᵥ)
    [W.IsElliptic] [W.IsMinimal (integers Kᵥ)] {x y : Kᵥ} (h : W.toAffine.Nonsingular x y)
    (hP : Affine.Point.some x y h ∈ placeNativeSmoothReductionSubgroup v W) :
    localNeronHeight (NormedField.toAbsoluteValue Kᵥ) W ⟨Affine.Point.some x y h, by simp⟩ =
      (1 / 2 : ℝ) * Real.log (max 1 ‖x‖) - Real.log ‖W.Δ‖ / 12 :=
  localNeronHeight_eq_of_smoothSubgroup W (placeNativeSmoothReductionSubgroup v W)
    (fun _ h' ↦ h') h hP

private theorem finitePlace_localNeronHeight_eq_of_smoothPoint (W : WeierstrassCurve Kᵥ)
    [W.IsElliptic] [W.IsMinimal (integers Kᵥ)]
    (P : {P : W.toAffine.Point // P ≠ 0}) (hP : P.val ∈ placeNativeSmoothReductionSubgroup v W) :
    localNeronHeight (NormedField.toAbsoluteValue Kᵥ) W P =
      (1 / 2 : ℝ) * Real.log (max 1 ‖P.val.xRep 0‖) - Real.log ‖W.Δ‖ / 12 := by
  obtain ⟨P, hn⟩ := P
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    simpa using finitePlace_localNeronHeight_eq_of_smooth v W h hP

omit [Fact p.Prime] in
/-- The global local-height term agrees with the completed height after
any genuine Weierstrass change of coordinates. The transported point
remains nonidentity. Minimality is only needed for a formula subsequently
applied to the resulting local model. -/
theorem numberField_localNeronHeight_eq_of_finitePlace_variableChange
    (W : WeierstrassCurve A) [W.IsElliptic] (C : VariableChange Kᵥ)
    {P : W.toAffine.Point} (h₀ : P ≠ 0) :
    let Q := (variableChangePointEquiv C (W.baseChange Kᵥ)).symm (baseChangePointHom Kᵥ W P)
    ∃ hQ : Q ≠ 0, localNeronHeight v.place.abv W ⟨P,h₀⟩ =
      localNeronHeight (NormedField.toAbsoluteValue Kᵥ) (C • W.baseChange Kᵥ) ⟨Q,hQ⟩ := by
  let e := variableChangePointEquiv C (W.baseChange Kᵥ)
  let Q := e.symm (baseChangePointHom Kᵥ W P)
  have he : e Q = baseChangePointHom Kᵥ W P := e.apply_symm_apply _
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact h₀ (baseChangePointHom_injective Kᵥ W (he.symm.trans (map_zero _).symm))
  refine ⟨hQ,?_⟩
  rw [← localNeronHeight_baseChange_eq v.place.abv (NormedField.toAbsoluteValue Kᵥ)
    (fun t ↦ v.place.norm_algebraMap t)]
  rw [← localNeronHeight_variableChange (NormedField.toAbsoluteValue Kᵥ) C (W.baseChange Kᵥ)]
  congr 1
  exact Subtype.ext he.symm

/-- The global finite term can be evaluated on any explicitly chosen minimal
model after the actual Weierstrass variable change, without assuming the global
equation was already minimal at the place. -/
theorem numberField_localNeronHeight_eq_of_finitePlace_minimalChange
    (W : WeierstrassCurve A) [W.IsElliptic] (C : VariableChange Kᵥ)
    [(C • W.baseChange Kᵥ).IsMinimal (integers Kᵥ)]
    {P : W.toAffine.Point} (h₀ : P ≠ 0) :
    let Q := (variableChangePointEquiv C (W.baseChange Kᵥ)).symm (baseChangePointHom Kᵥ W P)
    Q ∈ placeNativeSmoothReductionSubgroup v (C • W.baseChange Kᵥ) →
      localNeronHeight v.place.abv W ⟨P, h₀⟩ =
        (1 / 2 : ℝ) * Real.log (max 1 ‖Q.xRep 0‖) - Real.log ‖(C • W.baseChange Kᵥ).Δ‖ / 12 := by
  dsimp only
  intro hs
  obtain ⟨hQ, he⟩ := numberField_localNeronHeight_eq_of_finitePlace_variableChange v W C h₀
  exact he.trans (finitePlace_localNeronHeight_eq_of_smoothPoint v (C • W.baseChange Kᵥ) ⟨_,hQ⟩ hs)

end FinitePlace

end TruthMines.Core.NumberTheory.EllipticArithmetic

end
