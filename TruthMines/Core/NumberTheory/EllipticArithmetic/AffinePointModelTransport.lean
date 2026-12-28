module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange

/-! # Base-changed Weierstrass coordinate transport on actual affine points -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

/-- The base-changed point equivalence, natural in the extension field. -/
def baseChangedVariableChangePointEquiv {K L : Type*} [Field K] [Field L] [DecidableEq L]
    [Algebra K L] (C : VariableChange K) (W : WeierstrassCurve K) :
    ((C • W).toAffine ⁄ L).Point ≃+ (W.toAffine ⁄ L).Point :=
  let hbc : ((C • W).toAffine ⁄ L) = ((C.baseChange L) • W.baseChange L).toAffine := by
    change ((C • W).baseChange L).toAffine = ((C.baseChange L) • W.baseChange L).toAffine
    congr 1
    simpa [WeierstrassCurve.baseChange, VariableChange.baseChange] using
      (W.map_variableChange C (algebraMap K L)).symm
  (affineCurveEqPointEquiv hbc).trans
    ((variableChangePointEquiv (C.baseChange L) (W.baseChange L)).trans
      (affineCurveEqPointEquiv rfl))

theorem baseChangedVariableChangePointEquiv_comm_map
    {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂] [DecidableEq L₁] [DecidableEq L₂]
    [Algebra K L₁] [Algebra K L₂]
    (C : VariableChange K) (W : WeierstrassCurve K)
    (σ : L₁ →ₐ[K] L₂) (P : ((C • W).toAffine ⁄ L₁).Point) :
    baseChangedVariableChangePointEquiv C W (Point.map (W' := (C • W).toAffine) σ P) =
      Point.map (W' := W.toAffine) σ (baseChangedVariableChangePointEquiv C W P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    change Point.some _ _ _ = Point.map σ (Point.some _ _ _)
    rw [Point.map_some, Point.some.injEq]
    simp only [variableChangeX, variableChangeY, VariableChange.baseChange, VariableChange.map,
      Units.coe_map, MonoidHom.coe_ofClass, AlgHom.commutes, map_add, map_mul, map_pow]
    exact ⟨trivial, trivial⟩

theorem baseChangedVariableChangePointEquiv_symm_comm_map
    {K L₁ L₂ : Type*} [Field K] [Field L₁] [Field L₂] [DecidableEq L₁] [DecidableEq L₂]
    [Algebra K L₁] [Algebra K L₂]
    (C : VariableChange K) (W : WeierstrassCurve K)
    (σ : L₁ →ₐ[K] L₂) (P : (W.toAffine ⁄ L₁).Point) :
    (baseChangedVariableChangePointEquiv C W).symm (Point.map (W' := W.toAffine) σ P) =
      Point.map (W' := (C • W).toAffine) σ ((baseChangedVariableChangePointEquiv C W).symm P) := by
  apply (baseChangedVariableChangePointEquiv C W).injective
  rw [AddEquiv.apply_symm_apply, baseChangedVariableChangePointEquiv_comm_map,
    AddEquiv.apply_symm_apply]

end TruthMines.Core.NumberTheory.EllipticArithmetic
