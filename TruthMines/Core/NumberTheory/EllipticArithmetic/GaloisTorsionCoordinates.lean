module

public import TruthMines.Core.NumberTheory.Arith.Galois
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Matrix coordinates for the elliptic torsion Galois action

The actual torsion subgroup of the affine Weierstrass point group is the
Mathlib torsion subgroup for the modulus, with the natural-multiple carrier
spelling retained to support the existing proofs without casts. The rational geometric action
comes from Mathlib's point map and the chosen additive basis identifies
it with the standard two-dimensional `ZMod` matrix representation.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve
open TruthMines.Core.NumberTheory.Transcendence

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

-- Torsion membership is written with natural scalar multiplication in the
-- existing coordinate calculations rather than with a cast to the integers.
/-- The native affine point torsion subgroup, retaining the definitionally
natural-scalar carrier via Mathlib's `AddSubgroup.copy`.
It is equal to `AddSubgroup.torsionBy W.Point (ℓ : ℤ)` by `AddSubgroup.copy_eq`. -/
def torsionAddSubgroup {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve.Affine F) (ℓ : ℕ) : AddSubgroup W.Point :=
  (AddSubgroup.torsionBy W.Point (ℓ : ℤ)).copy {P | ℓ • P = 0}
    (Set.ext fun P => (AddSubgroup.torsionBy.nsmul_iff (n := ℓ) (x := P)).symm)

/-- The invertible matrix attached to an additive automorphism in the standard
two-dimensional `ZMod` basis, via Mathlib's linear equivalence and GL.
The original nonzero-modulus hypothesis is retained for the coordinate API. -/
def addEquivToGL {ℓ : ℕ} [NeZero ℓ] (e : (Fin 2 → ZMod ℓ) ≃+ (Fin 2 → ZMod ℓ)) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) :=
  Matrix.GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (e.toLinearEquiv (ZMod.map_smul e)))

/-- Covariant action of `σ ∈ GQ` on the `ℓ`-torsion subgroup `W(qbar)[ℓ]`. -/
def galTorsionAut (W : WeierstrassCurve ℚ) (ℓ : ℕ) (σ : GQ) :
    torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ ≃+
      torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ where
  toFun P := ⟨Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.1, by
    change ℓ • Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  invFun P := ⟨Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.1, by
    change ℓ • Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.1 = 0
    rw [← map_nsmul, P.2, map_zero]⟩
  left_inv P := by
    apply Subtype.ext
    change Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom
      (Affine.Point.map (W' := W.toAffine) σ.toAlgHom P.val) = P.val
    rw [Affine.Point.map_map]
    have h : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id ℚ qbar := by
      apply AlgHom.ext
      intro x
      exact σ.symm_apply_apply x
    rw [h]
    exact Affine.Point.map_id (W' := W.toAffine) P.val
  right_inv P := by
    apply Subtype.ext
    change Affine.Point.map (W' := W.toAffine) σ.toAlgHom
      (Affine.Point.map (W' := W.toAffine) σ.symm.toAlgHom P.val) = P.val
    rw [Affine.Point.map_map]
    have h : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id ℚ qbar := by
      apply AlgHom.ext
      intro x
      exact σ.apply_symm_apply x
    rw [h]
    exact Affine.Point.map_id (W' := W.toAffine) P.val
  map_add' P Q := by
    apply Subtype.ext
    exact map_add (Affine.Point.map (W' := W.toAffine) σ.toAlgHom) P.1 Q.1

/-- Canonical `GL(2, ZMod ℓ)` Galois representation attached to any basis isomorphism
`Ψ : (Fin 2 → ZMod ℓ) ≃+ W(qbar)[ℓ]`. -/
def galoisTorsionRep {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ) :
    GQ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ) where
  toFun σ := addEquivToGL (Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm))
  map_one' := by
    ext i j
    have h1 : (Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom =
        AddMonoidHom.id _ := by
      apply AddMonoidHom.ext
      intro v
      have hid : galTorsionAut W ℓ 1 (Ψ v) = Ψ v := by
        apply Subtype.ext
        exact Affine.Point.map_id (W' := W.toAffine) (Ψ v).1
      change Ψ.symm (galTorsionAut W ℓ 1 (Ψ v)) = v
      rw [hid, Ψ.symm_apply_apply]
    change (LinearMap.toMatrix'
      ((Ψ.trans ((galTorsionAut W ℓ 1).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) i j
    rw [h1]
    change (LinearMap.toMatrix'
      (LinearMap.id : (Fin 2 → ZMod ℓ) →ₗ[ZMod ℓ] (Fin 2 → ZMod ℓ))) i j = _
    rw [LinearMap.toMatrix'_id]
  map_mul' σ τ := by
    ext i j
    change (LinearMap.toMatrix'
      ((Ψ.trans ((galTorsionAut W ℓ (σ * τ)).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j =
      (LinearMap.toMatrix'
        ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ) *
        LinearMap.toMatrix'
        ((Ψ.trans ((galTorsionAut W ℓ τ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)) i j
    rw [← LinearMap.toMatrix'_comp]
    have hcomp :
        (Ψ.trans ((galTorsionAut W ℓ (σ * τ)).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ =
          ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ).comp
            ((Ψ.trans ((galTorsionAut W ℓ τ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ) := by
      apply LinearMap.ext
      intro v
      have hmul_pt : galTorsionAut W ℓ (σ * τ) (Ψ v) =
          galTorsionAut W ℓ σ (galTorsionAut W ℓ τ (Ψ v)) := by
        apply Subtype.ext
        change Affine.Point.map (W' := W.toAffine) (σ * τ).toAlgHom (Ψ v).1 =
          Affine.Point.map (W' := W.toAffine) σ.toAlgHom
            (Affine.Point.map (W' := W.toAffine) τ.toAlgHom (Ψ v).1)
        have hmul : (σ * τ).toAlgHom = σ.toAlgHom.comp τ.toAlgHom :=
          AlgHom.ext fun x => AlgEquiv.mul_apply σ τ x
        rw [Affine.Point.map_map, hmul]
      change Ψ.symm (galTorsionAut W ℓ (σ * τ) (Ψ v)) =
        Ψ.symm (galTorsionAut W ℓ σ (Ψ (Ψ.symm (galTorsionAut W ℓ τ (Ψ v)))))
      rw [Ψ.apply_symm_apply, hmul_pt]
    rw [hcomp]

theorem galoisTorsionRep_mulVec_iff {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (σ : GQ) (v v' : Fin 2 → ZMod ℓ) :
    (galoisTorsionRep Ψ σ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec v = v' ↔
      Affine.Point.map (W' := W.toAffine) σ.toAlgHom (Ψ v).1 = (Ψ v').1 := by
  change (LinearMap.toMatrix'
    ((Ψ.trans ((galTorsionAut W ℓ σ).trans Ψ.symm)).toAddMonoidHom.toZModLinearMap ℓ)).mulVec v = v' ↔ _
  rw [LinearMap.toMatrix'_mulVec]
  change Ψ.symm (galTorsionAut W ℓ σ (Ψ v)) = v' ↔ _
  rw [AddEquiv.symm_apply_eq, Subtype.ext_iff]
  rfl


/-- Change of chosen additive basis for the genuine torsion representation.
This is the common matrix identity used by the existing regulator, determinant,
and trace arguments. -/
theorem galoisTorsionRep_changeBasis {W : WeierstrassCurve ℚ} {ℓ : ℕ} [NeZero ℓ]
    (Ψ₁ Ψ₂ : (Fin 2 → ZMod ℓ) ≃+ torsionAddSubgroup (Affine.baseChange W.toAffine qbar) ℓ)
    (σ : GQ) :
    (galoisTorsionRep Ψ₂ σ).val =
      (addEquivToGL (Ψ₁.trans Ψ₂.symm)).val * (galoisTorsionRep Ψ₁ σ).val *
        ((addEquivToGL (Ψ₁.trans Ψ₂.symm))⁻¹).val := by
  let e_chg := Ψ₁.trans Ψ₂.symm
  let C_gl := addEquivToGL e_chg
  change (galoisTorsionRep Ψ₂ σ).val =
    C_gl.val * (galoisTorsionRep Ψ₁ σ).val * (C_gl⁻¹).val
  ext a b
  have hmv1 : (galoisTorsionRep Ψ₂ σ).val.mulVec (Pi.single b 1) =
      (C_gl.val * (galoisTorsionRep Ψ₁ σ).val * (C_gl⁻¹).val).mulVec (Pi.single b 1) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hC_inv : (C_gl⁻¹).val.mulVec (Pi.single b 1) = e_chg.symm (Pi.single b 1) :=
      LinearMap.toMatrix'_mulVec (e_chg.symm.toAddMonoidHom.toZModLinearMap _) (Pi.single b 1)
    rw [hC_inv]
    set w₀ := e_chg.symm (Pi.single b 1)
    have hΨ₁_w₀ : (Ψ₁ w₀).1 = (Ψ₂ (Pi.single b 1)).1 := by
      dsimp [w₀, e_chg]
      rw [Ψ₁.apply_symm_apply]
    set w₁ := (galoisTorsionRep Ψ₁ σ).val.mulVec w₀
    have hw₁ : Affine.Point.map (W' := W.toAffine) σ.toAlgHom (Ψ₁ w₀).1 = (Ψ₁ w₁).1 :=
      (galoisTorsionRep_mulVec_iff Ψ₁ σ w₀ w₁).mp rfl
    have hC_w₁ : C_gl.val.mulVec w₁ = Ψ₂.symm (Ψ₁ w₁) :=
      LinearMap.toMatrix'_mulVec (e_chg.toAddMonoidHom.toZModLinearMap _) w₁
    rw [hC_w₁]
    apply (galoisTorsionRep_mulVec_iff Ψ₂ σ (Pi.single b 1) _).mpr
    rw [Ψ₂.apply_symm_apply]
    rwa [← hΨ₁_w₀]
  simpa [Matrix.mulVec_single_one] using congrFun hmv1 a

end TruthMines.Core.NumberTheory.EllipticArithmetic
