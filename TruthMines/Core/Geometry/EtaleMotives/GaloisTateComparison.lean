module

public import TruthMines.Core.Geometry.EtaleMotives.TateModuleBridge
public import TruthMines.Core.NumberTheory.PadicHodge.IntegralKummer

/-!
# The Galois Tate module and étale μ-sections

The genuine topological Tate representation is identified with the
existing compatible global μ-sections over the separable field.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Geometry.EtaleMotives

open CategoryTheory AlgebraicGeometry Opposite
open TruthMines.Core.NumberTheory.PadicHodge
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Tate

variable (K L : Type) [Field K] [Field L] [Algebra K L] (ℓ : ℕ)

/-- The existing étale global-section group at the n-th level of the Tate tower. -/
abbrev muStage (n : ℕ) :=
  (muSheaf (Spec (.of L)) (ℓ^n)).obj.obj (op (terminalEtale (Spec (.of L))))

/-- The native roots on the Galois side and the existing étale μ-sections
are compared by Mathlib's global-sections isomorphism for affine schemes. -/
abbrev stageMuEquiv (n : ℕ) : tateStages K L ℓ n ≃+ muStage L ℓ n :=
  rootsOfUnityEquivMuGlobal L (ℓ^n)

theorem stageMuEquiv_transition (x : integralTateModule K L ℓ) (n : ℕ) :
    muPowTransitionGlobal (Spec (.of L)) ℓ n (stageMuEquiv K L ℓ (n+1) (x.val (n+1))) =
      stageMuEquiv K L ℓ n (x.val n) := by
  apply muPowTransitionGlobal_rootsOfUnityEquivMuGlobal_eq (fun j =>
    show rootsOfUnity (ℓ^j) L from x.val j)
  intro j
  have e := congrArg (fun t : tateStages K L ℓ j =>
    ((show rootsOfUnity (ℓ^j) L from t).val : L)) (x.prop j)
  exact e

theorem stageMuEquiv_symm_transition (x : muTateGlobal (Spec (.of L)) ℓ) (n : ℕ) :
    (tateTransition K L ℓ n).hom ((stageMuEquiv K L ℓ (n+1)).symm (x.val (n+1))) =
      (stageMuEquiv K L ℓ n).symm (x.val n) := by
  apply Subtype.ext
  apply Units.ext
  let ι := (Scheme.ΓSpecIso (CommRingCat.of L)).symm.commRingCatIsoToRingEquiv
  apply ι.injective
  have h := muPowTransitionGlobal_apply (Spec (.of L)) ℓ n (x.val (n+1))
  rw [x.prop n] at h
  have he := congrArg Units.val h
  rw [← (rootsOfUnityEquivMuGlobal L (ℓ^(n+1))).apply_symm_apply (x.val (n+1)),
    ← (rootsOfUnityEquivMuGlobal L (ℓ^n)).apply_symm_apply (x.val n)] at he
  change ι ((show rootsOfUnity (ℓ^n) L from (tateTransition K L ℓ n).hom
    ((stageMuEquiv K L ℓ (n+1)).symm (x.val (n+1)))).val.val) =
    ι ((show rootsOfUnity (ℓ^n) L from (stageMuEquiv K L ℓ n).symm (x.val n)).val.val)
  rw [tateTransition_apply, Units.val_pow_eq_pow_val, map_pow]
  exact he.symm

/-- The coefficient inverse limit on the Galois side is canonically the
existing inverse limit of μ-sections on Spec L, rather than a new choice
of torsion coefficients. -/
def integralTateEquivMuTateGlobal :
    integralTateModule K L ℓ ≃+ muTateGlobal (Spec (.of L)) ℓ where
  toFun x := ⟨fun n => stageMuEquiv K L ℓ n (x.val n), stageMuEquiv_transition K L ℓ x⟩
  invFun x := ⟨fun n => (stageMuEquiv K L ℓ n).symm (x.val n),
    stageMuEquiv_symm_transition K L ℓ x⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    exact (stageMuEquiv K L ℓ n).symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    funext n
    exact (stageMuEquiv K L ℓ n).apply_symm_apply _
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add (stageMuEquiv K L ℓ n) _ _

/-- Under this comparison the Galois action is exactly the action induced
on the existing étale global sections by automorphisms of the field. -/
theorem integralTateEquivMuTateGlobal_galois (g : Gal(L/K)) (x : integralTateModule K L ℓ) :
    integralTateEquivMuTateGlobal K L ℓ ((integralTateModule K L ℓ).ρ g x) =
      muTateGlobalMap ℓ g.toRingHom (integralTateEquivMuTateGlobal K L ℓ x) := by
  apply Subtype.ext
  funext n
  apply (stageMuEquiv K L ℓ n).symm.injective
  apply Subtype.ext
  apply Units.ext
  have he := muTateGlobalMap_apply_val ℓ g.toRingHom (integralTateEquivMuTateGlobal K L ℓ x) n
  rw [show (integralTateEquivMuTateGlobal K L ℓ x).val n = stageMuEquiv K L ℓ n (x.val n) from rfl] at he
  change ((show rootsOfUnity (ℓ^n) L from (stageMuEquiv K L ℓ n).symm
    ((muTateGlobalMap ℓ g.toRingHom (integralTateEquivMuTateGlobal K L ℓ x)).val n)).val : L) =
    g ((show rootsOfUnity (ℓ^n) L from (stageMuEquiv K L ℓ n).symm
      (stageMuEquiv K L ℓ n (x.val n))).val : L) at he
  rw [AddEquiv.symm_apply_apply] at he
  change ((show rootsOfUnity (ℓ^n) L from (stageMuEquiv K L ℓ n).symm
      (stageMuEquiv K L ℓ n (((integralTateModule K L ℓ).ρ g x).val n))).val : L) = _
  rw [AddEquiv.symm_apply_apply]
  exact he.symm

end Tate

end TruthMines.Core.Geometry.EtaleMotives
