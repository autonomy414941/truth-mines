module

public import TruthMines.Core.Geometry.Hodge.HKR.AffineHochschildFormality

/-!
# The explicit affine Hochschild-to-forms map

Use the signed classical chains already identified with native diagonal
Tor. The actual exterior power of Kähler differentials is the target of
the normalized tensor-term maps. The chain and smooth quasi-isomorphism
requirements below are the early-feedback specification.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct

namespace TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar

universe u

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The term of exterior Kähler forms in the explicit comparison. -/
abbrev differentialWordForms (n : ℕ) := ⋀[A]^n Ω[A⁄k]

/-- The universal derivations followed by the exterior product. -/
def differentialWordMultilinear (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => A) (differentialWordForms A n) :=
  ((exteriorPower.ιMulti A n).toMultilinearMap.restrictScalars k).compLinearMap
    (fun _ => (KaehlerDifferential.D k A).toLinearMap)

/-- Factor the multilinear evaluation through the actual finite tensor. -/
def differentialWordTensor (n : ℕ) : interiorPiAlg A n →ₗ[k] differentialWordForms A n :=
  PiTensorProduct.lift (differentialWordMultilinear A n)

/-- The unscaled A-linear word evaluation on the existing signed chain term. -/
def rawDifferentialWordEvaluation (n : ℕ) :
    (classicalHochschildComplex A).X n ⟶ ModuleCat.of A (differentialWordForms A n) :=
  (classicalPiLevelIso A n).hom ≫ (leftTensorActionIso A (interiorPiAlg A n)).symm.toModuleIso.hom ≫
    ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.lift
      ((LinearMap.id : A →ₗ[A] A).smulRight (differentialWordTensor A n)))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the coefficient and finite tensor applies the universal
derivation precisely to the non-coefficient entries. -/
theorem rawDifferentialWordEvaluation_word (n : ℕ) (a : Fin (n + 1) → A) :
    rawDifferentialWordEvaluation A n (hochschildWord A n a) =
      a 0 • exteriorPower.ιMulti A n (fun j => KaehlerDifferential.D k A (a j.succ)) := by
  let v := TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : A →ₗ[A] A).smulRight (differentialWordTensor A n))
  change v ((leftTensorActionIso A (interiorPiAlg A n)).symm
    ((classicalPiLevelIso A n).hom (hochschildWord A n a))) = _
  rw [classicalPiLevelIso_word]
  change v (a 0 ⊗ₜ[k] (show interiorPiAlg A n from PiTensorProduct.tprod k (fun j => a j.succ))) = _
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  change a 0 • (PiTensorProduct.lift (differentialWordMultilinear A n))
      (PiTensorProduct.tprod k (fun j => a j.succ)) = _
  simp [differentialWordMultilinear]

section CharacteristicZero

variable {K : Type u} [Field K] (B : CommAlgCat.{u} K)

/-- The factorial-normalized classical Hochschild-to-forms map on a term. -/
def normalizedDifferentialWordEvaluation (n : ℕ) :
    (classicalHochschildComplex B).X n ⟶ ModuleCat.of B (differentialWordForms B n) :=
  rawDifferentialWordEvaluation B n ≫
    ModuleCat.ofHom (algebraMap K B ((Nat.factorial n : K)⁻¹) •
      (LinearMap.id : differentialWordForms B n →ₗ[B] differentialWordForms B n))

/-- Literal tensor words have the classical coefficient and factorial. -/
theorem normalizedDifferentialWordEvaluation_word (n : ℕ) (a : Fin (n + 1) → B) :
    normalizedDifferentialWordEvaluation B n (hochschildWord B n a) =
      algebraMap K B ((Nat.factorial n : K)⁻¹) •
        (a 0 • exteriorPower.ιMulti B n (fun j => KaehlerDifferential.D K B (a j.succ))) := by
  change algebraMap K B ((Nat.factorial n : K)⁻¹) •
    rawDifferentialWordEvaluation B n (hochschildWord B n a) = _
  rw [rawDifferentialWordEvaluation_word]

/-- Early-feedback goal, not a theorem: the explicit normalized term maps
form a quasi-isomorphism for smooth characteristic-zero algebras and
agree with the intrinsic Tor map after the proposed sign correction.
The classical bar contracts left minus right; the conormal convention
takes the opposite degree-one differential. -/
def normalizedAffineHKRGoal [CharZero K] [Algebra.Smooth K B] : Prop :=
  ∃ f : classicalHochschildComplex B ⟶ affineKahlerFormsComplex B,
    QuasiIso f ∧ (∀ n, f.f n = normalizedDifferentialWordEvaluation B n) ∧
      ∀ (n : ℕ) (x : relative K B n),
        (affineKahlerFormsHomologyIso B n).hom
          (homologyMap f n ((classicalHochschildHomology B n).hom x)) =
          (-1 : B) ^ n • (intrinsicSmoothAffineHKR K B n).hom x

end CharacteristicZero

end TruthMines.Core.Geometry.Hodge.Hochschild.SignedBar
