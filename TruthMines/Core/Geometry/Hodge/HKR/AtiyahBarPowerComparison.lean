module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahYonedaPowers

/-! # Uncontracted bar representatives for the geometric Yoneda powers
The calculation is on a genuine resolution over the enveloping algebra;
unit-bordered words generate each free extension term, irrespective of
the algebra's finite generation or a choice of basis.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar ExplicitHKRDetail.KoszulWords
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower

set_option backward.isDefEq.respectTransparency false in
/-- An enveloping-algebra linear map on a bar term is determined by words
with both endpoints equal to one. -/
theorem bar_bordered_ext (n : ℕ) {N : ModuleCat.{u} (envelopeAlg A)}
    {f g : (barComplex A).X n ⟶ N}
    (h : ∀ y : Fin n → A, f (bordered A n 1 1 y) = g (bordered A n 1 1 y)) : f = g := by
  let E := envelopeAlg A
  let T := ModuleCat.of k (interior A n)
  let j := barLevelModuleIso A n
  let adj := ModuleCat.extendRestrictScalarsAdj (algebraMap k E)
  have hj (y : Fin n → A) : j.inv ((1 : E) ⊗ₜ[k,algebraMap k E] (show T from interiorWord A n y)) =
      bordered A n 1 1 y := by
    apply j.toLinearEquiv.symm_apply_eq.mpr
    symm
    exact (barLevelModuleIso_word A n (padded A n 1 1 y)).trans
      (by simp only [padded, Fin.snoc_apply_zero, Fin.cons_zero, Fin.snoc_last,
            Fin.snoc_castSucc, Fin.cons_succ]; rfl)
  apply (cancel_epi j.inv).1
  apply (adj.homEquiv T N).injective
  let i := (algebraGroundModule (k := k)).mapIso (interiorPiIso A n)
  apply (cancel_epi i.inv).1
  apply ModuleCat.hom_ext
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  have hi : i.inv (PiTensorProduct.tprod k y) = interiorWord A n y :=
    i.toLinearEquiv.symm_apply_eq.mpr (interiorPiIso_word A n y).symm
  change (adj.homEquiv T N (j.inv ≫ f)) (i.inv (PiTensorProduct.tprod k y)) =
    (adj.homEquiv T N (j.inv ≫ g)) (i.inv (PiTensorProduct.tprod k y))
  rw [hi, ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
    ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change f (j.inv ((1 : E) ⊗ₜ[k,algebraMap k E] (show T from interiorWord A n y))) =
    g (j.inv ((1 : E) ⊗ₜ[k,algebraMap k E] (show T from interiorWord A n y)))
  rw [hj]
  exact h y

/-- The cotangent-tensor cochain obtained by reducing the jet comparison. -/
def barTensorCochain (n : ℕ) :
    (barComplex A).X n ⟶ symmCoefficient k A (ModuleCat.of A (cotangentTensor A n)) :=
  barToJetTensor A n ≫ coefficientReduction A (ModuleCat.of A (cotangentTensor A n))

set_option backward.isDefEq.respectTransparency false in
theorem barTensorCochain_bordered {n : ℕ} (l r : A) (y : Fin n → A) :
    (show cotangentTensor A n from barTensorCochain A n (bordered A n l r y)) =
      (l*r) • tensorDifferentials A y := by
  change (show cotangentTensor A n from coefficientReduction A (ModuleCat.of A (cotangentTensor A n))
    (barToJetTensor A n (bordered A n l r y))) = _
  rw [barToJetTensor_bordered]
  change rightReduction A (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2)
    (l ⊗ₜ[k] r)) • tensorDifferentials A y = _
  apply congrArg (fun s : A => s • tensorDifferentials A y)
  change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
    (Ideal.Quotient.mk _ (l ⊗ₜ[k] r)) = l*r
  rw [AlgHom.kerSquareLift_mk, Algebra.TensorProduct.lmul'_apply_tmul]

set_option backward.isDefEq.respectTransparency false in
/-- The entire enveloping-module bar boundary lifts through the conormal
arrow of the next coefficient jet extension, without exterior projection. -/
theorem barToJetTensor_d (n : ℕ) :
    (barComplex A).d (n+1) n ≫ barToJetTensor A n =
      barTensorCochain A (n+1) ≫
        (ModuleCat.restrictScalars (multiplication k A)).map
          (ModuleCat.ofHom (prependTensor A n).symm.toLinearMap) ≫
        coefficientConormal A (ModuleCat.of A (cotangentTensor A n)) := by
  apply bar_bordered_ext
  intro y
  have hp : (prependTensor A n).symm (tensorDifferentials A y) =
      KaehlerDifferential.D k A (y 0) ⊗ₜ[A] tensorDifferentials A (fun j => y j.succ) := by
    apply (prependTensor A n).injective
    rw [LinearEquiv.apply_symm_apply]
    unfold tensorDifferentials
    rw [prependTensor_tprod]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hb := barTensorCochain_bordered A 1 1 y
  simp only [one_mul, one_smul] at hb
  change barToJetTensor A n ((barComplex A).d (n+1) n (bordered A (n+1) 1 1 y)) =
    (rightConormal A).rTensor (cotangentTensor A n) ((prependTensor A n).symm
      (show cotangentTensor A (n+1) from barTensorCochain A (n+1) (bordered A (n+1) 1 1 y)))
  rw [barToJetTensor_boundary, hb, hp, LinearMap.rTensor_tmul]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each uncontracted right-jet word is a cocycle, before applying
any map to exterior forms. -/
theorem barTensorCochain_closed (n : ℕ) :
    (barComplex A).d (n+1) n ≫ barTensorCochain A n = 0 := by
  unfold barTensorCochain
  rw [← Category.assoc, barToJetTensor_d, Category.assoc, Category.assoc,
    coefficientConormal_reduction, Limits.comp_zero, Limits.comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Exterior projection of the tensor-jet cochain equals the adjoint of
the independently constructed signed Hochschild-to-forms map. -/
theorem barTensorCochain_exterior (n : ℕ) :
    barTensorCochain A n ≫ (ModuleCat.restrictScalars (multiplication k A)).map
      (ModuleCat.ofHom (tensorToExterior A n)) =
    (ModuleCat.extendRestrictScalarsAdj (envelopeMultiplication A)).homEquiv _ _
      ((scalarBarLevelIso A n).hom ≫ rawDifferentialWordEvaluation A n) := by
  apply bar_bordered_ext
  intro y
  have hb := barTensorCochain_bordered A 1 1 y
  simp only [one_mul, one_smul] at hb
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  change tensorToExterior A n
    (show cotangentTensor A n from barTensorCochain A n (bordered A n 1 1 y)) =
    rawDifferentialWordEvaluation A n ((scalarBarLevelIso A n).hom
      ((1 : A) ⊗ₜ[envelopeAlg A,envelopeMultiplication A]
        (show (barComplex A).X n from barWord A n (Fin.snoc (Fin.cons 1 y) 1))))
  rw [hb, tensorToExterior_differentials, scalarBarLevelIso_word, collapse_snoc,
    rawDifferentialWordEvaluation_word]
  simp only [Fin.cons_zero, Fin.cons_succ, one_smul]

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
