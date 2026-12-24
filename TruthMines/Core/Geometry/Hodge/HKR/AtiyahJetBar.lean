module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahTensorWords
public import TruthMines.Core.Geometry.Hodge.HKR.ExplicitHKRSmallBar

/-! # Bar resolution comparison with the tensored infinitesimal diagonal

This uses the enveloping-algebra linear maps out of the actual signed bar
resolution. The boundary computation uses the right action on the jet algebra.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct BigOperators ChangeOfRings
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar ExplicitHKRDetail.KoszulWords

universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul

local instance envelopeJetAlg : Algebra (envelopeAlg A) (principalParts k A) :=
  (show envelopeAlg A →+* principalParts k A from
    (Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2) : Envelope k A →+* _)).toAlgebra

local instance envelopeJetComm : SMulCommClass A (envelopeAlg A) (principalParts k A) where
  smul_comm a s p := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

local instance groundJetComm : SMulCommClass A k (principalParts k A) where
  smul_comm a s p := by
    simp only [Algebra.smul_def]
    exact mul_left_comm _ _ _

local instance groundEnvelopeJetTower : IsScalarTower k (envelopeAlg A) (principalParts k A) := by
  apply IsScalarTower.of_algebraMap_eq
  intro s
  exact ((Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).commutes s).symm

local instance groundRightJetTower : IsScalarTower k A (principalParts k A) := by
  apply IsScalarTower.of_algebraMap_eq
  intro s
  exact (((Ideal.Quotient.mkₐ k ((KaehlerDifferential.ideal k A)^2)).comp
    (Algebra.TensorProduct.includeRight : A →ₐ[k] Envelope k A)).commutes s).symm

/-- The tensor (not wedge) of all interior universal derivatives extended linearly. -/
def tensorInterior (n : ℕ) : interior A n →ₗ[k] cotangentTensor A n :=
  (PiTensorProduct.lift (((PiTensorProduct.tprod A (s := fun _ : Fin n => Ω[A⁄k])).restrictScalars k).compLinearMap
    (fun _ => (KaehlerDifferential.D k A).toLinearMap))).comp (interiorPiIso A n).hom.hom.toLinearMap

@[simp] theorem tensorInterior_word {n : ℕ} (y : Fin n → A) :
    tensorInterior A n (interiorWord A n y) = tensorDifferentials A y := by
  unfold tensorInterior
  rw [LinearMap.comp_apply]
  change (PiTensorProduct.lift _) ((interiorPiIso A n).hom.hom (interiorWord A n y)) = _
  rw [interiorPiIso_word]
  simp [tensorDifferentials]

def jetInterior (n : ℕ) : interior A n →ₗ[k] jetTensor A n :=
  ((TensorProduct.mk A (principalParts k A) (cotangentTensor A n) (1 : principalParts k A)).restrictScalars k).comp
    (tensorInterior A n)

def liftedJet (n : ℕ) :
    (envelopeAlg A) ⊗[k] (interior A n) →ₗ[envelopeAlg A] jetTensor A n :=
  TensorProduct.AlgebraTensorModule.lift
    ((LinearMap.id : envelopeAlg A →ₗ[envelopeAlg A] envelopeAlg A).smulRight (jetInterior A n))

/-- Căldăraru's comparison from the actual degree-`n` term of the signed bar resolution. -/
def barToJetTensor (n : ℕ) :
    (barComplex A).X n ⟶ ModuleCat.of (envelopeAlg A) (jetTensor A n) :=
  (barLevelModuleIso A n).hom ≫
    ((algebraTensorModuleIso (envelopeAlg A) (interior A n)).trans
      (leftTensorActionIso (envelopeAlg A) (interior A n)).symm).toModuleIso.hom ≫
    ModuleCat.ofHom (liftedJet A n)

set_option backward.isDefEq.respectTransparency false in
theorem barToJetTensor_word {n : ℕ} (a : Fin (n+2) → A) :
    barToJetTensor A n (barWord A n a) =
      jetTensorWord A (a 0) (a (Fin.last (n+1))) (fun j => a j.succ.castSucc) := by
  let e := algebraTensorModuleIso (envelopeAlg A) (interior A n)
  let f := (leftTensorActionIso (envelopeAlg A) (interior A n)).symm
  change liftedJet A n (f (e ((barLevelModuleIso A n).hom (barWord A n a)))) = _
  rw [barLevelModuleIso_word, algebraTensorModuleIso_tmul]
  change liftedJet A n
    ((a 0 ⊗ₜ[k] a (Fin.last (n+1)) : envelopeAlg A) ⊗ₜ[k]
      interiorWord A n (fun j => a j.succ.castSucc)) = _
  rw [liftedJet, TensorProduct.AlgebraTensorModule.lift_tmul]
  change (a 0 ⊗ₜ[k] a (Fin.last (n+1)) : envelopeAlg A) •
    ((1 : principalParts k A) ⊗ₜ[A] tensorInterior A n (interiorWord A n _)) = _
  rw [tensorInterior_word, TensorProduct.smul_tmul']
  unfold jetTensorWord
  change ((Ideal.Quotient.mk ((KaehlerDifferential.ideal k A)^2)
    (a 0 ⊗ₜ[k] a (Fin.last (n+1))) * 1) ⊗ₜ[A] tensorDifferentials A _) = _
  rw [mul_one]

@[simp] theorem barToJetTensor_bordered {n : ℕ} (l r : A) (y : Fin n → A) :
    barToJetTensor A n (bordered A n l r y) = jetTensorWord A l r y := by
  rw [bordered, barToJetTensor_word]
  simp only [padded, Fin.snoc_apply_zero, Fin.cons_zero, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.cons_succ]

/-- The comparison on the actual signed bar differential in all degrees:
interior Leibniz terms cancel, leaving the true geometric conormal with its
remaining ordered tensor factors. No contraction or antisymmetrization is used. -/
theorem barToJetTensor_boundary {n : ℕ} (y : Fin (n+1) → A) :
    barToJetTensor A n ((barComplex A).d (n+1) n (bordered A (n+1) 1 1 y)) =
      conormalInclusion k A (KaehlerDifferential.D k A (y 0)) ⊗ₜ[A]
        tensorDifferentials A (fun j => y j.succ) := by
  let v := bordered A (n+1) 1 1 y
  let F (i : Fin (n+2)) := barToJetTensor A n (barFace A n i v)
  have hd : (barComplex A).d (n+1) n v =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • barFace A n i v := by
    rw [show (barComplex A).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • barFace A n i from
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n]
    change (∑ i : Fin (n+2), (-1 : ℤ)^i.val • barFace A n i).hom v = _
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
  change (barToJetTensor A n).hom ((barComplex A).d (n+1) n v) = _
  rw [hd, map_sum]
  simp_rw [map_zsmul]
  apply jetTensorWord_boundary A y F
  · simp only [F, v, border_face_left]
    exact barToJetTensor_bordered A _ _ _
  · intro j
    simp only [F, v, border_face_middle]
    exact barToJetTensor_bordered A _ _ _
  · simp only [F, v, border_face_last]
    exact barToJetTensor_bordered A _ _ _

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
