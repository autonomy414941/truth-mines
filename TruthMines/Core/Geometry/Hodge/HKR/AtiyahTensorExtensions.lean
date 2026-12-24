module

public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahJetBar
public import TruthMines.Core.Geometry.Hodge.HKR.AtiyahRightTensorSequence

/-! # The uncontracted extensions over the actual enveloping algebra

As right modules these sequences split. They are *not* split over the
enveloping algebra: their native extension classes can be composed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne SignedBar
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul
  envelopeJetAlg envelopeJetComm groundJetComm groundEnvelopeJetTower groundRightJetTower

/-- Tensoring the jet with an ordinary coefficient, through the right diagonal endpoint. -/
abbrev jetCoefficient (M : ModuleCat.{u} A) : ModuleCat.{u} (envelopeAlg A) :=
  ModuleCat.of _ (principalParts k A ⊗[A] M)

/-- True conormal map to jets with coefficients; both sides have their original
enveloping-algebra action, not just a right module structure. -/
def coefficientConormal (M : ModuleCat.{u} A) :
    symmCoefficient k A (ModuleCat.of A (Ω[A⁄k] ⊗[A] M)) ⟶ jetCoefficient A M := by
  let t := (rightConormal A).rTensor M
  refine ModuleCat.ofHom (X := symmCoefficient k A (ModuleCat.of A (Ω[A⁄k] ⊗[A] M)))
    (Y := jetCoefficient A M) { toFun := t, map_add' := t.map_add, map_smul' := ?_ }
  intro c x
  change t (multiplication k A c • (show Ω[A⁄k] ⊗[A] M from x)) =
    (show envelopeAlg A from c) • t x
  induction (show Ω[A⁄k] ⊗[A] M from x) using TensorProduct.inductionOn with
  | tmul b m =>
    rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      TensorProduct.smul_tmul']
    exact congrArg (fun v : principalParts k A => v ⊗ₜ[A] m)
      ((conormalInclusion k A).hom.map_smul c
        (show symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) from b))
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    exact (smul_add (show envelopeAlg A from c) (t x) (t y)).symm

/-- Reduction with coefficients including the actual left unit tensor isomorphism. -/
def coefficientReduction (M : ModuleCat.{u} A) :
    jetCoefficient A M ⟶ symmCoefficient k A M := by
  let t := (TensorProduct.lid A M).toLinearMap.comp ((rightReduction A).rTensor M)
  let μ : envelopeAlg A →+* A := multiplication k A
  let Y : ModuleCat.{u} (envelopeAlg A) := (ModuleCat.restrictScalars μ).obj M
  change jetCoefficient A M ⟶ Y
  refine ModuleCat.ofHom (X := jetCoefficient A M) (Y := Y)
    { toFun := t, map_add' := t.map_add, map_smul' := ?_ }
  intro c x
  change t ((show envelopeAlg A from c) • (show principalParts k A ⊗[A] M from x)) =
    multiplication k A c • t x
  induction (show principalParts k A ⊗[A] M from x) using TensorProduct.inductionOn with
  | tmul b m =>
    rw [TensorProduct.smul_tmul']
    change rightReduction A (_ • b) • m = multiplication k A c • (rightReduction A b • m)
    rw [← mul_smul]
    exact congrArg (fun z : A => z • m) ((principalAugmentation k A).hom.map_smul c b)
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

private abbrev rightTensorSeq (M : ModuleCat.{u} A) :=
  (rightJetSequence A).map (MonoidalCategory.tensorRight M)

theorem coefficientConormal_reduction (M : ModuleCat.{u} A) :
    coefficientConormal A M ≫ coefficientReduction A M = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  let S := rightTensorSeq A M
  have h : (rightReduction A).rTensor M ((rightConormal A).rTensor M x) = 0 :=
    congrArg (fun p : S.X₁ ⟶ S.X₃ => p x) S.zero
  change TensorProduct.lid A M ((rightReduction A).rTensor M ((rightConormal A).rTensor M x)) = 0
  rw [h, map_zero]

/-- The sequence which actually enters the uncontracted Yoneda power. -/
def coefficientSequence (M : ModuleCat.{u} A) : ShortComplex (ModuleCat.{u} (Envelope k A)) :=
  ShortComplex.mk (coefficientConormal A M) (coefficientReduction A M)
    (coefficientConormal_reduction A M)

theorem coefficientSequence_shortExact (M : ModuleCat.{u} A) :
    (coefficientSequence A M).ShortExact where
  mono_f := by
    apply (ModuleCat.mono_iff_injective _).mpr
    exact (ModuleCat.mono_iff_injective (rightTensorSeq A M).f).mp
      (rightJetTensor_shortExact A M).mono_f
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hz : (rightReduction A).rTensor M x = 0 :=
      (TensorProduct.lid A M).injective (hx.trans (map_zero (TensorProduct.lid A M)).symm)
    exact ((ShortComplex.moduleCat_exact_iff (rightTensorSeq A M)).mp
      (rightJetTensor_shortExact A M).exact) x hz
  epi_g := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro m
    let e := TensorProduct.lid A M
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (rightTensorSeq A M).g).mp
      (rightJetTensor_shortExact A M).epi_g (e.symm m)
    exact ⟨x, (congrArg (fun v => e v) hx).trans (e.apply_symm_apply m)⟩

/-- Atiyah's class with a whole coefficient module, not a scalar contraction. -/
def coefficientClass (M : ModuleCat.{u} A) :
    Ext (symmCoefficient k A M) (symmCoefficient k A (ModuleCat.of A (Ω[A⁄k] ⊗[A] M))) 1 :=
  (coefficientSequence_shortExact A M).extClass

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
