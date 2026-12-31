module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahJetScalarActions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Right-tensored principal parts sequences

The first-neighborhood extension splits as a right module, not as an
enveloping-algebra module. Consequently the right tensor preserves its
exactness even when the coefficient module is not flat.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open DiagonalDegreeOne
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

attribute [local instance] rightJetAlgebra rightJetModule rightJetDistrib rightJetSMul

/-- The conormal morphism considered over the second projection. -/
def rightConormal : Ω[A⁄k] →ₗ[A] principalParts k A where
  toFun v := conormalInclusion k A v
  map_add' x y := (conormalInclusion k A).hom.map_add x y
  map_smul' a v := conormalInclusion_right_smul k A a v

/-- Diagonal reduction is right linear, independently of the left action. -/
def rightReduction : principalParts k A →ₗ[A] A :=
  let p : principalParts k A →ₐ[A] A :=
    { toRingHom := (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift.toRingHom
      commutes' := fun a => by
        change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
          (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a)) = a
        rw [AlgHom.kerSquareLift_mk, Algebra.TensorProduct.lmul'_apply_tmul, one_mul] }
  p.toLinearMap

/-- Section of the jet augmentation as right modules. It is deliberately
not used as a section in modules over the square. -/
def rightSection : A →ₗ[A] principalParts k A :=
  Algebra.linearMap A (principalParts k A)

@[simp] theorem rightReduction_section (a : A) :
    rightReduction A (rightSection A a) = a := by
  change (Algebra.TensorProduct.lmul' k (S := A)).kerSquareLift
    (Ideal.Quotient.mk _ ((1 : A) ⊗ₜ[k] a)) = _
  rw [AlgHom.kerSquareLift_mk, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]

/-- The same extension in right modules has its canonical splitting. -/
def rightJetSequence : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.mk (ModuleCat.ofHom (rightConormal A)) (ModuleCat.ofHom (rightReduction A))
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact congrArg (fun h : symmCoefficient k A (ModuleCat.of A Ω[A⁄k]) ⟶ diagonal k A => h x)
        (conormal_aug_zero k A))

theorem rightJetSequence_shortExact : (rightJetSequence A).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr <|
    (ModuleCat.mono_iff_injective (principalPartsSES k A).f).mp (principalPartsSES_shortExact k A).mono_f
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact (ShortComplex.moduleCat_exact_iff (principalPartsSES k A)).mp (principalPartsSES_shortExact k A).exact
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (fun a => ⟨rightSection A a, rightReduction_section A a⟩)

/-- The induced retraction is right linear; there is no enveloping-algebra
splitting asserted. -/
def rightJetSplitting : (rightJetSequence A).Splitting :=
  ShortComplex.Splitting.ofExactOfSection _ (rightJetSequence_shortExact A).exact
    (ModuleCat.ofHom (rightSection A))
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; exact rightReduction_section A a)
    (rightJetSequence_shortExact A).mono_f

/-- Tensoring with any module on the right retains the short exact sequence.
This is stronger than exactness just for the locally free powers of forms. -/
theorem rightJetTensor_shortExact (M : ModuleCat.{u} A) :
    ((rightJetSequence A).map (MonoidalCategory.tensorRight M)).ShortExact :=
  ((rightJetSplitting A).map _).shortExact

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
