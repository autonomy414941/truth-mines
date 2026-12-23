import CasselsTateLeftProductNaturalityScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateLeftLocalResidualScratch

open WeierstrassCurve Affine CategoryTheory Rep groupCohomology
open CasselsWeierstrassRestrictedTwistScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductTwistScratch CasselsWeierstrassProductTwistAdditionScratch
open CasselsWeierstrassProductAdditionScratch
open CasselsWeierstrassProductBaseChangeScratch CasselsTateLeftGlobalClassScratch
open CasselsTateLeftGeometricScalarScratch CasselsTateRightAdditivityScratch
open CasselsTateLeftProductNaturalityScratch CasselsTateProductScalarRetractionScratch
open CasselsLocalScalarFiniteDescentScratch CasselsNativeLineScalarNaturalityScratch
open CasselsGeometricLocalResidualScratch
open CasselsWeierstrassTwistScratch (pointCoeff)
open scoped Classical

section Scalar

variable {K F G : Type} [Field K] [Field F] [CharZero F] [Algebra K F] [Group G]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (σ : G →* Gal(F/K)) (a c : PointCocycle W σ)
local notation "V" => W.baseChange F
local notation "L" => Affine.FunctionField (W.baseChange F)
local notation "M" => Affine.FunctionField (WeierstrassCurve.baseChange (W.baseChange F) (Affine.FunctionField (W.baseChange F)))

attribute [local instance] baseProductAlg baseProductTower productBaseK productBaseTowerF productBaseTowerL
attribute [local instance] funSMulF funSMulK firstBaseSMul secondBaseSMul prodSMulK
local instance : (W.baseChange F).IsElliptic := inferInstanceAs (W.map (algebraMap K F)).IsElliptic

private theorem first_scalar :
    scalarCoefficient W σ a ≫ firstProductCoeff W σ a c = productScalarCoeff W σ a c := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro z
  exact congrArg Additive.ofMul (Units.ext
    ((firstFactor V).commutes (show Additive Fˣ from z).toMul.val))

private theorem second_scalar :
    scalarCoefficient W σ c ≫ secondProductCoeff W σ a c = productScalarCoeff W σ a c := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro z
  rfl

private theorem add_scalar :
    scalarCoefficient W σ (addPointCocycle W σ a c) ≫ addProductCoeff W σ a c =
      productScalarCoeff W σ a c := by
  apply Rep.hom_ext
  apply DFunLike.ext
  intro z
  exact congrArg Additive.ofMul (Units.ext
    ((productAddPullback V).commutes (show Additive Fˣ from z).toMul.val))

theorem first_scalar_H2 :
    (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ a) ≫
      groupCohomology.map (MonoidHom.id G) (firstProductCoeff W σ a c) 2 =
    groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 := by
  change (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ a) ≫
      (groupCohomology.functor ℤ G 2).map (firstProductCoeff W σ a c) =
    (groupCohomology.functor ℤ G 2).map (productScalarCoeff W σ a c)
  rw [← Functor.map_comp,first_scalar]

theorem second_scalar_H2 :
    (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ c) ≫
      groupCohomology.map (MonoidHom.id G) (secondProductCoeff W σ a c) 2 =
    groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 := by
  change (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ c) ≫
      (groupCohomology.functor ℤ G 2).map (secondProductCoeff W σ a c) =
    (groupCohomology.functor ℤ G 2).map (productScalarCoeff W σ a c)
  rw [← Functor.map_comp,second_scalar]

theorem add_scalar_H2 :
    (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ (addPointCocycle W σ a c)) ≫
      groupCohomology.map (MonoidHom.id G) (addProductCoeff W σ a c) 2 =
    groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 := by
  change (groupCohomology.functor ℤ G 2).map (scalarCoefficient W σ (addPointCocycle W σ a c)) ≫
      (groupCohomology.functor ℤ G 2).map (addProductCoeff W σ a c) =
    (groupCohomology.functor ℤ G 2).map (productScalarCoeff W σ a c)
  rw [← Functor.map_comp,add_scalar]

end Scalar

section Cover

variable {K F T G H : Type} [Field K] [Field F] [Field T]
variable [CharZero F] [CharZero T] [Algebra K F] [Algebra K T] [Group G] [Group H]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
variable (σ : G →* Gal(F/K)) (τ : H →* Gal(T/K)) (q : H →* G) (ν : F →ₐ[K] T)
variable (hν : ∀ g, ν.comp (σ (q g)).toAlgHom = (τ g).toAlgHom.comp ν)
variable (a c : PointCocycle W σ)

local notation "a'" => (a.push W σ τ q ν hν)
local notation "c'" => (c.push W σ τ q ν hν)
local notation "b" => (addPointCocycle W σ a c)
local notation "b'" => (addPointCocycle W τ a' c')

private abbrev scalarH₂ (u : PointCocycle W τ) :=
  (groupCohomology.functor ℤ H 2).map (scalarCoefficient W τ u)

/-- The local difference for left addition is the restriction of
the *same* global scalar class, whenever both actual local twists
are trivial. -/
theorem leftResidual_difference
    (P Q : (W.baseChange T).Point)
    (hP : ∀ g, PointCocycle.toFun a' g + pointCoeff W (τ g) P = P)
    (hQ : ∀ g, PointCocycle.toFun c' g + pointCoeff W (τ g) Q = Q)
    (x : H2 (scalarUnitRep σ)) (f : H2 (twistUnitRep W σ b))
    (f₀ : H2 (twistUnitRep W σ a)) (f₁ : H2 (twistUnitRep W σ c))
    (r r₀ r₁ : H2 (scalarUnitRep τ))
    (hg :
      groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2 x =
      groupCohomology.map (MonoidHom.id G) (addProductCoeff W σ a c) 2 f -
        (groupCohomology.map (MonoidHom.id G) (firstProductCoeff W σ a c) 2 f₀ +
          groupCohomology.map (MonoidHom.id G) (secondProductCoeff W σ a c) 2 f₁))
    (hr : scalarH₂ W τ b' r = groupCohomology.map q (sumCoverCoeff W σ τ q ν hν a c) 2 f)
    (hr₀ : scalarH₂ W τ a' r₀ = groupCohomology.map q (rationalCoverCoeff W σ τ q ν hν a) 2 f₀)
    (hr₁ : scalarH₂ W τ c' r₁ = groupCohomology.map q (rationalCoverCoeff W σ τ q ν hν c) 2 f₁) :
    r-(r₀+r₁) = groupCohomology.map q (scalarOnCover σ τ q ν hν) 2 x := by
  let U := H2 (productUnitRep W τ a' c')
  let I := groupCohomology.map (MonoidHom.id G) (productScalarCoeff W σ a c) 2
  let J := groupCohomology.map (MonoidHom.id H) (productScalarCoeff W τ a' c') 2
  let C := groupCohomology.map q (productCoverCoeff W σ τ q ν hν a c) 2
  let S := groupCohomology.map q (scalarOnCover σ τ q ν hν) 2
  let L := groupCohomology.map (MonoidHom.id G) (addProductCoeff W σ a c) 2
  let L₀ := groupCohomology.map (MonoidHom.id G) (firstProductCoeff W σ a c) 2
  let L₁ := groupCohomology.map (MonoidHom.id G) (secondProductCoeff W σ a c) 2
  let M := groupCohomology.map (MonoidHom.id H) (addProductCoeff W τ a' c') 2
  let M₀ := groupCohomology.map (MonoidHom.id H) (firstProductCoeff W τ a' c') 2
  let M₁ := groupCohomology.map (MonoidHom.id H) (secondProductCoeff W τ a' c') 2
  have hM : C (L f) = J r :=
    (congrArg (fun z => (ConcreteCategory.hom z) f) (add_square W σ τ q ν hν a c)).trans
      ((congrArg (fun z => M z) hr.symm).trans
      (congrArg (fun z => (ConcreteCategory.hom z) r) (add_scalar_H2 W τ a' c')))
  have hM₀ : C (L₀ f₀) = J r₀ :=
    (congrArg (fun z => (ConcreteCategory.hom z) f₀) (first_square W σ τ q ν hν a c)).trans
      ((congrArg (fun z => M₀ z) hr₀.symm).trans
      (congrArg (fun z => (ConcreteCategory.hom z) r₀) (first_scalar_H2 W τ a' c')))
  have hM₁ : C (L₁ f₁) = J r₁ :=
    (congrArg (fun z => (ConcreteCategory.hom z) f₁) (second_square W σ τ q ν hν a c)).trans
      ((congrArg (fun z => M₁ z) hr₁.symm).trans
      (congrArg (fun z => (ConcreteCategory.hom z) r₁) (second_scalar_H2 W τ a' c')))
  have hS : C (I x) = J (S x) :=
    congrArg (fun z => (ConcreteCategory.hom z) x) (scalar_square W σ τ q ν hν a c)
  have hinj : Function.Injective J := productScalarH2_injective W τ a' c' P Q hP hQ
  apply hinj
  have H₀ : C (L f - (L₀ f₀ + L₁ f₁)) = J r - (J r₀ + J r₁) := by
    rw [map_sub,map_add,hM,hM₀,hM₁]
  have H₁ : J (r-(r₀+r₁)) = J r - (J r₀ + J r₁) := by rw [map_sub,map_add]
  exact H₁.trans (H₀.symm.trans ((congrArg (fun z => C z) hg.symm).trans hS))

#print axioms leftResidual_difference

end Cover

end CasselsTateLeftLocalResidualScratch
