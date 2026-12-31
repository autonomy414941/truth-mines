module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahDerivation
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahAffineSite

/-! # Identification of the actual jet augmentation kernel on the affine basis
The map is the universal linearization of the geometric derivation. Its
bijectivity is proved in the canonical chart of each affine open, not assumed.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

/-- Universal linearization of the difference of the two actual section maps,
on any open. Ordinary sections of relative differentials need not agree with
the module of Kähler differentials on a nonaffine open. -/
def conormalOnSections (V : X.Opens) :
    letI := jetGround f V
    letI := jetRightAlgebra f V
    letI := jetGroundAlgebra f V
    letI := jetGroundTower f V
    Ω[Γ(X, V)⁄Γ(S, ⊤)] →ₗ[Γ(X, V)] RingHom.ker (jetReduction f V).hom := by
  letI := jetGround f V
  letI := jetRightAlgebra f V
  letI := jetGroundAlgebra f V
  letI := jetGroundTower f V
  exact (jetDerivation f V).liftKaehlerDifferential

theorem conormalOnSections_D (V : X.Opens) (a : Γ(X, V)) :
    letI := jetGround f V
    letI := jetRightAlgebra f V
    letI := jetGroundAlgebra f V
    letI := jetGroundTower f V
    conormalOnSections f V (KaehlerDifferential.D _ _ a) = geometricDifference f V a := by
  let := jetGround f V
  let := jetRightAlgebra f V
  let := jetGroundAlgebra f V
  let := jetGroundTower f V
  exact (Derivation.liftKaehlerDifferential_comp_D _ _).trans (jetDerivation_apply f V a)

variable [IsAffine S]

/-- Every form goes to the same first jet as the actual affine conormal
injection in the canonical tensor chart. -/
theorem siteJetChart_conormal (U : X.AffineZariskiSite) :
    letI := siteGroundAlgebra f U
    ∀ v : Ω[affineSectionRing U⁄baseGlobalSections S],
      (siteJetChart f U).hom (conormalOnSections f U.toOpens v).1 =
        conormalInclusion (baseGlobalSections S) (affineSectionRing U) v := by
  let K := baseGlobalSections S
  let A := affineSectionRing U
  let := siteGroundAlgebra f U
  let := jetRightAlgebra f U.toOpens
  let := jetGroundAlgebra f U.toOpens
  let := jetGroundTower f U.toOpens
  let C := siteJetChart f U
  let F : Ω[affineSectionRing U⁄baseGlobalSections S] →ₗ[affineSectionRing U]
      RingHom.ker (jetReduction f U.toOpens).hom := conormalOnSections f U.toOpens
  intro v
  have hv : v ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  change C.hom (F v).1 = conormalInclusion K A v
  refine Submodule.span_induction (R := affineSectionRing U)
    (M := Ω[affineSectionRing U⁄baseGlobalSections S])
    (p := fun x _ => C.hom (F x).1 = conormalInclusion K A x) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨a,rfl⟩
    exact (congrArg (fun z : RingHom.ker (jetReduction f U.toOpens).hom => C.hom z.1)
      (conormalOnSections_D f U.toOpens a)).trans (siteJetChart_difference f U a)
  · rw [F.map_zero]
    exact (map_zero C.hom.hom).trans (conormalInclusion K A).hom.map_zero.symm
  · intro x y _ _ hx hy
    rw [F.map_add x y]
    change C.hom ((F x).1 + (F y).1) = _
    exact (map_add C.hom.hom _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((conormalInclusion K A).hom.map_add x y).symm)
  · intro a x _ hx
    rw [F.map_smul a x]
    change C.hom ((rightScalars f U.toOpens a) * (F x).1) = _
    exact (map_mul C.hom.hom _ _).trans ((congrArg₂ (· * ·) (siteJetChart_right f U a) hx).trans
      (conormalInclusion_right_smul K A a x).symm)

/-- Genuine, coefficient-linear isomorphism from Kähler differentials to
the kernel of the geometric augmentation over any affine open. -/
def siteConormalIso (U : X.AffineZariskiSite) :
    letI := siteGroundAlgebra f U
    letI := jetRightAlgebra f U.toOpens
    Ω[affineSectionRing U⁄baseGlobalSections S] ≃ₗ[affineSectionRing U]
      RingHom.ker (jetReduction f U.toOpens).hom := by
  let K := baseGlobalSections S
  let A := affineSectionRing U
  letI := siteGroundAlgebra f U
  letI := jetRightAlgebra f U.toOpens
  letI := jetGroundAlgebra f U.toOpens
  letI := jetGroundTower f U.toOpens
  let F := conormalOnSections f U.toOpens
  let C := siteJetChart f U
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    apply (principalPartsSES_shortExact K A).moduleCat_injective_f
    exact (siteJetChart_conormal f U x).symm.trans ((congrArg
      (fun z : RingHom.ker (jetReduction f U.toOpens).hom => C.hom z.1) h).trans
        (siteJetChart_conormal f U y))
  · intro z
    have hz : principalAugmentation K A (C.hom z.1) = 0 :=
      (siteJetChart_reduction f U z.1).trans z.2
    obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (principalPartsSES_shortExact K A).exact (C.hom z.1) hz
    refine ⟨v, Subtype.ext ((ConcreteCategory.bijective_of_isIso C.hom).1 ?_)⟩
    exact (siteJetChart_conormal f U v).trans hv

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
