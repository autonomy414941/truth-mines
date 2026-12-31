module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahConormalDescent
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahSiteJets

/-! # Descent of the actual first diagonal neighborhood on the affine site

The comparison respects arbitrary restrictions on the whole ring, with
no choice of a lift along the jet augmentation. It is checked on the two
geometric endpoints, which generate the quotient tensor algebra.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Sections of the *geometric* first neighborhood over the affine basis
of the second projection. -/
abbrev siteGeometricJetRings :=
  (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ (Opens.map (firstJetRight f).base).op ⋙
    (geometricFirstNeighborhood f).presheaf

variable [IsSeparated f] [IsAffine S]

theorem siteJetChart_product (U : X.AffineZariskiSite) (a b : affineSectionRing U) :
    letI := siteGroundAlgebra f U
    (siteJetChart f U).inv (Ideal.Quotient.mk _ (a ⊗ₜ[baseGlobalSections S] b)) =
      leftScalars f U.toOpens a * rightScalars f U.toOpens b := by
  letI := siteGroundAlgebra f U
  let i := siteJetChart f U
  apply (ConcreteCategory.bijective_of_isIso i.hom).injective
  change i.hom (i.inv _) = i.hom.hom (_ * _)
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  change Ideal.Quotient.mk _ (a ⊗ₜ[baseGlobalSections S] b) =
    i.hom.hom (leftScalars f U.toOpens a * rightScalars f U.toOpens b)
  rw [map_mul, siteJetChart_left, siteJetChart_right, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The entire geometric jet rings agree with the coherent algebraic jet
diagram, not merely their values at individual affine opens. -/
def siteGeometricJetsIso : siteGeometricJetRings f ≅ siteJetRings f :=
  NatIso.ofComponents (fun U => siteJetChart f U.unop) (by
    intro U V g
    letI := siteGroundAlgebra f U.unop
    letI := siteGroundAlgebra f V.unop
    let A := barChartAlgebra f U.unop
    let B := barChartAlgebra f V.unop
    let e := (barChartHom f g.unop).hom
    let k := baseGlobalSections S
    let a := siteJetChart f U.unop
    let b := siteJetChart f V.unop
    let r := (siteGeometricJetRings f).map g
    let s := (siteJetRings f).map g
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have h (z : principalParts k A) : b.hom.hom (r.hom (a.inv.hom z)) = principalMap e z := by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
      induction t using TensorProduct.inductionOn with
      | tmul l p =>
        rw [show a.inv.hom (Ideal.Quotient.mk _ (l ⊗ₜ[k] p)) = _ from siteJetChart_product f U.unop l p,
          map_mul, map_mul, principalMap_mk, Algebra.TensorProduct.map_tmul]
        let h : V.unop.toOpens ≤ U.unop.toOpens :=
          leOfHom ((Scheme.AffineZariskiSite.toOpensFunctor X).map g.unop)
        have h₁ := ConcreteCategory.congr_hom (leftScalars_res f h) l
        have h₂ := ConcreteCategory.congr_hom (rightScalars_res f h) p
        change r.hom (leftScalars f U.unop.toOpens l) = leftScalars f V.unop.toOpens (e l) at h₁
        change r.hom (rightScalars f U.unop.toOpens p) = rightScalars f V.unop.toOpens (e p) at h₂
        rw [h₁, h₂, siteJetChart_left, siteJetChart_right, ← map_mul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp only [map_add, hx, hy]
    change b.hom.hom (r.hom x) = s.hom (a.hom.hom x)
    have h' := h (a.hom.hom x)
    have hi : a.inv.hom (a.hom.hom x) = x := ConcreteCategory.congr_hom a.hom_inv_id x
    rwa [hi] at h')

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
