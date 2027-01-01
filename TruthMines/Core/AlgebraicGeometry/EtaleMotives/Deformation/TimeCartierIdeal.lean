/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SupportedCartierOpen
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

/-! # The actual ideal of the distinguished zero fibre of the normal deformation -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (k : Type u) [CommRing k]

/-- The origin in the parameter line is scheme-theoretically defined by its coordinate
as a global section, under the canonical affine global-functions isomorphism. -/
theorem originInclusion_kernel :
    (originInclusion k).ker = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span {((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv Polynomial.X)}) := by
  rw [Scheme.ker_of_isAffine]
  apply congrArg Scheme.IdealSheafData.ofIdealTop
  let R := CommRingCat.of (Polynomial k)
  let Q := CommRingCat.of (Polynomial k ⧸ originIdeal k)
  let e := Scheme.ΓSpecIso R
  let d := Scheme.ΓSpecIso Q
  let f : R ⟶ Q := CommRingCat.ofHom (Ideal.Quotient.mk (originIdeal k))
  have h : e.inv ≫ (Spec.map f).appTop ≫ d.hom = f := by simp [e,d]
  have eI : Ideal.map e.inv.hom (originIdeal k) = Ideal.span {e.inv Polynomial.X} := by
    rw [originIdeal,Ideal.map_span,Set.image_singleton]
  rw [←eI]
  ext x
  obtain ⟨r,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.inv).surjective x
  rw [Ideal.mem_map_iff_of_surjective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).surjective]
  have inj := (ConcreteCategory.bijective_of_isIso e.inv).injective
  constructor
  · intro hz
    refine ⟨r,?_,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (fun g : R ⟶ Q ↦ g r) h
    change d.hom ((originInclusion k).appTop (e.inv r)) = _ at hh
    change (originInclusion k).appTop (e.inv r) = 0 at hz
    exact hh.symm.trans ((congrArg d.hom hz).trans (map_zero _))
  · rintro ⟨b,hb,he⟩
    have br : b = r := inj he
    subst b
    change (originInclusion k).appTop (e.inv r) = 0
    apply (ConcreteCategory.bijective_of_isIso d.hom).injective
    rw [map_zero]
    exact (congrArg (fun g : R ⟶ Q ↦ g r) h).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hb)

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- In the previous global family, the kernel ideal of the actual cone immersion is generated
by its actual global parameter. This computes the ideal, not just its topological support. -/
theorem globalConeInclusion_kernel [QuasiCompact (globalTime X.toSpecΓ I)] :
    (globalConeInclusion I).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {timeSection I}) := by
  have : IsClosedImmersion (originInclusion Γ(X,⊤)) :=
    IsClosedImmersion.spec_of_surjective _ (fun z ↦ Ideal.Quotient.mk_surjective z)
  let s := X.toSpecΓ
  let H := normalConeOriginCartesian I s
  have he : (globalConeInclusion I).ker = (pullback.fst (globalTime s I) (originInclusion Γ(X,⊤))).ker := by
    rw [← Scheme.Hom.ker_comp_of_isIso H.isoPullback.hom, H.isoPullback_hom_fst]
  rw [he,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,originInclusion_kernel,
    globalIdeal_comap,Ideal.map_span,Set.image_singleton]
  rfl

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
