/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.SuccessiveSectionIntersection
public import TruthMines.Core.Geometry.EtaleMotives.ChowCodimension

/-! # Support and dimension of a proper section intersection
The support is scheme-theoretic at the first cut and homogeneous in
codimension two. No smoothness of either cut is imposed. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order Module IsLocalRing
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X] {M N : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local instance (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    AlgebraicGeometry.IsNoetherian (sectionZeroScheme hM s) := noetherian_of_immersion (sectionZeroImmersion hM s)
local instance : Fintype (genericPoints X) :=
  (genericPoints.finite NoetherianSpace.finite_irreducibleComponents).fintype

theorem fundamentalSectionIntersection_mem (δ : CycleDimensionFunction X) (d : ℤ)
    (hd : ∀ η : genericPoints X, δ.dim η.val = d) (hM : IsRankOneSchemeModule M)
    (s : Γ(M,⊤)) (h : ∀ η, sectionOnComponent s η ≠ 0) :
    fundamentalSectionIntersection hM s h ∈ degreeCycles δ (d-1) := by
  unfold fundamentalSectionIntersection
  apply (degreeCycles δ (d-1)).sum_mem
  intro η _
  apply (degreeCycles δ (d-1)).zsmul_mem
  let W := pointClosure X η.val
  let δW := δ.onClosed W.inclusion
  let D := sectionZeroCartier (isRankOneSchemeModule_pullback W.inclusion hM) (sectionOnComponent s η) (h η)
  have hdim : δW.dim (genericPoint W.carrier) = d :=
    (congrArg δ.dim (pointClosure_generic η.val)).trans (hd η)
  have hW := cartierWeilCycle_mem W.carrier δW D
  rw [hdim] at hW
  exact (closedGradedPush W.inclusion δ (d-1) ⟨_,hW⟩).2

theorem successiveSectionIntersection_mem [IsIntegral X] (δ : CycleDimensionFunction X)
    (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) (s : Γ(M,⊤)) (hs : s ≠ 0)
    (t : Γ(N,⊤)) (hp : sectionMeetsProperly hM s t) :
    successiveSectionIntersection hM hN s t hp ∈ degreeCycles δ (δ.dim (genericPoint X)-2) := by
  let i := sectionZeroImmersion hM s
  let δZ := δ.onClosed i
  let d := δ.dim (genericPoint X)
  have hη (η : genericPoints (sectionZeroScheme hM s)) : δZ.dim η.val = d-1 := by
    apply (mem_degreeCycles _ _ _).mp (sectionZeroFundamentalCycle_mem δ hM s hs) η.val
    rw [fundamentalCycle_apply,if_pos η.prop]
    exact_mod_cast (genericMultiplicity_pos η.prop).ne'
  have hmem := fundamentalSectionIntersection_mem δZ (d-1) hη (isRankOneSchemeModule_pullback i hN)
    (pullModuleSection i N ⊤ t) hp
  rw [show d-1-1=d-2 by omega] at hmem
  exact (closedGradedPush i δ (d-2) ⟨_,hmem⟩).2

theorem sectionLocalEquation_unit_of_outside (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    {x : X} (hx : x ∉ Set.range (sectionZeroImmersion hM s)) (e : RationalFrame M) (he : x ∈ e.U) :
    IsUnit (sectionLocalEquation s e he) := by
  let I := sectionZeroIdeal hM s
  let A := finiteFrameAtlas hM
  obtain ⟨i,hi,V,hV,a,ha,hg⟩ := zeroIdeal_germ_at A s x
  have hv : x ∉ I.support := fun h ↦ hx (I.range_subschemeι.ge h)
  change I.ideal V = Ideal.span {a} at ha
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hV,ha,X.zeroLocus_span,X.zeroLocus_singleton] at hv
  have hu := (X.mem_basicOpen a x hV).mp (not_not.mp hv)
  rw [hg] at hu
  exact (sectionLocalEquation_associated s (A.chart i) e hi he).isUnit hu

theorem sectionLocalEquation_nonzero [IsIntegral X] (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hs : s ≠ 0) (e : RationalFrame M) {x : X} (he : x ∈ e.U) : sectionLocalEquation s e he ≠ 0 := by
  intro h
  have hq := algebraMap_sectionLocalEquation s e he
  rw [h,map_zero] at hq
  exact rationalSectionCoordinate_ne_zero hM s hs e hq.symm

theorem sectionLocalEquation_mem_maximal (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (z : sectionZeroScheme hM s) (e : RationalFrame M) (he : sectionZeroImmersion hM s z ∈ e.U) :
    sectionLocalEquation s e he ∈ maximalIdeal (X.presheaf.stalk (sectionZeroImmersion hM s z)) := by
  let i := sectionZeroImmersion hM s
  have hm : sectionLocalEquation s e he ∈ RingHom.ker (i.stalkMap z).hom := by
    rw [sectionZeroStalkKernel hM s z e he]
    exact Ideal.mem_span_singleton_self _
  intro hu
  exact not_isUnit_zero (M₀ := (sectionZeroScheme hM s).presheaf.stalk z)
    (hm ▸ hu.map (i.stalkMap z).hom)

theorem sectionZeroScheme_coheight_one [IsIntegral X] (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (hs : s ≠ 0) (z : sectionZeroScheme hM s) (hx : coheight (sectionZeroImmersion hM s z) = 2) :
    coheight z = 1 := by
  let i := sectionZeroImmersion hM s
  let e := pointFrame hM (i z)
  have he := mem_pointFrame hM (i z)
  have hR : ringKrullDim (X.presheaf.stalk (i z)) = 2 := by rw [ringKrullDim_stalk_eq_coheight,hx]; rfl
  have hQ := principalQuotient_dimension_one hR (sectionLocalEquation_nonzero hM s hs e he)
    (sectionLocalEquation_mem_maximal hM s z e he)
  have hE := ringKrullDim_eq_of_ringEquiv (sectionZeroStalkEquiv hM s z e he)
  rw [ringKrullDim_stalk_eq_coheight] at hE
  exact_mod_cast hE.symm.trans hQ

theorem successiveSectionIntersection_codimension [IsIntegral X] {K : Type u} [Field K]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (hM : IsRankOneSchemeModule M)
    (hN : IsRankOneSchemeModule N) (s : Γ(M,⊤)) (hs : s ≠ 0) (t : Γ(N,⊤)) (hp : sectionMeetsProperly hM s t)
    {x : X} (hx : successiveSectionIntersection hM hN s t hp x ≠ 0) : coheight x = 2 := by
  let d := genericFieldDimension f
  have hdim : PureFieldDimension f d := by
    intro η
    have hη : η.val = genericPoint X := by simpa [genericPoints_eq_singleton] using η.prop
    change (CycleDimensionFunction.ofField f).dim η.val = (d:ℤ)
    rw [hη]; rfl
  exact (mem_degreeCycles_iff_codimension f hdim 2 _).mp
    (successiveSectionIntersection_mem (.ofField f) hM hN s hs t hp) x hx

end TruthMines.Core.Geometry.EtaleMotives
