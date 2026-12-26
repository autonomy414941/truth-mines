/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousHochschildSerre
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Maps.Strict.Group

@[expose] public noncomputable section
open Topology
namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [ZeroDimensionalSpace G]

/-- Every open subgroup of any subgroup is obtained by intersecting it
with an actual open subgroup of the profinite ambient group. -/
theorem exists_open_intersection (N : Subgroup G) (U : OpenSubgroup N) :
    ∃ S : OpenSubgroup G, S.toSubgroup.subgroupOf N = U.toSubgroup := by
  obtain ⟨O,hO,hpre⟩ := isOpen_induced_iff.mp U.isOpen
  have h1 : (1:G) ∈ O := by
    have h : (1:N) ∈ (U : Set N) := one_mem U
    rw [← hpre] at h
    exact h
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  let W := U.toSubgroup.map N.subtype ⊔ V.toSubgroup
  let S : OpenSubgroup G := ⟨W, Subgroup.isOpen_mono le_sup_right V.isOpen⟩
  have hVN (x : N) (hx : (x:G) ∈ V) : x ∈ U := by
    change x ∈ (U:Set N)
    rw [← hpre]
    exact hV hx
  refine ⟨S,?_⟩
  ext x
  change (x:G) ∈ W ↔ x ∈ U
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,hab⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨y,hy,rfl⟩ := ha
    have he : b = (y:G)⁻¹*(x:G) := by
      rw [← hab]
      change b = (y:G)⁻¹*((y:G)*b)
      simp
    have hbN : b ∈ N := by
      rw [he]
      exact N.mul_mem (N.inv_mem y.prop) x.prop
    let b' : N := ⟨b,hbN⟩
    have hbU : b' ∈ U := hVN b' hb
    have hx' : y*b' = x := Subtype.ext hab
    rw [← hx']
    exact U.toSubgroup.mul_mem hy hbU
  · intro hx
    have hm : U.toSubgroup.map N.subtype ≤ W := le_sup_left
    exact hm ⟨x,hx,rfl⟩

/-- Swap the two nested subgroups in a genuine intersection. -/
def intersectionSwap (H S : Subgroup G) :
    H.subgroupOf S ≃ₜ* S.subgroupOf H where
  toFun x := ⟨⟨x.val.val,x.prop⟩,x.val.prop⟩
  invFun x := ⟨⟨x.val.val,x.prop⟩,x.val.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

variable (N : Subgroup G) [N.Normal] [hN : IsClosed (N : Set G)]

abbrev restrictedProjection (S : Subgroup G) : S →* G ⧸ N :=
  (QuotientGroup.mk' N).comp S.subtype

theorem restrictedProjection_ker (S : Subgroup G) :
    (restrictedProjection N S).ker = N.subgroupOf S := by
  ext x
  change (QuotientGroup.mk (x:G) : G ⧸ N) = 1 ↔ (x:G) ∈ N
  exact QuotientGroup.eq_one_iff _

/-- Topological first-isomorphism comparison for restricting the genuine
quotient projection to any closed subgroup. -/
def restrictedProjectionQuotientEquiv (S : Subgroup G) (hS : IsClosed (S : Set G)) :
    S ⧸ (N.subgroupOf S) ≃ₜ* (restrictedProjection N S).range := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let f := restrictedProjection N S
  have hf : Continuous f := QuotientGroup.continuous_mk.comp continuous_subtype_val
  have e := ContinuousMulEquiv.quotientKerEquivRange (f := f) (hf.isClosedMap.isStrictMap hf)
  let e0 : S ⧸ (N.subgroupOf S) ≃* S ⧸ f.ker :=
    QuotientGroup.quotientMulEquivOfEq (restrictedProjection_ker N S).symm
  have he0 (x : S) : e0 (QuotientGroup.mk x) = QuotientGroup.mk x :=
    QuotientGroup.quotientMulEquivOfEq_mk _ _
  have he0inv (x : S) : e0.symm (QuotientGroup.mk x) = QuotientGroup.mk x := by
    apply e0.injective
    rw [e0.apply_symm_apply,he0]
  let E : S ⧸ (N.subgroupOf S) ≃ₜ* S ⧸ f.ker := {
    toMulEquiv := e0
    continuous_toFun := by
      rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      change Continuous (fun x : S => e0 (QuotientGroup.mk x))
      simp only [he0]
      exact QuotientGroup.continuous_mk
    continuous_invFun := by
      rw [← QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      change Continuous (fun x : S => e0.symm (QuotientGroup.mk x))
      simp only [he0inv]
      exact QuotientGroup.continuous_mk }
  exact E.trans e

theorem restrictedProjection_open (S : OpenSubgroup G) :
    IsOpen ((restrictedProjection N S.toSubgroup).range : Set (G ⧸ N)) := by
  have h : ((restrictedProjection N S.toSubgroup).range : Set (G ⧸ N)) =
      (QuotientGroup.mk : G → G ⧸ N) '' (S : Set G) := by
    ext q; constructor
    · rintro ⟨g,rfl⟩; exact ⟨g.val,g.prop,rfl⟩
    · rintro ⟨g,hg,rfl⟩; exact ⟨⟨g,hg⟩,rfl⟩
  rw [h]
  exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ S.isOpen

theorem restrictedProjection_preimage_range (P : Subgroup (G ⧸ N)) :
    (restrictedProjection N (P.comap (QuotientGroup.mk' N))).range = P := by
  ext q
  constructor
  · rintro ⟨g,rfl⟩; exact g.prop
  · intro hq
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨⟨g,hq⟩,rfl⟩

/-- The genuine subgroup topology inherits a clopen basis. -/
theorem subgroup_zeroDimensional (S : Subgroup G) : ZeroDimensionalSpace S := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis
    (u := (Set.preimage (Subtype.val : S → G)) '' {s : Set G | IsClopen s}) ?_
    (Topology.IsInducing.subtypeVal.isTopologicalBasis (isTopologicalBasis_isClopen (X := G)))
  rintro _ ⟨u,hu,rfl⟩
  exact hu.preimage continuous_subtype_val

/-- The true quotient by a closed normal subgroup of a profinite group
has a clopen basis, obtained from images of open normal subgroups. -/
theorem quotient_zeroDimensional : ZeroDimensionalSpace (G ⧸ N) := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro q
  apply (nhds_basis_opens q).to_hasBasis'
  · intro O hO
    let f := QuotientGroup.mk' N
    obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective N q
    let U : Set G := (fun h => f g * f h) ⁻¹' O
    have hU : IsOpen U := hO.2.preimage
      (continuous_const.mul (show Continuous f from QuotientGroup.continuous_mk))
    have h1 : (1:G) ∈ U := by
      change f g * f 1 ∈ O
      rw [map_one,mul_one,hg]
      exact hO.1
    obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
    let T : Subgroup (G ⧸ N) := V.toSubgroup.map f
    have hT : IsOpen (T : Set (G ⧸ N)) :=
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ V.isOpen
    let W : OpenSubgroup (G ⧸ N) := ⟨T,hT⟩
    refine ⟨(fun y => q*y) '' (W:Set (G ⧸ N)), ⟨?_,?_⟩,?_⟩
    · exact ⟨isClosedMap_mul_left q _ W.isClosed, isOpenMap_mul_left q _ W.isOpen⟩
    · exact ⟨1,one_mem W,by simp⟩
    · rintro y ⟨z,hz,rfl⟩
      obtain ⟨a,ha,rfl⟩ := hz
      rw [← hg]
      exact hV ha
  · exact fun U hU => hU.1.isOpen.mem_nhds hU.2

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
