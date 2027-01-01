/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalChowInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ChowSpecialization

/-! # Specialization from the complement of both scalar boundaries
Every lift from the doubly punctured family gives the same joint Chow class.
The two boundary equations may have common components. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty
variable {k : Type u} [Field k] {X U : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian U]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (j : U ⟶ X) [IsOpenImmersion j]
variable (a b : Γ(X,⊤))
local notation "I" => (jointZeroIdeal a b).subschemeι
variable (δ : CycleDimensionFunction X) (n : ℤ)
local notation "p" => n+1+1
local notation "Q" => QuotientAddGroup.mk' _
local instance : _root_.AlgebraicGeometry.IsNoetherian (jointZeroIdeal a b).subscheme := noetherian_of_immersion (I)

private theorem on_zero_point (t : Γ(X,⊤)) (x : X) (hx : x ∉ X.basicOpen t) :
    scalarCut t (pointBasisOne X x) = 0 := by
  rw [scalarCut_point]
  unfold scalarBranchCycle IntegralSubscheme.divisor
  dsimp only
  rw [pointClosure_appTop_zero t x hx,map_zero]
  have h : principalCycle (0 : (pointClosure X x).carrier.functionField) = 0 := by ext z; simp
  rw [h,map_zero]

private theorem cut_point_vanish (x : X) (hx : δ.dim x = p) (h : x ∉ X.basicOpen b) :
    supportedDoubleCut (I) a b δ n ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩ = 0 := by
  change Q _ = 0
  refine (congrArg (QuotientAddGroup.mk' _) ?_).trans (map_zero _)
  apply Subtype.ext
  change cycleRestrict _ (scalarCut a (scalarCut b (pointBasisOne X x))) = 0
  rw [on_zero_point b x h,map_zero,map_zero]

/-- Representative for a double specialization using extension of point cycles
from the open complement. This extension alone does not descend to Chow. -/
def puncturedDoubleCycleCut :
    degreeCycles (δ.onOpen j) p →+ ChowGroup (δ.onClosed (I)) n :=
  (supportedDoubleCut (I) a b δ n).comp (extendGraded (δ.onOpen j) δ p ⟨j,j.isOpenEmbedding.injective⟩ (fun _ ↦ rfl))

variable (hU : Set.range j = (X.basicOpen a : Set X) ∩ (X.basicOpen b : Set X))
include s hU in
theorem puncturedDoubleCycleCut_restrict (c : degreeCycles δ p) :
    puncturedDoubleCycleCut j a b δ n (openGradedRestrict j δ p c) = supportedDoubleCut (I) a b δ n c := by
  let e : U ↪ X := ⟨j,j.isOpenEmbedding.injective⟩
  suffices (puncturedDoubleCycleCut j a b δ n).comp (openGradedRestrict j δ p) = supportedDoubleCut (I) a b δ n from
    DFunLike.congr_fun this c
  apply degreeHom_ext_on_points
  intro x hx
  let v : degreeCycles δ p := ⟨pointBasisOne X x,pointBasisOne_mem_degree δ p x hx⟩
  by_cases h : x ∈ Set.range j
  · apply congrArg (supportedDoubleCut (I) a b δ n)
    apply Subtype.ext
    change cycleExtend e (cycleRestrict e (pointBasisOne X x)) = pointBasisOne X x
    apply cycleExtend_restrict_of_support
    intro y hy
    by_cases hxy : x = y
    · exact hxy ▸ h
    · exact (hy (by rw [pointBasisOne_apply,ite_eq_right hxy])).elim
  · have hz : openGradedRestrict j δ p v = 0 := by
      apply Subtype.ext
      ext y
      change pointBasisOne X x (j y) = 0
      rw [pointBasisOne_apply,ite_eq_right (fun he ↦ h ⟨y,he.symm⟩)]
    change puncturedDoubleCycleCut j a b δ n (openGradedRestrict j δ p v) = _
    rw [hz,map_zero]
    symm
    rw [hU,Set.mem_inter_iff,not_and_or] at h
    rcases h with ha|hb
    · rw [DFunLike.congr_fun (supportedDoubleCut_comm s a b δ n) v]
      change supportedDoubleCut (I) b a δ n v = 0
      change (QuotientAddGroup.mk' _) _ = 0
      refine (congrArg (QuotientAddGroup.mk' _) ?_).trans (map_zero _)
      apply Subtype.ext
      change cycleRestrict _ (scalarCut b (scalarCut a (pointBasisOne X x))) = 0
      rw [on_zero_point a x ha,map_zero,map_zero]
    · exact cut_point_vanish a b δ n x hx hb

/-- The canonical twice-supported specialization on the open where both
equations are invertible, not a choice of closure of representatives. -/
def doubleChowSpecialization :
    ChowGroup (δ.onOpen j) p →+ ChowGroup (δ.onClosed (I)) n :=
  ChowGroup.lift (δ.onOpen j) p (puncturedDoubleCycleCut j a b δ n) (by
    intro W hw f hf
    let c := W.divisorInDegree (δ.onOpen j) p hw f
    have h : IsRationalGenerator (δ.onOpen j) p c := ⟨W,hw,f,hf,rfl⟩
    obtain ⟨d,hd,hr⟩ := openGradedRestrict_lift_generator j δ p h
    change puncturedDoubleCycleCut j a b δ n c = 0
    rw [←hr,puncturedDoubleCycleCut_restrict s j a b δ n hU]
    let H := orderedPrincipalChowCap s a b (I) (orderedScalarZeroIso a b) (orderedScalarZeroIso_over a b) δ n
    have hz : (QuotientAddGroup.mk d : ChowGroup δ p) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure hd)
    rw [←orderedPrincipalChowCap_mk s a b (I) (orderedScalarZeroIso a b) (orderedScalarZeroIso_over a b)]
    exact (congrArg H hz).trans (map_zero H))

/-- Evaluation on any ambient lift is the actual composition of the two
principal supported Chow maps. -/
theorem doubleChowSpecialization_restrict (z : ChowGroup δ p) :
    doubleChowSpecialization s j a b δ n hU (openChowRestrict j δ p z) =
      orderedPrincipalChowCap s a b (I) (orderedScalarZeroIso a b) (orderedScalarZeroIso_over a b) δ n z := by
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    change puncturedDoubleCycleCut j a b δ n (openGradedRestrict j δ p c) = _
    rw [puncturedDoubleCycleCut_restrict s j a b δ n hU,orderedPrincipalChowCap_mk]

/-- Reversing the order gives exactly the same answer in the same scheme
structure on the common zero locus, for every ambient lift. -/
theorem doubleChowSpecialization_restrict_swap (z : ChowGroup δ p) :
    doubleChowSpecialization s j a b δ n hU (openChowRestrict j δ p z) =
      orderedPrincipalChowCap s b a (I) ((orderedScalarZeroIso b a) ≪≫ jointZeroSwapIso a b)
        (by simp) δ n z := by
  rw [doubleChowSpecialization_restrict,principalSupportChowCap_comm]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame