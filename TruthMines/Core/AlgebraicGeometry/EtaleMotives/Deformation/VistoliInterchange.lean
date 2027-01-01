/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliSwapCycles
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliConeSpecialization

/-! # Vistoli interchange on the product of the two schematic normal cones
Neither centre is required to be regular; in particular we never identify a
nonflat change of an associated graded algebra with the unchanged cone. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "qA" => globalConeInclusion A ≫ (pA)
local notation "qB" => globalConeInclusion B ≫ (pB)
local notation "jA" => productInclusion A s
local notation "jB" => productInclusion B s
local notation "wA" => pullback.fst (pA) (pB)
local notation "wB" => pullback.snd (pA) (pB)
local notation "vB" => pullback.fst (pB) (pA)
local notation "vA" => pullback.snd (pB) (pA)
local notation "aAB" => (wA).appTop (timeSection A)
local notation "bAB" => (wB).appTop (timeSection B)
local notation "bBA" => (vB).appTop (timeSection B)
local notation "aBA" => (vA).appTop (timeSection A)
local notation "σW" => (pullbackSymmetry (pA) (pB)).hom
local notation "σC" => (pullbackSymmetry (qA) (qB)).hom
local notation "cAB" => vistoliCornerInclusion A B
local notation "cBA" => vistoliCornerInclusion B A
local notation "uAB" => fromBoth (pA) (pB) (jA) (jB)
local notation "sAB" => (wA) ≫ (pA) ≫ s
local notation "sBA" => (vB) ≫ (pB) ≫ s
local notation "δAB" => CycleDimensionFunction.ofField (sAB)
local notation "δBA" => CycleDimensionFunction.ofField (sBA)
local notation "εAB" => CycleDimensionFunction.ofField ((cAB) ≫ (sAB))
local notation "εBA" => CycleDimensionFunction.ofField ((cBA) ≫ (sBA))
local notation "J" => (jointZeroIdeal (aAB) (bAB)).subschemeι
local instance biOpenNoetherian : _root_.AlgebraicGeometry.IsNoetherian (pullback ((jA) ≫ (pA)) ((jB) ≫ (pB))) :=
  noetherian_of_immersion (uAB)
local instance biJointNoetherian : _root_.AlgebraicGeometry.IsNoetherian (jointZeroIdeal (aAB) (bAB)).subscheme :=
  noetherian_of_immersion (J)

private theorem normalized_joint_eq (v₁ v₂ : Γ(vistoliFamily A B,⊤)) (n : ℤ) (z : degreeCycles δAB (n+1+1)) :
    vistoliCornerTransport s A B n (supportedDoubleCut (J) v₁ v₂ δAB n z) =
      normalizedDoubleCut (cAB) δAB εAB (vistoliCornerDimension s A B) v₁ v₂ n z :=
  normalizedClosedTransport_cut (cAB) δAB εAB (vistoliCornerDimension s A B) (J) (vistoliCornerIso A B).symm
    (by rw [←vistoliCornerIso_over A B]; exact Iso.inv_hom_id_assoc ..) v₁ v₂ n z

theorem vistoliCut_symm (n : ℤ) (z : degreeCycles δAB (n+1+1)) :
    normalizedDoubleCut (cAB) δAB εAB (vistoliCornerDimension s A B) (aAB) (bAB) n z =
      normalizedDoubleCut (cAB) δAB εAB (vistoliCornerDimension s A B) (bAB) (aAB) n z := by
  rw [←normalized_joint_eq,←normalized_joint_eq]
  exact congrArg (fun h => vistoliCornerTransport s A B n (h z))
    (supportedDoubleCut_comm (sAB) (aAB) (bAB) δAB n)

theorem vistoliCommonSpecialization_mk_lift (n : ℤ) (x : ChowGroup (.ofField s) n) (z : degreeCycles δAB (n+1+1))
    (h : openChowRestrict (uAB) δAB _ (QuotientAddGroup.mk z) = vistoliPullToTwoTori s A B n x) :
    vistoliCommonSpecialization s A B n x =
      normalizedDoubleCut (cAB) δAB εAB (vistoliCornerDimension s A B) (aAB) (bAB) n z := by
  rw [vistoliCommonSpecialization_onLift s A B n x _ h,orderedPrincipalChowCap_mk,normalized_joint_eq]

theorem vistoliSwap_cut (n : ℤ) (z : degreeCycles δAB (n+1+1)) :
    vistoliSwapCornerChow s A B n
      (normalizedDoubleCut (cAB) δAB εAB (vistoliCornerDimension s A B) (aAB) (bAB) n z) =
    normalizedDoubleCut (cBA) δBA εBA (vistoliCornerDimension s B A) (bBA) (aBA) n
      (extendGraded δAB δBA _ ⟨(σW),(σW).injective⟩ (vistoliSwap_family_dim s A B) z) := by
  have hb : (σW).appTop (bBA) = (bAB) := by
    change ((σW) ≫ (vB)).appTop (timeSection B) = _
    rw [pullbackSymmetry_hom_comp_fst]
  have ha : (σW).appTop (aBA) = (aAB) := by
    change ((σW) ≫ (vA)).appTop (timeSection A) = _
    rw [pullbackSymmetry_hom_comp_snd]
  rw [vistoliCut_symm,←hb,←ha]
  exact normalizedDoubleCut_closed_square (cAB) (cBA) (σW) (σC) (vistoliSwap_corner_cartesian A B)
    δAB δBA εAB εBA (vistoliCornerDimension s A B) (vistoliCornerDimension s B A)
    (vistoliSwap_family_dim s A B) (vistoliSwap_corner_dim s A B) (bBA) (aBA) n z

theorem vistoliCommonSpecialization_swap (n : ℤ) (x : ChowGroup (.ofField s) n) :
    vistoliSwapCornerChow s A B n (vistoliCommonSpecialization s A B n x) =
      vistoliCommonSpecialization s B A n x := by
  obtain ⟨yy,hy⟩ := openChowRestrict_surjective (uAB) δAB (n+1+1) (vistoliPullToTwoTori s A B n x)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ yy
  let zz := extendGraded δAB δBA (n+1+1) ⟨(σW),(σW).injective⟩ (vistoliSwap_family_dim s A B) z
  have hz := (vistoliSwapFamily_restrict s A B (n+1+1) (QuotientAddGroup.mk z)).trans
    ((congrArg (vistoliSwapTorusChow s A B (n+1+1)) hy).trans (vistoliSwapTorus_pull s A B n x))
  exact (congrArg (vistoliSwapCornerChow s A B n) (vistoliCommonSpecialization_mk_lift s A B n x z hy)).trans
    ((vistoliSwap_cut s A B n z).trans (vistoliCommonSpecialization_mk_lift s B A n x zz hz).symm)

/-- Two *genuine* successive normal cone specializations, pushed to their
common cone product, agree integrally on every class. -/
theorem vistoli_iterated_specializations_commute (n : ℤ) (x : ChowGroup (.ofField s) n) :
    vistoliSwapCornerChow s A B n
      (vistoliNormalizeCorner s A B n (vistoliPushIteratedCone s A B n
        (specializationToNormalCone ((qB) ≫ s) (A.comap (qB)) n (specializationToNormalCone s B n x)))) =
      vistoliNormalizeCorner s B A n (vistoliPushIteratedCone s B A n
        (specializationToNormalCone ((qA) ≫ s) (B.comap (qA)) n (specializationToNormalCone s A n x))) :=
  (congrArg (vistoliSwapCornerChow s A B n) (vistoliCommonSpecialization_iterated s A B n x).symm).trans
    ((vistoliCommonSpecialization_swap s A B n x).trans (vistoliCommonSpecialization_iterated s B A n x))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation