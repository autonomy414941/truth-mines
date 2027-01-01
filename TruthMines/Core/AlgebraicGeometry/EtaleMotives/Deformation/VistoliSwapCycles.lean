/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliSwap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliFaceLiftGlue

/-! # Transport of lifts and actual cycles under exchanging the two centres -/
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
local notation "iA" => globalConeInclusion A
local notation "iB" => globalConeInclusion B
local notation "qA" => (iA) ≫ (pA)
local notation "qB" => (iB) ≫ (pB)
local notation "jA" => productInclusion A s
local notation "jB" => productInclusion B s
local notation "uA" => pullback.fst ((jA) ≫ (pA)) ((jB) ≫ (pB))
local notation "uB" => pullback.fst ((jB) ≫ (pB)) ((jA) ≫ (pA))
local notation "σW" => (pullbackSymmetry (pA) (pB)).hom
local notation "σC" => (pullbackSymmetry (qA) (qB)).hom
local notation "σU" => pullbackSymmetry ((jA) ≫ (pA)) ((jB) ≫ (pB))
local notation "cAB" => vistoliCornerInclusion A B
local notation "cBA" => vistoliCornerInclusion B A
local notation "uAB" => fromBoth (pA) (pB) (jA) (jB)
local notation "uBA" => fromBoth (pB) (pA) (jB) (jA)
local notation "sAB" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "sBA" => pullback.fst (pB) (pA) ≫ (pB) ≫ s
local notation "δAB" => CycleDimensionFunction.ofField (sAB)
local notation "δBA" => CycleDimensionFunction.ofField (sBA)
local notation "εAB" => (δAB).onOpen (uAB)
local notation "εBA" => (δBA).onOpen (uBA)
local notation "π" => pullback.fst s (torusBase k)
local instance vistoliSwapCyclesInst41 (J L : Z.IdealSheafData) : _root_.AlgebraicGeometry.IsNoetherian
    (pullback (productInclusion J s ≫ globalToOriginal J) (productInclusion L s ≫ globalToOriginal L)) :=
  noetherian_of_immersion (fromBoth (globalToOriginal J) (globalToOriginal L) (productInclusion J s) (productInclusion L s))
local instance vistoliSwapCyclesInst44 (J L : Z.IdealSheafData) :
    Flat (pullback.fst (productInclusion J s ≫ globalToOriginal J) (productInclusion L s ≫ globalToOriginal L)) := by
  have : Flat (productInclusion L s ≫ globalToOriginal L) := by rw [productInclusion_toOriginal]; infer_instance
  infer_instance

/-- The canonical exchange map on the actual common product of normal cones,
with the intrinsic dimension grading over the field. -/
def vistoliSwapCornerChow (n : ℤ) :=
  closedChowPushCompatible (σC) (.ofField ((cAB) ≫ (sAB))) (.ofField ((cBA) ≫ (sBA))) n
    (vistoliSwap_corner_dim s A B)

def vistoliSwapFamilyChow (n : ℤ) : ChowGroup δAB n →+ ChowGroup δBA n :=
  closedChowPushCompatible (σW) δAB δBA n (vistoliSwap_family_dim s A B)

def vistoliSwapTorusChow (n : ℤ) : ChowGroup εAB n →+ ChowGroup εBA n :=
  closedChowPushCompatible (σU).hom εAB εBA n (vistoliSwap_open_dim s A B)

theorem vistoliSwapTorus_pull (n : ℤ) (x : ChowGroup (.ofField s) n) :
    vistoliSwapTorusChow s A B (n+1+1) (vistoliPullToTwoTori s A B n x) =
      vistoliPullToTwoTori s B A n x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨_,ha⟩ := vistoliTwoTori_mk s A B n a
    obtain ⟨_,hb⟩ := vistoliTwoTori_mk s B A n a
    rw [ha,hb]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences εBA (n+1+1)))
    apply Subtype.ext
    change cycleExtend ⟨(σU).hom,(σU).hom.injective⟩
      (fiberPullCycle (uA) (fiberPullCycle (π) a.val)) = fiberPullCycle (uB) (fiberPullCycle (π) a.val)
    rw [←fiberPullCycle_comp,←fiberPullCycle_comp]
    apply iso_extend_pull
    rw [pullbackSymmetry_hom_comp_fst_assoc]
    exact (vistoliTorusProjections_agree s A B).symm

theorem vistoliSwapFamily_restrict (n : ℤ) (z : ChowGroup δAB n) :
    openChowRestrict (uBA) δBA n (vistoliSwapFamilyChow s A B n z) =
      vistoliSwapTorusChow s A B n (openChowRestrict (uAB) δAB n z) := by
  induction z using QuotientAddGroup.induction_on with
  | _ v =>
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences εBA n))
    apply Subtype.ext
    exact cycleRestrict_extend_injective_square (vistoliSwap_open_cartesian s A B)
      (σW).injective (uBA).isOpenEmbedding.injective (uAB).isOpenEmbedding.injective (σU).hom.injective v.val

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
