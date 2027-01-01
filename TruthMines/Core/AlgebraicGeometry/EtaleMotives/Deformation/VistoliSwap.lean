/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliStripLifts
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalizedDoubleCutSquare

/-! # Symmetry of the actual two-centre normal-deformation diagram -/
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
local notation "wA" => pullback.fst (pA) (pB)
local notation "wB" => pullback.fst (pB) (pA)
local notation "σW" => (pullbackSymmetry (pA) (pB)).hom
local notation "σC" => (pullbackSymmetry (qA) (qB)).hom
local notation "σU" => (pullbackSymmetry ((jA) ≫ (pA)) ((jB) ≫ (pB))).hom
local notation "cAB" => vistoliCornerInclusion A B
local notation "cBA" => vistoliCornerInclusion B A
local notation "uAB" => fromBoth (pA) (pB) (jA) (jB)
local notation "uBA" => fromBoth (pB) (pA) (jB) (jA)
local notation "sAB" => (wA) ≫ (pA) ≫ s
local notation "sBA" => (wB) ≫ (pB) ≫ s

@[reassoc] theorem vistoliSwap_corner_over : (cAB) ≫ (σW) = (σC) ≫ (cBA) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

theorem vistoliSwap_corner_cartesian : IsPullback (cAB) (σC) (σW) (cBA) :=
  IsPullback.of_vert_isIso ⟨vistoliSwap_corner_over A B⟩

@[reassoc] theorem vistoliSwap_open_over : (uAB) ≫ (σW) = (σU) ≫ (uBA) := by
  apply pullback.hom_ext <;> simp [fromBoth,Category.assoc]

theorem vistoliSwap_open_cartesian : IsPullback (uAB) (σU) (σW) (uBA) :=
  IsPullback.of_vert_isIso ⟨vistoliSwap_open_over s A B⟩

theorem vistoliSwap_base : (σW) ≫ (sBA) = (sAB) := by
  rw [pullbackSymmetry_hom_comp_fst_assoc,←pullback.condition_assoc]

private theorem isoDimension {X Y : Scheme.{u}} (e : X ≅ Y)
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (hh : e.hom ≫ q = p) (x : X) : (CycleDimensionFunction.ofField q).dim (e.hom x) =
      (CycleDimensionFunction.ofField p).dim x :=
  congrArg (fun dd : CycleDimensionFunction X ↦ dd.dim x)
    ((ofField_onClosed e.hom q).trans (ofField_congr hh))

theorem vistoliSwap_family_dim (x : vistoliFamily A B) :
    (CycleDimensionFunction.ofField (sBA)).dim ((σW) x) = (CycleDimensionFunction.ofField (sAB)).dim x :=
  isoDimension _ _ _ (vistoliSwap_base s A B) x

theorem vistoliSwap_corner_dim (x : vistoliCorner A B) :
    (CycleDimensionFunction.ofField ((cBA) ≫ (sBA))).dim ((σC) x) =
      (CycleDimensionFunction.ofField ((cAB) ≫ (sAB))).dim x :=
  isoDimension _ _ _ (by rw [←vistoliSwap_corner_over_assoc,vistoliSwap_base]) x

theorem vistoliSwap_open_dim (x : (pullback ((jA) ≫ (pA)) ((jB) ≫ (pB)) : Scheme.{u})) :
    ((CycleDimensionFunction.ofField (sBA)).onOpen (uBA)).dim ((σU) x) =
      ((CycleDimensionFunction.ofField (sAB)).onOpen (uAB)).dim x := by
  exact (congrArg (fun h : _ ⟶ vistoliFamily B A ↦ (CycleDimensionFunction.ofField (sBA)).dim (h x))
    (vistoliSwap_open_over s A B).symm).trans (vistoliSwap_family_dim s A B ((uAB) x))

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation