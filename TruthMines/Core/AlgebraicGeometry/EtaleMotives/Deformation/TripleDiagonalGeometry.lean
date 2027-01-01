/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.DiagonalChowIntersection
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.TripleExterior

/-! # Two geometric diagonals in the triple product
The two test maps remember coordinates (1,2) and (1,3).  Restricting one
to the scheme-theoretic centre of the other gives the actual square X×X,
including the scheme structure. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open NormalDeformation NormalDeformation.ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsSeparated s]
local notation "P" => pullback s s
local notation "F" => pullback.fst s s
local notation "G" => pullback.snd s s
local notation "t" => (F) ≫ s
local notation "W" => pullback (t) s
local notation "p12" => pullback.fst (t) s
local notation "p3" => pullback.snd (t) s
local notation "δ" => pullback.diagonal s
local notation "I" => Scheme.Hom.ker (δ)
local notation "J" => Scheme.IdealSheafData.comap (I) (p12)
local notation "iJ" => Scheme.IdealSheafData.subschemeι (J)
local notation "iI" => Scheme.IdealSheafData.subschemeι (I)
local notation "m" => ChangeAmbient.centerMap (p12) (I)

/-- Fix one witness for the triple product used in all Chow families.  Shared
instances keep the coercions of additive maps on quotient groups small. -/
theorem tripleProductNoetherian [LocallyOfFiniteType s] [QuasiCompact s] :
    _root_.AlgebraicGeometry.IsNoetherian (W) := noetherianOverField ((p12) ≫ (t))

/-- Projection to coordinates one and three. -/
def tripleFirstThird : (W) ⟶ (P) :=
  pullback.lift ((p12)≫(F)) (p3) (by rw [Category.assoc]; exact pullback.condition)
@[reassoc (attr := simp)] theorem firstThird_fst : tripleFirstThird s ≫ (F) = (p12)≫(F) := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem firstThird_snd : tripleFirstThird s ≫ (G) = (p3) := pullback.lift_snd ..

/-- Exchange the last two entries, fixing the first. -/
def tripleFlip : (W) ⟶ (W) := pullback.lift (tripleFirstThird s) ((p12)≫(G)) (by
  rw [firstThird_fst_assoc,Category.assoc,pullback.condition])
@[reassoc (attr := simp)] theorem tripleFlip_pair : tripleFlip s ≫ (p12) = tripleFirstThird s := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem tripleFlip_last : tripleFlip s ≫ (p3) = (p12)≫(G) := pullback.lift_snd ..
@[reassoc (attr := simp)] theorem tripleFlip_third : tripleFlip s ≫ tripleFirstThird s = (p12) := by
  apply pullback.hom_ext <;> simp
@[reassoc (attr := simp)] theorem tripleFlip_sq : tripleFlip s ≫ tripleFlip s = 𝟙 (W) := by
  apply pullback.hom_ext <;> simp
theorem tripleFlip_overField : tripleFlip s ≫ ((p12) ≫ (t)) = (p12) ≫ (t) := by simp

def tripleFlipIso : (W) ≅ (W) where
  hom := tripleFlip s
  inv := tripleFlip s
  hom_inv_id := tripleFlip_sq s
  inv_hom_id := tripleFlip_sq s
instance : IsIso (tripleFlip s) := (tripleFlipIso s).isIso_hom

theorem diagonalImage_fst : (iI) ≫ (F) = inv (δ).toImage := by
  apply (cancel_epi (δ).toImage).mp
  change (δ).toImage ≫ (δ).imageι ≫ (F) = _
  rw [←Category.assoc,(δ).toImage_imageι,IsIso.hom_inv_id,pullback.diagonal_fst]
theorem firstFace_square :
    IsPullback (m) ((iJ)≫(p3)) ((iI)≫(t)) s :=
  ((centerCartesian (p12) (I)).paste_horiz (IsPullback.of_hasPullback (t) s).flip).flip
abbrev firstFaceProductMap :=
  pullback.map ((iI)≫(t)) s s s (inv (δ).toImage) (𝟙 X) (𝟙 _) ((Category.comp_id _).trans (image_over s).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
/-- On the centre of the first diagonal, the other test projection is an
isomorphism. This is not merely a bijection of supports. -/
def firstFaceIso : (J).subscheme ≅ (P) := (firstFace_square s).isoPullback ≪≫ asIso (firstFaceProductMap s)
theorem firstFaceIso_eq : (firstFaceIso s).hom = (iJ)≫tripleFirstThird s := by
  apply pullback.hom_ext
  · simp only [firstFaceIso,Iso.trans_hom,asIso_hom,Category.assoc,firstFaceProductMap,pullback.map,pullback.lift_fst,
      (firstFace_square s).isoPullback_hom_fst_assoc,firstThird_fst]
    rw [←diagonalImage_fst]
    symm
    simpa only [Category.assoc] using congrArg (fun v ↦ v ≫ (F)) (centerCartesian (p12) (I)).w
  · simp only [firstFaceIso,Iso.trans_hom,asIso_hom,Category.assoc,firstFaceProductMap,pullback.map,pullback.lift_snd,
      Category.comp_id,(firstFace_square s).isoPullback_hom_snd,firstThird_snd]

local notation "p13" => tripleFlip s ≫ (p12)
local notation "L" => Scheme.IdealSheafData.comap (I) (p13)
local notation "iL" => Scheme.IdealSheafData.subschemeι (L)
local notation "mL" => ChangeAmbient.testCenterMap (tripleFlip s) (p12) (I)
local instance flipCenterIso : IsIso (mL) := (testCenter_cartesian (tripleFlip s) (p12) (I)).isIso_snd_of_isIso

/-- The centre of the other test is likewise the genuine square, this
time projecting to coordinates one and two. -/
def secondFaceIso : (L).subscheme ≅ (P) := asIso (mL) ≪≫ firstFaceIso s
theorem secondFaceIso_eq : (secondFaceIso s).hom = (iL)≫(p12) := by
  change (mL) ≫ (firstFaceIso s).hom = _
  rw [firstFaceIso_eq,←Category.assoc,testCenter_ambient,Category.assoc,tripleFlip_third]

instance : IsIso ((iL) ≫ (p12)) := by rw [← secondFaceIso_eq]; infer_instance
instance : IsIso ((iJ) ≫ (p13)) := by
  rw [tripleFlip_pair,← firstFaceIso_eq]
  infer_instance

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.SmoothDiagonal
