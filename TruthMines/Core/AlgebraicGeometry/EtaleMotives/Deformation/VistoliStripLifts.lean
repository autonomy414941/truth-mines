/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliTorusStrip

/-! # Choosing an actual lift on one open strip
The projections to either torus give the same flat pull on the genuine two
torus product. Consequently a one-parameter lift may first be pulled to the
strip and then lifted by ordinary Chow localization to the ambient family. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open SingularTame Vistoli ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) [LocallyOfFiniteType s] (A B : Z.IdealSheafData)
local notation "pA" => globalToOriginal A
local notation "pB" => globalToOriginal B
local notation "jA" => productInclusion A s
local notation "jB" => productInclusion B s
local notation "p" => (jA) ≫ (pA)
local notation "q" => (jB) ≫ (pB)
local notation "jU" => fromBoth (pA) (pB) (jA) (jB)
local notation "jS" => fromLeft (pA) (pB) (jA)
local notation "d" => fromRight (p) (pB) (jB)
local notation "S" => pullback (p) (pB)
local notation "U" => pullback (p) (q)
local notation "zS" => pullback.snd (p) (pB)
local notation "uB" => pullback.snd (p) (q)
local notation "uA" => pullback.fst (p) (q)
local notation "π" => pullback.fst s (torusBase k)
local notation "w" => pullback.fst (pA) (pB) ≫ (pA) ≫ s
local notation "Δ" => CycleDimensionFunction.ofField (w)
local notation "δ" => (Δ).onOpen (jS)
local notation "ε" => (Δ).onOpen (jU)
local notation "δB" => CycleDimensionFunction.ofField ((pB) ≫ s)
local notation "εB" => (δB).onOpen (jB)
local instance vistoliStripLiftsInst40 : _root_.AlgebraicGeometry.IsNoetherian S := noetherian_of_immersion (jS)
local instance vistoliStripLiftsInst41 : _root_.AlgebraicGeometry.IsNoetherian U := noetherian_of_immersion (jU)
attribute [local instance] vistoliStrip_flat
local instance vistoliStripLiftsInst43 : Flat (uA) := by
  have : Flat (q) := by rw [productInclusion_toOriginal]; infer_instance
  infer_instance

theorem vistoliStripPuncture_over : (d) ≫ (jS) = (jU) := by
  apply pullback.hom_ext <;> simp [fromBoth,Category.assoc]

theorem vistoliTorusProjections_agree : (uA) ≫ (π) = (uB) ≫ (π) := by
  calc
    _ = (uA) ≫ (p) := congrArg (fun h ↦ (uA) ≫ h) (productInclusion_toOriginal s A).symm
    _ = (uB) ≫ (q) := pullback.condition
    _ = _ := congrArg (fun h ↦ (uB) ≫ h) (productInclusion_toOriginal s B)

theorem vistoliTorusRightDim : ε = CycleDimensionFunction.ofField ((uB) ≫ (jB) ≫ (pB) ≫ s) := by
  rw [ofField_onOpen]
  apply ofField_congr
  rw [←vistoliStripPuncture_over,Category.assoc,vistoliStrip_over,fromRight_snd_assoc]

theorem openTowerDim {X Y T : Scheme.{u}} (δ₀ : CycleDimensionFunction X)
    (j : Y ⟶ X) [IsOpenImmersion j] (h : T ⟶ Y) (g : T ⟶ X) [IsOpenImmersion g]
    (e : h ≫ j = g) (z : T) : (δ₀.onOpen j).dim (h z) = (δ₀.onOpen g).dim z :=
  congrArg δ₀.dim (congrArg (fun m : T ⟶ X ↦ m z) e)

def vistoliStripOpenRestrict (n : ℤ) : ChowGroup δ n →+ ChowGroup ε n :=
  openChowRestrictCompatible (d) δ ε n (openTowerDim Δ (jS) (d) (jU) (vistoliStripPuncture_over s A B))

def vistoliStripOpenPull (n : ℤ) : ChowGroup εB n →+ ChowGroup ε (n+1) :=
  ChangeAmbient.flatPresentation (uB) ((jB) ≫ (pB) ≫ s) (ofField_onOpen (jB) ((pB) ≫ s))
    (vistoliTorusRightDim s A B) (vistoliStrip_pure s A (q)) n (n+1) rfl

theorem vistoliBiPuncture_viaStrip (n : ℤ) (x : ChowGroup Δ n) :
    vistoliStripOpenRestrict s A B n (openChowRestrict (jS) Δ n x) = openChowRestrict (jU) Δ n x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε n))
    apply Subtype.ext
    ext z
    change a.val ((jS) ((d) z)) = a.val ((jU) z)
    exact congrArg (fun h : U ⟶ vistoliFamily A B ↦ a.val (h z)) (vistoliStripPuncture_over s A B)

theorem vistoliStripOpenPull_restrict (n : ℤ) (x : ChowGroup δB n) :
    vistoliStripOpenRestrict s A B (n+1) (vistoliStripPull s A B n x) =
      vistoliStripOpenPull s A B n (openChowRestrict (jB) δB n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨_,ha⟩ := ChangeAmbient.flatPresentation_mk (zS) ((pB) ≫ s) rfl (vistoliStripDim s A B)
      (vistoliStrip_pure s A (pB)) n (n+1) rfl a
    let b := openGradedRestrict (jB) δB n a
    obtain ⟨_,hb⟩ := ChangeAmbient.flatPresentation_mk (uB) ((jB) ≫ (pB) ≫ s)
      (ofField_onOpen (jB) _) (vistoliTorusRightDim s A B) (vistoliStrip_pure s A (q)) n (n+1) rfl b
    unfold vistoliStripPull vistoliStripOpenPull
    rw [ha]
    change _ = ChangeAmbient.flatPresentation _ _ _ _ _ _ _ _ (QuotientAddGroup.mk b)
    rw [hb]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε (n+1)))
    apply Subtype.ext
    exact fiberPullCycle_restrict_square (rightSquare (p) (pB) (jB)) a.val

theorem vistoliTwoTori_mk (n : ℤ) (a : degreeCycles (.ofField s) n) :
    ∃ h, vistoliPullToTwoTori s A B n (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (⟨fiberPullCycle (uA) (fiberPullCycle (π) a.val),h⟩ : degreeCycles ε (n+1+1)) := by
  unfold vistoliPullToTwoTori
  simp only [AddMonoidHom.comp_apply,fieldFlatChowPull_mk]
  let v := fiberPullCycle (uA) (fiberPullCycle (π) a.val)
  have h : v ∈ degreeCycles (.ofField ((jU) ≫ (w))) (n+1+1) :=
    (fiberPullGradedCompatible (uA) _ _ (vistoliBiPuncture_over s A B).symm (vistoliPuncture_pure s A B) _ _ rfl
      (fiberPullGradedCompatible (π) s _ (by rw [←Category.assoc,productInclusion_toOriginal]) (productProjection_pureOne k s) _ _ rfl a)).property
  have h' : v ∈ degreeCycles ε (n+1+1) := (ofField_onOpen (jU) (w)).symm ▸ h
  exact ⟨h',specializationChowRegrade_mk _ _ v h h'⟩

theorem vistoliTwoTori_viaRight (n : ℤ) (x : ChowGroup (.ofField s) n) :
    vistoliStripOpenPull s A B (n+1) (pullToPunctured s B n x) = vistoliPullToTwoTori s A B n x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    obtain ⟨h,v⟩ := pullToPunctured_mk_fiberCycle s B n a
    obtain ⟨_,v'⟩ := ChangeAmbient.flatPresentation_mk (uB) ((jB) ≫ (pB) ≫ s)
      (ofField_onOpen (jB) _) (vistoliTorusRightDim s A B) (vistoliStrip_pure s A (q)) (n+1) (n+1+1) rfl ⟨_,h⟩
    obtain ⟨_,hx⟩ := vistoliTwoTori_mk s A B n a
    unfold vistoliStripOpenPull
    rw [v,v',hx]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ε (n+1+1)))
    apply Subtype.ext
    exact (fiberPullCycle_comp_of_square (uA) (π) (uB) (π) (vistoliTorusProjections_agree s A B) a.val).symm

theorem vistoliStripLift_isTotalLift (n : ℤ) (x : ChowGroup (.ofField s) n) (y : ChowGroup δB (n+1))
    (hy : openChowRestrict (jB) δB (n+1) y = pullToPunctured s B n x)
    (z : ChowGroup Δ (n+1+1)) (hz : openChowRestrict (jS) Δ _ z = vistoliStripPull s A B (n+1) y) :
    openChowRestrict (jU) Δ _ z = vistoliPullToTwoTori s A B n x := by
  rw [←vistoliBiPuncture_viaStrip,hz,vistoliStripOpenPull_restrict,hy,vistoliTwoTori_viaRight]

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
