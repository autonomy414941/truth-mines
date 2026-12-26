/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.SpectralObjectIntervals
public import Mathlib.CategoryTheory.Subobject.Lattice

/-! The abutment filtration and its graded quotients for a native
spectral object. Verdier, *Des catégories dérivées des catégories
abéliennes*, II §4.4. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v

variable {C : Type u} [Category.{v, u} C] [Abelian C] (Y : Abelian.SpectralObject C EInt)

set_option backward.isDefEq.respectTransparency false

/-- The genuine spectral-object abutment Hⁿ(-∞,+∞). -/
abbrev spectralAbutment (n : ℤ) : C := spectralInterval Y n ⊥ ⊤ bot_le

/-- The map whose image is the increasing filtration on the abutment. -/
abbrev spectralFiltrationMap (n : ℤ) (p : EInt) :
    spectralInterval Y n ⊥ p bot_le ⟶ spectralAbutment Y n :=
  spectralIntervalMap Y n bot_le bot_le le_rfl le_top

/-- The filtration object at index p: the image of the actual map
Hⁿ(-∞,p) → Hⁿ(-∞,+∞). -/
abbrev spectralFiltrationObject (n : ℤ) (p : EInt) : C :=
  image (spectralFiltrationMap Y n p)

/-- The comparison is induced by the image universal property. -/
def spectralFiltrationInclusion (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    spectralFiltrationObject Y n p ⟶ spectralFiltrationObject Y n q :=
  image.lift
    { I := spectralFiltrationObject Y n q
      m := image.ι _
      e := spectralIntervalMap Y n bot_le bot_le le_rfl hpq ≫
        factorThruImage (spectralFiltrationMap Y n q)
      fac := by
        rw [Category.assoc, image.fac]
        exact spectralIntervalMap_comp Y n bot_le bot_le bot_le le_rfl hpq le_rfl le_top }

@[reassoc, simp]
theorem spectralFiltrationInclusion_ι (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    spectralFiltrationInclusion Y n hpq ≫ image.ι (spectralFiltrationMap Y n q) =
      image.ι (spectralFiltrationMap Y n p) :=
  image.lift_fac _

instance spectralFiltrationInclusion_mono (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    Mono (spectralFiltrationInclusion Y n hpq) := image.lift_mono _

@[reassoc, simp]
theorem spectralFiltrationInclusion_factor (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    factorThruImage (spectralFiltrationMap Y n p) ≫ spectralFiltrationInclusion Y n hpq =
    spectralIntervalMap Y n bot_le bot_le le_rfl hpq ≫
      factorThruImage (spectralFiltrationMap Y n q) := image.fac_lift _

/-- The actual increasing filtration on the abutment, as subobjects. -/
def spectralAbutmentFiltration (n : ℤ) : EInt →o Subobject (spectralAbutment Y n) where
  toFun p := Subobject.mk (image.ι (spectralFiltrationMap Y n p))
  monotone' _ _ hpq := Subobject.mk_le_mk_of_comm
    (spectralFiltrationInclusion Y n hpq) (spectralFiltrationInclusion_ι Y n hpq)

theorem spectralAbutmentFiltration_eq_bot (n : ℤ) (p : EInt)
    (hz : IsZero (spectralInterval Y n ⊥ p bot_le)) :
    spectralAbutmentFiltration Y n p = ⊥ := by
  change Subobject.mk (image.ι (spectralFiltrationMap Y n p)) = ⊥
  rw [Subobject.mk_eq_bot_iff_zero]
  apply (cancel_epi (factorThruImage (spectralFiltrationMap Y n p))).1
  rw [image.fac, comp_zero]
  exact hz.eq_of_src _ _

theorem spectralAbutmentFiltration_eq_top (n : ℤ) (p : EInt)
    (hz : IsZero (spectralInterval Y n p ⊤ le_top)) :
    spectralAbutmentFiltration Y n p = ⊤ := by
  let _ : Epi (spectralFiltrationMap Y n p) := by
    change Epi (spectralIntervalMap Y n (bot_le : (⊥ : EInt) ≤ p)
      (bot_le : (⊥ : EInt) ≤ ⊤) le_rfl le_top)
    rw [spectralIntervalMap_right Y n (bot_le : (⊥ : EInt) ≤ p) (le_top : p ≤ ⊤)]
    exact (Y.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ p)) (homOfLE (le_top : p ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _) n).epi_f (hz.eq_of_tgt _ _)
  let _ : Epi (image.ι (spectralFiltrationMap Y n p)) := epi_image_of_epi _
  let _ : IsIso (image.ι (spectralFiltrationMap Y n p)) := isIso_of_mono_of_epi _
  change Subobject.mk (image.ι (spectralFiltrationMap Y n p)) = ⊤
  exact Subobject.mk_eq_top_of_isIso _

/-- The abutment is projected to the interval Hⁿ(p,+∞). -/
abbrev spectralAbutmentProjection (n : ℤ) (p : EInt) :
    spectralAbutment Y n ⟶ spectralInterval Y n p ⊤ le_top :=
  spectralIntervalMap Y n bot_le le_top bot_le le_rfl

/-- The map from Hⁿ(-∞,q) to Hⁿ(p,+∞) describing the limiting
spectral term Eⁿ(-∞,p,q,+∞). -/
abbrev spectralGradedMap (n : ℤ) (p q : EInt) :
    spectralInterval Y n ⊥ q bot_le ⟶ spectralInterval Y n p ⊤ le_top :=
  spectralIntervalMap Y n bot_le le_top bot_le le_top

theorem spectralFiltrationMap_projection (n : ℤ) (p q : EInt) :
    spectralFiltrationMap Y n q ≫ spectralAbutmentProjection Y n p =
      spectralGradedMap Y n p q :=
  spectralIntervalMap_comp Y n bot_le bot_le le_top le_rfl le_top bot_le le_rfl

/-- The square defining the actual quotient image comparison. -/
def spectralFiltrationQuotientSquare (n : ℤ) (p q : EInt) :
    Arrow.mk (spectralFiltrationMap Y n q) ⟶ Arrow.mk (spectralGradedMap Y n p q) :=
  Arrow.homMk' (𝟙 _) (spectralAbutmentProjection Y n p) (by
    simpa only [Category.id_comp] using (spectralFiltrationMap_projection Y n p q).symm)

/-- Projection of the q-filtration object onto the image describing its
quotient by the p-filtration object. -/
def spectralFiltrationQuotientMap (n : ℤ) (p q : EInt) :
    spectralFiltrationObject Y n q ⟶ image (spectralGradedMap Y n p q) :=
  image.map (spectralFiltrationQuotientSquare Y n p q)

@[reassoc, simp]
theorem spectralFiltrationQuotientMap_ι (n : ℤ) (p q : EInt) :
    spectralFiltrationQuotientMap Y n p q ≫ image.ι (spectralGradedMap Y n p q) =
      image.ι (spectralFiltrationMap Y n q) ≫ spectralAbutmentProjection Y n p :=
  image.map_ι _

@[reassoc, simp]
theorem spectralFiltrationQuotientMap_factor (n : ℤ) (p q : EInt) :
    factorThruImage (spectralFiltrationMap Y n q) ≫ spectralFiltrationQuotientMap Y n p q =
      factorThruImage (spectralGradedMap Y n p q) := by
  exact (image.factor_map (spectralFiltrationQuotientSquare Y n p q)).trans (Category.id_comp _)

instance spectralFiltrationQuotientMap_epi (n : ℤ) (p q : EInt) :
    Epi (spectralFiltrationQuotientMap Y n p q) :=
  epi_of_epi_fac (spectralFiltrationQuotientMap_factor Y n p q)

/-- The successive-filtration comparison and projection give this
short complex. Its exactness identifies the graded object. -/
def spectralFiltrationQuotientComplex (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    ShortComplex C :=
  ShortComplex.mk (spectralFiltrationInclusion Y n hpq)
    (spectralFiltrationQuotientMap Y n p q) (by
      apply (cancel_mono (image.ι (spectralGradedMap Y n p q))).1
      rw [Category.assoc, spectralFiltrationQuotientMap_ι,
        spectralFiltrationInclusion_ι_assoc, zero_comp]
      apply (cancel_epi (factorThruImage (spectralFiltrationMap Y n p))).1
      rw [image.fac_assoc, comp_zero]
      change spectralIntervalMap Y n (bot_le : (⊥ : EInt) ≤ p)
          (bot_le : (⊥ : EInt) ≤ ⊤) le_rfl le_top ≫
        spectralIntervalMap Y n (bot_le : (⊥ : EInt) ≤ ⊤)
          (le_top : p ≤ ⊤) bot_le le_rfl = 0
      rw [spectralIntervalMap_right Y n (bot_le : (⊥ : EInt) ≤ p) (le_top : p ≤ ⊤),
        spectralIntervalMap_left Y n (bot_le : (⊥ : EInt) ≤ p) (le_top : p ≤ ⊤)]
      exact Y.zero₂ _ _ _ (Subsingleton.elim _ _) n)

theorem spectralFiltrationQuotientComplex_exact (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    (spectralFiltrationQuotientComplex Y n hpq).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  have hx' :
      (x ≫ image.ι (spectralFiltrationMap Y n q)) ≫ spectralAbutmentProjection Y n p = 0 := by
    have hz : x ≫ spectralFiltrationQuotientMap Y n p q = 0 := hx
    rw [Category.assoc, ← spectralFiltrationQuotientMap_ι, ← Category.assoc, hz, zero_comp]
  obtain ⟨T', e, he, y, hy⟩ :=
    (Y.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ p))
      (homOfLE (le_top : p ≤ ⊤)) (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))
      (Subsingleton.elim _ _) n).exact_up_to_refinements
      (x ≫ image.ι (spectralFiltrationMap Y n q)) (by
        change (x ≫ image.ι (spectralFiltrationMap Y n q)) ≫
          (Y.H n).map (twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : EInt) ≤ p))
            (homOfLE (le_top : p ≤ ⊤)) (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))
            (Subsingleton.elim _ _)) = 0
        rw [← spectralIntervalMap_left Y n (bot_le : (⊥ : EInt) ≤ p) (le_top : p ≤ ⊤)]
        exact hx')
  refine ⟨T', e, he, y ≫ factorThruImage (spectralFiltrationMap Y n p), ?_⟩
  apply (cancel_mono (image.ι (spectralFiltrationMap Y n q))).1
  change (e ≫ x) ≫ image.ι (spectralFiltrationMap Y n q) =
    ((y ≫ factorThruImage (spectralFiltrationMap Y n p)) ≫
      spectralFiltrationInclusion Y n hpq) ≫ image.ι (spectralFiltrationMap Y n q)
  simp only [Category.assoc, spectralFiltrationInclusion_factor_assoc, image.fac, spectralIntervalMap_comp]
  change e ≫ (x ≫ image.ι (spectralFiltrationMap Y n q)) =
    y ≫ (Y.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ p))
      (homOfLE (le_top : p ≤ ⊤)) (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))
      (Subsingleton.elim _ _)) at hy
  rw [← spectralIntervalMap_right Y n (bot_le : (⊥ : EInt) ≤ p) (le_top : p ≤ ⊤)] at hy
  exact hy

/-- The quotient of actual filtration image objects F_q/F_p
identifies with the actual limiting spectral term. -/
def spectralFiltrationGradedIso (n : ℤ) {p q : EInt} (hpq : p ≤ q) :
    spectralIntervalPage Y n (bot_le : (⊥ : EInt) ≤ p) hpq le_top ≅
      cokernel (spectralFiltrationInclusion Y n hpq) := by
  let S := spectralFiltrationQuotientComplex Y n hpq
  letI : Epi S.g := spectralFiltrationQuotientMap_epi Y n p q
  exact spectralIntervalPageImageIso Y n bot_le hpq le_top ≪≫
    (spectralFiltrationQuotientComplex_exact Y n hpq).gIsCokernel.coconePointUniqueUpToIso
      (colimit.isColimit (parallelPair S.f (0 : S.X₁ ⟶ S.X₂)))

end TruthMines.Core.CategoryTheory
