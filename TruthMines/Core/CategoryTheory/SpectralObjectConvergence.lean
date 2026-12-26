/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.CategoryTheory.SpectralObjectFiltration

/-! Verdier's stationary convergence criterion for the actual spectral
objects of an arbitrary abelian category. Reference: Verdier,
*Des catégories dérivées des catégories abéliennes*, Astérisque 239
(1996), II §4.4, Theorem 4.4.3. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v

variable {C : Type u} [Category.{v, u} C] [Abelian C] (Y : Abelian.SpectralObject C EInt)

set_option backward.isDefEq.respectTransparency false

/-- Verdier's stationary condition (II Definition 4.4.2) on the native
spectral object: in every degree, intervals sufficiently far on either
side have zero object. -/
class SpectralStationary : Prop where
  bounds (n : ℤ) : ∃ u v : ℤ,
    (∀ a b : EInt, ∀ hab : a ≤ b, (u : EInt) ≤ a → IsZero (spectralInterval Y n a b hab)) ∧
    (∀ a b : EInt, ∀ hab : a ≤ b, b ≤ (v : EInt) → IsZero (spectralInterval Y n a b hab))

variable [SpectralStationary Y]

/-- A right vanishing bound in degree n. -/
def spectralStationaryUpper (n : ℤ) : ℤ :=
  Classical.choose (SpectralStationary.bounds (Y := Y) n)

/-- A left vanishing bound in degree n. -/
def spectralStationaryLower (n : ℤ) : ℤ :=
  Classical.choose (Classical.choose_spec (SpectralStationary.bounds (Y := Y) n))

theorem spectralStationaryUpper_zero (n : ℤ) {a b : EInt} (hab : a ≤ b)
    (h : (spectralStationaryUpper Y n : EInt) ≤ a) : IsZero (spectralInterval Y n a b hab) :=
  (Classical.choose_spec (Classical.choose_spec (SpectralStationary.bounds (Y := Y) n))).1
    a b hab h

theorem spectralStationaryLower_zero (n : ℤ) {a b : EInt} (hab : a ≤ b)
    (h : b ≤ (spectralStationaryLower Y n : EInt)) : IsZero (spectralInterval Y n a b hab) :=
  (Classical.choose_spec (Classical.choose_spec (SpectralStationary.bounds (Y := Y) n))).2
    a b hab h

/-- Verdier 4.4.3(a): the image filtration of the actual abutment is
finite in each degree, with a zero starting term and the whole
abutment as its terminal term. -/
theorem spectralStationaryFiltration_finite (n : ℤ) :
    ∃ l u : ℤ, l ≤ u ∧
      spectralAbutmentFiltration Y n (l : EInt) = ⊥ ∧
      spectralAbutmentFiltration Y n (u : EInt) = ⊤ := by
  let l := spectralStationaryLower Y n
  let u := max l (spectralStationaryUpper Y n)
  refine ⟨l, u, le_max_left .., ?_, ?_⟩
  · exact spectralAbutmentFiltration_eq_bot Y n _ (spectralStationaryLower_zero Y n bot_le le_rfl)
  · apply spectralAbutmentFiltration_eq_top Y n _
    apply spectralStationaryUpper_zero Y n le_top
    exact WithBotTop.coe_le_coe.mpr (le_max_right l (spectralStationaryUpper Y n))

omit [SpectralStationary Y] in
/-- The native first-quadrant assumption implies the general stationary
condition, with explicit bounds 0 and n+1. -/
instance spectralStationary_of_firstQuadrant [Y.IsFirstQuadrant] : SpectralStationary Y where
  bounds n := by
    refine ⟨n+1,0,?_,?_⟩
    · intro a b hab ha
      apply Y.isZero₂_of_isFirstQuadrant a b hab n
      apply lt_of_lt_of_le _ ha
      exact WithBotTop.coe_lt_coe.mpr (lt_add_one n)
    · intro a b hab hb
      exact Y.isZero₁_of_isFirstQuadrant a b hab hb n

omit [SpectralStationary Y] in
theorem spectralInterval_diagonal_zero (n : ℤ) (a : EInt) :
    IsZero (spectralInterval Y n a a le_rfl) :=
  Y.isZero_H_obj_of_isIso (𝟙 a) inferInstance n

/-- The morphism of the two actual three-arrow diagrams, keeping the
middle endpoints fixed. -/
def spectralPageEndpointComparison {a a' b c d d' : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha'b : a' ≤ b) (hcd' : c ≤ d') (ha : a ≤ a') (hd : d ≤ d') :
    mk₃ (homOfLE hab) (homOfLE hbc) (homOfLE hcd) ⟶
      mk₃ (homOfLE ha'b) (homOfLE hbc) (homOfLE hcd') :=
  homMk₃ (homOfLE ha) (𝟙 _) (𝟙 _) (homOfLE hd)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The native map of the spectral terms induced by changing their
outer endpoints. -/
def spectralPageEndpointMap (n : ℤ) {a a' b c d d' : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha'b : a' ≤ b) (hcd' : c ≤ d') (ha : a ≤ a') (hd : d ≤ d') :
    spectralIntervalPage Y n hab hbc hcd ⟶ spectralIntervalPage Y n ha'b hbc hcd' :=
  Y.map (homOfLE hab) (homOfLE hbc) (homOfLE hcd) (homOfLE ha'b) (homOfLE hbc) (homOfLE hcd')
    (spectralPageEndpointComparison hab hbc hcd ha'b hcd' ha hd) (n-1) n (n+1)

omit [SpectralStationary Y] in
@[reassoc]
theorem spectralPageEndpointMap_comp (n : ℤ) {a a' a'' b c d d' d'' : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha'b : a' ≤ b) (hcd' : c ≤ d') (ha''b : a'' ≤ b) (hcd'' : c ≤ d'')
    (ha : a ≤ a') (hd : d ≤ d') (ha' : a' ≤ a'') (hd' : d' ≤ d'') :
    spectralPageEndpointMap Y n hab hbc hcd ha'b hcd' ha hd ≫
      spectralPageEndpointMap Y n ha'b hbc hcd' ha''b hcd'' ha' hd' =
    spectralPageEndpointMap Y n hab hbc hcd ha''b hcd'' (ha.trans ha') (hd.trans hd') := by
  unfold spectralPageEndpointMap
  rw [← Y.map_comp _ _ _ _ _ _ _ _ _ _ _ (n-1) n (n+1)]
  congr 1

omit [SpectralStationary Y] in
/-- The exact endpoint criterion for an isomorphism of the actual
spectral terms: the left-endpoint change is monic on the outgoing
term, the right-endpoint change epic on the incoming term. -/
theorem spectralPageEndpointMap_isIso (n : ℤ) {a a' b c d d' : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha'b : a' ≤ b) (hcd' : c ≤ d') (ha : a ≤ a') (hd : d ≤ d')
    (hleft : IsZero (spectralInterval Y (n+1) a a' ha))
    (hright : IsZero (spectralInterval Y (n-1) d d' hd)) :
    IsIso (spectralPageEndpointMap Y n hab hbc hcd ha'b hcd' ha hd) := by
  let φ := Y.shortComplexMap (homOfLE hab) (homOfLE hbc) (homOfLE hcd)
    (homOfLE ha'b) (homOfLE hbc) (homOfLE hcd')
    (spectralPageEndpointComparison hab hbc hcd ha'b hcd' ha hd) (n-1) n (n+1)
  have h₁ : φ.τ₁ = spectralIntervalMap Y (n-1) hcd hcd' le_rfl hd := by
    dsimp [φ, spectralPageEndpointComparison, spectralIntervalMap]
    congr 1
  have h₂ : φ.τ₂ = 𝟙 (spectralInterval Y n b c hbc) := by
    calc
      _ = spectralIntervalMap Y n hbc hbc le_rfl le_rfl := by
        dsimp [φ, spectralPageEndpointComparison, spectralIntervalMap]
        congr 1
      _ = _ := spectralIntervalMap_id Y n hbc
  have h₃ : φ.τ₃ = spectralIntervalMap Y (n+1) hab ha'b ha le_rfl := by
    dsimp [φ, spectralPageEndpointComparison, spectralIntervalMap]
    congr 1
  let _ : Epi φ.τ₁ := by
    rw [h₁]
    exact spectralIntervalMap_right_epi Y (n-1) hcd hd hright
  let _ : IsIso φ.τ₂ := by
    rw [h₂]
    exact (Iso.refl (spectralInterval Y n b c hbc)).isIso_hom
  let _ : Mono φ.τ₃ := by
    rw [h₃]
    exact spectralIntervalMap_left_mono Y (n+1) ha ha'b hleft
  change IsIso (ShortComplex.homologyMap φ)
  infer_instance

/-- A canonical isomorphism from a term whose outer endpoints have
reached the vanishing regions to the term at the two infinite
endpoints. Both comparison arrows are maps of the native spectral
objects. -/
def spectralPageLimitIso (n : ℤ) {a b c d : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hleft : IsZero (spectralInterval Y (n+1) ⊥ a bot_le))
    (hright : IsZero (spectralInterval Y (n-1) d ⊤ le_top)) :
    spectralIntervalPage Y n hab hbc hcd ≅
      spectralIntervalPage Y n bot_le hbc le_top := by
  let f := spectralPageEndpointMap Y n (bot_le : (⊥ : EInt) ≤ b) hbc hcd hab hcd bot_le le_rfl
  let g := spectralPageEndpointMap Y n (bot_le : (⊥ : EInt) ≤ b) hbc hcd bot_le le_top le_rfl le_top
  letI : IsIso f := spectralPageEndpointMap_isIso Y n bot_le hbc hcd hab hcd bot_le le_rfl
    hleft (spectralInterval_diagonal_zero Y (n-1) d)
  letI : IsIso g := spectralPageEndpointMap_isIso Y n bot_le hbc hcd bot_le le_top le_rfl le_top
    (spectralInterval_diagonal_zero Y (n+1) ⊥) hright
  exact (asIso f).symm ≪≫ asIso g

omit [SpectralStationary Y] in
/-- The limiting identification takes the canonical map from the common
left endpoint to the canonical map to the common right endpoint. -/
@[reassoc]
theorem spectralPageEndpointMap_limitIso_hom (n : ℤ) {a b c d : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hleft : IsZero (spectralInterval Y (n+1) ⊥ a bot_le))
    (hright : IsZero (spectralInterval Y (n-1) d ⊤ le_top)) :
    spectralPageEndpointMap Y n bot_le hbc hcd hab hcd bot_le le_rfl ≫
      (spectralPageLimitIso Y n hab hbc hcd hleft hright).hom =
    spectralPageEndpointMap Y n (bot_le : (⊥ : EInt) ≤ b) hbc hcd bot_le le_top
      le_rfl le_top := by
  simp only [spectralPageLimitIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
    IsIso.hom_inv_id_assoc]

omit [SpectralStationary Y] in
/-- The canonical limiting isomorphisms are coherent with actual
spectral-object comparison maps, not just abstract object isomorphisms. -/
@[reassoc]
theorem spectralPageLimitIso_natural (n : ℤ) {a a' b c d d' : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha'b : a' ≤ b) (hcd' : c ≤ d') (ha : a ≤ a') (hd : d ≤ d')
    (hl : IsZero (spectralInterval Y (n+1) ⊥ a bot_le))
    (hu : IsZero (spectralInterval Y (n-1) d ⊤ le_top))
    (hl' : IsZero (spectralInterval Y (n+1) ⊥ a' bot_le))
    (hu' : IsZero (spectralInterval Y (n-1) d' ⊤ le_top)) :
    spectralPageEndpointMap Y n hab hbc hcd ha'b hcd' ha hd ≫
      (spectralPageLimitIso Y n ha'b hbc hcd' hl' hu').hom =
      (spectralPageLimitIso Y n hab hbc hcd hl hu).hom := by
  let f := spectralPageEndpointMap Y n bot_le hbc hcd hab hcd bot_le le_rfl
  let _ : IsIso f := spectralPageEndpointMap_isIso Y n bot_le hbc hcd hab hcd
    bot_le le_rfl hl (spectralInterval_diagonal_zero Y (n-1) d)
  apply (cancel_epi f).1
  dsimp only [f]
  rw [spectralPageEndpointMap_limitIso_hom,
    ← Category.assoc, spectralPageEndpointMap_comp]
  rw [← spectralPageEndpointMap_comp Y n bot_le hbc hcd bot_le hcd' ha'b hcd'
    le_rfl hd bot_le le_rfl, Category.assoc, spectralPageEndpointMap_limitIso_hom,
    spectralPageEndpointMap_comp]

/-- Verdier 4.4.3(c), with the canonical limiting term and its
identification with the actual image-filtration graded quotient.
The bounds use the two adjacent cohomological degrees. -/
def spectralStationaryPageGradedIso (n : ℤ) {a b c d : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (ha : a ≤ (spectralStationaryLower Y (n+1) : EInt))
    (hd : (spectralStationaryUpper Y (n-1) : EInt) ≤ d) :
    spectralIntervalPage Y n hab hbc hcd ≅
      cokernel (spectralFiltrationInclusion Y n hbc) :=
  spectralPageLimitIso Y n hab hbc hcd
    (spectralStationaryLower_zero Y (n+1) bot_le ha)
    (spectralStationaryUpper_zero Y (n-1) le_top hd) ≪≫
    spectralFiltrationGradedIso Y n hbc

end TruthMines.Core.CategoryTheory
