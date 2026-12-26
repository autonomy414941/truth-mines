/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-! Interval maps and the image description of the actual spectral terms.
This is the categorical mechanism used in the stationary convergence
theorem of Verdier, *Des catégories dérivées des catégories abéliennes*,
II §4.3–4.4. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian CategoryTheory.Abelian.SpectralObject

namespace TruthMines.Core.CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] (Y : SpectralObject C EInt)

set_option backward.isDefEq.respectTransparency false

/-- The actual interval object Hⁿ(a,b) of the native spectral object. -/
abbrev spectralInterval (n : ℤ) (a b : EInt) (hab : a ≤ b) : C :=
  (Y.H n).obj (mk₁ (homOfLE hab))

/-- Functorial interval map of the native spectral object, with each
endpoint increasing. -/
def spectralIntervalMap (n : ℤ) {a b c d : EInt} (hab : a ≤ b) (hcd : c ≤ d)
    (hac : a ≤ c) (hbd : b ≤ d) :
    spectralInterval Y n a b hab ⟶ spectralInterval Y n c d hcd :=
  (Y.H n).map (homMk₁ (homOfLE hac) (homOfLE hbd) (Subsingleton.elim _ _))

@[simp]
theorem spectralIntervalMap_id (n : ℤ) {a b : EInt} (hab : a ≤ b) :
    spectralIntervalMap Y n hab hab le_rfl le_rfl = 𝟙 _ := by
  calc
    _ = (Y.H n).map (𝟙 (mk₁ (homOfLE hab))) := by
      unfold spectralIntervalMap
      congr 1
    _ = _ := (Y.H n).map_id _

@[reassoc]
theorem spectralIntervalMap_comp (n : ℤ) {a b c d e f : EInt}
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (hac : a ≤ c) (hbd : b ≤ d) (hce : c ≤ e) (hdf : d ≤ f) :
    spectralIntervalMap Y n hab hcd hac hbd ≫
      spectralIntervalMap Y n hcd hef hce hdf =
    spectralIntervalMap Y n hab hef (hac.trans hce) (hbd.trans hdf) := by
  rw [spectralIntervalMap, spectralIntervalMap, spectralIntervalMap, ← Functor.map_comp]
  congr 1

/-- Increasing just the right endpoint is the first map of the
spectral object's exact sequence for three endpoints. -/
theorem spectralIntervalMap_right (n : ℤ) {a b c : EInt} (hab : a ≤ b) (hbc : b ≤ c) :
    spectralIntervalMap Y n hab (hab.trans hbc) le_rfl hbc =
    (Y.H n).map (twoδ₂Toδ₁ (homOfLE hab) (homOfLE hbc)
      (homOfLE (hab.trans hbc)) (Subsingleton.elim _ _)) := by
  rw [spectralIntervalMap]
  congr 1

/-- Increasing just the left endpoint is the second map of the
spectral object's exact sequence for three endpoints. -/
theorem spectralIntervalMap_left (n : ℤ) {a b c : EInt} (hab : a ≤ b) (hbc : b ≤ c) :
    spectralIntervalMap Y n (hab.trans hbc) hbc hab le_rfl =
    (Y.H n).map (twoδ₁Toδ₀ (homOfLE hab) (homOfLE hbc)
      (homOfLE (hab.trans hbc)) (Subsingleton.elim _ _)) := by
  rw [spectralIntervalMap]
  congr 1

/-- The actual spectral-object exact sequence at three endpoints. -/
def spectralIntervalExactComplex (n : ℤ) {a b c : EInt} (hab : a ≤ b) (hbc : b ≤ c) :
    ShortComplex C :=
  ShortComplex.mk (spectralIntervalMap Y n hab (hab.trans hbc) le_rfl hbc)
    (spectralIntervalMap Y n (hab.trans hbc) hbc hab le_rfl) (by
      rw [spectralIntervalMap_right, spectralIntervalMap_left]
      exact Y.zero₂ _ _ _ (Subsingleton.elim _ _) n)

theorem spectralIntervalExactComplex_exact (n : ℤ) {a b c : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (spectralIntervalExactComplex Y n hab hbc).Exact := by
  let S := Y.sc₂ (homOfLE hab) (homOfLE hbc) (homOfLE (hab.trans hbc))
    (Subsingleton.elim _ _) n
  let e : S ≅ spectralIntervalExactComplex Y n hab hbc :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact spectralIntervalMap_right Y n hab hbc)
      (by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        exact spectralIntervalMap_left Y n hab hbc)
  exact ShortComplex.exact_of_iso e (Y.exact₂ _ _ _ (Subsingleton.elim _ _) n)

theorem spectralIntervalMap_left_mono (n : ℤ) {a b c : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hz : IsZero (spectralInterval Y n a b hab)) :
    Mono (spectralIntervalMap Y n (hab.trans hbc) hbc hab le_rfl) :=
  (spectralIntervalExactComplex_exact Y n hab hbc).mono_g (hz.eq_of_src _ _)

theorem spectralIntervalMap_right_epi (n : ℤ) {a b c : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hz : IsZero (spectralInterval Y n b c hbc)) :
    Epi (spectralIntervalMap Y n hab (hab.trans hbc) le_rfl hbc) :=
  (spectralIntervalExactComplex_exact Y n hab hbc).epi_f (hz.eq_of_tgt _ _)

theorem spectralIntervalMap_left_epi (n : ℤ) {a b c : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hz : IsZero (spectralInterval Y (n+1) a b hab)) :
    Epi (spectralIntervalMap Y n (hab.trans hbc) hbc hab le_rfl) := by
  rw [spectralIntervalMap_left]
  exact (Y.exact₃ (homOfLE hab) (homOfLE hbc) (homOfLE (hab.trans hbc))
    (Subsingleton.elim _ _) n (n+1)).epi_f (hz.eq_of_tgt _ _)

theorem spectralIntervalMap_right_mono (n : ℤ) {a b c : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hz : IsZero (spectralInterval Y (n-1) b c hbc)) :
    Mono (spectralIntervalMap Y n hab (hab.trans hbc) le_rfl hbc) := by
  rw [spectralIntervalMap_right]
  exact (Y.exact₁ (homOfLE hab) (homOfLE hbc) (homOfLE (hab.trans hbc))
    (Subsingleton.elim _ _) (n-1) n).mono_g (hz.eq_of_src _ _)

/-- The actual spectral term at four ordered endpoints, using the
native homology of the two consecutive connecting maps. -/
abbrev spectralIntervalPage (n : ℤ) {a b c d : EInt} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) : C :=
  Y.E (homOfLE hab) (homOfLE hbc) (homOfLE hcd) (n-1) n (n+1)

/-- The spectral term Eⁿ(a,b,c,d) is the image of Hⁿ(a,c) → Hⁿ(b,d).
The two pieces of the factorization are the native lift into cycles
and quotient to E, followed by the inclusion of E into opcycles and
the native descent from opcycles. These are epi and mono respectively. -/
def spectralIntervalPageImageIso (n : ℤ) {a b c d : EInt}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    spectralIntervalPage Y n hab hbc hcd ≅
      image (spectralIntervalMap Y n (hab.trans hbc) (hbc.trans hcd) hab hcd) := by
  let e := Y.toCycles (homOfLE hab) (homOfLE hbc) (homOfLE (hab.trans hbc))
      (Subsingleton.elim _ _) n ≫ Y.πE (homOfLE hab) (homOfLE hbc) (homOfLE hcd)
        (n-1) n (n+1) (by omega) (by omega)
  let m := Y.ιE (homOfLE hab) (homOfLE hbc) (homOfLE hcd)
      (n-1) n (n+1) (by omega) (by omega) ≫
      Y.fromOpcycles (homOfLE hbc) (homOfLE hcd) (homOfLE (hbc.trans hcd))
        (Subsingleton.elim _ _) n
  letI : Epi e := by dsimp [e]; infer_instance
  letI : StrongEpi e := strongEpi_of_epi e
  letI : Mono m := by dsimp [m]; infer_instance
  refine image.isoStrongEpiMono e m ?_
  dsimp only [e, m]
  simp only [Category.assoc, πE_ιE_assoc, toCycles_i_assoc, p_fromOpcycles]
  rw [← spectralIntervalMap_left, ← spectralIntervalMap_right]
  exact spectralIntervalMap_comp Y n (hab.trans hbc) hbc (hbc.trans hcd)
    hab le_rfl le_rfl hcd

end TruthMines.Core.CategoryTheory
