module

public import Mathlib.MeasureTheory.Group.Integral
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar

/-! # Root Haar -/

@[expose] public section

open Set MeasurableSpace MeasureTheory MeasureTheory.Measure
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Arith.Thesis

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)

theorem additiveHaar_inv_module_inv (f : Fv → ℂ) :
    (∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x⁻¹ ∂unitAdditiveHaar v) =
      ∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x ∂unitAdditiveHaar v := by
  rw [unitAdditiveHaar,integral_smul_measure,integral_smul_measure,
    ← ((Place.fin v).densityDmul_transfer_comp (fun x => f x⁻¹)).2,
    ← ((Place.fin v).densityDmul_transfer_comp f).2]
  congr 1
  simpa only [Units.val_inv_eq_inv_val] using
    (integral_inv_eq_self (fun x : Fvˣ => f x.val) (Place.fin v).densityDmul)

private theorem character_translate_indicator (χ : Multiplicative Fv →* ℂˣ)
    (S : AddSubgroup Fv) {a : Fv} (ha : a ∈ S) (x : Fv) :
    (S : Set Fv).indicator (fun y => ((χ (Multiplicative.ofAdd y) : ℂˣ) : ℂ)) (a+x) =
    (χ (Multiplicative.ofAdd a) : ℂ) *
      (S : Set Fv).indicator (fun y => ((χ (Multiplicative.ofAdd y) : ℂˣ) : ℂ)) x := by
  have he : a + x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      simpa [add_assoc] using S.add_mem (S.neg_mem ha) hx
    · exact S.add_mem ha
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx]
    change (χ (Multiplicative.ofAdd a * Multiplicative.ofAdd x) : ℂ) = _
    rw [map_mul,Units.val_mul]
  · rw [Set.indicator_of_notMem (fun h => hx (he.mp h)),Set.indicator_of_notMem hx,mul_zero]

theorem additiveHaar_character_integral_eq_zero (χ : Multiplicative Fv →* ℂˣ)
    (S : AddSubgroup Fv) (hS : MeasurableSet (S : Set Fv))
    {a : Fv} (ha : a ∈ S) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) :
    (∫ x in (S : Set Fv), (χ (Multiplicative.ofAdd x) : ℂ) ∂unitAdditiveHaar v) = 0 := by
  let g : Fv → ℂ := (S : Set Fv).indicator (fun y => (χ (Multiplicative.ofAdd y) : ℂ))
  let r : ℂ := (χ (Multiplicative.ofAdd a) : ℂ)
  have hI : (∫ x, g x ∂unitAdditiveHaar v) = r * ∫ x, g x ∂unitAdditiveHaar v := calc
    _ = ∫ x, g (a+x) ∂unitAdditiveHaar v := (integral_add_left_eq_self g a).symm
    _ = ∫ x, r * g x ∂unitAdditiveHaar v := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (character_translate_indicator v χ S ha)
    _ = _ := integral_const_mul _ _
  have hz : (∫ x, g x ∂unitAdditiveHaar v) = 0 := by
    by_contra hn
    apply hχ
    apply Units.ext
    change r = 1
    exact mul_right_cancel₀ hn (by simpa only [one_mul] using hI.symm)
  rw [← integral_indicator hS]
  exact hz

end Spherical
