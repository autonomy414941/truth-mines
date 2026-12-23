module

public import Mathlib.MeasureTheory.Group.Integral
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar

/-!
# Module-weighted inversion and oscillatory compact character integration
-/

@[expose] public section

open Set MeasurableSpace MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open scoped ENNReal

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)

private theorem density_integral_eq (f : Fv → ℂ) :
    (∫ x : Fvˣ, f x.val ∂(Place.fin v).densityDmul) =
      ∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x ∂(Place.fin v).dx := by
  let w : Fvˣ → ℝ≥0∞ := fun x => ENNReal.ofReal (((Place.fin v).moduleCharacter x.val)⁻¹)
  have hw : Measurable w := (ENNReal.continuous_ofReal.comp (Place.fin v).continuous_inv_moduleCharacter).measurable
  have hfin : ∀ᵐ x ∂(Place.fin v).unitsDx, w x < ∞ := Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  change (∫ x : Fvˣ, f x.val ∂(Place.fin v).unitsDx.withDensity w) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
  rw [← (Place.fin v).map_unitsDx,(Place.fin v).measurableEmbedding_val.integral_map]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (w x).toReal • f x.val = ((Place.fin v).moduleCharacter x.val)⁻¹ • f x.val
  rw [show (w x).toReal = ((Place.fin v).moduleCharacter x.val)⁻¹ from
    ENNReal.toReal_ofReal (inv_pos.mpr ((Place.fin v).moduleCharacter_pos x)).le]

theorem additiveHaar_inv_module_inv (f : Fv → ℂ) :
    (∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x⁻¹ ∂unitAdditiveHaar v) =
      ∫ x : Fv, ((Place.fin v).moduleCharacter x)⁻¹ • f x ∂unitAdditiveHaar v := by
  rw [unitAdditiveHaar,integral_smul_measure,integral_smul_measure,← density_integral_eq v,
    ← density_integral_eq v]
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

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
