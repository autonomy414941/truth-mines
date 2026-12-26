/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.SymbolShift
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reflection of the two Fourier indices

Derive the action on physical coefficients from the L² identity.
No value of a representative on a prescribed circle is used.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory

variable {U : Type} [MeasurableSpace U] {μ : Measure Label} {ν : Measure U}

private lemma product_frequency (A B L m : ℤ) (z : Torus) :
    frequency (-L) (-m) z * frequency A B z =
      frequency (-(A-L)) (-(B-m)) z⁻¹ := by
  simp only [frequency,Prod.fst_inv,Prod.snd_inv,Circle.coe_inv,inv_zpow,← zpow_neg,
    neg_neg, sub_eq_add_neg,zpow_add₀ z.1.coe_ne_zero,zpow_add₀ z.2.coe_ne_zero]
  ring

private lemma reflect_integral (a : ℂ) (A B L m : ℤ) (F H : Wave ν)
    (h : ∀ᵐ z ∂torusMass, H z = (a * frequency A B z) • F z⁻¹) :
    coefficient H L m = a • coefficient F (A-L) (B-m) := by
  unfold coefficient
  rw [← integral_inv_eq_self
    (fun z => frequency (-(A-L)) (-(B-m)) z • F z) torusMass,← integral_smul]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz,smul_smul,smul_smul,mul_left_comm,product_frequency]

public lemma reflect_channel {D : InducingData} {v w : Table μ ν} (h : HankelStep D v w)
    (hi : ∀ {P : Label → Prop}, (∀ᵐ p ∂μ, P p) → ∀ᵐ p ∂μ, P p⁻¹) (c : Channel) :
    ∃ d : Channel, ∀ᵐ p ∂μ, w c p = symbol D Angular.char p (c.χ,1) • v d p⁻¹ := by
  obtain ⟨F,H,hF,hH,he⟩ := h c.χ
  obtain ⟨A,B,hab⟩ := symbol_mode D c.χ
  refine ⟨⟨A-c.L,B-c.m,c.χ⁻¹⟩,?_⟩
  filter_upwards [he,hH c.L c.m,hi (hF (A-c.L) (B-c.m))] with p hp hh hf
  have hw : w c p = coefficient (H p) c.L c.m := hh
  rw [hw,hf]
  refine reflect_integral _ _ _ _ _ _ _ ?_
  filter_upwards [hp] with z hz
  rw [hz,hab]

end TruthMines.Results.TripleProductFiberObstruction.Chart
