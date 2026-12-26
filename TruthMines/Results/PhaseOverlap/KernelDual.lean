module

public import TruthMines.Results.PhaseOverlap.Views
public import TruthMines.Results.PhaseOverlap.Dual
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Sharp quadratic duality for families of measures

Disintegrate the density of the unpaid part back into the fibres. The
density is jointly measurable, even if the two kernel laws have atoms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace.CountableOrCountablyGenerated Ω T]
    {κ η ζ : Kernel Ω T} [IsFiniteKernel κ] [IsFiniteKernel η] [IsFiniteKernel ζ]
    {L : Measure Ω} [IsFiniteMeasure L] {U : Measure T} [IsFiniteMeasure U] {B : ℝ≥0∞}

private lemma joint_integral (h : ∀ p, κ p ≤ ζ p) {f : Ω × T → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, κ.rnDeriv ζ z.1 z.2 * f z ∂L ⊗ₘ ζ) = ∫⁻ p, ∫⁻ t, f (p,t) ∂κ p ∂L := by
  have hm := Kernel.measurable_rnDeriv κ ζ
  rw [Measure.lintegral_compProd (f := fun z => κ.rnDeriv ζ z.1 z.2 * f z) (hm.mul hf)]
  apply lintegral_congr
  intro p
  have hm' : Measurable (κ.rnDeriv ζ p) := hm.comp measurable_prodMk_left
  have hf' : Measurable (fun t => f (p,t)) := hf.comp measurable_prodMk_left
  exact ((lintegral_withDensity_eq_lintegral_mul _ hm' hf').symm).trans
    (by rw [density_rep (h p)])

private lemma joint_finite (h : ∀ p, κ p ≤ ζ p) :
    (∫⁻ z, κ.rnDeriv ζ z.1 z.2 ∂L ⊗ₘ ζ) ≠ ∞ := by
  have e := joint_integral (L := L) h (f := fun _ => 1) measurable_const
  simp only [mul_one] at e
  rw [e, ← Measure.lintegral_compProd (μ := L) (κ := κ) (f := fun _ => 1) measurable_const]
  simp [measure_ne_top]

theorem kernel_duality (ht : ∀ f : Ω × T → ℝ≥0∞, Measurable f →
    2 * (∫⁻ p, ∫⁻ t, f (p,t) ∂κ p ∂L) ≤
      2 * (∫⁻ p, ∫⁻ t, f (p,t) ∂η p ∂L) + (∫⁻ p, ∫⁻ t, f (p,t)^2 ∂U ∂L) + B)
    (hB : B < ∞) :
    ∃ H : Ω × T → ℝ≥0∞, Measurable H ∧ (∫⁻ p, ∫⁻ t, H (p,t)^2 ∂U ∂L) ≤ B ∧
      ∀ᵐ p ∂L, κ p = (κ p ⊓ η p) + U.withDensity (fun t => H (p,t)) := by
  let ξ := Kernel.const Ω U
  let ζ := κ + η + ξ
  have hk (p : Ω) : κ p ≤ ζ p := by
    intro s
    change κ p s ≤ κ p s + η p s + U s
    exact le_self_add.trans le_self_add
  have he (p : Ω) : η p ≤ ζ p := by
    intro s
    change η p s ≤ κ p s + η p s + U s
    exact le_add_self.trans le_self_add
  have hx (p : Ω) : ξ p ≤ ζ p := by
    intro s
    change U s ≤ κ p s + η p s + U s
    exact le_add_self
  have hm := Kernel.measurable_rnDeriv κ ζ
  have hn := Kernel.measurable_rnDeriv η ζ
  have hu := Kernel.measurable_rnDeriv ξ ζ
  have h := density_of_tests hm hn hu (joint_finite (L := L) hk)
    (joint_finite he) (joint_finite hx) (B := B) (by
      intro f hf
      rw [joint_integral hk hf, joint_integral he hf,
        joint_integral hx (f := fun z => f z^2) (hf.pow_const _)]
      exact ht f hf) hB
  obtain ⟨H, hH, hc, ha⟩ := h
  rw [joint_integral hx (f := fun z => H z^2) (hH.pow_const _)] at hc
  refine ⟨H, hH, hc, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd ha] with p hp
  have hm' : Measurable (κ.rnDeriv ζ p) := hm.comp measurable_prodMk_left
  have hn' : Measurable (η.rnDeriv ζ p) := hn.comp measurable_prodMk_left
  have hu' : Measurable (ξ.rnDeriv ζ p) := hu.comp measurable_prodMk_left
  have hh : Measurable (fun t => H (p,t)) := hH.comp measurable_prodMk_left
  have hr : κ.rnDeriv ζ p =ᵐ[ζ p] (fun t => min (κ.rnDeriv ζ p t) (η.rnDeriv ζ p t)) +
      ξ.rnDeriv ζ p * (fun t => H (p,t)) := hp
  have e := withDensity_congr_ae hr
  rw [withDensity_add_right _ (hu'.mul hh), withDensity_mul _ hu' hh,
    ← inf_density hm' hn', density_rep (hk p), density_rep (he p), density_rep (hx p)] at e
  exact e

end TruthMines.PhaseOverlap
