module
public import TruthMines.Results.WilsonAdjointEdge.LocalChange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform comparison of Wilson and product Haar laws on any link cylinder. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Gibbs

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def mask (s : Finset (Link4D L)) (V : GaugeConfig 2 L) : GaugeConfig 2 L :=
  fun e => if e ∈ s then V e else 1

def Uses (s : Finset (Link4D L)) (A : Set (GaugeConfig 2 L)) :=
  ∀ U V, (∀ e ∈ s, U e = V e) → (U ∈ A ↔ V ∈ A)

omit [∀ i, NeZero (L i)] in
theorem mask_cont (s : Finset (Link4D L)) : Continuous (mask s) := by
  apply continuous_pi
  intro e
  by_cases h : e ∈ s
  · simpa [mask,h] using (continuous_apply e : Continuous fun V : GaugeConfig 2 L => V e)
  · simp [mask,h, continuous_const]

omit [∀ i, NeZero (L i)] in
theorem mask_out (s : Finset (Link4D L)) (U V : GaugeConfig 2 L) (e : Link4D L) (he : e ∉ s) :
    (mask s V * U) e = U e := by simp [mask, he]

theorem density_meas (β : ℝ) : Measurable (wilsonDensityENN 2 L β) :=
  (ENNReal.continuous_ofReal.comp ((continuous_boltzmannWeight β).div_const _)).measurable

def cost (B : ℝ) (s : Finset (Link4D L)) :=
  ENNReal.ofReal (Real.exp (12 * B * s.card))

theorem translate (s : Finset (Link4D L)) {β B : ℝ} (hb : β ∈ Icc 0 B)
    {A : Set (GaugeConfig 2 L)} (ha : MeasurableSet A) (V : GaugeConfig 2 L) :
    wilsonMeasure 2 L β A ≤
        cost B s * wilsonMeasure 2 L β ((fun U => mask s V * U) ⁻¹' A) ∧
    wilsonMeasure 2 L β ((fun U => mask s V * U) ⁻¹' A) ≤
        cost B s * wilsonMeasure 2 L β A := by
  let g := fun U => mask s V * U
  have hg : MeasurePreserving g (configHaar 2 L) (configHaar 2 L) :=
    measurePreserving_mul_left _ _
  have h := (measurePreserving_withDensity_pullback hg (density_meas β)).measure_preimage
    ha.nullMeasurableSet
  have h1 : wilsonMeasure 2 L β A =
      ∫⁻ U in g ⁻¹' A, wilsonDensityENN 2 L β (g U) ∂configHaar 2 L := by
    rw [withDensity_apply _ (hg.measurable ha)] at h
    exact h.symm
  have h2 : wilsonMeasure 2 L β (g ⁻¹' A) =
      ∫⁻ U in g ⁻¹' A, wilsonDensityENN 2 L β U ∂configHaar 2 L :=
    withDensity_apply _ (hg.measurable ha)
  have hc : cost B s ≠ ⊤ := ENNReal.ofReal_ne_top
  change wilsonMeasure 2 L β A ≤ cost B s * wilsonMeasure 2 L β (g ⁻¹' A) ∧
    wilsonMeasure 2 L β (g ⁻¹' A) ≤ cost B s * wilsonMeasure 2 L β A
  rw [h1,h2,← lintegral_const_mul' _ _ hc,← lintegral_const_mul' _ _ hc]
  exact ⟨lintegral_mono fun U => density_diff (mask_out s U V) hb,
    lintegral_mono fun U => density_diff (s := s) (fun e he => (mask_out s U V e he).symm) hb⟩

theorem mask_average {s : Finset (Link4D L)} {A : Set (GaugeConfig 2 L)}
    (ha : MeasurableSet A) (hs : Uses s A) (β : ℝ) :
    (∫⁻ V, wilsonMeasure 2 L β ((fun U => mask s V * U) ⁻¹' A) ∂configHaar 2 L) =
      configHaar 2 L A := by
  let D := {p : GaugeConfig 2 L × GaugeConfig 2 L | mask s p.1 * p.2 ∈ A}
  have hd : MeasurableSet D :=
    ha.preimage (((mask_cont s).comp continuous_fst).mul continuous_snd).measurable
  have h := (Measure.prod_apply (μ := configHaar 2 L) (ν := wilsonMeasure 2 L β) hd
    ).symm.trans (Measure.prod_apply_symm hd)
  have he (U : GaugeConfig 2 L) : configHaar 2 L ((fun V => (V,U)) ⁻¹' D) =
      configHaar 2 L A := by
    rw [← measure_preimage_mul_right (configHaar 2 L) U A]
    congr 1
    ext V
    exact hs _ _ fun e he => by simp [mask, he]
  simp only [he, lintegral_const, measure_univ, mul_one] at h
  exact h

theorem cylinder {s : Finset (Link4D L)} {β B : ℝ} (hb : β ∈ Icc 0 B)
    {A : Set (GaugeConfig 2 L)} (ha : MeasurableSet A) (hs : Uses s A) :
    (wilsonMeasure 2 L β).real A ≤ Real.exp (12*B*s.card) * (configHaar 2 L).real A ∧
    (configHaar 2 L).real A ≤ Real.exp (12*B*s.card) * (wilsonMeasure 2 L β).real A := by
  have hc : cost B s ≠ ⊤ := ENNReal.ofReal_ne_top
  have h (V : GaugeConfig 2 L) := translate s hb ha V
  have h1 := lintegral_mono (μ := configHaar 2 L) fun V => (h V).1
  have h2 := lintegral_mono (μ := configHaar 2 L) fun V => (h V).2
  rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ hc,
    mask_average ha hs] at h1
  rw [lintegral_const, measure_univ, mul_one, mask_average ha hs] at h2
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (measure_ne_top _ _)) h1
  have hr' := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (measure_ne_top _ _)) h2
  simp only [cost, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hr hr'
  exact ⟨hr,hr'⟩

end Gibbs

end
end
end TruthMines.Results.WilsonAdjointEdge
