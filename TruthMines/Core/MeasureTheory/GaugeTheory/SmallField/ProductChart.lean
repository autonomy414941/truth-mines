/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite periodic products of the existing `SU(N)` Haar chart

The one-link chart in `SUNLieChartAndHaar` already supplies the actual Haar
density.  This file tensors that identity without an independent chart or
any assumption of independence for the interacting Wilson weight.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Finset Set
open scoped ENNReal BigOperators

private theorem pi_withDensity_nonneg {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (j : X → ℝ)
    (hj : ∀ x, 0 ≤ j x) (hi : Integrable j μ) :
    Measure.pi (fun _ : ι => μ.withDensity (fun x => ENNReal.ofReal (j x))) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, j (x i))) := by
  classical
  let : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (j x))) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), Measure.restrict_pi_pi]
  have hsI (i : ι) : Integrable j (μ.restrict (s i)) := hi.integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i : ι => hsI i))
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hj (x i))]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun i _ => by
      rw [withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal
        (hsI i) (Filter.Eventually.of_forall hj)]
  · intro i _
    exact integral_nonneg hj

theorem chart_product_image {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [SigmaFinite μ]
    (ν : Measure Y) [SigmaFinite ν] (Ψ : X → Y) (hΨ : Measurable Ψ)
    (j : X → ℝ) (hj : ∀ x, 0 ≤ j x) (hi : Integrable j μ)
    (hmap : (μ.withDensity (fun x => ENNReal.ofReal (j x))).map Ψ = ν) :
    ((Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, j (x i)))).map
        (fun x i => Ψ (x i)) = Measure.pi (fun _ : ι => ν) := by
  rw [← pi_withDensity_nonneg μ j hj hi]
  have hs : SigmaFinite ((μ.withDensity (fun x => ENNReal.ofReal (j x))).map Ψ) := by
    rw [hmap]
    infer_instance
  rw [Measure.pi_map_pi (hμ := fun _ => hs) (fun _ => hΨ.aemeasurable), hmap]

theorem one_link_chart_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (Ψ : X → Y) (hΨ : Measurable Ψ)
    (j J : X → ℝ) (hJm : Measurable J) (c : ℝ) (hc : 0 ≤ c) (B : Set X) (hB : MeasurableSet B) (V : Set Y)
    (hJ : ∀ x ∈ B, 0 ≤ J x ∧ j x = c * J x)
    (hint : ∀ F : Y → ℝ≥0∞, Measurable F →
      (∫⁻ u in V, F u ∂ν) =
      ENNReal.ofReal c * ∫⁻ x in B, ENNReal.ofReal (J x) * F (Ψ x) ∂μ) :
    ((μ.restrict B).withDensity (fun x => ENNReal.ofReal (j x))).map Ψ = ν.restrict V := by
  classical
  ext s hs
  let F : Y → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hs
  have ht := hint F hF
  have hu : (∫⁻ u in V, F u ∂ν) = (ν.restrict V) s :=
    lintegral_indicator_const hs 1 |>.trans (by simp)
  rw [hu] at ht
  rw [Measure.map_apply hΨ hs, withDensity_apply _ (hΨ hs), ht,
    ← lintegral_const_mul (μ := μ.restrict B) (ENNReal.ofReal c)
      (show Measurable (fun x => ENNReal.ofReal (J x) * F (Ψ x)) from
        hJm.ennreal_ofReal.mul (hF.comp hΨ))]
  -- Write the restricted integral over the inverse image as an indicator
  -- and use only the chart values of the density.
  rw [← lintegral_indicator (hΨ hs)]
  refine setLIntegral_congr_fun hB fun x hx => ?_
  obtain ⟨hJ0, hjx⟩ := hJ x hx
  by_cases hxs : Ψ x ∈ s
  · have hpre : x ∈ Ψ ⁻¹' s := hxs
    simp [F, hxs, hpre, hjx, ENNReal.ofReal_mul hc]
  · have hpre : x ∉ Ψ ⁻¹' s := hxs
    simp [F, hxs, hpre]


/-- Tensor chart substitution for a measurable cutoff and a nonnegative
observable.  The cutoff is expressed using the actual inverse chart. -/
theorem finite_product_chart_lintegral {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν]
    (Ψ : X → Y) (hΨ : Measurable Ψ) (Φ : Y → X) (hΦ : Measurable Φ)
    (j : X → ℝ) (hj : ∀ x, 0 ≤ j x) (hjm : Measurable j)
    (B : Set X) (hB : MeasurableSet B) (V : Set Y)
    (hi : Integrable j (μ.restrict B))
    (hmap : ((μ.restrict B).withDensity (fun x => ENNReal.ofReal (j x))).map Ψ =
      ν.restrict V)
    (hleft : ∀ x ∈ B, Φ (Ψ x) = x)
    (D : Set (ι → X)) (hD : MeasurableSet D) (hDB : D ⊆ Set.univ.pi fun _ => B)
    (W : (ι → Y) → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ u in ((fun u i => Φ (u i)) ⁻¹' D) ∩ Set.univ.pi (fun _ => V),
        W u ∂Measure.pi (fun _ : ι => ν)) =
      ∫⁻ x in D, ENNReal.ofReal (∏ i : ι, j (x i)) * W (fun i => Ψ (x i))
        ∂Measure.pi (fun _ : ι => μ) := by
  classical
  let inv : (ι → Y) → (ι → X) := fun u i => Φ (u i)
  let chart : (ι → X) → (ι → Y) := fun x i => Ψ (x i)
  let jprod : (ι → X) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i : ι, j (x i))
  let f : (ι → Y) → ℝ≥0∞ := (inv ⁻¹' D).indicator W
  let η : Measure (ι → X) := (Measure.pi (fun _ : ι => μ.restrict B)).withDensity jprod
  have hinv : Measurable inv :=
    Measurable.of_eval fun i => hΦ.comp (measurable_pi_apply i)
  have hchart : Measurable chart :=
    Measurable.of_eval fun i => hΨ.comp (measurable_pi_apply i)
  have hcutmeas : MeasurableSet (inv ⁻¹' D) := hinv hD
  have hf : Measurable f := hW.indicator hcutmeas
  have hη : η.map chart = (Measure.pi fun _ : ι => ν).restrict (Set.univ.pi fun _ => V) := by
    rw [Measure.restrict_pi_pi]
    exact chart_product_image (μ.restrict B) (ν.restrict V) Ψ hΨ j hj hi hmap
  have hJprod : Measurable jprod :=
    (Finset.measurable_prod _ fun i _ => hjm.comp (measurable_pi_apply i)).ennreal_ofReal
  change (∫⁻ u in (inv ⁻¹' D) ∩ Set.univ.pi (fun _ => V), W u
    ∂Measure.pi (fun _ : ι => ν)) = _
  rw [← Measure.restrict_restrict hcutmeas, ← lintegral_indicator hcutmeas, ← hη,
    lintegral_map hf hchart]
  dsimp only [η]
  rw [lintegral_withDensity_eq_lintegral_mul _ hJprod
    (show Measurable (fun x => f (chart x)) from hf.comp hchart)]
  rw [← Measure.restrict_pi_pi]
  have hBP : MeasurableSet (Set.univ.pi (fun _ : ι => B)) :=
    .univ_pi fun _ => hB
  calc
    _ = ∫⁻ x in Set.univ.pi (fun _ : ι => B),
        D.indicator (fun x => jprod x * W (chart x)) x ∂Measure.pi (fun _ : ι => μ) := by
      refine setLIntegral_congr_fun hBP fun x hx => ?_
      have hx' (i : ι) : x i ∈ B := Set.mem_univ_pi.mp hx i
      have hround : inv (chart x) = x := funext fun i => hleft (x i) (hx' i)
      by_cases hxD : x ∈ D
      · have hr : chart x ∈ inv ⁻¹' D := by simpa only [Set.mem_preimage, hround]
        simp [f, Set.indicator_of_mem hr, Set.indicator_of_mem hxD]
      · have hr : chart x ∉ inv ⁻¹' D := by simpa only [Set.mem_preimage, hround]
        simp [f, Set.indicator_of_notMem hr, Set.indicator_of_notMem hxD]
    _ = _ := by
      rw [lintegral_indicator hD, Measure.restrict_restrict hD,
        Set.inter_eq_left.mpr hDB]

end TruthMines.Core.MeasureTheory.GaugeTheory
