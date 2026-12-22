/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite product densities and measured charts

Shared product-measure currying, products of one-coordinate densities, and
change of variables for a measurable cutoff and an arbitrary nonnegative
observable. Periodic transfer and Haar-chart integration use the same product API.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Finset Set
open scoped ENNReal BigOperators

/-- Currying a finite product of sigma-finite measures preserves the
iterated product measure, including for nonconstant coordinate measures. -/
theorem measurePreserving_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (ν : ι × κ → Measure X) [∀ p, SigmaFinite (ν p)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X) (Measure.pi ν)
      (Measure.pi fun i => Measure.pi fun j => ν (i, j)) := by
  let e := MeasurableEquiv.curry ι κ X
  suffices h : MeasurePreserving e.symm (Measure.pi fun i => Measure.pi fun j => ν (i, j))
      (Measure.pi ν) from h.symm
  refine ⟨e.symm.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro sets hsets
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.pi Set.countable_univ (fun i _ => hsets i))]
  have hpre : e.symm ⁻¹' (Set.pi Set.univ sets) =
      Set.pi Set.univ (fun i => Set.pi Set.univ fun j => sets (i, j)) := by
    ext f
    simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry]
  rw [hpre]
  simp only [Measure.pi_pi, Fintype.prod_prod_type]

private theorem lintegral_product_weights_fin {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin n → X, (∏ i, f i (x i)) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fprod : Measurable (fun x : Fin (n + 1) → X => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hrest : Measurable (fun x : Fin n → X => ∏ i : Fin n, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    calc
      _ = ∫⁻ x : X × (Fin n → X), f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)
            ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
        rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm).lintegral_comp fprod]
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ x, f 0 x ∂μ) * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂μ := by
        rw [lintegral_prod_mul (hf 0).aemeasurable hrest.aemeasurable, ih _ (fun i => hf i.succ)]
      _ = _ := by rw [Fin.prod_univ_succ]

private theorem lintegral_product_weights {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → X, (∏ i, f i (x i)) ∂Measure.pi (fun _ : ι => μ)) =
      ∏ i, ∫⁻ x, f i x ∂μ := by
  classical
  let e := (Fintype.equivFin ι).symm
  have hprod : Measurable (fun x : ι → X => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => μ) e).lintegral_comp hprod]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_product_weights_fin μ (fun i => f (e i)) (fun i => hf (e i))

/-- A product of one-coordinate densities relative to a sigma-finite
measure is the density of the finite product of the tilted measures.
The individual tilts may have infinite total mass. -/
theorem finite_pi_withDensity {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (μ.withDensity (f i))] :
    Measure.pi (fun i => μ.withDensity (f i)) =
      (Measure.pi (fun _ : ι => μ)).withDensity (fun x => ∏ i, f i (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← lintegral_indicator (.univ_pi hs)]
  have hind (x : ι → X) :
      (Set.univ.pi s).indicator (fun x => ∏ i, f i (x i)) x =
        ∏ i, (s i).indicator (f i) (x i) := by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (Set.mem_univ_pi.mp hx i) _).symm
    · rw [Set.indicator_of_notMem hx]
      have hh : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi, not_forall] using hx
      obtain ⟨i, hi⟩ := hh
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [hind]
  rw [lintegral_product_weights μ _ (fun i => (hf i).indicator (hs i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

private theorem pi_withDensity_nonneg {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (j : X → ℝ)
    (hj : ∀ x, 0 ≤ j x) (hjm : Measurable j) (hi : Integrable j μ) :
    Measure.pi (fun _ : ι => μ.withDensity (fun x => ENNReal.ofReal (j x))) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, j (x i))) := by
  let : IsFiniteMeasure (μ.withDensity (fun x => ENNReal.ofReal (j x))) :=
    isFiniteMeasure_withDensity_ofReal hi.hasFiniteIntegral
  rw [finite_pi_withDensity μ (fun _ : ι => fun x => ENNReal.ofReal (j x))
    (fun _ => hjm.ennreal_ofReal)]
  congr 1
  funext x
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => hj (x i)]

/-- Tensoring a measured chart carries the finite product of the source
densities to the genuine product target measure. -/
theorem chart_product_image {ι X Y : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) [SigmaFinite μ]
    (ν : Measure Y) [SigmaFinite ν] (Ψ : X → Y) (hΨ : Measurable Ψ)
    (j : X → ℝ) (hj : ∀ x, 0 ≤ j x) (hjm : Measurable j) (hi : Integrable j μ)
    (hmap : (μ.withDensity (fun x => ENNReal.ofReal (j x))).map Ψ = ν) :
    ((Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i : ι, j (x i)))).map
        (fun x i => Ψ (x i)) = Measure.pi (fun _ : ι => ν) := by
  rw [← pi_withDensity_nonneg μ j hj hjm hi]
  have hs : SigmaFinite ((μ.withDensity (fun x => ENNReal.ofReal (j x))).map Ψ) := by
    rw [hmap]
    infer_instance
  rw [Measure.pi_map_pi (hμ := fun _ => hs) (fun _ => hΨ.aemeasurable), hmap]

/-- An integral chart identity against all nonnegative measurable tests
identifies the underlying restricted pushforward measure. -/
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
    exact chart_product_image (μ.restrict B) (ν.restrict V) Ψ hΨ j hj hjm hi hmap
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
