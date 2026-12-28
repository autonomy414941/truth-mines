module

public import TruthMines.Results.FiveBody.PhysicalDirect

/-!
# Lifting the weighted double-binary estimate
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

lemma weighted_slice (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {G : A → ENNReal} (hG : Measurable G) {s : Set E} (hs : MeasurableSet s) {C : ENNReal}
    (hz : ∀ x ∈ s, (e x).1 ∈ Z) (hf : ∀ w ∈ Z, (∫⁻ y in fiber e s w, G y) ≤ C) :
    (∫⁻ x in s, G (e x).2) ≤ jacobian e * volume Z * C := by
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  let f (x : E) := G (e x).2
  rw [← lintegral_indicator hs]
  apply slice_integral e hZ ((hG.comp he.snd).indicator hs)
  · intro x hn
    exact hz x (by by_contra h; simp [h] at hn)
  · intro w hw
    have hu : (fun y => s.indicator f (e.symm (w,y))) = (fiber e s w).indicator G := by
      funext y
      by_cases hy : e.symm (w,y) ∈ s <;> simp [fiber,f,hy]
    change (∫⁻ y, s.indicator f (e.symm (w,y))) ≤ C
    rw [hu,lintegral_indicator (measurable_fiber e hs w)]
    exact hf w hw

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (e : Arrangement)

set_option maxHeartbeats 600000 in
theorem physical_double {V Q R H r N E v C : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hE : 0 ≤ E) (hv : 0 < v) (hC : 0 < C)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (directJacobi hm p .two e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w y u o x z, directJacobi hm p .two e a = (w,(y,u),o,x,z) →
      0 < ‖y‖ ∧ v^2*‖y‖ ≤ C ∧ ‖u‖^2 * ‖y‖ ≤ C ∧ physicalTest hm p V Q R H r N E a w o x z) :
    (∫⁻ a in s, ENNReal.ofReal (1 + ‖(directJacobi hm p .two e a).2.1.2‖/v)) ≤
      jacobian (directJacobi hm p .two e) * volume Z *
      ENNReal.ofReal (8192*C^3/v^3*directFactor V Q R (H+N) r N (width hm p E)) := by
  let j := directJacobi hm p .two e
  apply weighted_slice j hZ (G := fun y => ENNReal.ofReal (1 + ‖y.1.2‖/v)) (by fun_prop) hs hz
  intro w _
  refine double_binary_volume hV hQ hR (add_nonneg hH hN) hr hN (width_nonneg hm p hE) hv hC
    (measurable_fiber j hs w) (fun y u a => limitEnergy hm p .two e E w a y u) ?_
  intro y u o x z ha
  have hc := j.apply_symm_apply (w,(y,u),o,x,z)
  obtain ⟨hy,hu,hp,he⟩ := ht _ ha _ _ _ _ _ _ hc
  exact ⟨hy,hu,hp,direct_test hm p .two e hQ hc he⟩

end PhaseChange
end TruthMines.FiveBody
