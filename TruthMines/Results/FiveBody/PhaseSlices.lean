module

public import TruthMines.Results.FiveBody.OuterMap
public import TruthMines.Results.FiveBody.JacobiRules

/-!
# Lifting uniform reduced estimates to physical phase space

The reduced test can depend on the center-of-mass state. Freeze this
state before using the innermost energy window.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

set_option synthInstance.maxSize 512

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasureSpace A] [BorelSpace A]
    [FiniteDimensional ℝ A] [Measure.IsAddHaarMeasure (volume : Measure A)]

lemma slice_integral (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {G : E → ENNReal} (hG : Measurable G) {C : ENNReal}
    (hs : ∀ x, G x ≠ 0 → (e x).1 ∈ Z)
    (hf : ∀ w ∈ Z, (∫⁻ y, G (e.symm (w,y))) ≤ C) :
    (∫⁻ x, G x) ≤ jacobian e * volume Z * C := by
  let f := G ∘ e.symm
  have hm : Measurable f := hG.comp e.symm.toContinuousLinearEquiv.continuous.measurable
  have he : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  have hu : (∫⁻ z, f z) ≤ volume Z * C := by
    rw [Measure.volume_eq_prod,lintegral_prod _ hm.aemeasurable,mul_comm,
      ← setLIntegral_const,← lintegral_indicator hZ]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ Z
    · rw [indicator_of_mem hw]
      exact hf w hw
    · have h : ∀ y, f (w,y) = 0 := by
        intro y
        by_contra hn
        have := hs _ hn
        rw [e.apply_symm_apply] at this
        exact hw this
      simp [h,hw]
  have hi : G = fun x => f (e x) := by ext; simp [f]
  rw [hi,← lintegral_map hm he, Measure.isAddLeftInvariant_eq_smul (volume.map e) volume,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,mul_assoc]
  exact mul_le_mul_right hu _

def fiber (e : E ≃ₗ[ℝ] PairPhase × A) (s : Set E) (w : PairPhase) :=
  {z : A | e.symm (w,z) ∈ s}

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure A)] in
lemma measurable_fiber (e : E ≃ₗ[ℝ] PairPhase × A) {s : Set E} (hs : MeasurableSet s)
    (w : PairPhase) : MeasurableSet (fiber e s w) :=
  (hs.preimage e.symm.toContinuousLinearEquiv.continuous.measurable).preimage
    (measurable_const.prodMk measurable_id)

lemma slice_volume (e : E ≃ₗ[ℝ] PairPhase × A) {Z : Set PairPhase} (hZ : MeasurableSet Z)
    {s : Set E} (hs : MeasurableSet s) {C : ENNReal}
    (hz : ∀ x ∈ s, (e x).1 ∈ Z) (hf : ∀ w ∈ Z, volume (fiber e s w) ≤ C) :
    volume s ≤ jacobian e * volume Z * C := by
  have h : volume s = ∫⁻ x, s.indicator (fun _ => (1 : ENNReal)) x := by
    rw [lintegral_indicator hs,setLIntegral_const,one_mul]
  rw [h]
  refine slice_integral e hZ (measurable_const.indicator hs) ?_ ?_
  · intro x hn
    exact hz x (by by_contra hu; simp [hu] at hn)
  · intro w hw
    have hu : (fun y => s.indicator (fun _ => (1 : ENNReal)) (e.symm (w,y))) =
        (fiber e s w).indicator (fun _ => (1 : ENNReal)) := by
      funext y
      by_cases hy : e.symm (w,y) ∈ s <;> simp [fiber,hy]
    rw [hu,lintegral_indicator (measurable_fiber e hs w),setLIntegral_const,one_mul]
    exact hf w hw

end PhaseChange
end TruthMines.FiveBody
