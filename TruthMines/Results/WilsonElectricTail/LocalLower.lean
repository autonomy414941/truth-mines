module

public import TruthMines.Results.WilsonElectricTail.LowerPrice

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type}

theorem Regular.trim [TopologicalSpace X] {F : Frame X} (h : Regular F) (b : ℝ) (n : ℕ) :
    Continuous (fun p : (X × X) × Star => reduced b n F p.1.1 p.1.2 p.2) := by
  have hs := h.side
  have hp := h.past
  have hf := h.future
  unfold reduced outer sides fan detours
  fun_prop

theorem mean_floor {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℝ} {a : ℝ} (hc : Continuous f) (h : ∀ y, a ≤ f y) :
    a ≤ ∫ y, f y ∂ν := by
  simpa [Measure.real_def] using integral_mono (μ := ν) (integrable_const a) (cInt hc) h

theorem local_lower {b : ℝ} (hb : 0 < b) (F : Frame X) (l r : X) (n : ℕ) :
    Real.exp (-60*b) * pledge b n ^ 2 ≤ ∫ u, reduced b n F l r u ∂du := by
  have hc : Continuous (reduced b n F l r) := by
    unfold reduced outer sides fan
    fun_prop
  rw [integral_prod _ (cInt hc)]
  apply (mul_le_mul_of_nonneg_left (probe_lower hb n) (Real.exp_pos _).le).trans
  rw [← integral_const_mul]
  apply integral_mono (cInt (continuous_const.mul ((probe_cont (b/2) n).pow 2)))
    (cInt (cAv (f := fun s p => reduced b n F l r (s,p)) hc))
  intro s
  change _ ≤ ∫ p, reduced b n F l r (s,p) ∂de.prod de
  rw [reduced_slice]
  have h0 : Real.exp (-60*b) ≤ ∫ t, outer b F l r s t ∂de := by
    apply mean_floor (by unfold outer sides fan; fun_prop)
    intro t
    rw [show -60*b = -2*b*(30 : ℕ) by push_cast; ring]
    exact (Envelope.outside hb.le F l r s t).low
  exact mul_le_mul h0 (project_sq n (bouquet (b/2) s)) (sq_nonneg _) ((Real.exp_pos _).le.trans h0)

end TruthMines.Results.WilsonElectricTail
