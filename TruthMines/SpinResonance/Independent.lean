module

public import TruthMines.SpinResonance.Coordinates

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

/-- Each trial uses the next 5n+6 sites. -/
def start (n j : ℕ) : ℤ := ((5*n+6 : ℕ) : ℤ) * j + buffer n + 1

def location (n m : ℕ) (p : Fin m × Slots n) : ℤ :=
  start n p.1 + offset n p.2

theorem location_lt {n m : ℕ} {a b : Fin m × Slots n} (h : a.1 < b.1) :
    location n m a < location n m b := by
  have he : (a.1.val : ℤ) + 1 ≤ b.1.val := by omega
  have hv := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ ((5*n+6 : ℕ) : ℤ))
  rw [mul_add, mul_one] at hv
  have h₁ := (offset_range a.2).2
  have h₂ := (offset_range b.2).1
  unfold location start buffer
  unfold buffer at h₁ h₂
  omega

theorem location_injective (n m : ℕ) : Function.Injective (location n m) := by
  intro a b h
  rcases lt_trichotomy a.1 b.1 with h' | h' | h'
  · exact False.elim ((location_lt h').ne h)
  · apply Prod.ext h'
    unfold location at h
    rw [h'] at h
    exact offset_injective n (add_left_cancel h)
  · exact False.elim ((location_lt h').ne h.symm)

def batch (n m : ℕ) (ω : ℤ → ℝ) (i : Fin m) :=
  readWindow n (start n i.val) ω

theorem batch_law (W : ℝ) (n m : ℕ) :
    MeasurePreserving (batch n m) (iid W) (Measure.pi fun _ : Fin m => fieldLaw W n) := by
  let μ := fun _ : Fin m × Slots n => siteLaw W
  let r := fun ω : ℤ → ℝ => fun i => ω (location n m i)
  have hr : MeasurePreserving r (iid W) (Measure.infinitePi μ) :=
    ⟨Measurable.of_eval (fun _ => measurable_pi_apply _),
      Measure.map_infinitePi_infinitePi_of_inj (location_injective n m)⟩
  let B := Measure.pi fun _ : Slots n => siteLaw W
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Slots n) ℝ)
      (Measure.infinitePi μ) (Measure.pi fun _ : Fin m => B) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi] using
      Measure.infinitePi_map_curry (fun _ : Fin m => fun _ : Slots n => siteLaw W)
  have ha : MeasurePreserving (fun u : Fin m → Slots n → ℝ => fun i => assemble n (u i))
      (Measure.pi fun _ : Fin m => B) (Measure.pi fun _ => fieldLaw W n) := by
    refine ⟨Measurable.of_eval (fun i => (assemble_law W n).measurable.comp
      (measurable_pi_apply i)), ?_⟩
    have : IsProbabilityMeasure (B.map (assemble n)) := by
      change IsProbabilityMeasure ((Measure.pi _).map _)
      rw [(assemble_law W n).map_eq]
      infer_instance
    rw [Measure.pi_map_pi (μ := fun _ : Fin m => B) (f := fun _ => assemble n)
      (fun _ => (assemble_law W n).measurable.aemeasurable)]
    simp only [B, (assemble_law W n).map_eq]
  exact ha.comp (hc.comp hr)

end TruthMines.SpinResonance
