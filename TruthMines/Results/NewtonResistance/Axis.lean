module

public import TruthMines.Results.NewtonResistance.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radial trace, extended by zero beyond the disk. Its outward
difference bounds the full Euclidean slope for a radial profile. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
namespace TruthMines.Results.NewtonResistance

def trace (u : ℂ → ℝ) (r : ℝ) : ℝ := disk.indicator u (r • (1 : ℂ))

variable {M : ℝ} {u : ℂ → ℝ} {x : ℂ} {r s : ℝ}

theorem axis_norm (hr : 0 ≤ r) : ‖r • (1 : ℂ)‖ = r := by
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hr]

theorem trace_inside (u : ℂ → ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    trace u r = u (r • (1 : ℂ)) :=
  indicator_of_mem (mem_disk.mpr ((axis_norm hr).trans_lt hr')) _

theorem trace_outside (u : ℂ → ℝ) (hr : 1 ≤ r) : trace u r = 0 := by
  unfold trace
  exact indicator_of_notMem (by rw [mem_disk, axis_norm (by linarith)]; linarith) _

theorem Radial.trace_eq (hu : Radial u) (hx : x ∈ disk) : trace u ‖x‖ = u x := by
  have hn := axis_norm (norm_nonneg x)
  rw [trace_inside u (norm_nonneg _) (mem_disk.mp hx)]
  exact hu _ (mem_disk.mpr (hn.trans_lt (mem_disk.mp hx))) x hx hn

theorem Admissible.trace_anti (hu : Admissible M u) (hr : Radial u) :
    AntitoneOn (trace u) (Ici 0) := by
  intro r hr0 s hs0 hrs
  change 0 ≤ r at hr0
  change 0 ≤ s at hs0
  rcases le_or_gt 1 s with hs | hs
  · rw [trace_outside u hs]
    exact (hu.extended _).1
  rcases hrs.eq_or_lt with h | h
  · exact h ▸ le_rfl
  have hs' : 0 < s := hr0.trans_lt h
  rw [trace_inside u hr0 (h.trans hs), trace_inside u hs0 hs]
  let a := (s + r) / (2 * s)
  let b := (s - r) / (2 * s)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have he : a * s - b * s = r := by unfold a b; field_simp; ring
  have hx : s • (1 : ℂ) ∈ disk := mem_disk.mpr ((axis_norm hs0).trans_lt hs)
  have hy : -(s • (1 : ℂ)) ∈ disk := by simpa using hx
  have hc := hu.1.2 hx hy ha hb hab
  rw [hr _ hy _ hx (norm_neg _), smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul,
    smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, ← sub_smul, he] at hc
  exact hc

/-- Apply the supporting inequality on the ray opposite the gradient.
Radial symmetry allows us to evaluate the height on any ray. -/
theorem Admissible.trace_step (hu : Admissible M u) (hr : Radial u) (hx : x ∈ disk)
    {e : ℝ} (he : 0 < e) (h : ‖x‖ + e < 1) :
    speed u x ≤ (trace u ‖x‖ - trace u (‖x‖ + e)) / e := by
  rcases (speed_nonneg u x).eq_or_lt with hp | hp
  · rw [← hp]
    exact div_nonneg (sub_nonneg.mpr (hu.trace_anti hr (norm_nonneg _)
      (by change 0 ≤ ‖x‖ + e; positivity) (by linarith))) he.le
  obtain ⟨v, hv, hv'⟩ := down_direction (fderiv ℝ u x) hp
  have hn : ‖(‖x‖ + e) • v‖ = ‖x‖ + e := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv, mul_one]
  have hy : (‖x‖ + e) • v ∈ disk := mem_disk.mpr (hn.trans_lt h)
  have hb := hu.support hx hp hy
  rw [map_smul, hv', smul_eq_mul] at hb
  have ht := hr.trace_eq hy
  rw [hn] at ht
  rw [hr.trace_eq hx, ht, le_div_iff₀ he]
  change u ((‖x‖ + e) • v) ≤ u x + dropAt u x + (‖x‖ + e) * -speed u x at hb
  linarith [drop_le u x]

end TruthMines.Results.NewtonResistance
