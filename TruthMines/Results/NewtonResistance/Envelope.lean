module

public import TruthMines.Results.NewtonResistance.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonincreasing envelope along each ray.
Taking a supremum discards inward-facing gradients, so an outward finite
difference of the calibrated height never gives a negative contribution. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

def envelope (u : ℂ → ℝ) (x : ℂ) : ℝ :=
  ⨆ t : Ici (1 : ℝ), disk.indicator u (t.val • x)

variable {u : ℂ → ℝ} {M : ℝ} {x : ℂ}

theorem Admissible.nonneg (hu : Admissible M u) : 0 ≤ M := by
  obtain ⟨hl, hh⟩ := hu.2 0 (by simp)
  exact hl.trans hh

theorem Admissible.extended (hu : Admissible M u) (x : ℂ) :
    0 ≤ disk.indicator u x ∧ disk.indicator u x ≤ M := by
  by_cases hx : x ∈ disk
  · rw [indicator_of_mem hx]
    exact hu.2 x hx
  · rw [indicator_of_notMem hx]
    exact ⟨le_rfl, hu.nonneg⟩

private theorem bounded (hu : Admissible M u) (x : ℂ) :
    BddAbove (range fun t : Ici (1 : ℝ) => disk.indicator u (t.val • x)) :=
  ⟨M, by rintro _ ⟨t, rfl⟩; exact (hu.extended _).2⟩

theorem Admissible.envelope_measurable (hu : Admissible M u) : Measurable (envelope u) := by
  have hc : LowerSemicontinuous (disk.indicator u) := by
    intro x y hy
    by_cases hx : x ∈ disk
    · have hnx : disk ∈ 𝓝 x := isOpen_ball.mem_nhds hx
      rw [indicator_of_mem hx] at hy
      have h := (hu.1.continuousOn isOpen_ball).continuousAt hnx
      filter_upwards [hnx, h.eventually (lt_mem_nhds hy)] with z hz hz'
      rwa [indicator_of_mem hz]
    · rw [indicator_of_notMem hx] at hy
      exact Eventually.of_forall fun z => hy.trans_le (hu.extended z).1
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_ciSup
    (f := fun t : Ici (1 : ℝ) => fun z : ℂ => disk.indicator u (t.val • z))
    (bounded hu) (fun t => hc.comp (continuous_const_smul t.val))

theorem Admissible.le_envelope (hu : Admissible M u) (x : ℂ) :
    disk.indicator u x ≤ envelope u x := by
  simpa only [one_smul, envelope] using le_ciSup (bounded hu x) ⟨1, le_rfl⟩

theorem Admissible.envelope_bounds (hu : Admissible M u) (x : ℂ) :
    0 ≤ envelope u x ∧ envelope u x ≤ M :=
  ⟨(hu.extended x).1.trans (hu.le_envelope x), ciSup_le fun _ => (hu.extended _).2⟩

theorem envelope_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 1 ≤ t → t • x ∈ disk → u (t • x) ≤ b) : envelope u x ≤ b := by
  apply ciSup_le
  intro t
  by_cases ht : t.val • x ∈ disk
  · rw [indicator_of_mem ht]
    exact h t.val t.property ht
  · rw [indicator_of_notMem ht]
    exact hb

theorem Admissible.envelope_zero (hu : Admissible M u) (hx : x ∉ disk) :
    envelope u x = 0 := by
  refine le_antisymm (envelope_le le_rfl ?_) (hu.envelope_bounds x).1
  intro t ht hd
  rw [mem_disk, norm_smul, Real.norm_of_nonneg (by linarith)] at hd
  exact (hx (mem_disk.mpr ((le_mul_of_one_le_left (norm_nonneg _) ht).trans_lt hd))).elim

theorem Admissible.envelope_anti (hu : Admissible M u) (x : ℂ) {a : ℝ} (ha : 1 ≤ a) :
    envelope u (a • x) ≤ envelope u x := by
  apply ciSup_le
  intro t
  rw [smul_smul]
  exact le_ciSup (bounded hu x) ⟨t.val * a, one_le_mul_of_one_le_of_one_le t.property ha⟩

theorem Admissible.envelope_support (hu : Admissible M u) (hx : x ∈ disk)
    (hp : 0 < speed u x) (hd : 0 ≤ dropAt u x) {e : ℝ} (he : 0 ≤ e)
    (hy : (1 + e) • x ∈ disk) :
    envelope u ((1 + e) • x) ≤ u x - e * dropAt u x := by
  have ht := (hu.2 _ hy).1.trans (hu.support hx hp hy)
  rw [map_smul, smul_eq_mul] at ht
  unfold dropAt at *
  apply envelope_le (by linarith)
  intro t ht hz
  have hh := hu.support hx hp hz
  rw [smul_smul, map_smul, smul_eq_mul] at hh
  unfold dropAt at hh
  rw [smul_smul]
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1 + e by positivity)) hd]

theorem Admissible.envelope_eq (hu : Admissible M u) (hx : x ∈ disk)
    (hp : 0 < speed u x) (hd : 0 ≤ dropAt u x) : envelope u x = u x := by
  have h := hu.le_envelope x
  rw [indicator_of_mem hx] at h
  exact le_antisymm (by simpa using hu.envelope_support hx hp hd (le_refl 0) (by simpa using hx)) h

end TruthMines.Results.NewtonResistance
