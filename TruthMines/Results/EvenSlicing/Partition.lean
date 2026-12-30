module

public import TruthMines.Results.EvenSlicing.SmoothRules
public import TruthMines.Results.EvenSlicing.Cut

/-!
# A partition of unity with exact cancellation after signed inversion
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open Finset

def scale (i : ℕ) : ℝ := (1/256)^i

lemma scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity

lemma scale_step (i : ℕ) : 256 * scale (i+1) = scale i := by
  rw [scale, scale, pow_succ]
  ring

lemma scale_anti : Antitone scale := by
  exact antitone_nat_of_succ_le fun i => by linarith [scale_step i, scale_pos (i+1)]

lemma scale_unit (i : ℕ) : scale i ≤ 1 := by
  simpa only [scale, pow_zero] using scale_anti (Nat.zero_le i)

lemma scale_limit : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

open TruthMines.Core.MeasureTheory.OrthogonalHaar

open TruthMines.Core.Analysis.TransportDual

/-- Only locality, positivity and commutation on compact tests enter
the partition argument. -/
structure Averages (d : ℕ) where
  smooth : ℝ → Operator d
  smooth_one : ∀ {r : ℝ}, 0 < r → smooth r 1 = 1
  smooth_mem : ∀ {r : ℝ}, 0 < r → ∀ {f : Test d} {x : Space d} {a b : ℝ},
    (∀ z, ‖z‖ ≤ r → f (x+z) ∈ Icc a b) → smooth r f x ∈ Icc a b
  smooth_mono : ∀ {r : ℝ}, 0 < r → ∀ {f k : Test d} {x : Space d},
    (∀ z, ‖z‖ ≤ r → f (x+z) ≤ k (x+z)) → smooth r f x ≤ smooth r k x
  smooth_comm : ∀ {r s : ℝ}, 0 < r → 0 < s → ∀ {f : Test d} {B : ℝ}, vanishes f B →
    smooth r (smooth s f) = smooth s (smooth r f)

namespace Slice

variable {d m : ℕ} {P : Gauge} (E : Envelope d m P)

/-- All gaps are admitted at the last stage. The first stage admits none. -/
def gate (N i : ℕ) : Test d := if i ≤ N then E.cut (256 * scale i) else 1

lemma gate_start (N : ℕ) : gate E N 0 = 0 := by
  simp only [gate, Nat.zero_le, ite_true, scale, pow_zero, mul_one]
  ext x
  exact E.cut_zero (by norm_num)
    ((E.gap_ub x).trans (P.mono (by norm_num) (by norm_num)))

lemma gate_end (N : ℕ) : gate E N (N+1) = 1 := ite_eq_right (by omega)

end Slice

namespace Averages

open Slice

variable {d m : ℕ} {P : Gauge} (A : Averages d) (E : Envelope d m P)

lemma gate_comm (N i : ℕ) :
    A.smooth (scale i) (A.smooth (scale (i+1)) (gate E N i)) =
    A.smooth (scale (i+1)) (A.smooth (scale i) (gate E N i)) := by
  unfold gate
  split
  · exact A.smooth_comm (scale_pos _) (scale_pos _)
      (E.cut_vanishes (mul_pos (by norm_num) (scale_pos _)))
  · simp only [smooth_one _ (scale_pos _)]

/-- Opposite shifts in the two radii make adjacent scales cancel under
either of the two operators, even though the individual weights differ. -/
def weight (N i : ℕ) : Test d :=
  A.smooth (scale (i+2)) (gate E N (i+1)) - A.smooth (scale i) (gate E N i)

theorem partition (N : ℕ) :
    ∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.weight E N i) = 1 := by
  let f (i : ℕ) := A.smooth (scale i) (A.smooth (scale (i+1)) (gate E N i))
  have h (i : ℕ) : A.smooth (scale (i+1)) (A.weight E N i) = f (i+1) - f i := by
    rw [weight, map_sub, ← A.gate_comm E N i]
  simp only [h]
  rw [sum_range_sub]
  simp only [f, gate_end, gate_start, smooth_one _ (scale_pos _),
    map_zero, sub_zero]

end Averages

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def averages : Averages d where
  smooth := A.smooth
  smooth_one := A.smooth_one
  smooth_mem := A.smooth_mem
  smooth_mono := A.smooth_mono
  smooth_comm := A.smooth_comm

lemma gate_comm (N i : ℕ) :
    A.smooth (scale i) (A.smooth (scale (i+1)) (gate E N i)) =
    A.smooth (scale (i+1)) (A.smooth (scale i) (gate E N i)) :=
  A.averages.gate_comm E N i

lemma gate_inverse (N i : ℕ) :
    A.inverse (scale i) (A.smooth (scale (i+1)) (gate E N i)) =
    A.inverse (scale (i+1)) (A.smooth (scale i) (gate E N i)) := by
  unfold gate
  split
  · exact A.inverse_smooth (scale_pos _) (scale_pos _)
      (E.cut_vanishes (mul_pos (by norm_num) (scale_pos _)))
  · simp only [smooth_one _ (scale_pos _), inverse_one]

def weight (N i : ℕ) : Test d :=
  A.smooth (scale (i+2)) (gate E N (i+1)) - A.smooth (scale i) (gate E N i)

theorem partition (N : ℕ) :
    ∑ i ∈ range (N+1), A.smooth (scale (i+1)) (A.weight E N i) = 1 :=
  A.averages.partition E N

theorem cancellation (N : ℕ) :
    ∑ i ∈ range (N+1), A.inverse (scale (i+1)) (A.weight E N i) = 0 := by
  let f (i : ℕ) := A.inverse (scale i) (A.smooth (scale (i+1)) (gate E N i))
  have h (i : ℕ) : A.inverse (scale (i+1)) (A.weight E N i) = f (i+1) - f i := by
    rw [weight, map_sub, ← A.gate_inverse E N i]
  simp only [h]
  rw [sum_range_sub]
  simp only [f, gate_end, gate_start, smooth_one _ (scale_pos _),
    map_zero, inverse_one, sub_zero]

end Slice

end TruthMines.EvenSlicing
