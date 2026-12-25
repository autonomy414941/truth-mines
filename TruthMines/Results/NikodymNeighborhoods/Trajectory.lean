module

public import TruthMines.Results.NikodymNeighborhoods.Increments
public import TruthMines.Results.NikodymNeighborhoods.Control

/-!
# The limiting slope of the alternating sweeps
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

namespace Schedule

variable (s : Schedule)

def line (p : Plane) : ℕ → Plane
  | 0 => 0
  | k+1 => s.update k p (line p k)

lemma line_measurable (k : ℕ) : Measurable (fun p => s.line p k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact s.update_measurable k ih

lemma line_fits {p : Plane} (hp : p ∈ square) (k : ℕ) : s.Fits k p (s.line p k) := by
  induction k with
  | zero => simpa [Fits,line,reserve,eval] using hp.1
  | succ k ih => exact s.update_fits hp ih

lemma line_change (p : Plane) (k : ℕ) :
    |(s.line p (k+1)).2 - (s.line p k).2| ≤ 2*tailScale k := by
  have ha := mul_pos (s.amplitude_pos k) (s.v_pos k)
  apply (Greedy.slope ha (s.step_slope k (s.band k p)) p (s.line p k) (3*size k)).trans
  apply (mul_le_of_le_one_right ha.le (sub_le_self _ (dyad_pos _).le)).trans
  apply (mul_le_mul (s.amplitude_le k) (s.bounds k).2 (s.v_pos k).le
    (mul_nonneg (by norm_num) (radius_pos k).le)).trans
  unfold tailScale
  exact le_of_eq (by ring)

lemma control : Control (fun k p => (s.line p k).2) (fun k => 4*tailScale k) where
  measurable k := (s.line_measurable k).snd
  positive k := mul_pos (by norm_num) (tailScale_pos k)
  zero := by simpa using tailScale_limit.const_mul 4
  step p k := by linarith only [s.line_change p k,tailScale_refine k]

def velocity (p : Plane) := (s.control.converges p).choose

lemma measurable_velocity : Measurable s.velocity := s.control.measurable_limit

lemma velocity_error (p : Plane) (k : ℕ) :
    |s.velocity p - (s.line p k).2| ≤ 4*tailScale k := s.control.close p k

lemma velocity_bound (p : Plane) : |s.velocity p| ≤ 4 := by
  simpa [tailScale,line] using s.velocity_error p 0

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
