module

public import TruthMines.Results.NikodymNeighborhoods.Allowance
public import TruthMines.Results.NikodymNeighborhoods.Greedy
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Nested bands with an alternating orientation

Place the origin one band width below the band in an upward block
and one width above it in a downward block. Distance in the chosen
orientation is positive on the whole band.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

def side : ℕ → ℝ
  | 0 => 1
  | k+1 => -side k

lemma sides (k : ℕ) : side k = 1 ∨ side k = -1 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih => rcases ih with h|h <;> simp [side,h]

@[simp] lemma abs_side (k : ℕ) : |side k| = 1 := by
  rcases sides k with h|h <;> simp [h]

namespace Schedule

variable (s : Schedule)

def band (k : ℕ) (p : Plane) := ⌊p.2 * (s.count k:ℝ)⌋₊

def origin (k i : ℕ) := ((i:ℝ)+(1-3*side k)/2) * s.width k

def H (k : ℕ) (p : Plane) := s.origin k (s.band k p)

def height (k i : ℕ) (y : ℝ) := side k * (y - s.origin k i)

lemma height_succ (k i : ℕ) (y : ℝ) :
    s.height k (i+1) y = s.height k i y - side k * s.width k := by
  simp only [height,origin,Nat.cast_succ]
  ring

lemma H_measurable (k : ℕ) : Measurable (s.H k) := by
  unfold H origin band
  fun_prop

lemma band_nested {p q : Plane} {i j : ℕ} (hij : i ≤ j) (h : s.band j p = s.band j q) :
    s.band i p = s.band i q := by
  let d : ℕ := 2^(s.a j - s.a i)
  have hd : d ≠ 0 := by unfold d; positivity
  have he : s.count j = s.count i * d := by
    unfold count d
    rw [← pow_add,Nat.add_sub_of_le (s.mono hij)]
  have he' (u : Plane) : s.band j u / d = s.band i u := by
    unfold band
    rw [he,Nat.cast_mul,← mul_assoc,Nat.mul_cast_floor_div_cancel hd]
  rw [← he' p, ← he' q, h]

variable {p : Plane}

lemma band_range (k : ℕ) (hp : p ∈ square) : s.band k p < s.count k + 1 :=
  Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_left (by positivity) hp.2.2))

lemma offset (k : ℕ) (hp : p ∈ square) :
    s.width k ≤ s.height k (s.band k p) p.2 ∧ s.height k (s.band k p) p.2 ≤ 2*s.width k := by
  have h0 := hp.2.1
  have hw := (s.width_pos k).le
  have h1 := mul_le_mul_of_nonneg_right
    (Nat.floor_le (show 0 ≤ p.2 * (s.count k : ℝ) by positivity)) hw
  have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (p.2 * (s.count k : ℝ))).le hw
  rw [mul_assoc, count_width, mul_one] at h2
  rw [mul_assoc, count_width, mul_one] at h1
  unfold height origin band
  rcases sides k with h|h <;> rw [h] <;> constructor <;> linarith

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
