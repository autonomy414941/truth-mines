module

public import TruthMines.CircleFillingArea.Refine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Bilinear grids with a common boundary subdivision

Choose the two grid sizes separately to match the horizontal and vertical
bounds. Fans reconcile these choices with the prescribed uniform subdivision
on every side.
-/

@[expose] public noncomputable section

open Set

namespace TruthMines.CircleFillingArea.Rectangles

open Grid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_start (a b : E) : line a b 0 = a := by simp [line]

lemma line_end (a b : E) : line a b 1 = b := by simp [line]

lemma line_interchange (a b c d : E) (s t : ℝ) :
    line (line a b s) (line d c s) t = line (line a d t) (line b c t) s := by
  unfold line
  module

lemma line_bound {a b c d : E} {r : ℝ} (hb : ‖b - a‖ ≤ r) (hc : ‖c - d‖ ≤ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖line b c t - line a d t‖ ≤ r := by
  have he : line b c t - line a d t = (1 - t) • (b - a) + t • (c - d) := by
    unfold line
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hc ht.1]

lemma line_step {m : ℕ} (hm : 0 < m) (i : ℕ) {a b : E} {δ : ℝ} (h : ‖b - a‖ ≤ m * δ) :
    dist (line a b (coord m i)) (line a b (coord m (i+1))) ≤ δ := by
  rw [line_dist, coord_add_one, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (m : ℝ))]
  exact h

theorem grid_segments (a b c d : E) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {δ : ℝ}
    (hab : ‖b - a‖ ≤ m * δ) (hdc : ‖c - d‖ ≤ m * δ)
    (had : ‖d - a‖ ≤ n * δ) (hbc : ‖c - b‖ ≤ n * δ) :
    Fills δ (segment m a b + segment n b c - segment m d c - segment n a d)
      (m * (n : ℝ) * δ ^ 2) := by
  let f (i j : ℕ) := line (line a b (coord m i)) (line d c (coord m i)) (coord n j)
  have hx (i : ℕ) (_ : i < m) (j : ℕ) (hj : j ≤ n) : dist (f i j) (f (i+1) j) ≤ δ := by
    unfold f
    rw [line_interchange, line_interchange a b c d (coord m (i+1))]
    exact line_step hm i (line_bound hab hdc (coord_mem hj))
  have hy (i : ℕ) (hi : i ≤ m) (j : ℕ) (_ : j < n) : dist (f i j) (f i (j+1)) ≤ δ :=
    line_step hn j (line_bound had hbc (coord_mem hi))
  have hg := Fills.grid f m n hx hy
  simpa only [f, coord_zero, coord_self hm, coord_self hn, line_start, line_end,
    segment, samples] using hg

theorem grid_refined (q : Quad E) {m n N : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hN : 0 < N) (hmN : m ∣ N) (hnN : n ∣ N) {δ : ℝ}
    (hab : ‖q.b - q.a‖ ≤ m * δ) (hdc : ‖q.c - q.d‖ ≤ m * δ)
    (had : ‖q.d - q.a‖ ≤ n * δ) (hbc : ‖q.c - q.b‖ ≤ n * δ) :
    Fills δ (refineChain N q.rim) (m * (n : ℝ) * δ ^ 2 + 4 * N * δ ^ 2) := by
  have r {a b : E} {k : ℕ} (hk : 0 < k) (hkN : k ∣ N) (hl : ‖b - a‖ ≤ k * δ) :
      Fills δ (segment N a b - segment k a b) (N * δ ^ 2) := by
    obtain ⟨j, rfl⟩ := hkN
    exact segment_refine _ _ hk (Nat.pos_of_mul_pos_left hN) hl
  have h := grid_segments q.a q.b q.c q.d hm hn hab hdc had hbc
  have g := (((h.add (r hm hmN hab)).add (r hn hnN hbc)).sub (r hm hmN hdc)).sub
    (r hn hnN had)
  simp only [Quad.rim, map_sub, map_add, refine_edge]
  convert g using 1
  · abel
  · ring

end TruthMines.CircleFillingArea.Rectangles
