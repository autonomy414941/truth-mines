module

public import TruthMines.CircleFillingArea.ChangeBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A thin collar from a coarse profile polygon to a fine one

Repeat each of the coarse labels on a block of fine labels. This costs
nothing on the filling and has uniform boundary error at most one coarse
side. The collar correcting the error costs at most the perimeter times
that side length, independently of the fine scale.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.CircleFillingArea.Rectangles

open Grid

abbrev wave (n : ℕ) := triangleWave (regularAnchors n)

lemma wave_closed (n : ℕ) : wave n 1 = wave n 0 := by
  ext i
  have ha := anchors_regular n i
  unfold wave triangleWave circleDist
  rw [zero_sub, abs_neg, abs_of_nonneg ha.1, abs_of_nonneg (by linarith [ha.2] :
    0 ≤ 1 - regularAnchors n i), sub_sub_cancel, min_comm]

lemma circleDist_variation (s t x y : ℝ) :
    |circleDist s x - circleDist t y| ≤ 2 * π * |(s - x) - (t - y)| := by
  unfold circleDist
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
  refine mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans ?_) (by positivity)
  rw [sub_sub_sub_cancel_left, abs_sub_comm |t - y|, max_self]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma wave_lip (n : ℕ) (s t : ℝ) : dist (wave n s) (wave n t) ≤ 2 * π * |s - t| := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, wave, triangleWave, triangleWave, sub_sub_sub_cancel_left]
  simpa only [sub_sub_sub_cancel_right, abs_sub_comm t s] using
    circleDist_variation t s (regularAnchors n i) (regularAnchors n i)

lemma wave_step (n : ℕ) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    dist (wave n (coord (2*m) i)) (wave n (coord (2*m) (i+1))) ≤ π / m := by
  refine (wave_lip n _ _).trans ?_
  rw [coord_add_one, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
  push_cast
  field_simp
  exact le_rfl

lemma wave_arc (n : ℕ) {m : ℕ} (hm : 0 < m) (i : ℕ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (arc (wave n) (2*m) i s) (arc (wave n) (2*m) i t) ≤ π / m := by
  unfold arc
  refine (wave_lip n _ _).trans ?_
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, Nat.abs_cast]
  push_cast
  field_simp
  exact abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩

variable {n M : ℕ}

def repeatLabels (hM : 0 < M) (x : Fin n → ℝ) (i : Fin (n*M)) : ℝ :=
  x ⟨i.val / M, (Nat.div_lt_iff_lt_mul hM).mpr i.isLt⟩

lemma repeatLabels_short (hM : 0 < M) (x y : Fin n → ℝ) :
    dist (repeatLabels hM x) (repeatLabels hM y) ≤ dist x y := by
  rw [dist_pi_le_iff dist_nonneg]
  exact fun _ ↦ dist_le_pi_dist x y _

lemma repeatLabels_close (hn : 0 < n) (hM : 0 < M) (t : ℝ) :
    dist (wave (n*M) t) (repeatLabels hM (wave n t)) ≤ M * (π / (n*M : ℕ)) := by
  rw [dist_pi_le_iff (by positivity)]
  intro i
  let j : Fin n := ⟨i.val / M, (Nat.div_lt_iff_lt_mul hM).mpr i.isLt⟩
  have hi : (i.val : ℝ) = ↑j.val * (M : ℝ) + (i.val % M : ℕ) := by
    exact_mod_cast (Nat.div_add_mod i.val M).symm.trans (by rw [Nat.mul_comm])
  have he : regularAnchors (n*M) i - regularAnchors n j =
      (i.val % M : ℕ) / (2 * (n : ℝ) * M) := by
    unfold regularAnchors coord
    push_cast
    rw [hi]
    field_simp
    ring
  change dist (π / 2 - circleDist t (regularAnchors (n*M) i))
    (π / 2 - circleDist t (regularAnchors n j)) ≤ _
  rw [Real.dist_eq, sub_sub_sub_cancel_left]
  refine (circleDist_variation _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, he, abs_of_nonneg (by positivity)]
  push_cast
  field_simp
  exact_mod_cast (Nat.mod_lt i.val hM).le

lemma Fills.add_collar (hn : 0 < n) (hM : 0 < M) {r : ℝ}
    (h : Fills (π / (n*M : ℕ)) (samples (wave n) (2 * (n*M))) r) :
    Fills (π / (n*M : ℕ)) (samples (wave (n*M)) (2 * (n*M))) (r + 2 * π ^ 2 / n) := by
  let m := n*M
  let f : (Fin n → ℝ) → (Fin m → ℝ) := repeatLabels hM
  have hm : 0 < m := Nat.mul_pos hn hM
  have hf := h.map f fun a b ha ↦ (repeatLabels_short hM a b).trans ha
  rw [push_samples] at hf
  let p (i : ℕ) := wave m (coord (2*m) i)
  let q (i : ℕ) := f (wave n (coord (2*m) i))
  have hg : Fills (π / m) (path p (2*m) - path q (2*m))
      (↑(2*m : ℕ) * (M : ℝ) * (π / m) ^ 2) := by
    refine Fills.collar p q hM (fun i _ ↦ wave_step m hm i)
      (fun i _ ↦ (repeatLabels_short hM _ _).trans (wave_step n hm i)) ?_ ?_
      (fun i _ ↦ repeatLabels_close hn hM _)
    · simp only [p, coord_self (by positivity : 0 < 2*m), coord_zero, wave_closed]
    · simp only [q, coord_self (by positivity : 0 < 2*m), coord_zero, wave_closed]
  have hs := hg.add hf
  change Fills _ (path p (2*m) - path q (2*m) + path q (2*m)) _ at hs
  rw [sub_add_cancel] at hs
  refine hs.mono ?_
  unfold m
  push_cast
  field_simp
  exact le_of_eq (by ring)

end TruthMines.CircleFillingArea.Rectangles
