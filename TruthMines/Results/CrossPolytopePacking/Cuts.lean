module

public import TruthMines.Results.CrossPolytopePacking.Widths
public import TruthMines.Results.CrossPolytopePacking.Features
public import Mathlib.Analysis.Real.Sqrt

/-!
# An embedding by centered interval cuts

Cut `l` is the indicator of the first `l` blocks, centered under the
uniform distribution. Squared Euclidean distances add the weights of
the separating cuts. The weight dominates the length of block `l`.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {d : ℕ}

def weightCut (l : Fin d) : ℝ := d * shape d l.val / area d l.val

lemma weightCut_nonneg (l : Fin d) : 0 ≤ weightCut l :=
  div_nonneg (mul_nonneg (by positivity) (shape_pos l).le) (area_nonneg l)

lemma area_pos {l : Fin d} (h : 0 < l.val) : 0 < area d l.val :=
  mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast l.isLt))

lemma breadth_le_cut {l : Fin d} (h : 0 < l.val) : breadth l ≤ weightCut l := by
  refine div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (shape_pos l).le)
    (area_pos h) ?_
  exact mul_le_mul_of_nonneg_right (by linarith : (l.val : ℝ) ≤ l.val + 1)
    (sub_nonneg.mpr (by exact_mod_cast l.isLt.le))

def mark (j l : Fin d) : ℝ := if j < l then 1 else 0

def cut (j l : Fin d) : ℝ := √(weightCut l) * (mark j l - l.val / (d : ℝ))

def cost (j : Fin d) : ℝ := inner (cut j) (cut j)

lemma sum_mark (l : Fin d) (f : ℕ → ℝ) :
    ∑ j : Fin d, f j.val * mark j l = ∑ j ∈ range l.val, f j := by
  simp only [mark, Fin.lt_def, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < l.val then f j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, and_iff_right_iff_imp]
  exact fun h => h.trans l.isLt

private lemma mark_sum (l : Fin d) : ∑ j, mark j l = (l.val : ℝ) := by
  simpa using sum_mark l (fun _ => 1)

private lemma column (l : Fin d) : ∑ j, (cut j l)^2 ≤ shape d l.val := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le _).trans_lt l.isLt
  have he (j : Fin d) : (cut j l)^2 =
      weightCut l * ((1 - 2 * (l.val / (d : ℝ))) * mark j l + (l.val / (d : ℝ))^2) := by
    rw [cut, mul_pow, sq_sqrt (weightCut_nonneg _)]
    unfold mark
    split <;> ring
  simp only [he, ← mul_sum, sum_add_distrib, mark_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 - 2 * (l.val / (d : ℝ))) * l.val + d * (l.val / (d : ℝ))^2 =
    area d l.val / d by unfold area; field_simp; ring]
  rcases Nat.eq_zero_or_pos l.val with h | h
  · rw [h]
    simpa [area, h] using (shape_pos l).le
  · have := area_pos h
    unfold weightCut
    field_simp
    exact le_rfl

lemma cost_sum (d : ℕ) [NeZero d] : (∑ j : Fin d, cost j) ≤ (d : ℝ) := by
  unfold cost inner
  simp_rw [← sq]
  rw [sum_comm]
  refine (sum_le_sum (fun l _ => column l)).trans ?_
  simp only [shape, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sum_tilt]
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

lemma cut_diff (j k l : Fin d) :
    (cut j l - cut k l)^2 = weightCut l * (mark j l - mark k l)^2 := by
  unfold cut
  rw [← mul_sub, sub_sub_sub_cancel_right, mul_pow, sq_sqrt (weightCut_nonneg _)]

/-- An integer position measured back from the right edge of its block. -/
def edge (s : ℝ) (j : Fin d) : ℕ := ∑ l : Fin d, if j < l then 0 else width s l

def encode (s : ℝ) (j : Fin d) (u : Fin (width s j)) : ℕ := edge s j - u.val

lemma encode_le (s : ℝ) (j : Fin d) (u : Fin (width s j)) :
    encode s j u ≤ ∑ l : Fin d, width s l :=
  (Nat.sub_le ..).trans (sum_le_sum fun l _ => by split <;> simp)

private lemma width_le_edge (s : ℝ) (j : Fin d) : width s j ≤ edge s j := by
  simpa [edge] using single_le_sum (f := fun l => if j < l then 0 else width s l)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

private lemma encode_lt (s : ℝ) {j k : Fin d} (h : j < k)
    (u : Fin (width s j)) (v : Fin (width s k)) : encode s j u < encode s k v := by
  have he : edge s j + width s k ≤ edge s k := by
    rw [show width s k = ∑ l : Fin d, if l = k then width s l else 0 by simp]
    unfold edge
    rw [← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    by_cases e : l = k
    · simp [e, h]
    simp only [ite_eq_right e, add_zero]
    by_cases hl : k < l
    · simp [h.trans hl, hl]
    · rw [ite_eq_right hl]
      split <;> simp
  unfold encode
  omega

lemma encode_injective (s : ℝ) :
    Function.Injective (fun x : Σ j : Fin d, Fin (width s j) => encode s x.1 x.2) := by
  rintro ⟨j, u⟩ ⟨k, v⟩ he
  change encode s j u = encode s k v at he
  rcases lt_trichotomy j k with h | h | h
  · exact ((encode_lt s h u v).ne he).elim
  · subst k
    have := width_le_edge s j
    unfold encode at he
    have huv : u = v := Fin.ext (by omega)
    rw [huv]
  · exact ((encode_lt s h v u).ne he.symm).elim

private lemma edge_diff {s : ℝ} (hs : 0 < s) (j k : Fin d) :
    (edge s k : ℝ) - edge s j ≤ s * ∑ l, (cut j l - cut k l)^2 := by
  unfold edge
  rw [mul_sum, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_le_sum fun l _ => ?_
  rw [cut_diff]
  by_cases hj : j < l
  · by_cases hk : k < l
    · simp [hj, hk, mark]
    · have hp : 0 < l.val := (Nat.zero_le _).trans_lt hj
      simpa [hj, hk, mark] using (width_le hs.le l).trans
        (mul_le_mul_of_nonneg_left (breadth_le_cut hp) hs.le)
  · refine le_trans (b := 0) ?_ (mul_nonneg hs.le
      (mul_nonneg (weightCut_nonneg l) (sq_nonneg _)))
    rw [ite_eq_right hj, sub_nonpos, Nat.cast_le]
    split <;> simp

lemma encode_dist {s : ℝ} (hs : 0 < s) (j k : Fin d)
    (u : Fin (width s j)) (v : Fin (width s k)) :
    |(encode s j u : ℝ) - encode s k v| ≤
      s * (cost j + cost k - 2 * inner (cut j) (cut k) + breadth j + breadth k) := by
  have he (j k : Fin d) : (∑ l, (cut j l - cut k l)^2) =
      cost j + cost k - 2 * inner (cut j) (cut k) := by
    unfold cost inner
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h₁ := edge_diff hs j k
  have h₂ := edge_diff hs k j
  rw [he] at h₁
  rw [he, inner_comm (cut k) (cut j)] at h₂
  have hu : (u.val : ℝ) ≤ s * breadth j := (Nat.cast_le.mpr u.isLt.le).trans (width_le hs.le _)
  have hv : (v.val : ℝ) ≤ s * breadth k := (Nat.cast_le.mpr v.isLt.le).trans (width_le hs.le _)
  unfold encode
  rw [Nat.cast_sub (u.isLt.le.trans (width_le_edge s j)),
    Nat.cast_sub (v.isLt.le.trans (width_le_edge s k))]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) v.val, mul_pos hs (breadth_pos k)],
    by linarith [Nat.cast_nonneg (α := ℝ) u.val, mul_pos hs (breadth_pos j)]⟩

end TruthMines.Results.CrossPolytopePacking
