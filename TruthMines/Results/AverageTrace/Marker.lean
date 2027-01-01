module

public import TruthMines.Results.AverageTrace.Walk

/-!
# Location and score of a candidate marker
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real

/-- The window length is w and the source chunk length is c times w. -/
structure Marker (p : Parameter) where
  c : ℕ
  w : ℕ
  hw : 0 < w
  hc : 3 ≤ c * rate p

namespace Marker

variable {p : Parameter} (b : Marker p) {k : ℕ}

def C := b.c * b.w

lemma c_three : 3 ≤ b.c := by
  have hh : (3:ℝ) ≤ b.c := b.hc.trans (mul_le_of_le_one_right (by positivity) (rate_lt p).le)
  exact_mod_cast hh

lemma C_pos : 0 < b.C := Nat.mul_pos (by have := b.c_three; omega) b.hw

lemma C_large : 3 * (b.w:ℝ) ≤ b.C * rate p := by
  unfold C
  rw [Nat.cast_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right b.hc (by positivity)

def position (i : ℕ) := ⌊(i*b.C:ℕ) * rate p⌋₊ + b.w

lemma end_le {i : ℕ} (h : i < k) : b.position i + b.w ≤ k * b.C := by
  have ht := b.C_large
  have hp := rate_pos p
  have hu := Nat.floor_le (show 0 ≤ (↑(i*b.C):ℝ) * rate p by positivity)
  have he := mul_le_of_le_one_right (show 0 ≤ (↑((i+1)*b.C):ℝ) by positivity) (rate_lt p).le
  rw [Nat.succ_mul,Nat.cast_add] at he
  refine le_trans ?_ (Nat.mul_le_mul_right b.C h)
  rw [Nat.succ_mul]
  unfold position
  have hh : (↑⌊(↑(i*b.C):ℝ) * rate p⌋₊:ℝ) + b.w + b.w ≤ (↑(i*b.C):ℝ) + b.C := by
    linarith
  exact_mod_cast hh

def theta := arccos (exp (-1 / (b.w:ℝ)))

def low := exp (-(b.c:ℝ))
def high := exp (1 - (b.c:ℝ))
def margin := (b.high - b.low) / 2

lemma margin_pos : 0 < b.margin := by
  unfold margin high low
  exact half_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))

lemma margin_le : b.margin ≤ 2 := by
  have hc : (3:ℝ) ≤ b.c := by exact_mod_cast b.c_three
  have ht := exp_le_one_iff.mpr (show 1 - (b.c:ℝ) ≤ 0 by linarith)
  unfold margin high low
  linarith [exp_pos (-(b.c:ℝ))]

lemma angle : cos b.theta = exp (-1 / (b.w:ℝ)) :=
  cos_arccos (by linarith [exp_pos (-1 / (b.w:ℝ))])
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))

lemma low_id : cos b.theta ^ b.C = b.low := by
  rw [b.angle,← exp_nat_mul,low,C,Nat.cast_mul]
  have hw : (b.w:ℝ) ≠ 0 := by exact_mod_cast b.hw.ne'
  congr 1
  field_simp

lemma high_id : cos b.theta ^ (b.C - b.w) = b.high := by
  have h : b.w ≤ b.C := Nat.le_mul_of_pos_left _ (by have := b.c_three; omega)
  rw [b.angle,← exp_nat_mul,high,Nat.cast_sub h,C,Nat.cast_mul]
  have hw : (b.w:ℝ) ≠ 0 := by exact_mod_cast b.hw.ne'
  congr 1
  field_simp
  ring

def compareChunk (x y : Bits) := cos (b.theta * (walk x - walk y))

def score (k : ℕ) (x y : Bits) :=
  ∑ i ∈ range k, b.compareChunk (slice (i*b.C) b.C x) (slice (b.position i) b.w y)

def passes (k : ℕ) (x y : Bits) := (b.low + b.margin) * k ≤ b.score k x y

lemma fake_chunk (y : Bits) :
    (source b.C).E (fun x => b.compareChunk x y) ≤ b.low := by
  unfold compareChunk
  simp only [sub_eq_add_neg,walk_cos,b.low_id]
  exact mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)

lemma true_chunk {u : List Bool} (hu : u.length = b.C) {j : ℕ}
    (hj : j+b.w ≤ u.count true) :
    (source b.C).E (fun x => b.compareChunk x (slice j b.w (selectBits u x))) = b.high := by
  simpa only [hu,add_zero,mul_zero,cos_zero,mul_one,b.high_id,compareChunk] using
    matching_cos b.theta 0 u j b.w hj

lemma extend_read {x y : Bits}
    (h : ∀ i < k, b.position i + b.w ≤ y.length) (z : Bits) :
    b.score k x (y ++ z) = b.score k x y := by
  apply sum_congr rfl
  intro i hi
  rw [slice_first (h i (mem_range.mp hi))]

lemma next_chunk {x y : Bits} (hx : x.length = k*b.C) (hy : y.length = b.C) (z : Bits) :
    b.score (k+1) (x ++ y) z = b.score k x z +
      b.compareChunk y (slice (b.position k) b.w z) := by
  unfold score
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hh := Nat.mul_le_mul_right b.C (mem_range.mp hi)
    rw [Nat.succ_mul] at hh
    rw [slice_first (hh.trans hx.ge)]
  rw [slice_second hx.le,← hx,Nat.sub_self,slice,List.drop_zero,List.take_of_length_le hy.le]

end Marker

end

end TruthMines.Results.AverageTrace
