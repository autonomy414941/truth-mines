module

public import TruthMines.Results.LargeAlphabetDeletion.Swap

/-!
# Observable events for excess first-flag ambiguity

For suffixes y starting with b distinct from a, compare the two possible
ways to observe ay from ax. If keeping a is more likely, a trace of x
starting with ab can be charged to one starting with bab, using an
earlier b. The full output then exhibits abab. When b equals a, the
charged pattern is aaa.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

lemma hit_nonneg (a : Fin q) (i : ℕ) (y : Word q) : 0 ≤ hit a i y := by
  unfold hit
  split <;> norm_num

lemma hit_le_one (a : Fin q) (i : ℕ) (y : Word q) : hit a i y ≤ 1 := by
  unfold hit
  split <;> norm_num

def nearHits (a : Fin q) (y : Word q) : ℝ := hit a 0 y + hit a 1 y

def flag : Word q → ℝ
  | [] => 0
  | b::y => nearHits b y

def doubleHit (a : Fin q) (y : Word q) : ℝ := nearHits a y * flag y

lemma nearHits_nonneg (a : Fin q) (y : Word q) : 0 ≤ nearHits a y :=
  add_nonneg (hit_nonneg _ _ _) (hit_nonneg _ _ _)

lemma flag_nonneg (y : Word q) : 0 ≤ flag y := by
  cases y with
  | nil => exact le_rfl
  | cons b y => exact nearHits_nonneg b y

lemma doubleHit_nonneg (a : Fin q) (y : Word q) : 0 ≤ doubleHit a y :=
  mul_nonneg (nearHits_nonneg a y) (flag_nonneg y)

lemma triple (a : Fin q) (y : Word q) : 1 ≤ doubleHit a (a::a::y) := by
  unfold doubleHit
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_le_of_nonneg (by simp [hit]) (hit_nonneg _ _ _)
  rw [flag, nearHits]
  exact le_add_of_le_of_nonneg (by simp [hit]) (hit_nonneg _ _ _)

lemma alternating (a b : Fin q) (y : Word q) : 1 ≤ doubleHit a (b::a::b::y) := by
  unfold doubleHit
  apply one_le_mul_of_one_le_of_one_le
  · exact le_add_of_nonneg_of_le (hit_nonneg _ _ _) (by simp [hit])
  rw [flag, nearHits]
  exact le_add_of_nonneg_of_le (hit_nonneg _ _ _) (by simp [hit])

def witnessTrace (a : Fin q) : Word q → Word q
  | [] => []
  | b::y => if b = a then b::b::y else b::a::b::y

lemma witness_injective (a : Fin q) : Function.Injective (witnessTrace a) := by
  intro u v h
  cases u <;> cases v
  · rfl
  · simp only [witnessTrace] at h; split at h <;> contradiction
  · simp only [witnessTrace] at h; split at h <;> contradiction
  · simp only [witnessTrace] at h
    split at h <;> split at h <;> simp_all

lemma witness_length (a : Fin q) (y : Word q) :
    (witnessTrace a y).length ≤ y.length + 2 := by
  cases y with
  | nil => simp [witnessTrace]
  | cons b y => simp only [witnessTrace]; split <;> simp

lemma witness_sum (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    ∑ y ∈ traces q x.length,
      channel d x (witnessTrace a y) * doubleHit a (witnessTrace a y) ≤
        avg d x (doubleHit a) := by
  rw [avg_extend (Nat.le_add_right x.length 2)]
  let f := fun y => channel d x y * doubleHit a y
  have inj := (witness_injective a).injOn (s := ↑(traces q x.length))
  rw [← sum_image (f := f) inj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (mem_traces _ _).mpr ((witness_length a z).trans
      (Nat.add_le_add_right ((mem_traces _ _).mp hz) 2))
  · exact fun y _ _ => mul_nonneg (channel_nonneg hd hd' x y) (doubleHit_nonneg a y)

/-- A one-letter trace may come from any single occurrence, all with
the same probability. -/
lemma empty_suffix (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q)
    (h : d*channel d x [a] < (1-d)*channel d x []) : channel d x [a] = 0 := by
  induction x with
  | nil => simp [channel]
  | cons b x ih =>
    simp only [channel] at h
    by_cases e : a = b
    · rw [ite_eq_left e] at h
      have hp := mul_nonneg hd.le (mul_nonneg hd.le (channel_nonneg hd hd' x [a]))
      linarith
    rw [ite_eq_right e, add_zero, mul_left_comm (1-d)] at h
    rw [channel, ite_eq_right e, ih ((mul_lt_mul_iff_right₀ hd).mp h)]
    simp

lemma earlier_letter (hd : 0 < d) (hd' : d < 1) (a b : Fin q) (hab : b ≠ a)
    (x y : Word q) (h : d*channel d x (a::b::y) < (1-d)*channel d x (b::y)) :
    (1-d)*channel d x (a::b::y) ≤ d*channel d x (b::a::b::y) := by
  induction x with
  | nil => simp [channel]
  | cons c x ih =>
    simp only [channel] at h
    by_cases e : a = c
    · subst c
      rw [ite_eq_left rfl, ite_eq_right hab, add_zero] at h
      have hp := mul_nonneg hd.le (mul_nonneg hd.le (channel_nonneg hd hd' x (a::b::y)))
      linarith
    rw [ite_eq_right e, add_zero] at h
    simp only [channel, ite_eq_right e, add_zero]
    by_cases f : b = c
    · rw [ite_eq_left f]
      have hp := mul_nonneg hd.le (mul_nonneg hd.le (channel_nonneg hd hd' x (b::a::b::y)))
      linarith
    rw [ite_eq_right f, add_zero, mul_left_comm (1-d)] at h
    rw [ite_eq_right f, add_zero, mul_left_comm (1-d)]
    exact mul_le_mul_of_nonneg_left (ih ((mul_lt_mul_iff_right₀ hd).mp h)) hd.le

theorem charge (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x y : Word q)
    (h : d*channel d x (a::y) < (1-d)*channel d x y) :
    (1-d)*(d*channel d x (a::y)) ≤
      channel d x (witnessTrace a y) * doubleHit a (witnessTrace a y) := by
  cases y with
  | nil => simp [empty_suffix hd hd' a x h, witnessTrace, doubleHit, flag]
  | cons b y =>
    rw [witnessTrace]
    split
    · next e =>
      subst b
      have hp := channel_nonneg hd hd' x (a::a::y)
      apply le_trans _ (le_mul_of_one_le_right hp (triple a y))
      exact (mul_le_of_le_one_left (mul_nonneg hd.le hp) (by linarith)).trans
        (mul_le_of_le_one_left hp hd'.le)
    · next e =>
      have hp := channel_nonneg hd hd' x (b::a::b::y)
      apply le_trans _ (le_mul_of_one_le_right hp (alternating a b y))
      rw [mul_left_comm]
      apply (mul_le_mul_of_nonneg_left (earlier_letter hd hd' a b e x y h) hd.le).trans
      exact (mul_le_of_le_one_left (mul_nonneg hd.le hp) hd'.le).trans
        (mul_le_of_le_one_left hp hd'.le)

end

end TruthMines.Results.LargeAlphabetDeletion
