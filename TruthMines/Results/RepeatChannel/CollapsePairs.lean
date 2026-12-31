module

public import TruthMines.Results.RepeatChannel.RunCost
public import TruthMines.Results.RepeatChannel.Partition

/-!
# Effect of merging adjacent equal symbols on the pair statistics
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q : ℕ} {r : ℝ}

def moveCost (r : ℝ) := (1-r)⁻¹ + ((1-r)⁻¹)^2

lemma moveCost_nonneg (hr : r < 1) : 0 ≤ moveCost r := by
  have := sub_pos.mpr hr
  unfold moveCost
  positivity

lemma near_splice (hr : 0 ≤ r) (hr' : r < 1) (b : Option (Fin q))
    (x : Word q) (a : Fin q) (y : Word q) :
    |near r b (x ++ a :: y) - near r b (x ++ y)| ≤ r^x.length * (1-r)⁻¹ := by
  induction x with
  | nil =>
    simp only [List.nil_append, List.length_nil, pow_zero, one_mul]
    rw [abs_le]
    constructor <;> linarith only [near_le hr hr' b y, near_le hr hr' b (a::y),
      near_nonneg hr b y, near_nonneg hr b (a::y)]
  | cons c x ih =>
    rw [List.cons_append, List.cons_append, near, near, add_sub_add_left_eq_sub,
      ← mul_sub, abs_mul, abs_of_nonneg hr, List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih hr

lemma pairs_splice (hr : 0 ≤ r) (hr' : r < 1)
    (x : Word q) (a : Fin q) (y : Word q) :
    |pairs r (x ++ a :: y) - pairs r (x ++ y)| +
      r^x.length * ((1-r)⁻¹)^2 ≤ moveCost r := by
  induction x with
  | nil =>
    simp only [List.nil_append, List.length_nil, pow_zero, one_mul, pairs, add_sub_cancel_right,
      moveCost, abs_of_nonneg (near_nonneg hr (some a) y)]
    exact add_le_add (near_le hr hr' _ _) le_rfl
  | cons b x ih =>
    rw [List.cons_append, List.cons_append, pairs, pairs, add_sub_add_comm,
      List.length_cons, pow_succ]
    have h := near_splice hr hr' (some b) x a y
    have e : r^x.length * (1-r)⁻¹ =
        r^x.length * ((1-r)⁻¹)^2 - r^x.length * r * ((1-r)⁻¹)^2 := by
      have := sub_pos.mpr hr'
      field_simp
    rw [e] at h
    linarith only [h,ih,abs_add_le (near r (some b) (x ++ a::y) - near r (some b) (x ++ y))
      (pairs r (x ++ a::y) - pairs r (x ++ y))]

lemma find_splice (y : Word q) (h : collapse none y ≠ y) :
    ∃ (x : Word q) (a : Fin q) (t : Word q), y = x ++ a :: a :: t := by
  induction y with
  | nil => exact False.elim (h rfl)
  | cons a y ih =>
    by_cases he : collapse none y = y
    · cases y with
      | nil => simp [collapse] at h
      | cons b y =>
        by_cases hab : a = b
        · subst b
          exact ⟨[], a, y, rfl⟩
        simp only [collapse, reduceCtorEq, ite_false, List.cons.injEq, true_and] at he
        simp [collapse, hab, he] at h
    obtain ⟨x,b,t,ht⟩ := ih he
    exact ⟨a::x,b,t,by rw [ht, List.cons_append]⟩

lemma collapse_splice (b : Option (Fin q)) (x : Word q) (a : Fin q) (y : Word q) :
    collapse b (x ++ a :: a :: y) = collapse b (x ++ a :: y) := by
  induction x generalizing b with
  | nil => simp [collapse]
  | cons c x ih => simp only [List.cons_append,collapse,ih]

lemma pairs_collapse (hr : 0 ≤ r) (hr' : r < 1) (y : Word q) :
    |pairs r (collapse none y) - pairs r y| ≤ moveCost r * dups y := by
  by_cases he : collapse none y = y
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg (moveCost_nonneg hr') (dups_nonneg y)
  obtain ⟨x,a,t,hy⟩ := find_splice y he
  let z := x ++ a :: t
  have hz : z.length + 1 = y.length := by simp [z,hy,add_assoc]
  have hc : collapse none y = collapse none z := by rw [hy, collapse_splice]
  have hd : dups y = dups z + 1 := by
    have h1 := size_runs y
    rw [hc, ← hz, Nat.cast_add, Nat.cast_one] at h1
    linarith only [h1,size_runs z]
  have ht : |pairs r z - pairs r y| ≤ moveCost r := by
    rw [abs_sub_comm, hy]
    exact (le_add_of_nonneg_right
      (mul_nonneg (pow_nonneg hr x.length) (sq_nonneg ((1-r)⁻¹)))).trans
        (pairs_splice hr hr' x a (a::t))
  have hu := pairs_collapse hr hr' z
  rw [hc, hd, mul_add, mul_one]
  exact (abs_sub_le _ (pairs r z) _).trans (add_le_add hu ht)
termination_by y.length

end

end TruthMines.Results.RepeatChannel
