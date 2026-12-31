module

public import TruthMines.Results.DeletionCrossover.Decoder

/-!
# Decoding one repeated symbol and factoring traces of concatenations
-/

@[expose] public section

namespace TruthMines.Results.DeletionCrossover

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q k n : ℕ} {d : ℝ}

lemma avg_append (u x : Word q) (f : Word q → ℝ) :
    avg d (u ++ x) f = avg d u (fun w => avg d x (fun y => f (w ++ y))) := by
  induction u generalizing f with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, avg_cons, avg_cons, ih, ih]
    rfl

lemma split_positive (hd : 0 < d) (hd' : d < 1) {u x y : Word q}
    (hy : 0 < channel d (u ++ x) y) :
    ∃ w z, y = w ++ z ∧ 0 < channel d u w ∧ 0 < channel d x z := by
  induction u generalizing y with
  | nil => exact ⟨[], y, by simp, by simp [channel], by simpa using hy⟩
  | cons a u ih =>
    rw [List.cons_append] at hy
    by_cases h : 0 < channel d (u ++ x) y
    · obtain ⟨w,z,hy',hw,hz⟩ := ih h
      refine ⟨w,z,hy',?_,hz⟩
      cases w with
      | nil => exact mul_pos hd hw
      | cons b w =>
        rw [channel]
        by_cases h₁ : b = a
        · rw [ite_eq_left h₁]
          exact add_pos_of_pos_of_nonneg (mul_pos hd hw)
            (mul_nonneg (sub_nonneg.mpr hd'.le) (channel_nonneg hd hd' _ _))
        · simp only [h₁, ite_false, add_zero]
          exact mul_pos hd hw
    push Not at h
    cases y with
    | nil =>
      rw [channel] at hy
      exact False.elim ((not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hd.le h)) hy)
    | cons b y =>
      rw [channel] at hy
      have hb : 0 < (if b = a then (1-d)*channel d (u ++ x) y else 0) := by
        linarith only [hy,mul_nonpos_of_nonneg_of_nonpos hd.le h]
      split at hb
      · rename_i he
        subst b
        obtain ⟨w,z,hy',hw,hz⟩ := ih (pos_of_mul_pos_right hb (sub_nonneg.mpr hd'.le))
        refine ⟨a::w,z,by simp [hy'],?_,hz⟩
        rw [channel, ite_eq_left rfl]
        exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (channel_nonneg hd hd' _ _))
          (mul_pos (sub_pos.mpr hd') hw)
      · exact False.elim ((lt_irrefl _) hb)

lemma repeated_head {a : Fin q} {b : Fin q} {y : Word q}
    (hy : 0 < channel d (List.replicate k a) (b :: y)) (hd : 0 < d) : b = a := by
  by_contra h
  induction k with
  | zero => simp [channel] at hy
  | succ k ih =>
    rw [List.replicate_succ, channel, ite_eq_right h, add_zero] at hy
    exact ih (pos_of_mul_pos_right hy hd.le)

/-- Guess uniformly if no symbol survived. Otherwise use the first letter. -/
def letterScore (a : Fin q) (j : ℕ) (y : Word q) : ℝ :=
  if j = 0 then 1 else if y.head? = some a then q else 0

def revealed (y : Word q) : ℝ := if y = [] then 0 else log q

lemma letterScore_nonneg (a : Fin q) (j : ℕ) (y : Word q) :
    0 ≤ letterScore a j y := by unfold letterScore; split_ifs <;> positivity

lemma letterScore_sum (j : ℕ) (y : Word q) :
    ∑ a : Fin q, letterScore a j y ≤ (q:ℝ) := by
  by_cases h : j = 0
  · simp [letterScore,h]
  cases y <;> simp [letterScore,h]

lemma letterScore_true (hq : 0 < q) (hd : 0 < d) (a : Fin q) (y w : Word q)
    (hy : 0 < channel d (List.replicate k a) y) :
    0 < letterScore a y.length (y ++ w) ∧
      log (letterScore a y.length (y ++ w)) = revealed y := by
  cases y with
  | nil => simp [letterScore,revealed]
  | cons b y =>
    obtain rfl := repeated_head hy hd
    simp [letterScore, revealed, hq]

lemma revealed_avg (a : Fin q) (k : ℕ) :
    avg d (List.replicate k a) revealed = (1-d^k)*log q := by
  induction k with
  | zero => simp [revealed]
  | succ k ih =>
    rw [List.replicate_succ, avg_cons, ih, pow_succ]
    have h : (fun y : Word q => revealed (a::y)) = (fun _ => log q) := by
      funext y
      simp [revealed]
    rw [h, avg_const]
    ring

/-- The last group, which can be shorter, needs no length guess. -/
def finalGroup (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (k : ℕ) :
    Decoder q k d ((1-d^k)*log q) where
  m := 1
  encode
    | a :: _ => List.replicate k a
    | [] => []
  score
    | a :: _, y => letterScore a y.length y
    | [], _ => 0
  length z hz := by
    cases z with
    | nil => simp at hz
    | cons a z => simp
  nonneg z _ y := by
    cases z with
    | nil => exact le_rfl
    | cons a z => exact letterScore_nonneg _ _ _
  budget y := by
    rw [words_sum]
    simpa [words] using letterScore_sum y.length y
  pos z hz y hy := by
    cases z with
    | nil => simp at hz
    | cons a z => simpa using (letterScore_true hq hd a y [] hy).1
  rate z hz := by
    cases z with
    | nil => simp at hz
    | cons a z =>
      rw [← revealed_avg a k]
      apply avg_le hd hd'
      intro y hy
      simpa using (letterScore_true hq hd a y [] hy).2.symm.le

end

end TruthMines.Results.DeletionCrossover
