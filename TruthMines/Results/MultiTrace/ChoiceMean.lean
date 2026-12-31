module

public import TruthMines.Results.MultiTrace.Pop

/-!
# Summing over possible starts and their waiting times
-/

@[expose] public section

namespace TruthMines.Results.MultiTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real LargeAlphabetDeletion

variable {α : Type} {t : ℕ} {d : ℝ}

open scoped Classical in
def possible (a : Mark t) (s : Skeleton t) : ℝ := if candidate s a then 1 else 0

def misses (P : Experiment (Mark t)) (a : Mark t) := P.E (separate a)
def second (P : Experiment (Mark t)) := P.E (fun a => (misses P a)^2)

lemma misses_nn (P : Experiment (Mark t)) (a : Mark t) : 0 ≤ misses P a :=
  P.nonneg fun _ => by unfold separate; split <;> norm_num

lemma possible_step (P : Experiment (Mark t)) (a : Mark t) (n : ℕ) :
    (shapes P (n+1)).E (possible a) ≤ P.mass a + misses P a * (shapes P n).E (possible a) := by
  classical
  have he (b : Mark t) (w : Frames t) :
      possible a (shape (b::w)) ≤ (if a = b then 1 else 0) +
        separate a b * possible a (shape w) := by
    unfold possible separate
    by_cases h : candidate (shape (b::w)) a
    · rcases candidate_step h with rfl|⟨hs,hw⟩
      · simp only [ite_true,h]
        split_ifs <;> norm_num
      simp [h,hs,hw]
      split <;> norm_num
    split_ifs <;> norm_num
  rw [shapes,eval_push,sample_succ]
  apply (P.mono fun b => (sample P n).mono (he b)).trans
  simp only [Experiment.add,Experiment.point_const,Experiment.mul]
  rw [emul_right]
  apply add_le_add _ le_rfl
  rw [Experiment.mass]
  apply P.mono
  intro b
  by_cases h : a = b <;> simp [h]

lemma possible_bound (P : Experiment (Mark t)) (a : Mark t) (n : ℕ)
    (hd : d < 1) (hm : a ≠ blank t → misses P a ≤ d) :
    (shapes P n).E (possible a) ≤
      P.mass a * (1 + misses P a + (misses P a)^2 / (1-d)) := by
  have hr := misses_nn P a
  have hs := P.mass_nonneg a
  have hd' := sub_pos.mpr hd
  by_cases ha : a = blank t
  · have he (s : Skeleton t) : ¬candidate s a := fun h => h.1 ha
    rw [show possible a = fun _ => 0 by funext s; exact ite_eq_right (he s),Experiment.const]
    positivity
  induction n with
  | zero =>
    simp only [shapes,eval_push,sample_nil,possible,candidate_nil,ite_false]
    positivity
  | succ n ih =>
    apply (possible_step P a n).trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hr)).trans
    suffices h : 1 + misses P a * (1 + misses P a + (misses P a)^2 / (1-d)) ≤
        1 + misses P a + (misses P a)^2 / (1-d) by
      linarith only [mul_le_mul_of_nonneg_left h hs]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (hm ha) (sq_nonneg (misses P a))]

lemma full_sum [Fintype α] (P : Experiment α) (f : α → ℝ) :
    P.E f = ∑ a, P.mass a * f a := by
  obtain ⟨s,h⟩ := P.expand
  exact P.expand_on h (subset_univ _) f

lemma choices_mean (P : Experiment (Mark t)) (n : ℕ)
    (hd : d < 1) (hm : ∀ a, a ≠ blank t → misses P a ≤ d) :
    (shapes P n).E (fun s => (choices s).card) ≤
      1 + pairChance P + second P / (1-d) := by
  classical
  have he (s : Skeleton t) : ((choices s).card:ℝ) = ∑ a, possible a s := by
    simp [possible,choices]
  simp_rw [he]
  rw [Experiment.sum]
  apply (sum_le_sum (s := univ) (fun a _ => possible_bound P a n hd (hm a))).trans
  rw [← full_sum P,Experiment.add,Experiment.add,Experiment.const]
  unfold pairChance second misses
  simp only [div_eq_mul_inv,emul_right]
  exact le_rfl

lemma shapes_lower (P : Experiment (Mark t)) (h : P.mass (blank t) = 0)
    (hd : d < 1) (hm : ∀ a, a ≠ blank t → misses P a ≤ d) (n : ℕ) :
    n * (entropy P - log 2 * (pairChance P + second P / (1-d))) ≤ entropy (shapes P n) := by
  induction n with
  | zero => simp [shapes_nil]
  | succ n ih =>
    have hu := gap_choices P h n
    rw [gap] at hu
    have hh := mul_le_mul_of_nonneg_left (choices_mean P (n+1) hd hm)
      (show 0 ≤ log 2 from log_nonneg (by norm_num))
    rw [Nat.cast_succ]
    linarith only [hu,hh,ih]

end

end TruthMines.Results.MultiTrace
