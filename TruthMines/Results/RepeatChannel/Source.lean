module

public import TruthMines.Results.RepeatChannel.Partition

/-!
# A uniform source avoiding nearby equal symbols

Generate from right to left, choosing uniformly from the letters absent in
the next K positions. The cost and the estimates below include the ends.
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d : ℝ}

def free (K : ℕ) (x : Word q) := univ \ window K x

@[simp] lemma mem_free (K : ℕ) (a : Fin q) (x : Word q) :
    a ∈ free K x ↔ a ∉ window K x := by simp [free]

def choices (K : ℕ) (x : Word q) : ℝ := ((free K x).card:ℝ)

lemma degree_id (K : ℕ) (x : Word q) :
    choices K x + (window K x).card = q := by
  have he := card_sdiff_add_card_eq_card (subset_univ (window K x))
  rw [card_univ, Fintype.card_fin] at he
  unfold choices free
  exact_mod_cast he

lemma degree_ge (K : ℕ) (x : Word q) :
    (q:ℝ)-K ≤ choices K x := by
  have h : ((window K x).card : ℝ) ≤ K := by exact_mod_cast window_card K x
  linarith only [h,degree_id K x]

lemma degree_pos (hk : K < q) (x : Word q) : 0 < choices K x :=
  (sub_pos.mpr (by exact_mod_cast hk : (K:ℝ) < q)).trans_le (degree_ge _ _)

def chance (K : ℕ) (a : Fin q) (x : Word q) : ℝ :=
  if a ∈ free K x then (choices K x)⁻¹ else 0

def sourceWeight (K : ℕ) : Word q → ℝ
  | [] => 1
  | a :: x => sourceWeight K x * chance K a x

lemma chance_nn (K : ℕ) (a : Fin q) (x : Word q) : 0 ≤ chance K a x :=
  ite_nonneg (by unfold choices; positivity) le_rfl

lemma chance_sum (hk : K < q) (x : Word q) : ∑ a : Fin q, chance K a x = 1 := by
  simp only [chance, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (degree_pos hk x).ne'

lemma chance_bound (hk : K < q) (a : Fin q) (x : Word q) :
    chance K a x ≤ (choices K x)⁻¹ := by
  unfold chance
  split
  · exact le_rfl
  exact (inv_pos.mpr (degree_pos hk x)).le

lemma source_nn (K : ℕ) (x : Word q) : 0 ≤ sourceWeight K x := by
  induction x with
  | nil => exact zero_le_one
  | cons a x ih => exact mul_nonneg ih (chance_nn _ _ _)

lemma source_free {x : Word q} {a : Fin q} (h : 0 < sourceWeight K (a::x)) :
    a ∉ window K x ∧ 0 < sourceWeight K x := by
  rw [sourceWeight] at h
  have he := pos_of_mul_pos_right h (source_nn K x)
  refine ⟨?_,pos_of_mul_pos_left h (chance_nn _ _ _)⟩
  by_contra ht
  simp [chance,ht] at he

def source (hk : K < q) (n : ℕ) : Law q n where
  p := sourceWeight K
  nonneg x _ := source_nn K x
  total := by
    induction n with
    | zero => simp [words, sourceWeight]
    | succ n ih =>
      rw [words_sum, sum_comm]
      simp only [sourceWeight, ← mul_sum, chance_sum hk, mul_one, ih]

def draw (hk : K < q) (n : ℕ) := input (source hk n)

lemma draw_zero (hk : K < q) (f : Word q → ℝ) : (draw hk 0).E f = f [] := by
  change (∑ x ∈ words q 0, sourceWeight K x * f x) = _
  simp [words,sourceWeight]

lemma draw_step (hk : K < q) (n : ℕ) (f : Word q → ℝ) :
    (draw hk (n+1)).E f = (draw hk n).E (fun x =>
      ∑ a : Fin q, chance K a x * f (a::x)) := by
  change (∑ x ∈ words q (n+1), sourceWeight K x * f x) = _
  rw [words_sum, sum_comm]
  simp only [sourceWeight, mul_assoc, ← mul_sum]
  rfl

lemma draw_mono (hk : K < q) (n : ℕ) {f g : Word q → ℝ}
    (h : ∀ x : Word q, x.length = n → 0 < sourceWeight K x → f x ≤ g x) :
    (draw hk n).E f ≤ (draw hk n).E g :=
  input_mono (source hk n) fun x hx => h x ((mem_words ..).mp hx)

lemma draw_length (hk : K < q) (n : ℕ) : (draw hk n).E (fun x => x.length) = n := by
  rw [← (draw hk n).const (n:ℝ)]
  apply le_antisymm <;> apply draw_mono <;> intro x hx _ <;> simp [hx]

lemma draw_additive (hk : K < q) (n : ℕ) (f : Word q → ℝ) (g : Fin q → Word q → ℝ)
    (c : ℝ) (h0 : f [] = 0)
    (he : ∀ a x, f (a::x) = g a x + f x)
    (hg : ∀ x, ∑ a : Fin q, chance K a x * g a x ≤ c) :
    (draw hk n).E f ≤ n*c := by
  induction n with
  | zero => simp [draw_zero,h0]
  | succ n ih =>
    rw [draw_step]
    have eq (x : Word q) :
        ∑ a : Fin q, chance K a x * f (a::x) =
          ∑ a : Fin q, chance K a x * g a x + f x := by
      simp only [he,mul_add,sum_add_distrib,← sum_mul,chance_sum hk,one_mul]
    simp_rw [eq]
    rw [Experiment.add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ c]
    exact add_le_add ((draw hk n).upper hg) ih

end

end TruthMines.Results.RepeatChannel
