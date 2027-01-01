module

public import TruthMines.Results.MatrixTrace.Separation

/-!
# A single decoder for an entire matrix family
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {n k : ℕ} {U : Grid} {L : ℝ}

open scoped Classical

variable {ι μ : Type}

lemma finite_decoder [Inhabited ι] (A : Finset ι) (T : ι → Experiment μ)
    (hL : 0 ≤ L) (m : ℕ)
    (h : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y →
      ∃ f : μ → ℝ, bounded f ∧ 2*exp (-L) ≤ (T X).E f - (T Y).E f) :
    ∃ D : List μ → ι, ∀ X ∈ A, prob (sample (T X) m) (fun u => D u ≠ X) ≤
      ((A.card:ℝ)*A.card)*(2*exp (-(exp (-L)^2)*m/8)) := by
  have he (a : ι × ι) : ∃ f : μ → ℝ, bounded f ∧
      (a.1 ∈ A → a.2 ∈ A → a.1 ≠ a.2 → 2*exp (-L) ≤ (T a.1).E f - (T a.2).E f) := by
    by_cases ha : a.1 ∈ A ∧ a.2 ∈ A ∧ a.1 ≠ a.2
    · obtain ⟨f,hf,hg⟩ := h _ ha.1 _ ha.2.1 ha.2.2
      exact ⟨f,hf,fun _ _ _ => hg⟩
    exact ⟨fun _ => 0,fun _ => by simp,fun hx hy hn => (ha ⟨hx,hy,hn⟩).elim⟩
  choose W hw hg using he
  let fits (u : List μ) (X : ι) := X ∈ A ∧ ∀ a ∈ A ×ˢ A,
    |total (W a) u - m * (T X).E (W a)| < exp (-L)*m
  have unique (u : List μ) (X Y : ι) (hx : fits u X) (hy : fits u Y) : X = Y := by
    by_contra hn
    have ha : (X,Y) ∈ A ×ˢ A := mem_product.mpr (And.intro hx.1 hy.1)
    have h₁ := abs_lt.mp (hx.2 (X,Y) ha)
    have h₂ := abs_lt.mp (hy.2 (X,Y) ha)
    linarith only [h₁.1,h₂.2,mul_le_mul_of_nonneg_left (hg (X,Y) hx.1 hy.1 hn)
      (Nat.cast_nonneg (α := ℝ) m)]
  let D (u : List μ) := if h : ∃ X, fits u X then h.choose else default
  refine ⟨D,fun X hx => ?_⟩
  have hu := prob_union (sample (T X) m) (A ×ˢ A)
    (fun a u => exp (-L)*m ≤ |total (W a) u - m * (T X).E (W a)|)
    (fun a _ => sample_tail _ (hw a) (exp_pos _).le
      ((exp_le_one_iff.mpr (by linarith)).trans (by norm_num)) m)
  rw [card_product,Nat.cast_mul] at hu
  refine (prob_mono ?_).trans hu
  intro u _ hn
  by_contra! hh
  have he : ∃ Y, fits u Y := ⟨X,hx,hh⟩
  rw [show D u = he.choose from dite_eq_left he] at hn
  exact hn (unique _ _ _ he.choose_spec ⟨hx,hh⟩)

def candidates (n : ℕ) : ℕ → Finset Grid
  | 0 => {[]}
  | k+1 => (words 2 n ×ˢ candidates n k).image fun t => t.1 :: t.2

lemma candidate_iff : U ∈ candidates n k ↔ U.length = k ∧ ∀ x ∈ U, x.length = n := by
  induction k generalizing U with
  | zero => cases U <;> simp [candidates]
  | succ k ih =>
    cases U with
    | nil => simp [candidates]
    | cons x U => simp [candidates,ih,and_assoc,and_left_comm]

lemma candidate_card (n k : ℕ) : (candidates n k).card ≤ (2^n)^k := by
  induction k with
  | zero => simp [candidates]
  | succ k ih =>
    rw [candidates,pow_succ']
    refine card_image_le.trans ?_
    rw [card_product,card_words]
    exact Nat.mul_le_mul_left _ ih

end

end TruthMines.Results.MatrixTrace
