module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Events, bounded tests and unions for finite experiments
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests
open TruthMines.Core.InformationTheory.UniformAverage (ind ind_nonneg ind_le_one)

variable {α β : Type} {P : Experiment α} {A B : α → Prop}

open scoped Classical

lemma prob_mono (h : ∀ a, 0 < P.mass a → A a → B a) : prob P A ≤ prob P B := by
  apply P.mono_mass
  intro a ha
  by_cases hA : A a
  · simp [ind,hA,h a ha hA]
  simpa [ind,hA] using ind_nonneg (B a)

lemma prob_le (P : Experiment α) (A : α → Prop) : prob P A ≤ 1 := P.upper fun _ => ind_le_one _

lemma prob_ge (P : Experiment α) (A : α → Prop) : 0 ≤ prob P A := P.nonneg fun _ => ind_nonneg _

lemma prob_or (P : Experiment α) (A B : α → Prop) :
    prob P (fun a => A a ∨ B a) ≤ prob P A + prob P B := by
  unfold prob
  rw [← P.add]
  apply P.mono
  intro a
  by_cases h : A a
  · simpa [ind,h] using ind_nonneg (B a)
  simp [ind,h]

lemma prob_union (P : Experiment α) (s : Finset β) (F : β → α → Prop) {b : ℝ}
    (h : ∀ i ∈ s, prob P (F i) ≤ b) :
    prob P (fun a => ∃ i ∈ s, F i a) ≤ s.card * b := by
  calc
    _ ≤ P.E (fun a => ∑ i ∈ s, ind (F i a)) := by
      apply P.mono
      intro a
      by_cases ha : ∃ i ∈ s, F i a
      · obtain ⟨i,hi,hf⟩ := ha
        refine (ind_le_one _).trans ?_
        simpa only [ind,ite_eq_left hf] using
          single_le_sum (f := fun j => ind (F j a)) (fun j _ => ind_nonneg _) hi
      rw [ind,ite_eq_right ha]
      exact sum_nonneg fun _ _ => ind_nonneg _
    _ ≤ _ := by
      rw [P.sum]
      simpa only [sum_const,nsmul_eq_mul,prob] using
        (sum_le_sum h : (∑ i ∈ s, prob P (F i)) ≤ ∑ _ ∈ s, b)

lemma prob_push (P : Experiment α) (g : α → β) (B : β → Prop) :
    prob (push P g) B = prob P (fun a => B (g a)) := rfl

lemma bad_mean {f g : α → ℝ} (hf : bounded f) (hg : bounded g)
    (h : ∀ a, 0 < P.mass a → ¬ A a → f a = g a) :
    |P.E f - P.E g| ≤ 2 * prob P A := by
  rw [← P.sub,prob,← P.mul]
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← eneg]
    apply P.mono_mass
    intro a ha
    by_cases hA : A a
    · simp only [ind, ite_eq_left hA]
      linarith [(abs_le.mp (hf a)).1, (abs_le.mp (hg a)).2]
    simp [ind,hA,h a ha hA]
  apply P.mono_mass
  intro a ha
  by_cases hA : A a
  · simp only [ind,ite_eq_left hA]
    linarith [(abs_le.mp (hf a)).2, (abs_le.mp (hg a)).1]
  simp [ind,hA,h a ha hA]

lemma markov {f : α → ℝ} {a : ℝ} (hf : ∀ x, 0 < P.mass x → 0 ≤ f x)
    (ha : 0 < a) (h : ∀ x, 0 < P.mass x → A x → a ≤ f x) :
    prob P A ≤ P.E f / a := by
  rw [le_div_iff₀ ha,prob,← emul_right]
  apply P.mono_mass
  intro x hx
  by_cases hA : A x
  · simpa [ind,hA] using h x hx hA
  simpa [ind,hA] using hf x hx

end

end TruthMines.Results.AverageTrace
