module

public import TruthMines.Results.RecoveringSets.Step

/-!
# Coupling along a short projection

Expose the projection one bit at a time. Previously exposed bits
are observation-measurable, so their product means persist.
The complementary coordinates only need the uniform bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringSets

open Finset Real
open TruthMines.Core.InformationTheory
open scoped Classical
open TruthMines.Sandglass
open TruthMines.Sandglass.Antithetic

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I]

variable (X : Ω → Finset I)

private theorem partial_bound (s : Finset I) :
    ∃ q : Controlled (Law.uniform Ω), Small q ∧
      2 * (Law.uniform Ω).entropy + 0.042 * (Law.uniform Ω).info (Law.proj X s) +
        (∑ i ∈ s, debit q X i) ≤ q.joint.entropy + 0.01583 * s.card := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Controlled.independent _,initial _,by simp [independent_entropy]⟩
  | @insert i s hi ih =>
    obtain ⟨q,hq,hh⟩ := ih
    let o := Law.proj X s
    let q' := expose X i o q
    have hr (j : I) (hj : j ∈ s) :
        productMean q'.joint (miss X j) = productMean q.joint (miss X j) := by
      apply q.retained o (signals X i o (Law.uniform Ω))
      intro a b hab
      have ha := Finset.ext_iff.mp hab j
      simp only [o,Law.proj,mem_inter,hj,and_true] at ha
      simp [miss,off,ha]
    have he : ∑ j ∈ s, debit q' X j = ∑ j ∈ s, debit q X j :=
      sum_congr rfl fun j hj ↦ by unfold debit; rw [hr j hj]
    refine ⟨q',hq.step X i o,?_⟩
    rw [sum_insert hi,he,Law.grow,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hc := balance X i o hq
    unfold q' o
    unfold o at hc
    linarith only [hh,hc]

theorem coupled (s : Finset I) :
    ∃ q : Controlled (Law.uniform Ω),
      2 * log (Fintype.card Ω) + 0.042 * (Law.uniform Ω).info (Law.proj X s) +
        (∑ i, debit q X i) ≤ q.joint.entropy + 0.01583 * s.card := by
  obtain ⟨q,hq,hh⟩ := partial_bound X s
  rw [Law.entropy_uniform] at hh
  have hc : ∑ i ∈ sᶜ, debit q X i ≤ 0 := by
    apply sum_nonpos
    intro i _
    unfold debit
    linarith only [hq.basic X i]
  refine ⟨q,?_⟩
  rw [← sum_add_sum_compl s]
  linarith only [hh,hc]

end TruthMines.RecoveringSets
