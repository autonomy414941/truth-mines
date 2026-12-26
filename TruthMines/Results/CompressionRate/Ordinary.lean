module

public import TruthMines.Results.CompressionRate.Basic

/-!
# Ordinary messages and the reserved part of the table

The default for a block depends on the number of earlier messages
larger than the VC dimension. An ordinary encoder sends the disagreements
with this default. Each step rules out one prescribed large set of marks.
This will let us switch decoders without sending auxiliary information.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open CubeJoin
open scoped symmDiff

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}

/-- Positions at which the sample domain is larger than the VC dimension. -/
def large (s : Fin n → Obs F) : Finset (Fin n) :=
  univ.filter (fun i => F.vcDim < (s i).1.card)

omit [Fintype X] in
@[simp] theorem mem_large {s : Fin n → Obs F} {i : Fin n} :
    i ∈ large s ↔ F.vcDim < (s i).1.card := by simp [large]

/-- At step j, reserve the j-th subset if it is large enough. -/
def listed (X : Type*) [Fintype X] (j : ℕ) : Finset X :=
  if h : j < Fintype.card (Finset X) then (Fintype.equivFin (Finset X)).symm ⟨j,h⟩
  else ∅

omit [DecidableEq X] in
theorem listed_index (R : Finset X) :
    listed X ((Fintype.equivFin (Finset X)) R).val = R := by
  rw [listed, dite_eq_left (Fin.isLt _)]
  exact Equiv.symm_apply_apply _ _

/-- Number of earlier blocks carrying more than d marks. -/
def index (d : ℕ) (u : Word X n) (i : Fin n) : ℕ :=
  (univ.filter (fun j => j < i ∧ d < (u j).card)).card

/-- A message that can never be sent by the ordinary rule. -/
def Special (F : Finset (Finset X)) (u : Word X n) : Prop :=
  ∃ i, F.vcDim < (u i).card ∧ u i = listed X (index F.vcDim u i)

def ordinary (F : Finset (Finset X)) (u : Word X n) : Word X n :=
  fun i => mask F (listed X (index F.vcDim u i)) ∆ u i

/-- Successively choose marks, since each step depends only on earlier choices. -/
private theorem choose_marks (s : Fin n → Obs F) (A : Finset (Fin n)) :
    ∃ u : Word X n, ∀ i ∈ A, u i =
      marks (s i).1 ((s i).1 ∩ (s i).2.val) (mask F (listed X (index F.vcDim u i))) := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | insert i A hi ih =>
    obtain ⟨u, hu⟩ := ih
    let T := marks (s i).1 ((s i).1 ∩ (s i).2.val) (mask F (listed X (index F.vcDim u i)))
    let v := Function.update u i T
    have same (j : Fin n) (hj : j ≤ i) : index F.vcDim v j = index F.vcDim u j := by
      unfold index
      congr 1
      ext k
      by_cases hk : k < j
      · simp [v, Function.update_of_ne (hk.trans_le hj).ne]
      · simp [hk]
    refine ⟨v, fun j hj => ?_⟩
    rcases mem_insert.1 hj with rfl | hj
    · rw [same _ le_rfl]
      exact Function.update_self _ _ _
    · rw [same _ (hi _ hj).le]
      exact (Function.update_of_ne (hi _ hj).ne _ _).trans (hu _ hj)

/-- The ordinary rule costs at most d in each small block and at most
the domain size elsewhere. It avoids every special message. -/
theorem ordinary_covers (s : Fin n → Obs F) :
    ∃ u : Word X n, ¬Special F u ∧ cost u ≤ n * F.vcDim + (large s).card * Fintype.card X ∧
      ∀ i, Hit (s i) (u i) (ordinary F u i) := by
  obtain ⟨u, hu⟩ := choose_marks s univ
  have sub (i : Fin n) : u i ⊆ (s i).1 := by
    rw [hu i (mem_univ i)]
    exact inter_subset_left
  refine ⟨u, ?_, ?_, fun i => ⟨sub i, ?_⟩⟩
  · rintro ⟨i, hcard, he⟩
    rw [he] at hcard
    exact marks_ne (s i).2.property (s i).1 _ hcard ((hu i (mem_univ i)).symm.trans he)
  · have bound (i : Fin n) :
        (u i).card ≤ F.vcDim + if i ∈ large s then Fintype.card X else 0 := by
      split
      · exact le_add_left (card_le_univ _)
      · rename_i h
        rw [add_zero]
        exact (card_le_card (sub i)).trans (le_of_not_gt (mt mem_large.2 h))
    unfold cost
    apply (sum_le_sum (s := univ) (fun i _ => bound i)).trans
    rw [sum_add_distrib, ← sum_filter]
    simp [large]
  · unfold ordinary
    rw [hu i (mem_univ i)]
    exact marks_correct _ _ _

end

end TruthMines.Results.CompressionRate
