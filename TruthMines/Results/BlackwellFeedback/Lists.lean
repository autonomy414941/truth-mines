module

public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic coloring with uniformly short lists

Given finitely many sets of at most D possible messages, count
colorings with L+1 messages of a common color in any one set.
This union bound guarantees one map that works for every list
and every color simultaneously.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset
open scoped Classical

variable {A C I : Type} [Fintype A] [Fintype C] [Fintype I]

def cylinder (s : Finset A) (c : C) : Finset (A → C) :=
  Fintype.piFinset (fun a ↦ if a ∈ s then {c} else univ)

theorem cylinder_card (s : Finset A) (c : C) :
    (cylinder s c).card * Fintype.card C ^ s.card = Fintype.card C ^ Fintype.card A := by
  have he (a : A) : (if a ∈ s then ({c} : Finset C) else univ).card =
      if a ∈ s then 1 else Fintype.card C := by split <;> simp
  rw [cylinder,Fintype.card_piFinset]
  simp_rw [he]
  have hs : univ.filter (fun a ↦ a ∉ s) = sᶜ := by ext; simp
  rw [prod_ite,prod_const_one,one_mul,hs,prod_const,← pow_add,card_compl,
    Nat.sub_add_cancel (card_le_univ _)]

theorem coloring [Nonempty C] (s : I → Finset A) {L D : ℕ} (hs : ∀ i, (s i).card ≤ D)
    (ht : Fintype.card I * D^(L+1) < Fintype.card C ^ L) :
    ∃ f : A → C, ∀ i c, ((s i).filter (fun a ↦ f a = c)).card ≤ L := by
  let M := Fintype.card C
  let N := M ^ Fintype.card A
  have hm : 0 < M := Fintype.card_pos
  have hn : 0 < N := by unfold N; positivity
  let bad (p : I × C) := ((s p.1).powersetCard (L+1)).biUnion fun t ↦ cylinder t p.2
  have hbad (p : I × C) : (bad p).card * M^(L+1) ≤ D^(L+1) * N := by
    refine (Nat.mul_le_mul_right _ (card_biUnion_le (t := fun t ↦ cylinder t p.2))).trans ?_
    rw [sum_mul]
    calc
      _ = ∑ _ ∈ (s p.1).powersetCard (L+1), N := by
        apply sum_congr rfl
        intro t ht
        rw [← (mem_powersetCard.mp ht).2]
        exact cylinder_card _ _
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,card_powersetCard]
        exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (hs _) _))
  have hb : (univ.biUnion bad).card * M^(L+1) < N * M^(L+1) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    apply lt_of_le_of_lt (sum_le_sum (fun p _ ↦ hbad p))
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_prod]
    have hl := Nat.mul_lt_mul_of_pos_right ht (Nat.mul_pos hm hn)
    change Fintype.card I * M * (D^(L+1)*N) < _
    rw [pow_succ M L]
    convert hl using 1 <;> unfold M <;> ring
  have hlt : (univ.biUnion bad).card < (univ : Finset (A → C)).card := by
    rw [card_univ,Fintype.card_fun]
    exact lt_of_mul_lt_mul_right hb (Nat.zero_le _)
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨f,fun i c ↦ ?_⟩
  by_contra! h
  obtain ⟨t,ht',htc⟩ := exists_subset_card_eq (show L+1 ≤ _ from h)
  apply hf
  refine mem_biUnion.mpr ⟨(i,c),mem_univ _,mem_biUnion.mpr ⟨t,?_,?_⟩⟩
  · exact mem_powersetCard.mpr ⟨ht'.trans (filter_subset _ _),htc⟩
  · apply Fintype.mem_piFinset.mpr
    intro a
    by_cases ha : a ∈ t
    · simpa [ha] using (mem_filter.mp (ht' ha)).2
    · simp [ha]


end TruthMines.BMC.Feedback
