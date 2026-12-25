module

public import TruthMines.Results.HighGirthDegeneracy.Peel

/-!
# Repeated independent sets and the surviving witnesses
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

open TruthMines.Results.HighGirthDegeneracy

variable {V : Type*} {A : OrderData V} {s k q r d t : ℕ} {W X Y : Finset V}

variable [Fintype V] {a : ℚ} {J : Finset (Finset V)}

theorem rounds (limit : ∀ x, #(A.pred x) ≤ d) (tree : A.Branches (k+2))
    (marks : A.Marked k t J) (lo : 0 ≤ a) (hi : a ≤ 1/4)
    (budget : 16*a^2*(1+4*a)^d ≤ a/2) (q : ℕ) :
    ∃ X, A.Paint X q ∧
      ((#(J.filter fun U => Disjoint U X) : ℕ) : ℚ) ≤ #J * ((1-a/2)^t)^q := by
  induction q generalizing J with
  | zero => exact ⟨∅, paint_empty A 0, by simp⟩
  | succ q ih =>
    obtain ⟨I, quiet, one⟩ := Stage.one_round limit tree marks lo hi budget
    let J' := J.filter fun U => Disjoint U I
    have marks' : A.Marked k t J' := fun U hu => marks U (mem_filter.mp hu).1
    obtain ⟨X, col, many⟩ := ih marks'
    refine ⟨X ∪ I, col.union quiet.paint, ?_⟩
    have eq : J.filter (fun U => Disjoint U (X ∪ I)) = J'.filter (fun U => Disjoint U X) := by
      ext U
      simp only [mem_filter, J', disjoint_union_right]
      tauto
    rw [eq, pow_succ', ← mul_assoc]
    exact many.trans (mul_le_mul_of_nonneg_right one
      (pow_nonneg (pow_nonneg (by linarith) _) _))

/-- Include all t-subsets of all the kth generations. Duplicates are harmless. -/
def marks (A : OrderData V) (k t : ℕ) : Finset (Finset V) :=
  univ.biUnion fun v => powersetCard t (A.layer k v)

theorem marked (A : OrderData V) (k t : ℕ) : A.Marked k t (A.marks k t) := by
  intro U hu
  obtain ⟨v, _, h⟩ := mem_biUnion.mp hu
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp h
  exact ⟨hc, v, hs⟩

theorem marks_card (limit : ∀ x, #(A.pred x) ≤ d) (k t : ℕ) :
    #(A.marks k t) ≤ Fintype.card V * 2^(d^k) := by
  refine card_biUnion_le.trans ?_
  have h (x : V) (_ : x ∈ (univ : Finset V)) :
      #(powersetCard t (A.layer k x)) ≤ 2^(d^k) := by
    have sub : powersetCard t (A.layer k x) ⊆ (A.layer k x).powerset :=
      fun U hu => mem_powerset.mpr (mem_powersetCard.mp hu).1
    refine (card_le_card sub).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (A.layer_card limit k x)
  simpa using sum_le_card_nsmul univ (fun v => #(powersetCard t (A.layer k v))) (2^(d^k)) h

theorem hit_all (limit : ∀ x, #(A.pred x) ≤ d) (tree : A.Branches (k+2))
    (lo : 0 ≤ a) (hi : a ≤ 1/4) (budget : 16*a^2*(1+4*a)^d ≤ a/2)
    (enough : (Fintype.card V : ℚ) * 2^(d^k) * ((1-a/2)^t)^q < 1) :
    ∃ X, A.Paint X q ∧ ∀ x, #(A.layer k x \ X) < t := by
  obtain ⟨X, col, bound⟩ := rounds limit tree (A.marked k t) lo hi budget q
  have hc : (#(A.marks k t) : ℚ) ≤ Fintype.card V * 2^(d^k) := by
    exact_mod_cast marks_card limit k t
  have lt := lt_of_le_of_lt (bound.trans (mul_le_mul_of_nonneg_right hc
    (pow_nonneg (pow_nonneg (by linarith : 0 ≤ 1-a/2) t) q))) enough
  refine ⟨X, col, ?_⟩
  intro x
  by_contra! h
  obtain ⟨U, hu⟩ := powersetCard_nonempty.mpr h
  obtain ⟨sub, eq⟩ := mem_powersetCard.mp hu
  have mem : U ∈ A.marks k t := mem_biUnion.mpr ⟨x, mem_univ x,
    mem_powersetCard.mpr ⟨sub.trans sdiff_subset, eq⟩⟩
  have dis : Disjoint U X := disjoint_left.mpr fun _ hy => (mem_sdiff.mp (sub hy)).2
  have pos : 1 ≤ #((A.marks k t).filter fun U => Disjoint U X) :=
    card_pos.mpr ⟨U, mem_filter.mpr ⟨mem, dis⟩⟩
  exact lt.not_ge (by exact_mod_cast pos)

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData (rounds marks marked marks_card hit_all)
end OrderData

end TruthMines.Results.HighGirthDegeneracy
