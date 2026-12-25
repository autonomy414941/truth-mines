module

public import TruthMines.Results.HighGirthDegeneracy.Palette

/-!
# Peeling an uncolored set into low-degeneracy classes
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Core.Combinatorics.OrderData

open TruthMines.Results.HighGirthDegeneracy

variable {V : Type*} {A : OrderData V} {s k q r d t : ℕ} {W X Y : Finset V}

/-- Keep only vertices with at least s predecessors still present. -/
def core (A : OrderData V) (W : Finset V) (s : ℕ) : ℕ → Finset V
  | 0 => W
  | n+1 => (core A W s n).filter fun x => s ≤ #(A.pred x ∩ core A W s n)

theorem core_step (n : ℕ) : A.core W s (n+1) ⊆ A.core W s n :=
  filter_subset _ _

theorem core_sub (n : ℕ) : A.core W s n ⊆ W := by
  induction n with
  | zero => exact Subset.refl W
  | succ n ih => exact (core_step n).trans ih

/-- A surviving vertex has at least s^n distinct predecessors n steps away. -/
theorem core_large (tree : A.Branches (k+2)) {n : ℕ} (depth : n ≤ k)
    {x : V} (hx : x ∈ A.core W s n) : s^n ≤ #(A.layer n x ∩ W) := by
  induction n generalizing x with
  | zero =>
    have h : x ∈ W := hx
    simp [layer, h]
  | succ n ih =>
    let Y := A.pred x ∩ A.core W s n
    let B (y) := A.layer n y ∩ W
    have many : s ≤ #Y := (mem_filter.mp hx).2
    have disj : (Y : Set V).PairwiseDisjoint B := by
      intro y hy z hz hne
      refine disjoint_left.mpr fun w hwy hwz => hne ?_
      exact tree (mem_inter.mp hy).1 (mem_inter.mp hz).1 (by omega : n < k+2) (by omega)
        (mem_inter.mp hwy).1 (mem_inter.mp hwz).1
    have sub : Y.biUnion B ⊆ A.layer (n+1) x ∩ W := by
      intro z hz
      obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hz
      exact mem_inter.mpr ⟨A.mem_step.mpr ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hz).1⟩,
        (mem_inter.mp hz).2⟩
    rw [pow_succ']
    refine (Nat.mul_le_mul_right (s^n) many).trans (le_trans ?_ (card_le_card sub))
    rw [card_biUnion disj]
    have hh := sum_le_sum (s := Y) (f := fun _ => s^n) (g := fun y => #(B y))
      (fun y hy => ih (by omega) (mem_inter.mp hy).2)
    simpa using hh

theorem paint_layers (cost : ∀ X ⊆ W, (∀ x ∈ X, #(A.pred x ∩ X) < s) → A.Paint X q)
    (n : ℕ) : A.Paint (W \ A.core W s n) (n*q) := by
  induction n with
  | zero => simpa [core] using paint_empty A 0
  | succ n ih =>
    let X := A.core W s n \ A.core W s (n+1)
    have h : A.Paint X q := by
      apply cost X ((sdiff_subset).trans (core_sub n))
      intro x hx
      have deg : #(A.pred x ∩ A.core W s n) < s := by
        by_contra! h
        exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)
      exact lt_of_le_of_lt (card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)) deg
    rw [Nat.succ_mul]
    refine (ih.union h).mono ?_ le_rfl
    intro x hx
    obtain ⟨hw, hn⟩ := mem_sdiff.mp hx
    by_cases hm : x ∈ A.core W s n
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hm, hn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, hm⟩)

theorem paint_residual (tree : A.Branches (k+2))
    (thin : ∀ x, #(A.layer k x ∩ W) < s^k)
    (cost : ∀ X ⊆ W, (∀ x ∈ X, #(A.pred x ∩ X) < s) → A.Paint X q) :
    A.Paint W (k*q) := by
  have e : A.core W s k = ∅ :=
    eq_empty_of_forall_notMem fun x hx => (thin x).not_ge (core_large tree le_rfl hx)
  simpa only [e, sdiff_empty] using paint_layers cost k

end TruthMines.Core.Combinatorics.OrderData

namespace TruthMines.Results.HighGirthDegeneracy

namespace OrderData
export TruthMines.Core.Combinatorics.OrderData
  (core core_step core_sub core_large paint_layers paint_residual)
end OrderData

end TruthMines.Results.HighGirthDegeneracy
