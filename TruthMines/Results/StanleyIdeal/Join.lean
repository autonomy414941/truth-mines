module

public import TruthMines.Results.StanleyIdeal.Certificate
public import Mathlib.Data.Fintype.Prod

/-!
# Constructible joins

Adjoin a complex on a fresh row of the ground set. Gluing in either
factor commutes with the join and the ranks add.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype V]

def row (t : Finset (I × V)) (i : I) := prodRow t i

@[simp] theorem mem_row {t : Finset (I × V)} {i : I} {v : V} :
    v ∈ row t i ↔ (i, v) ∈ t := mem_prodRow

def extend (i : I) (A : Set (Finset (I × V))) (B : Set (Finset V)) :=
  {t | (t.filter fun z => z.1 ≠ i) ∈ A ∧ row t i ∈ B}

variable {A : Set (Finset (I × V))} {B : Set (Finset V)}
  {i : I} {m r : ℕ}

private theorem simplex_join (s : Finset (I × V)) (hs : ∀ z ∈ s, z.1 ≠ i)
    (t : Finset V) :
    Constructible (s.card + t.card) (extend i {u | u ⊆ s} {v | v ⊆ t}) := by
  let a := ({i} : Finset I) ×ˢ t
  have hd : Disjoint s a := disjoint_left.mpr fun z hz ha =>
    hs z hz (mem_singleton.mp (mem_product.mp ha).1)
  have he : extend i {u | u ⊆ s} {v | v ⊆ t} = {u | u ⊆ s ∪ a} := by
    ext u
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨j, v⟩ hz
      by_cases hj : j = i
      · subst j
        exact mem_union_right _ (mem_product.mpr ⟨mem_singleton_self _, h₂ (mem_row.mpr hz)⟩)
      exact mem_union_left _ (h₁ (mem_filter.mpr ⟨hz, hj⟩))
    intro h
    constructor
    · intro z hz
      obtain ⟨hu, hn⟩ := mem_filter.mp hz
      exact (mem_union.mp (h hu)).resolve_right fun ha =>
        hn (mem_singleton.mp (mem_product.mp ha).1)
    intro v hv
    have ha := (mem_union.mp (h (mem_row.mp hv))).resolve_left fun hz => hs _ hz rfl
    exact (mem_product.mp ha).2
  rw [he, show s.card + t.card = (s ∪ a).card by rw [card_union_of_disjoint hd]; simp [a]]
  exact .simplex _

private theorem join_simplex (ha : Constructible m A)
    (hf : ∀ s ∈ A, ∀ z ∈ s, z.1 ≠ i) (t : Finset V) :
    Constructible (m + t.card) (extend i A {v | v ⊆ t}) := by
  induction ha with
  | simplex s => exact simplex_join s (hf s (Subset.refl _)) t
  | @glue n K L _ _ _ ihk ihl ih =>
    have e₁ : ∀ U, extend i (K ∪ L) U = extend i K U ∪ extend i L U := by
      intro U
      ext
      simp only [extend, Set.mem_ofPred_eq, Set.mem_union, or_and_right]
    have e₂ : ∀ U, extend i (K ∩ L) U = extend i K U ∩ extend i L U := by
      intro U
      ext
      simp only [extend, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [e₁, Nat.succ_add]
    apply Constructible.glue
    · rw [Nat.add_right_comm n t.card 1]
      exact ihk fun s hs => hf s (.inl hs)
    · rw [Nat.add_right_comm n t.card 1]
      exact ihl fun s hs => hf s (.inr hs)
    rw [← e₂]
    exact ih fun s hs => hf s (.inl hs.1)

theorem extend_constructible (ha : Constructible m A) (hb : Constructible r B)
    (hf : ∀ s ∈ A, ∀ z ∈ s, z.1 ≠ i) :
    Constructible (m + r) (extend i A B) := by
  induction hb with
  | simplex t => exact join_simplex ha hf t
  | @glue n K L _ _ _ ihk ihl ih =>
    have e₁ : extend i A (K ∪ L) = extend i A K ∪ extend i A L := by
      ext
      simp only [extend, Set.mem_ofPred_eq, Set.mem_union, and_or_left]
    have e₂ : extend i A (K ∩ L) = extend i A K ∩ extend i A L := by
      ext
      simp only [extend, Set.mem_ofPred_eq, Set.mem_inter_iff]
      tauto
    rw [e₁]
    exact Constructible.glue ihk ihl (e₂ ▸ ih)

end TruthMines.Results.StanleyIdeal
