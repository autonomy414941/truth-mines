module

public import TruthMines.Results.SquarefulTriples.QuadraticReduction

/-!
# Counting alternating classes by the boundary

On a row of lattice points a unit step interchanges the two parities.
For either parity there is at most one point of the row whose successor
is outside the region.
-/

@[expose] public section

open Finset

namespace SquarefulTriples.Grid

variable {α β : Type*} {S A B : Set α} {r : Finset β} {e : α → α} {g : α → β}

structure Rows (S : Set α) (e : α → α) (g : α → β) (r : Finset β) : Prop where
  finite : S.Finite
  injective : Function.Injective e
  proj : ∀ x ∈ S, g x ∈ r
  last : ∀ x ∈ S, ∀ y ∈ S, g x = g y → e x ∉ S → e y ∉ S → x = y

lemma Rows.bound (h : Rows S e g r) (ha : A ⊆ S) (hb : B ⊆ S)
    (ht : ∀ x ∈ A, e x ∈ S → e x ∈ B) :
    A.ncard ≤ B.ncard + #r := by
  let U := {x | x ∈ A ∧ e x ∈ S}
  let V := {x | x ∈ A ∧ e x ∉ S}
  have he : A = U ∪ V := by ext x; simp [U,V]; tauto
  have hu : U.ncard ≤ B.ncard :=
    Set.ncard_le_ncard_of_injOn e (fun x hx => ht x hx.1 hx.2) h.injective.injOn (h.finite.subset hb)
  have hv : V.ncard ≤ (r : Set β).ncard :=
    Set.ncard_le_ncard_of_injOn g (fun x hx => h.proj x (ha hx.1))
      (fun x hx y hy he => h.last x (ha hx.1) y (ha hy.1) he hx.2 hy.2) r.finite_toSet
  rw [Set.ncard_coe_finset] at hv
  rw [he]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hu hv)

lemma Rows.alternate (h : Rows S e g r) (P : α → Prop)
    (hp : ∀ x, P (e x) ↔ ¬P x) :
    |(S.ncard : ℝ) - 2*({x | x ∈ S ∧ P x} : Set α).ncard| ≤ #r := by
  let A := {x | x ∈ S ∧ P x}
  have ha : A ⊆ S := fun _ hx => hx.1
  have hb : S \ A ⊆ S := Set.sdiff_subset
  have h₁ := h.bound ha hb (fun x hx he => ⟨he,fun ht => ((hp x).mp ht.2) hx.2⟩)
  have h₂ := h.bound hb ha (fun x hx he => ⟨he,(hp x).mpr (fun ht => hx.2 ⟨hx.1,ht⟩)⟩)
  have h₃ := Set.ncard_sdiff_add_ncard_of_subset ha h.finite
  change |(S.ncard : ℝ) - 2*A.ncard| ≤ #r
  have hx : ((S \ A).ncard : ℝ) + A.ncard = S.ncard := by exact_mod_cast h₃
  have hy : (A.ncard : ℝ) ≤ (S \ A).ncard + (#r : ℝ) := by exact_mod_cast h₁
  have hz : ((S \ A).ncard : ℝ) ≤ A.ncard + (#r : ℝ) := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

end SquarefulTriples.Grid
