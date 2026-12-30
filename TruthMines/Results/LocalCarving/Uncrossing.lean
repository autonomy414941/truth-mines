module

public import TruthMines.Results.LocalCarving.Statement
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.SDiff

@[expose] public section

noncomputable section

namespace TruthMines.Results.LocalCarving

open Finset
open scoped BigOperators Classical

variable {V : Type} {f : Finset V → ℕ} {K : ℕ}

private theorem trim (P : V → Prop) [DecidablePred P]
    (he : f ∅ = 0) {A : Finset V} (h : Layout f K true A)
    (hP : ∀ X ⊆ A, f (X.filter P) ≤ f X) : Layout f K true (A.filter P) := by
  induction h with
  | empty h => simpa using Layout.empty (strict := true) h
  | one x h =>
    by_cases hp : P x
    · rw [show ({x} : Finset V).filter P = {x} by ext y; simp; rintro rfl; exact hp]
      exact .one x h
    · rw [show ({x} : Finset V).filter P = ∅ by ext y; simp; rintro rfl; exact hp]
      exact .empty (by rw [he]; omega)
  | @join A B _ _ h hd hl hr =>
    rw [filter_union]
    have l := hl fun X hx => hP X (hx.trans subset_union_left)
    have r := hr fun X hx => hP X (hx.trans subset_union_right)
    refine l.join r ?_ (fun _ => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hd rfl))
    rw [← filter_union]
    exact (hP _ Subset.rfl).trans h

private theorem uncross_pair (he : f ∅ = 0)
    (hs : ∀ A B, f (A ∩ B) + f (A ∪ B) ≤ f A + f B)
    (hp : ∀ A B, f (A \ B) + f (B \ A) ≤ f A + f B)
    {A B : Finset V} (L : Layout f K true A) (R : Layout f K true B)
    (h : f (A ∪ B) ≤ K) : Layout f K true (A ∪ B) := by
  let T := A.powerset.filter fun Z => Z ∪ B = A ∪ B
  have ha : A ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, rfl⟩
  obtain ⟨Z,hZ,hmin⟩ := exists_min_image T f ⟨_, ha⟩
  have hz := mem_powerset.mp (mem_filter.mp hZ).1
  have heq := (mem_filter.mp hZ).2
  have h₁ : Layout f K true (A.filter fun x => x ∈ Z) := by
    apply trim _ he L
    intro X hx
    have hU : X ∪ Z ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hx hz), ?_⟩
      rw [union_assoc, heq, union_eq_right.mpr (hx.trans subset_union_left)]
    rw [filter_mem_eq_inter]
    have hb := hmin _ hU
    have ht := hs X Z
    omega
  have h₂ : Layout f K true (B.filter fun x => x ∉ Z) := by
    apply trim _ he R
    intro Y hy
    have hU : Z \ Y ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans hz), ?_⟩
      refine Eq.trans ?_ heq
      ext x
      have hw : x ∈ Y → x ∈ B := @hy x
      simp only [mem_union, mem_sdiff]
      tauto
    rw [show (Y.filter fun x => x ∉ Z) = Y \ Z by ext; simp]
    have hb := hmin _ hU
    have ht := hp Y Z
    omega
  rw [filter_mem_eq_inter, inter_eq_right.mpr hz] at h₁
  have ht : Z ∪ (B.filter fun x => x ∉ Z) = A ∪ B := by
    refine Eq.trans ?_ heq
    ext
    simp only [mem_union, mem_filter]
    tauto
  rw [← ht]
  refine h₁.join h₂ (by rwa [ht]) ?_
  exact fun _ => disjoint_left.mpr fun _ hx hy => (mem_filter.mp hy).2 hx

theorem uncrossing_bound : Claim.uncrossing := by
  intro V f K he hs hp A h
  induction h with
  | empty h => exact .empty h
  | one x h => exact .one x h
  | join _ _ ht _ hl hr => exact uncross_pair he hs hp hl hr ht

end TruthMines.Results.LocalCarving
