module

public import TruthMines.Results.StabilizerBarrier.Frame
public import Mathlib.Algebra.Field.ZMod

/-!
# Selecting a basis and separating binary linear tests
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω : Type} [Fintype Ω] {l m : ℕ}

theorem small_span (S : Finset (Label l)) (V : Submodule Bit (Label l))
    (hV : ∀ a ∈ S, a ∈ V) :
    ∃ C ⊆ S, C.card ≤ Module.finrank Bit V ∧
      ∀ D : Submodule Bit (Label l), (∀ a ∈ C, a ∈ D) → ∀ a ∈ S, a ∈ D := by
  let span (C : Finset (Label l)) := Submodule.span Bit (C : Set (Label l))
  let A := S.powerset.filter fun C => C.card ≤ Module.finrank Bit (span C)
  have hem : ∅ ∈ A := by simp [A]
  obtain ⟨C,hC,hmax⟩ := exists_max_image A Finset.card ⟨∅,hem⟩
  obtain ⟨hc,hd⟩ := mem_filter.mp hC
  have hs := mem_powerset.mp hc
  have hle : span C ≤ V := Submodule.span_le.mpr fun a ha => hV a (hs ha)
  refine ⟨C,hs,hd.trans (Submodule.finrank_mono hle),?_⟩
  intro D hD a ha
  have hcd : span C ≤ D := Submodule.span_le.mpr fun x hx => hD x hx
  apply hcd
  by_contra hn
  have hnot : a ∉ C := fun h => hn (Submodule.subset_span h)
  have hg : span C < span (insert a C) := by
    refine lt_of_le_not_ge (Submodule.span_mono ?_) ?_
    · exact fun x hx => mem_insert_of_mem hx
    · exact fun h => hn (h (Submodule.subset_span (mem_insert_self ..)))
  have hlt := Submodule.finrank_lt_finrank_of_lt (K := Bit) hg
  have hi : insert a C ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset ha hs),?_⟩
    rw [card_insert_of_notMem hnot]
    exact Nat.succ_le_of_lt (hd.trans_lt hlt)
  have h := hmax _ hi
  rw [card_insert_of_notMem hnot] at h
  omega

theorem small_tests (T : Finset (Label l)) (Z : Label l → Submodule Bit (Label l))
    (V : Submodule Bit (Label l)) :
    ∃ C ⊆ T, C.card ≤ Module.finrank Bit V ∧
      ∀ x ∈ V, (∀ a ∈ C, x ∈ Z a) → ∀ a ∈ T, x ∈ Z a := by
  suffices ∀ n : ℕ, ∀ U : Submodule Bit (Label l), Module.finrank Bit U ≤ n →
      ∃ C ⊆ T, C.card ≤ n ∧ ∀ x ∈ U, (∀ a ∈ C, x ∈ Z a) → ∀ a ∈ T, x ∈ Z a from
    this _ V le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hn
    by_cases hall : ∀ x ∈ U, ∀ a ∈ T, x ∈ Z a
    · exact ⟨∅,empty_subset _,by simp,fun x hx _ => hall x hx⟩
    push Not at hall
    obtain ⟨x,hx,a,ha,hb⟩ := hall
    have hd : U ⊓ Z a < U :=
      lt_of_le_not_ge inf_le_left fun h => hb (h hx).2
    have hlt := (Submodule.finrank_lt_finrank_of_lt (K := Bit) hd).trans_le hn
    obtain ⟨C,hC,hs,hg⟩ := ih _ hlt _ le_rfl
    refine ⟨insert a C, insert_subset ha hC, ?_,?_⟩
    · exact (card_insert_le ..).trans (Nat.succ_le_of_lt (hs.trans_lt hlt))
    · intro y hy hc
      exact hg y ⟨hy, hc a (mem_insert_self ..)⟩ fun b h => hc b (mem_insert_of_mem h)

end TruthMines.Results.StabilizerBarrier
