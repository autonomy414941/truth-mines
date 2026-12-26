module

public import TruthMines.Results.FixedOrderBases.Avoid
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Simultaneous independent representatives for a truncated family -/

@[expose] public section

open Finset Submodule Module
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T E : Type} [Fintype T] [AddCommGroup E] [Module ℚ E] [Module.Finite ℚ E]

def Room (h : ℕ) (V : T → Submodule ℚ E) : Prop :=
  ∀ s : Finset T, s.card ≤ h → s.card ≤ finrank ℚ ↥(s.sup V)

/-- Shrink one space to a generic line while keeping every required inequality. -/
private theorem shrink {h : ℕ} (V : T → Submodule ℚ E) (hv : Room h V) (i : T) :
    ∃ x ∈ V i, Room h (Function.update V i (ℚ ∙ x)) := by
  obtain ⟨x, hx, hw⟩ := avoid_spaces (V i) (fun s : Finset T => s.sup V)
  refine ⟨x, hx, ?_⟩
  let W := Function.update V i (ℚ ∙ x)
  have he (s : Finset T) (hi : i ∉ s) : s.sup W = s.sup V :=
    sup_congr rfl fun j hj => Function.update_of_ne (show j ≠ i by aesop) _ _
  intro s hs
  change _ ≤ finrank ℚ ↥(s.sup W)
  by_cases hi : i ∈ s
  · set p := s.erase i
    have hc : p.card + 1 = s.card := card_erase_add_one hi
    have hi' : i ∉ p := notMem_erase i s
    have hp : insert i p = s := insert_erase hi
    rw [← hp, sup_insert, he p hi', show W i = ℚ ∙ x from Function.update_self .., sup_comm]
    by_cases hmem : x ∈ p.sup V
    · have hle : s.sup V ≤ p.sup V := by
        rw [← hp, sup_insert]
        exact sup_le (hw p hmem) le_rfl
      rw [hp]
      exact (hv s hs).trans (finrank_mono (hle.trans (le_sup_left (b := ℚ ∙ x))))
    · rw [finrank_sup_span_singleton hmem, card_insert_of_notMem hi']
      exact Nat.add_le_add_right (hv p (by omega)) 1
  · rw [he s hi]
    exact hv s hs

private theorem shrink_all {h : ℕ} (V : T → Submodule ℚ E) (hv : Room h V) (s : Finset T) :
    ∃ W : T → Submodule ℚ E, W ≤ V ∧ Room h W ∧ ∀ i ∈ s, ∃ x, W i = ℚ ∙ x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨V, le_rfl, hv, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨W, hw, hr, he⟩ := ih
    obtain ⟨x, hx, hnew⟩ := shrink W hr i
    refine ⟨_, ?_, hnew, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact ((span_singleton_le_iff_mem x _).mpr hx).trans (hw i)
      · rw [Function.update_of_ne hj]
        exact hw j
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨_, Function.update_self ..⟩
      · rw [Function.update_of_ne (show j ≠ i by aesop)]
        exact he j hj

/-- A single choice works for every h-element set of labels. -/
theorem representatives {h : ℕ} (V : T → Submodule ℚ E) (hv : Room h V) :
    ∃ v : T → E, (∀ i, v i ∈ V i) ∧ ∀ f : Fin h ↪ T, LinearIndependent ℚ (v ∘ f) := by
  obtain ⟨W, hw, hr, he⟩ := shrink_all V hv univ
  choose v hv' using fun i => he i (mem_univ i)
  refine ⟨v, fun i => hw i (by rw [hv']; exact mem_span_singleton_self _), ?_⟩
  intro f
  let s := univ.image f
  have hc : s.card = Fintype.card (Fin h) := by
    rw [show s = univ.image f from rfl, card_image_of_injective _ f.injective, card_univ]
  rw [linearIndependent_iff_card_le_finrank_span, ← hc]
  apply (hr s (by simp [hc])).trans
  apply finrank_mono
  apply Finset.sup_le_iff.mpr
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_image.mp hi
  rw [hv']
  exact (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨j, rfl⟩)

end TruthMines.Results.FixedOrderBases
