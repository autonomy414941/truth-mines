module

public import TruthMines.Results.AvoidingThreshold.Protected
import Mathlib.Tactic.Linarith

/-!
# Avoiding a state in at most n²/2 + n steps

States outside the terminal components can be cleared at triangular
cost. We only need to clear those which can reach the target. If the
target belongs to a terminal component, we then apply the strongly
connected result inside that component.
-/

open Finset TruthMines.Core.Automata

@[expose] public section

namespace TruthMines.Results.AvoidingThreshold

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}

omit [Fintype Q] in
private lemma drain (A : Automaton Q α) (X : Finset Q)
    (hclosed : ∀ x ∉ X, ∀ w, A.eval x w ∉ X)
    (hex : ∀ x ∈ X, ∃ w, A.eval x w ∉ X) (S : Finset Q) (hS : S ⊆ X) :
    ∃ w : List α, (∀ x ∈ S, A.eval x w ∉ X) ∧
      2*w.length + (#X - #S)*(#X - #S + 1) ≤ #X*(#X+1) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨[], by simp⟩
  obtain ⟨a, ha, y, hy, he⟩ := A.exit_path S X hS ⟨x, hx, hex x (hS hx)⟩
  let R := A.image S a ∩ X
  have hr : #R < #S := by
    refine lt_of_lt_of_le (card_lt_card ?_) (A.card_image_le S a)
    refine ⟨inter_subset_left, fun h => he ?_⟩
    exact (mem_inter.mp (h (A.mem_image.mpr ⟨y, hy, rfl⟩))).2
  obtain ⟨b, hb, hlen⟩ := drain A X hclosed hex R inter_subset_right
  refine ⟨a ++ b, ?_, ?_⟩
  · intro z hz
    rw [A.eval_append]
    by_cases h : A.eval z a ∈ X
    · exact hb _ (mem_inter.mpr ⟨A.mem_image.mpr ⟨z, hz, rfl⟩, h⟩)
    · exact hclosed _ h _
  · have := card_le_card hS
    have hu : #X - #S + 1 ≤ #X - #R := by omega
    have hc : (#X - #S + 1)*(#X - #S + 2) ≤ (#X - #R)*(#X - #R + 1) :=
      Nat.mul_le_mul hu (by omega)
    rw [List.length_append]
    nlinarith only [hlen, hc, show a.length ≤ #X - #S + 1 by omega]
termination_by #S

private lemma in_component (A : Automaton Q α) (C : Finset Q)
    (hc : ∀ x ∈ C, ∀ w, A.eval x w ∈ C)
    (hsc : ∀ x ∈ C, ∀ y ∈ C, ∃ w, A.eval x w = y)
    (q : Q) (hq : q ∈ C) (ha : ∃ w, q ∉ A.image univ w) :
    ∃ w : List α, (∀ x ∈ C, A.eval x w ≠ q) ∧ 2*w.length ≤ #C^2 + 2*#C := by
  let B : Automaton C α := ⟨fun x a => ⟨A.step x.val a, hc _ x.property [a]⟩⟩
  have hev (x : C) (w : List α) : (B.eval x w).val = A.eval x.val w := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih => exact ih (B.step x a)
  have hB : B.IsStronglyConnected := by
    intro x y
    obtain ⟨u, hu⟩ := hsc _ x.property _ y.property
    exact ⟨u, Subtype.ext ((hev x u).trans hu)⟩
  have hqB : ∃ w, (⟨q, hq⟩ : C) ∉ B.image univ w := by
    obtain ⟨u, hu⟩ := ha
    refine ⟨u, fun h => hu ?_⟩
    obtain ⟨x, _, hx⟩ := B.mem_image.mp h
    exact A.mem_image.mpr ⟨x.val, mem_univ _, (hev x u).symm.trans (congrArg Subtype.val hx)⟩
  obtain ⟨w, hw, hl⟩ := avoiding_strongly_connected_proof B hB _ hqB
  rw [Fintype.card_coe] at hl
  refine ⟨w, ?_, hl⟩
  intro x hx he
  exact hw (B.mem_image.mpr ⟨⟨x, hx⟩, mem_univ _, Subtype.ext ((hev ⟨x, hx⟩ w).trans he)⟩)

/-- In a complete deterministic automaton, any state avoidable from
the whole state set is avoidable in at most `n²/2 + n` letters. -/
theorem avoiding_word_half_proof (A : Automaton Q α) (q : Q)
    (ha : ∃ w, q ∉ A.image univ w) :
    ∃ w : List α, q ∉ A.image univ w ∧
      2*w.length ≤ Fintype.card Q ^ 2 + 2*Fintype.card Q := by
  classical
  let P := univ.filter fun x => ∃ v, A.eval x v = q
  let C := univ.filter fun x => (∃ u, A.eval q u = x) ∧ ∀ w, A.eval q w ∈ P
  let X := P \ C
  have hc (x) (hx : x ∈ C) (v) : A.eval x v ∈ C := by
    obtain ⟨⟨u, rfl⟩, h⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, ⟨u ++ v, A.eval_append _ _ _⟩, h⟩
  have hout (x) (hx : x ∉ X) (v) : A.eval x v ∉ X := by
    intro hy
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hy
    obtain ⟨z, hz⟩ := (mem_filter.mp hp).2
    apply hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, v ++ z, by simpa using hz⟩,
      fun h => hn (hc x h v)⟩
  have hex (x) (hx : x ∈ X) : ∃ v, A.eval x v ∉ X := by
    obtain ⟨z, hz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
    by_cases h : ∀ w, A.eval q w ∈ P
    · have hq : q ∈ C := mem_filter.mpr ⟨mem_univ _, ⟨[], rfl⟩, h⟩
      exact ⟨z, fun hh => (mem_sdiff.mp hh).2 (hz.symm ▸ hq)⟩
    · obtain ⟨w, hw⟩ := not_forall.mp h
      refine ⟨z ++ w, ?_⟩
      rw [A.eval_append, hz]
      exact fun hh => hw (mem_sdiff.mp hh).1
  obtain ⟨a, haX, hlen⟩ := drain A X hout hex X (Subset.refl _)
  have hclear (x : Q) : A.eval x a ∉ X := by
    by_cases h : x ∈ X
    · exact haX x h
    · exact hout x h a
  have hlast : ∃ w : List α, (∀ x ∈ C, A.eval x w ≠ q) ∧
      2*w.length ≤ #C^2 + 2*#C := by
    by_cases hq : q ∈ C
    · refine in_component A C hc ?_ q hq ha
      intro x hx y hy
      obtain ⟨⟨u, rfl⟩, h⟩ := (mem_filter.mp hx).2
      obtain ⟨v, hv⟩ := (mem_filter.mp (h u)).2
      obtain ⟨w, hw⟩ := (mem_filter.mp hy).2.1
      exact ⟨v ++ w, by rw [A.eval_append, hv, hw]⟩
    · exact ⟨[], fun x hx he => hq (he ▸ hc x hx []), Nat.zero_le _⟩
  obtain ⟨w, hw, hwlen⟩ := hlast
  refine ⟨a ++ w, ?_, ?_⟩
  · intro h
    obtain ⟨x, _, he⟩ := A.mem_image.mp h
    rw [A.eval_append] at he
    exact hclear x (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, w, he⟩, fun h => hw _ h he⟩)
  · have hs : #X + #C ≤ Fintype.card Q := by
      unfold X
      rw [card_sdiff_add_card]
      exact card_le_univ _
    rw [List.length_append]
    nlinarith only [hlen, hwlen, hs, Nat.pow_le_pow_left hs 2,
      Nat.zero_le (#X*#C), Nat.zero_le #X, Nat.zero_le ((#X - #X)*(#X - #X + 1))]

/-- Every state of a strongly connected synchronizing automaton on
at least two states has an avoiding word of length at most `n²/2 + n`. -/
theorem avoiding_threshold_half_proof (A : Automaton Q α) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) (q : Q) :
    ∃ w : List α, q ∉ A.image univ w ∧
      2*w.length ≤ Fintype.card Q ^ 2 + 2*Fintype.card Q := by
  apply avoiding_strongly_connected_proof A hsc
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hn q
  obtain ⟨w, x, hw⟩ := hsync
  obtain ⟨u, hu⟩ := hsc x y
  refine ⟨w ++ u, fun h => hy ?_⟩
  obtain ⟨z, _, hz⟩ := A.mem_image.mp h
  rwa [A.eval_append, hw, hu] at hz

end TruthMines.Results.AvoidingThreshold
