module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourExchange

/-!
# A single demand fails for at most one partner of a given mark

Let `G` be loopless and let `M`, `N`, `Z` have the local shape of `MarkData`. Suppose the
mark `z` together with the far end `w` of an edge `e` of `M ∪ N` at another mark `x` lies
in a set closed under `M ∪ N` without `e` that contains no mark other than `z`.
`MarkData.blocked_unique` shows that this cannot happen for two different marks `x` with
the same `z`. For four marks, such a set is exactly a failure certificate `Fail1` for the
demand of `e` at `x` when `x` and `z` form a pair.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {M N H : Finset E} {Z : Finset V}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
lemma Closed.mono {A A' : Finset E} {W : Finset V} (h : Closed G A' W) (hsub : A ⊆ A') :
    Closed G A W := fun e he => h e (hsub he)

omit [Fintype V] in
/-- The boundary of a set closed away from two edges consists of those among the two that
cross it. -/
lemma card_cut_two {e₁ e₂ : E} (h₁ : e₁ ∈ H) (h₂ : e₂ ∈ H) (hne : e₁ ≠ e₂) {W : Finset V}
    (hW : Closed G ((H.erase e₁).erase e₂) W) :
    (cutEdges G W ∩ H).card = (if (G.src e₁ ∈ W ↔ G.dst e₁ ∈ W) then 0 else 1) +
      (if (G.src e₂ ∈ W ↔ G.dst e₂ ∈ W) then 0 else 1) := by
  have hH : H = insert e₁ (insert e₂ ((H.erase e₁).erase e₂)) := by
    rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, h₂⟩), Finset.insert_erase h₁]
  have n₂ : e₂ ∉ (H.erase e₁).erase e₂ := Finset.notMem_erase e₂ _
  have n₁ : e₁ ∉ insert e₂ ((H.erase e₁).erase e₂) := by
    simp [hne]
  have key := card_cut_insert G n₁ W
  rw [card_cut_insert G n₂ W, hW.card_eq_zero, ← hH] at key
  omega

omit [Fintype V] in
/-- **At most one blocked mark.** In a loopless graph with `MarkData`, let `z` be a mark.
Two different marks `x₁, x₂` other than `z` cannot both have an edge of `M ∪ N` whose far
end lies, together with `z`, in a set closed under `M ∪ N` without that edge and
containing no mark other than `z`. -/
theorem MarkData.blocked_unique (md : MarkData G M N Z) (hloop : ∀ e : E, G.src e ≠ G.dst e)
    {z x₁ x₂ w₁ w₂ : V} {e₁ e₂ : E} (hz : z ∈ Z) (hx₁ : x₁ ∈ Z) (hx₂ : x₂ ∈ Z) (hx : x₁ ≠ x₂)
    (hxz₁ : x₁ ≠ z) (hxz₂ : x₂ ≠ z) (he₁ : e₁ ∈ M ∪ N) (he₂ : e₂ ∈ M ∪ N)
    (j₁ : Joins G e₁ x₁ w₁) (j₂ : Joins G e₂ x₂ w₂) {W₁ W₂ : Finset V}
    (c₁ : Closed G ((M ∪ N).erase e₁) W₁) (c₂ : Closed G ((M ∪ N).erase e₂) W₂)
    (hw₁ : w₁ ∈ W₁) (hw₂ : w₂ ∈ W₂) (hz₁ : z ∈ W₁) (hz₂ : z ∈ W₂)
    (m₁ : ∀ m ∈ Z, m ∈ W₁ → m = z) (m₂ : ∀ m ∈ Z, m ∈ W₂ → m = z) : False := by
  have n₁₁ : x₁ ∉ W₁ := fun h => hxz₁ (m₁ x₁ hx₁ h)
  have n₁₂ : x₁ ∉ W₂ := fun h => hxz₁ (m₂ x₁ hx₁ h)
  have n₂₁ : x₂ ∉ W₁ := fun h => hxz₂ (m₁ x₂ hx₂ h)
  have n₂₂ : x₂ ∉ W₂ := fun h => hxz₂ (m₂ x₂ hx₂ h)
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    rcases j₁.ends_eq j₂ with ⟨h, -⟩ | ⟨h, -⟩
    · exact hx h
    · exact n₁₂ (h ▸ hw₂)
  have cl₁ : Closed G (((M ∪ N).erase e₁).erase e₂) W₁ := c₁.mono (Finset.erase_subset _ _)
  have cl₂ : Closed G (((M ∪ N).erase e₁).erase e₂) W₂ := c₂.mono (by
    intro g hg
    obtain ⟨hg₂, hg⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_erase.mpr ⟨hg₂, (Finset.mem_erase.mp hg).2⟩)
  have cross₁ := j₁.cross_iff
  have cross₂ := j₂.cross_iff
  by_cases a : w₁ ∈ W₂ <;> by_cases b : w₂ ∈ W₁
  · have hP := md.parity hloop (W₁ ∩ W₂)
    rw [card_cut_two he₁ he₂ hne (cl₁.inter cl₂)] at hP
    have hPZ : W₁ ∩ W₂ ∩ Z = {z} := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, -⟩, hm⟩
        exact m₁ m hm h
      · rintro rfl
        exact ⟨⟨hz₁, hz₂⟩, hz⟩
    rw [hPZ, Finset.card_singleton, Nat.even_iff] at hP
    simp only [cross₁, cross₂] at hP
    simp [n₁₁, n₂₁, hw₁, hw₂, a, b] at hP
  · have hD := md.parity hloop (W₂ \ W₁)
    rw [card_cut_two he₁ he₂ hne (cl₂.sdiff cl₁)] at hD
    have hDZ : (W₂ \ W₁) ∩ Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      obtain ⟨hm, hmZ⟩ := Finset.mem_inter.mp hm
      obtain ⟨hm₂, hm₁⟩ := Finset.mem_sdiff.mp hm
      exact hm₁ (m₂ m hmZ hm₂ ▸ hz₁)
    rw [hDZ, Finset.card_empty, Nat.even_iff] at hD
    simp only [cross₁, cross₂] at hD
    simp [n₁₂, n₂₂, hw₁, hw₂, a, b] at hD
  · have hD := md.parity hloop (W₁ \ W₂)
    rw [card_cut_two he₁ he₂ hne (cl₁.sdiff cl₂)] at hD
    have hDZ : (W₁ \ W₂) ∩ Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      obtain ⟨hm, hmZ⟩ := Finset.mem_inter.mp hm
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_sdiff.mp hm
      exact hm₂ (m₁ m hmZ hm₁ ▸ hz₂)
    rw [hDZ, Finset.card_empty, Nat.even_iff] at hD
    simp only [cross₁, cross₂] at hD
    simp [n₁₁, n₂₁, hw₁, hw₂, a, b] at hD
  · have hP := md.parity hloop (W₁ ∩ W₂)
    rw [card_cut_two he₁ he₂ hne (cl₁.inter cl₂)] at hP
    have hPZ : W₁ ∩ W₂ ∩ Z = {z} := by
      ext m
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h, -⟩, hm⟩
        exact m₁ m hm h
      · rintro rfl
        exact ⟨⟨hz₁, hz₂⟩, hz⟩
    rw [hPZ, Finset.card_singleton, Nat.even_iff] at hP
    simp only [cross₁, cross₂] at hP
    simp [n₁₁, n₂₁, hw₁, hw₂, a, b] at hP

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
