module

public import TruthMines.Results.FixedOrderBases.Directions

/-! # A prescribed set of quiet labels in the main run -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T J : Type} [Fintype J]

def Quiet (d : Family T J) (l : T) : Prop := d l none = 0 ∧ d l (some none) = 0

private lemma empty_balanced {R : Type} [Fintype R] [Fintype T] (d : T → Option R → ℤ)
    (ht : Fintype.card T ≤ Fintype.card R) : Balanced d := by
  have hn (f : Option R ↪ T) : False := by
    have := Fintype.card_le_of_embedding f
    rw [Fintype.card_option] at this
    omega
  exact ⟨fun f => (hn f).elim, fun f => (hn f).elim⟩

private theorem seed (J : Type) [Fintype J] :
    ∃ d : Family J J, Prepared d ∧ ∀ l, Quiet d l := by
  let d : Family J J := fun l i => i.elim 0 fun j => j.elim 0 (Pi.single l 1)
  have he : Fintype.card J ≤ Fintype.card (Option J) := by simp
  refine ⟨d, ⟨⟨empty_balanced _ he, (empty_balanced (tail d) le_rfl).full⟩,
    ⟨empty_balanced _ le_rfl, ?_⟩⟩, fun _ => ⟨rfl, rfl⟩⟩
  intro f x hx
  ext i
  have ht := hx (f i)
  simpa [tail, front, d, Pi.single_apply, f.injective.eq_iff] using ht

private def reorder : J ⊕ Option T ↪ Option (J ⊕ T) where
  toFun := Sum.elim (fun j => some (.inl j)) (Option.map Sum.inr)
  inj' := by rintro (a | _ | b) (c | _ | d) <;> simp

private theorem with_extras (J T : Type) [Fintype J] [Fintype T] :
    ∃ d : Family (J ⊕ T) J, Prepared d ∧ ∀ l, Quiet d (.inl l) := by
  apply Fintype.induction_empty_option
    (P := fun S _ => ∃ d : Family (J ⊕ S) J, Prepared d ∧ ∀ l, Quiet d (.inl l))
  · intro S U _ e h
    obtain ⟨d, hd, hq⟩ := h
    let g := Equiv.sumCongr (Equiv.refl J) e.symm
    exact ⟨_, hd.comp g.toEmbedding, hq⟩
  · obtain ⟨d, hd, hq⟩ := seed J
    exact ⟨_, hd.comp (Equiv.sumEmpty J PEmpty).toEmbedding, hq⟩
  · intro S _ h
    obtain ⟨d, hd, hq⟩ := h
    have hf : Balanced (front (adjoinFirst d)) := by
      rw [front_adjoin]
      exact adjoin_balanced hd.front
    have hc : Fintype.card J < Fintype.card (Option (J ⊕ S)) := by
      rw [Fintype.card_option, Fintype.card_sum]; omega
    obtain ⟨g, hg, he⟩ := prepare (adjoin_balanced hd.all) hf hc
    refine ⟨_, hg.comp reorder, fun l => ?_⟩
    change g (some (.inl l)) none = 0 ∧ g (some (.inl l)) (some none) = 0
    rw [he (some (.inl l)) (hq l).1]
    exact hq l

theorem quiet_directions [Fintype T] (w : J ↪ T) :
    ∃ d : Family T J, Prepared d ∧ ∀ i, Quiet d (w i) := by
  let U := {l : T // l ∉ Set.range w}
  let g : J ⊕ U ≃ T := (Equiv.sumCongr (Equiv.ofInjective w w.injective)
    (Equiv.refl U)).trans (Equiv.sumCompl (· ∈ Set.range w))
  obtain ⟨d, hd, hq⟩ := with_extras J U
  refine ⟨_, hd.comp g.symm.toEmbedding, fun i => ?_⟩
  have he : g (.inl i) = w i := rfl
  change Quiet (d ∘ g.symm) (w i)
  rw [← he]
  simpa only [Quiet, Function.comp_apply, Equiv.symm_apply_apply] using hq i

end TruthMines.Results.FixedOrderBases
