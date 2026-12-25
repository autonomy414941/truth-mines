module

public import TruthMines.Results.LatticeSandglass.Labels

/-!
# Counting compatible words

Fix one visible color at each active position and one for
each active word. In a word with label k, the letter at any
active position equals k or the fixed color of that position.
Code the choice by a bit. Other positions are unrestricted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.LatticeSandglass

open Finset Concept
open scoped Classical

variable {n : ℕ}

theorem low_le (c : Model n) :
    (low c).card ≤ (slots c).card * copies n := by
  let f (j : ↥(low c)) : ↥(slots c) × Fin (copies n) :=
    (⟨j.val.1,mem_image.mpr ⟨j.val,j.property,rfl⟩⟩,j.val.2)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) he) (congrArg (fun z ↦ z.2) he))
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

private theorem slot_color (c : Model n) (x : ↥(slots c)) :
    ∃ l : Color, ∀ (i : Word n) (k : Color), Sum.inr (i,k) ∈ c.intent →
      i.1 x = l ∨ i.1 x = k := by
  obtain ⟨j,hj,hx⟩ := mem_image.mp x.property
  obtain ⟨l,hl⟩ := mem_low.mp hj
  refine ⟨l,fun i k hk ↦ ?_⟩
  rw [← hx]
  have hh := rel_extent_intent hl hk
  exact hh

private abbrev Short (s : Finset (Fin n)) :=
  (Color × Fin (copies n)) × (↥s → Bool) × ({x // x ∉ s} → Color)

private theorem encode (c : Model n) :
    ∃ f : ↥(high c) → Short (slots c), Function.Injective f := by
  choose L hL using slot_color c
  choose K hK using fun i : ↥(high c) ↦ mem_high.mp i.property
  let f (i : ↥(high c)) : Short (slots c) :=
    ((K i,i.val.2),(fun x ↦ decide (i.val.1 x = L x)),fun x ↦ i.val.1 x)
  refine ⟨f,?_⟩
  intro i j he
  have hk : K i = K j := congrArg (fun z ↦ z.1.1) he
  refine Subtype.ext (Prod.ext ?_ (congrArg (fun z ↦ z.1.2) he))
  funext x
  by_cases hx : x ∈ slots c
  · let u : ↥(slots c) := ⟨x,hx⟩
    have hh : decide (i.val.1 u = L u) = decide (j.val.1 u = L u) :=
      congrArg (fun z ↦ z.2.1 u) he
    have hc : i.val.1 u = L u ↔ j.val.1 u = L u := by simpa using hh
    by_cases h : i.val.1 u = L u
    · exact h.trans (hc.mp h).symm
    exact ((hL u i.val (K i) (hK i)).resolve_left h).trans (hk.trans
      ((hL u j.val (K j) (hK j)).resolve_left (mt hc.mpr h)).symm)
  exact congrArg (fun z ↦ z.2.2 ⟨x,hx⟩) he

theorem high_le (c : Model n) :
    (high c).card ≤ 3 * copies n * (2^(slots c).card * 3^(n-(slots c).card)) := by
  obtain ⟨f,hf⟩ := encode c
  have he := Fintype.card_le_of_injective f hf
  simpa [Short,Color,Fintype.card_subtype_compl,Fintype.card_fun] using he


end TruthMines.Results.LatticeSandglass
