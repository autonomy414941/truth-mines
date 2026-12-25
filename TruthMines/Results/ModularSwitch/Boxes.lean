module

public import TruthMines.Results.ModularSwitch.Character

/-!
# Covering frequency space by boxes of coordinatewise disagreement
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {N m : ℕ} [NeZero m]

def box (u : Freq N m) : Finset (Freq N m) :=
  univ.filter (fun v => ∀ i, v i ≠ u i)

theorem box_card (u : Freq N m) : (box u).card = (m-1)^N := by
  let e : {v : Freq N m // ∀ i, v i ≠ u i} ≃ ((i : Fin N) → {a : ZMod m // a ≠ u i}) :=
    { toFun := fun v i => ⟨v.val i, v.property i⟩
      invFun := fun w => ⟨fun i => (w i).val, fun i => (w i).property⟩
      left_inv := by intro v; rfl
      right_inv := by intro w; rfl }
  have hc (i : Fin N) : Fintype.card {a : ZMod m // a ≠ u i} = m-1 := by
    rw [Fintype.card_subtype_compl (fun a => a = u i), Fintype.card_subtype_eq, ZMod.card]
  rw [box, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp only [hc, prod_const, card_univ, Fintype.card_fin]

theorem cover_bound {S : Finset (Freq N m)}
    (h : ∀ v : Freq N m, ∃ u ∈ S, ∀ i, v i ≠ u i) :
    m^N ≤ S.card * (m-1)^N := by
  have hs : (univ : Finset (Freq N m)) ⊆ S.biUnion box := by
    intro v _
    obtain ⟨u, hu, hv⟩ := h v
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  simpa only [card_univ, Freq, Fintype.card_fun, ZMod.card, Fintype.card_fin, box_card,
    sum_const, smul_eq_mul] using (card_le_card hs).trans card_biUnion_le


end TruthMines.Results.ModularSwitch
