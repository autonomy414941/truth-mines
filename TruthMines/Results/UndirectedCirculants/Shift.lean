module

public import TruthMines.Results.UndirectedCirculants.Fibers
public import TruthMines.Results.UndirectedCirculants.Pairs


/-! # Avoiding self-inverse jumps in a lift -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {h t M w W : ℕ} [NeZero w] [NeZero M]

private theorem avoid_fixed {I : Type} [Fintype I] (b : I → ZMod (w*M))
    (hm : 2 * Fintype.card I < M) :
    ∃ c, project w M c = 0 ∧ ∀ i, -(c + b i) ≠ c + b i := by
  let g (j : Fin M) : ZMod (w*M) := ((w*j.val : ℕ) : ZMod (w*M))
  have hg : Function.Injective g := by
    intro i j he
    have H := congrArg ZMod.val he
    unfold g at H
    rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left i.isLt (NeZero.pos w)),
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left j.isLt (NeZero.pos w))] at H
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos w) H)
  let a : ZMod (w*M) := ((w*M/2 : ℕ) : ZMod (w*M))
  let S := (univ.image fun i => 0 - b i) ∪ (univ.image fun i => a - b i)
  have hc : S.card ≤ 2 * Fintype.card I := by
    rw [two_mul, ← card_univ]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨j,hj⟩ : ∃ j, g j ∉ S := by
    by_contra! h
    have := card_le_card (image_subset_iff.mpr (fun i _ => h i) : univ.image g ⊆ S)
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin] at this
    omega
  refine ⟨g j, by simp [g], ?_⟩
  intro i hi
  apply hj
  rcases antipode hi with he | he
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,(eq_sub_iff_add_eq.mpr he).symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(eq_sub_iff_add_eq.mpr he).symm⟩)

theorem free_lift {a : Fin t → ZMod w} (ha : Restricted h 2 w a)
    (hs : Spread h t M W) (hm : 2*t*W < M) :
    ∃ b : Fin t × Fin W → ZMod (w*M), (∀ i, -b i ≠ b i) ∧ Restricted h 2 (w*M) b := by
  obtain ⟨b, hb⟩ := main_fibers a hs
  obtain ⟨c, hc, h⟩ := avoid_fixed b (by simpa only [Fintype.card_prod,
    Fintype.card_fin, ← mul_assoc] using hm)
  exact ⟨fun i => c + b i, h, fun x => hb c hc x (ha _)⟩

end TruthMines.Results.UndirectedCirculants
