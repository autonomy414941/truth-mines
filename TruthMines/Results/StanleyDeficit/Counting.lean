module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Counting bad directions in a finite grid

Choose a bad point on each directed line. Overwriting one component
of a word is reversible given the direction and original symbol.
This forces many bad directions simultaneously at some word.
-/

@[expose] public section

namespace TruthMines.Results.StanleyDeficit

open Finset

open Function

theorem many_bad {B I : Type} [Fintype B] [Nonempty B] [Fintype I] [DecidableEq I]
    (bad : (I → B) → I → Prop) [∀ w, DecidablePred (bad w)]
    (hb : ∀ i w, ∃ b, bad (update w i b) i) :
    ∃ w, Fintype.card I ≤ Fintype.card B * (univ.filter (bad w)).card := by
  choose pick hpick using hb
  let f : I × (I → B) → B × (Σ w : I → B, {i // bad w i}) :=
    fun (i, w) => (w i, ⟨update w i (pick i w), ⟨i, hpick i w⟩⟩)
  have hi : Injective f := by
    rintro ⟨i, w⟩ ⟨j, v⟩ he
    have hij : i = j := congrArg (fun z => z.2.2.val) he
    subst j
    have hu : update w i (pick i w) = update v i (pick i v) :=
      congrArg (fun z => z.2.1) he
    have hw : w = v := by
      funext a
      by_cases ha : a = i
      · subst a
        exact congrArg Prod.fst he
      simpa only [update_of_ne ha] using congrFun hu a
    rw [hw]
  obtain ⟨v, _, hmax⟩ := exists_max_image (univ : Finset (I → B))
    (fun w => (univ.filter (bad w)).card) univ_nonempty
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma] at hc
  refine ⟨v, Nat.le_of_mul_le_mul_right (c := Fintype.card (I → B)) ?_ Fintype.card_pos⟩
  apply hc.trans
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm, ← card_univ, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro w hw
  rw [Fintype.card_subtype]
  exact hmax w hw

end TruthMines.Results.StanleyDeficit
