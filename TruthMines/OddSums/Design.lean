module

public import TruthMines.EvenSums.Rate

/-!
# Testing distinct subsets of an odd size by deleting an auxiliary slot
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums

variable {A : Type} {a b s : ℕ}

/-- Distinct h-element sets of items have distinct vectors of test counts.
The matrix f assigns one binary column to each item. -/
def Tests (h : ℕ) (f : A → Word a) : Prop :=
  ∀ S T : Finset A, S.card = h → T.card = h →
    (∀ i, ∑ x ∈ S, (f x i).toNat = ∑ x ∈ T, (f x i).toNat) → S = T

/-- If two injective tuples agree in one slot, we can cancel that slot
and apply the hypothesis for subsets of size 2s−1. -/
def Shared (s : ℕ) (f : A → Word a) (g : A → Word b) : Prop :=
  ∀ (u v : Tuple s A) (j : Slots s), Injective u → Injective v → u j = v j →
    total f u = total f v → total g u = total g v → Set.range u = Set.range v

theorem Tests.cancel {f : A → Word a} (hc : Tests (2*s-1) f)
    {u v : Tuple s A} (j : Slots s) (hu : Injective u) (hv : Injective v)
    (hj : u j = v j) (he : total f u = total f v) : Set.range u = Set.range v := by
  let I := univ.erase j
  have hh : I.card = 2*s-1 := by rw [card_erase_of_mem (mem_univ _),card_univ,card_slots]
  have hi : I.image u = I.image v := by
    refine hc _ _ ((card_image_of_injective I hu).trans hh)
      ((card_image_of_injective I hv).trans hh) ?_
    intro i
    rw [sum_image hu.injOn, sum_image hv.injOn]
    have h := congrFun he i
    rw [total, total, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun k ↦ (f (v k) i).toNat)
      (mem_univ j), hj] at h
    exact Nat.add_left_cancel h
  have h (w : Tuple s A) : Set.range w = insert (w j) (↑(I.image w) : Set A) := by
    have e : insert (w j) (I.image w) = univ.image w := by
      rw [← image_insert, show insert j I = univ by exact insert_erase (mem_univ _)]
    rw [← coe_insert, e, coe_image, coe_univ, Set.image_univ]
  rw [h u,h v,hj,hi]

theorem Tests.shared {h : A → Word (a+b)} (hc : Tests (2*s-1) h) :
    Shared s (fun x i ↦ h x (Fin.castAdd b i)) (fun x i ↦ h x (Fin.natAdd a i)) := by
  intro u v j hu hv hj h1 h2
  apply hc.cancel j hu hv hj
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

end TruthMines.OddSums
