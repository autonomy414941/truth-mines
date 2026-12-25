module

public import TruthMines.Results.ModularSwitch.Collision
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Prod

/-!
# Two ways to hold part of a switched input fixed
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {t N q n s m : ℕ}

abbrev Layout (t N q n : ℕ) := Fin t × (Fin N ⊕ Fin q) ↪ Fin n

theorem exists_layout (hn : t*(N+q) ≤ n) : Nonempty (Layout t N q n) :=
  Function.Embedding.nonempty_of_card_le (by simpa using hn)

/-- On switched copies of the input, unused locations are zero.
The padding is part of each copy and can be chosen independently of x. -/
def repeatOn (e : Layout t N q n) (S : Point t) (x : Point N) (z : Point q) : Point n :=
  (S ×ˢ (x.disjSum z)).map e

theorem repeat_card (e : Layout t N q n) (S : Point t) (x : Point N) (z : Point q) :
    (repeatOn e S x z).card = S.card * (x.card + z.card) := by
  rw [repeatOn, card_map, card_product, card_disjSum]

def asSwitches (e : Layout t N q n) (C : Bank n s m) (x : Point N) (z : Point q) :
    Bank t s m where
  weight i j := ∑ v ∈ x.disjSum z, C.weight i (e (j,v))
  shift := C.shift
  table := C.table

theorem asSwitches_total (e : Layout t N q n) (C : Bank n s m)
    (x : Point N) (z : Point q) (S : Point t) :
    (asSwitches e C x z).total S = C.total (repeatOn e S x z) := by
  simp only [Bank.total, repeatOn, sum_map, sum_product, asSwitches]

theorem asSwitches_empty (e : Layout t N q n) (C : Bank n s m)
    (x y : Point N) (z : Point q) :
    (asSwitches e C x z).total ∅ = (asSwitches e C y z).total ∅ := by
  simp [asSwitches, Bank.total]

def asData (e : Layout t N q n) (C : Bank n s m) (S : Point t) (z : Point q) :
    Bank N s m where
  weight i v := ∑ j ∈ S, C.weight i (e (j, .inl v))
  shift i := C.shift i + ∑ j ∈ S, ∑ v ∈ z, C.weight i (e (j, .inr v))
  table := C.table

theorem asData_total (e : Layout t N q n) (C : Bank n s m)
    (S : Point t) (z : Point q) (x : Point N) :
    (asData e C S z).total x = C.total (repeatOn e S x z) := by
  simp only [Bank.total, asData, repeatOn, sum_map, sum_product, sum_disjSum,
    sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := x) (t := S), add_assoc, add_comm (∑ j ∈ S, ∑ v ∈ z, _)]

/-- The mask index type only contains sets at the prescribed layer. -/
abbrev Mask (t J : ℕ) := ↥((univ : Point t).powersetCard J)

theorem card_mask (t J : ℕ) : Fintype.card (Mask t J) = t.choose J := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

def pad (j : ℕ) (hj : j ≤ q) : Point q := univ.map (Fin.castLEEmb hj)

@[simp] theorem pad_size (j : ℕ) (hj : j ≤ q) : (pad j hj).card = j := by
  simp [pad]


end TruthMines.Results.ModularSwitch
