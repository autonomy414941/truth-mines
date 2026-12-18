module

public import TruthMines.Core.InformationTheory.SubsetSumPacking
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The cubic graph distinguishes pairs over a binary field
-/

@[expose] public section

noncomputable section

namespace TruthMines.TripleGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory.SubsetSum

section
variable {K : Type} [Field K] [CharP K 2] [DecidableEq K]

theorem cubic_pairs {x y z w : K} (h : x ≠ y) (hs : x+y = z+w)
    (hc : x^3+y^3 = z^3+w^3) :
    ({x,y} : Finset K) = {z,w} := by
  have hn : x+y ≠ 0 := by
    intro he
    exact h (add_right_cancel (he.trans (CharTwo.add_self_eq_zero y).symm))
  have ht : (3:K) ≠ 0 := by
    rw [show (3:K) = 1+1+1 by ring, CharTwo.add_self_eq_zero, zero_add]
    exact one_ne_zero
  have hp : x*y = z*w := by
    apply mul_right_cancel₀ (mul_ne_zero ht hn)
    calc
      _ = (x+y)^3-(x^3+y^3) := by ring
      _ = (z+w)^3-(z^3+w^3) := by rw [hs,hc]
      _ = _ := by rw [hs]; ring
  have hm : (x-z)*(x-w) = 0 := by
    rw [show (x-z)*(x-w)=x^2-x*(z+w)+z*w by ring, ← hs, ← hp]
    ring
  rcases mul_eq_zero.mp hm with hx|hx
  · have := sub_eq_zero.mp hx
    subst z
    rw [add_left_cancel hs]
  · have := sub_eq_zero.mp hx
    subst w
    rw [add_comm z] at hs
    rw [add_left_cancel hs, pair_comm]

end

def bit (z : ZMod 2) := decide (z = 1)

theorem cast_bit (z : ZMod 2) : ((bit z).toNat : ZMod 2) = z := by
  revert z
  decide +kernel

variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] {k n : ℕ}

def cubicWord (e : K ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (_h : k+k ≤ n) (x : K) : Word n :=
  fun i ↦ if hi : i.val < k+k then
    bit (Fin.append (e x) (e (x^3)) ⟨i.val,hi⟩) else false

theorem cubic_tests (e : K ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (h : k+k ≤ n) :
    Tests 2 (cubicWord e h) := by
  intro S T hS hT hh
  obtain ⟨x,y,hx,rfl⟩ := card_eq_two.mp hS
  obtain ⟨z,w,hz,rfl⟩ := card_eq_two.mp hT
  simp only [sum_pair hx, sum_pair hz] at hh
  have he (i : Fin (k+k)) :
      Fin.append (e x) (e (x^3)) i + Fin.append (e y) (e (y^3)) i =
      Fin.append (e z) (e (z^3)) i + Fin.append (e w) (e (w^3)) i := by
    have hu := congrArg (Nat.cast : ℕ → ZMod 2) (hh (Fin.castLE h i))
    simpa only [Nat.cast_add,cubicWord,Fin.val_castLE,dite_eq_left i.isLt,cast_bit] using hu
  apply cubic_pairs hx
  · apply e.injective
    rw [map_add,map_add]
    funext j
    simpa only [Pi.add_apply, Fin.append_left] using he (Fin.castAdd k j)
  · apply e.injective
    rw [map_add,map_add]
    funext j
    simpa only [Pi.add_apply, Fin.append_right] using he (Fin.natAdd k j)

/-- In every length n ≥ 2 the field construction gives 2^⌊n/2⌋ items. -/
theorem pair_construction (n : ℕ) (hn : 2 ≤ n) :
    ∃ (B : Type) (_ : Fintype B) (g : B → Word n), Tests 2 g ∧ Fintype.card B = 2^(n/2) := by
  let k := n/2
  have hk : k ≠ 0 := by unfold k; omega
  let K := GaloisField 2 k
  let _ := Fintype.ofFinite K
  let e := (Module.finBasisOfFinrankEq (ZMod 2) K (GaloisField.finrank 2 hk)).equivFun
  have h : k+k ≤ n := by unfold k; omega
  exact ⟨K, inferInstance, cubicWord e h, cubic_tests e h,
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 k hk)⟩

end TruthMines.TripleGap
