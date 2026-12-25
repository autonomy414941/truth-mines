module

public import TruthMines.Results.LocalDegeneracy.Parameters

/-!
# Initial positivity for the four-step neighborhoods
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

open TruthMines.Core.Combinatorics

variable {K : Type*} {A : OrderData V} {x y : V}

namespace Scale

variable {P : Scale} {w : V → K → ℚ} {L : V → Finset K} {W : Finset V}

variable {Z : Zone V} {n m r : ℕ}

private theorem degree (hn : 0 < n) {k : ℕ} (card : k ≤ (2^n+1)^4) :
    (k:ℚ) * (2 / 2^(12*n)) ≤ 1/2 := by
  have pow : (2^n+1)^4 ≤ 2^(8*n) := by
    have le : 2^n+1 ≤ 2^(n+1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := n)
      omega
    refine (Nat.pow_le_pow_left le 4).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have small : 4*k ≤ 2^(12*n) := by
    refine (Nat.mul_le_mul_left 4 (card.trans pow)).trans ?_
    rw [show 4 = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h : (4:ℚ)*k ≤ 2^(12*n) := by exact_mod_cast small
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem start (hn : 0 < n) (hr : 0 < r) (large : 4*2^(8*r) ≤ m)
    (limit : ∀ y, #(A.pred y) ≤ n*m*r) (size : ∀ y, 32*n*m ≤ #(L y))
    (card : ∀ y, #(Z.near y) ≤ (2^n+1)^4) :
    let P := makeScale hn hr large
    Z.Safe (P.penalty A L (fun _ _ => P.a)) := by
  apply Zone.initial (u := 2 / 2^(12*n)) (by positivity)
  · simpa only [Nat.cast_one, one_mul] using degree (k := 1) hn
      (show 0 < (2^n+1)^4 by positivity)
  · exact fun y => degree hn (card y)
  intro x
  rw [show (2:ℚ) / 2^(12*n) / 2 = 1 / 2^(12*n) by ring]
  exact initial_bound hn hr large limit size x

variable [Fintype V]

theorem list_color (tri : Sparse A) (hn : 0 < n) (hr : 0 < r) (large : 4*2^(8*r) ≤ m)
    (limit : ∀ y, #(A.pred y) ≤ n*m*r) (size : ∀ y, 32*n*m ≤ #(L y))
    (cover : ∀ x, Z.Together (affects A x)) (card : ∀ y, #(Z.near y) ≤ (2^n+1)^4) :
    ∃ g : V → K, (∀ y, g y ∈ L y) ∧ ∀ y, ∀ z ∈ A.pred y, g y ≠ g z := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) large
  exact color tri cover (fun x => card_pos.mp (lt_of_lt_of_le (by positivity) (size x)))
    (start hn hr large limit size card)

end Scale

end TruthMines.Results.LocalDegeneracy
