module

public import TruthMines.Results.MycielskiHaemers.Compression
import Mathlib.Tactic.Ring

/-! Scale consecutive blocks in the ratio (b−a) : a so that a pair
of blocks fits an integral number of copies of an input representation
of demand a in dimension b. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open TruthMines.Core.Combinatorics.FractionalHaemers TruthMines.Core.LinearAlgebra.SplitPair Matrix

def width (a b r : ℕ) (i : Fin (r+1)) : ℕ :=
  a ^ (r - i.val) * (b-a) ^ i.val

variable {a b r : ℕ}

theorem first_width : width a b r 0 = a ^ r := by simp [width]

theorem width_pos (ha : 0 < a) : 0 < Fintype.card (Slot (width a b r)) := by
  rw [card_slot]
  exact lt_of_lt_of_le (show 0 < width a b r 0 by rw [first_width]; positivity)
    (single_le_sum (f := width a b r) (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem pair_width (hab : a ≤ b) (i : Fin (r+1)) (hi : i.val < r) :
    ∃ m : ℕ, width a b r i = a * m ∧ Fintype.card (Band (width a b r) i) = b * m := by
  let j : Fin (r+1) := ⟨i.val + 1, by omega⟩
  let m := a ^ (r - j.val) * (b-a) ^ i.val
  have he : j.val = i.val + 1 := rfl
  have h₁ : width a b r i = a * m := by
    unfold width m
    rw [show r - i.val = r - j.val + 1 by omega, pow_succ]
    ring
  have h₂ : width a b r j = (b-a) * m := by
    unfold width m
    rw [he, pow_succ]
    ring
  refine ⟨m, h₁, ?_⟩
  rw [card_band _ i j he, h₁, h₂, ← Nat.add_mul, Nat.add_sub_of_le hab]

variable {V A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {G : SimpleGraph V}
  {K : Type*} [Field K]

theorem make_layers [Nonempty V] (R : Rep G K A B) (r : ℕ) :
    Nonempty (Layers G K (width (Fintype.card A) (Fintype.card B) r)) := by
  let c := width (Fintype.card A) (Fintype.card B) r
  have aux (i : Fin (r+1)) :
      ∃ (X : V → Matrix (Band c i) (Fin (c i)) K)
        (Y : V → Matrix (Fin (c i)) (Band c i) K),
        (∀ v, Y v * X v = 1) ∧ (i.val < r → ∀ {v w}, G.Adj v w → Y v * X w = 0) := by
    by_cases hi : i.val < r
    · obtain ⟨m, hm, hn⟩ := pair_width R.card_le i hi
      let f : Fin (c i) ≃ A × Fin m := Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]; exact hm)
      let g : Band c i ≃ B × Fin m := Fintype.equivOfCardEq (by
        rw [Fintype.card_prod, Fintype.card_fin]; exact hn)
      let P := (R.copies (Fin m)).relabel f g
      exact ⟨P.X, P.Y, P.self, fun _ _ _ e => P.edge e⟩
    · exact ⟨fun _ => ((1 : Matrix (Band c i) (Band c i) K).submatrix (home c i) id)ᵀ, fun _ => ((1 : Matrix (Band c i) (Band c i) K).submatrix (home c i) id),
        fun _ => by rw [identitySubmatrix_mul_transpose, Matrix.submatrix_one _ (home_inj c i)], fun e => (hi e).elim⟩
  choose X Y h h' using aux
  exact ⟨⟨X, Y, h, h'⟩⟩

end TruthMines.Results.MycielskiHaemers
