module

public import TruthMines.Results.CompressWithAnother.RankPrice

/-!
# Balancing three rank minimizers

Test the independent sets from the images at prices 2, 3 and 4 against
the same word, a minimizer at price 2. Optimality at adjacent prices
eliminates the intermediate ranks and lengths.
-/

@[expose] public section

open TruthMines.Core.Automata Finset

namespace TruthMines.Results.CompressWithAnother

/-- Here `x,y,z` are the lengths at prices 2,3,4, and `R,S,V` are the
corresponding ranks multiplied by `n`. The time available is `U-1`. -/
private lemma balance {U n x y z R S V m : ℕ}
    (hU : U ≤ x + R) (h23 : R + 2*x ≤ S + 2*y) (h34 : S + 3*y ≤ V + 3*z)
    (h4 : V + 4*z ≤ m)
    (hx : U ≤ x + x + n ∨ 2*U + R ≤ 2*(x + x + R + 2*n))
    (hy : U ≤ y + x + n ∨ 3*U + S ≤ 3*(y + x + R + 2*n))
    (hz : U ≤ z + x + n ∨ 4*U + V ≤ 4*(z + x + R + 2*n)) :
    32*U ≤ 19*m + 64*n := by
  by_contra! h
  -- In the short-time cases, optimality bounds the omitted rank term.
  have hR : 3*m ≤ 16*R := by omega
  have h2 : 2*U ≤ 4*x + R + 4*n := by omega
  have h3 : 3*U + S ≤ 3*(y + x + R + 2*n) := by omega
  have h4' : 4*U + V ≤ 4*(z + x + R + 2*n) := by omega
  -- Use weights 8, 4 and 1, then substitute at prices 2, 3 and 4.
  linarith only [h, h2, h3, h4', h23, h34, h4, Nat.zero_le z]

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {q : Q} {T : ℕ}

/-- An upper bound on the collision time in terms of the rank and length
of an arbitrary word. In particular a word of linear length and rank `r`
gives a bound of `19 n r / 32 + O(n)`. -/
lemma Isolated.rank_price_bound (hT : Isolated A q T) (hsync : A.IsSynchronizing)
    (hsc : A.IsStronglyConnected) (hn : 2 ≤ Fintype.card Q) (v : List α) :
    32*(T+1) ≤ 19*(#(A.image univ v)*Fintype.card Q + 4*v.length) + 64*Fintype.card Q := by
  obtain ⟨v₂, h₂⟩ := exists_priced A 2
  obtain ⟨v₃, h₃⟩ := exists_priced A 3
  obtain ⟨v₄, h₄⟩ := exists_priced A 4
  have hU : T+1 ≤ v₂.length + #(A.image univ v₂)*Fintype.card Q :=
    (hT.rank_bound hsync hn v₂).trans_le
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) _)
  exact balance hU (h₂ v₃) (h₃ v₄) (h₄ v)
    (h₂.compare (by decide) hT hsync hsc hn v₂)
    (h₃.compare (by decide) hT hsync hsc hn v₂)
    (h₄.compare (by decide) hT hsync hsc hn v₂)

end TruthMines.Results.CompressWithAnother
