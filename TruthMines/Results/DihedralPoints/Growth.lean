module

public import TruthMines.Results.DihedralPoints.ChartMass
public import TruthMines.Results.DihedralPoints.Statement

/-!
# Polynomial dependence on the three coefficients

The base for all polynomial estimates is twice their product.
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {F : O f}

def base (f : Form) := 2 * f.weight

lemma base_pos (f : Form) : 0 < base f := Nat.mul_pos (by decide) f.weight_pos

lemma disc_bound (f : Form) : 2 * disc f ≤ base f :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ f.hc)

lemma scale_bound (f : Form) : 1 + disc f ≤ base f := by
  have := disc_bound f
  have := disc_pos f
  omega

lemma coeff_bound (f : Form) (k : ℕ) :
    f.a * f.c * (1 + disc f)^k ≤ base f ^ (k+1) := by
  rw [pow_succ']
  have ha : f.a * f.c ≤ f.weight :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ f.hb)
  exact Nat.mul_le_mul (ha.trans (Nat.le_mul_of_pos_left _ (by decide)))
    (Nat.pow_le_pow_left (scale_bound f) _)

lemma denominator_bound (hF : Admissible k F A) : denom f F ≤ base f ^ (k+2) := by
  rw [denom,hF.norm,pow_succ' _ (k+1)]
  exact Nat.mul_le_mul (disc_bound f)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF.bound _)).trans (coeff_bound f k))

lemma reps_bound (f : Form) (k : ℕ) : #(reps f k) ≤ 9 * base f ^ (2*k+3) := by
  have hp := pow_pos (base_pos f) (k+1)
  have he := coeff_bound f k
  have hh : 2 * (f.a * f.c * (1 + disc f)^k) + 1 ≤ 3 * base f ^ (k+1) := by omega
  apply (card_reps f k).trans
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hh 2) (scale_bound f)).trans_eq ?_
  ring

end DihedralPoints
