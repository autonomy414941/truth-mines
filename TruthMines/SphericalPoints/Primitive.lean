import TruthMines.SphericalPoints.Divisors

/-!
# Counting primitive signed lattice vectors on a coset
-/

open Finset ArithmeticFunction SquarefulTriples Real

noncomputable section

namespace SphericalPoints.Region

variable (S : Region) {m : ℕ} [NeZero m] (z : ZMod m × ZMod m) {X : ℝ}

lemma scale_error (hX : 0 < X) (hz : IsCoprime z.1 z.2) (d : ℕ) :
    ‖(moebius d : ℝ) * #(S.multiples z X d) - factor m d * (S.area * (X/m)^2)‖ ≤
      15*S.cost * (S.R*X)^(3/2:ℝ) * (1 / (d : ℝ) ^ (3/2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  by_cases hd : d = 0
  · subst d
    simp [factor,Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
  by_cases hc : Nat.Coprime d m
  · have hd' := Nat.pos_of_ne_zero hd
    rw [S.multiples_eq z hX hd' hc,factor,ite_eq_left hc]
    let t := Form.reduceClass d z
    have hh := S.refined t (show 0 < X/d by positivity)
    rw [show (moebius d : ℝ) / d^2 * (S.area * (X/m)^2) =
       (moebius d : ℝ) * (S.area * (X/d/m)^2) by ring,← mul_sub,abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
    · exact_mod_cast abs_moebius_le_one (n := d)
    · rw [← mul_div_assoc S.R X,Real.div_rpow (mul_pos S.pos hX).le
        (by positivity)] at hh
      exact hh.trans_eq (by ring)
  · have he : S.multiples z X d = ∅ := by
      by_contra! h
      exact hc (S.unit_of_multiple z hz h)
    simp only [he,card_empty,Nat.cast_zero,mul_zero,factor,ite_eq_right hc,
      zero_mul,sub_zero,abs_zero]
    have := S.cost_pos
    have := S.pos
    positivity

def discrepancy : ℝ := 15/4*S.cost*sieveCost*S.R^(3/2:ℝ)

lemma discrepancy_nonneg : 0 ≤ S.discrepancy := by
  have := S.cost_pos
  have := S.pos
  have := sieveCost_nonneg
  unfold discrepancy
  positivity

def coefficient (m : ℕ) := density m * (S.area / m^2)

theorem primitive_error (hX : 0 < X) (hz : IsCoprime z.1 z.2) :
    |(#(S.primitive z X) : ℝ) - S.coefficient m * X^2| ≤
      S.discrepancy * X^(3/2:ℝ) := by
  have h₁ := S.sieve z hX
  have h₂ := (factor_summable m).hasSum.mul_right (S.area * (X/m)^2)
  have h₃ := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)).mul_left
    (15*S.cost * (S.R*X)^(3/2:ℝ))
  have hs := h₁.sub h₂
  rw [show S.coefficient m * X^2 = (∑' d, factor m d) * (S.area * (X/m)^2) by
    unfold coefficient density; ring,← hs.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans ?_
  refine (hs.summable.norm.tsum_le_tsum (S.scale_error z hX hz) h₃).trans ?_
  rw [tsum_mul_left,discrepancy,sieveCost,Real.mul_rpow S.pos.le hX.le]
  exact le_of_eq (by ring)

end SphericalPoints.Region
