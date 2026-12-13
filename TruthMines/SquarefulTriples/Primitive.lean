import TruthMines.SquarefulTriples.PrimitiveDensity

/-!
# Primitive directions in an ellipse

The error constant is independent of the ellipse, the modulus and the
primitive residue class.
-/

open Filter Finset Real ArithmeticFunction

noncomputable section

namespace SquarefulTriples.Form

variable (f : Form) {r : ℝ} {m : ℕ} [NeZero m] (z : ClassPair m)

lemma scale_error (hr : 0 < r) (hz : IsCoprime z.1 z.2) (d : ℕ) :
    ‖(moebius d : ℝ) * #(f.multiples r z d) - factor m d * (f.area * (r/m)^2)‖ ≤
      4 * r ^ (3/2 : ℝ) * (1 / (d : ℝ) ^ (3/2 : ℝ)) := by
  rw [Real.norm_eq_abs]
  by_cases hd : d = 0
  · subst d
    simp [factor,Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
  by_cases hc : Nat.Coprime d m
  · have hd' := Nat.pos_of_ne_zero hd
    rw [f.multiples_eq z hr.le hd' hc,factor,ite_eq_left hc]
    let s := reduceClass d z
    have hh := f.refined_cell s (show 0 < r / d by positivity)
    rw [show (moebius d : ℝ) / d^2 * (f.area * (r/m)^2) =
       (moebius d : ℝ) * (f.area * (r/d/m)^2) by ring,← mul_sub,abs_mul]
    refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) ?_
    · exact_mod_cast abs_moebius_le_one (n := d)
    · rw [Real.div_rpow hr.le (by positivity)] at hh
      exact hh.trans_eq (by ring)
  · have he : f.multiples r z d = ∅ := by
      by_contra! h
      exact hc (f.unit_of_multiple z hz h)
    simp only [he,card_empty,Nat.cast_zero,mul_zero,factor,ite_eq_right hc,zero_mul,sub_zero,abs_zero]
    positivity

theorem primitive_error (hr : 0 < r) (hz : IsCoprime z.1 z.2) :
    |(#(f.primitive r z) : ℝ) - density m * (f.area * (r/m)^2)| ≤
      sieveCost * r ^ (3/2 : ℝ) := by
  have h₁ : Summable (fun d : ℕ => (moebius d : ℝ) * #(f.multiples r z d)) := by
    refine summable_of_ne_finset_zero (s := range (⌊r⌋₊+1)) ?_
    intro d hd
    have hh : f.multiples r z d = ∅ := by
      by_contra! h
      have := (f.multiples_bound z hr.le h).2
      exact hd (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor this)))
    simp [hh]
  have h₂ := (factor_summable m).mul_right (f.area * (r/m)^2)
  have h₃ := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)).mul_left
    (4 * r ^ (3/2 : ℝ))
  rw [f.sieve z hr.le,density,← tsum_mul_right,← h₁.tsum_sub h₂,← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm (h₁.sub h₂).norm)
  apply le_trans ((h₁.sub h₂).norm.tsum_le_tsum (f.scale_error z hr hz) h₃)
  rw [tsum_mul_left,sieveCost]
  exact le_of_eq (by ring)

end SquarefulTriples.Form
