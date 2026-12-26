module

public import TruthMines.Results.TwistClusters.Mollifier
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Dirichlet

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Absolute convergence and the gap in the mollified series -/

open HybridDensity.LogFree

variable {d : ℕ} {F : Family d} {x : Twist} {Q : ℝ} {s : ℂ}

private theorem inverse_gap (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q)
    (x : Twist) (hs : 2 ≤ s.re) :
    ‖M F P Q 0 x s - LSeries (twist x F.b) s‖ ≤
      weightTwo F.b * 2 * Real.exp (-P.a * (s.re-2) * Real.log Q) := by
  have hm := M_series F P hQ 0 x s
  have hb := (right_series hf.invMean x hs).1.LSeriesHasSum
  have hh := (summable_weight_two hf.invMean).hasSum
  refine HasSum.norm_le_of_bounded (hm.sub hb) ((hh.mul_right 2).mul_right _) fun n => ?_
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  rw [LSeries.norm_term_eq, ite_eq_right hn,Pi.sub_apply]
  have hn0 : 0 < (n:ℝ) := by positivity
  by_cases h : Real.log n ≤ P.a * Real.log Q
  · have he : inverse F P (Real.log Q) 0 n = F.b n := by
      simp [inverse,phase,P.window_flat (Real.log_pos hQ) hn h]
    simp only [twist,he,sub_self,norm_zero,zero_div]
    positivity
  have ht : ‖twist x (inverse F P (Real.log Q) 0) n - twist x F.b n‖ ≤ ‖F.b n‖*2 := by
    refine (norm_sub_le _ _).trans ?_
    have ha := (norm_twist_le x _ n).trans (inverse_le F P (Real.log Q) 0 n)
    linarith [norm_twist_le x F.b n]
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  calc
    _ = ‖F.b n‖ / (n:ℝ)^2 * 2 * Real.exp (-(s.re-2)*Real.log n) := by
      rw [show (n:ℝ)^s.re = (n:ℝ)^(2:ℝ) * (n:ℝ)^(s.re-2) from
        (by rw [← Real.rpow_add hn0];ring_nf), Real.rpow_ofNat,
        Real.rpow_def_of_pos hn0, neg_mul,Real.exp_neg,mul_comm (s.re-2)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (not_le.mp h).le (sub_nonneg.mpr hs)]

theorem G_gap (hf : F.Admissible) (hx : x ∈ F.twists) (P : Cutoff)
    (hQ : 1 < Q) (hs : 2 ≤ s.re) :
    ‖G F P Q 0 x s - 1‖ ≤
      (weightTwo F.a * (weightTwo F.b * 2)) * Real.exp (-P.a * (s.re-2) * Real.log Q) := by
  have hb := (right_series hf.invMean x hs).1.LSeriesHasSum
  have hsa : LSeriesHasSum (twist x F.a) s (F.L x s) := hf.series x hx s (by linarith)
  have he := (hsa.convolution hb).LSeries_eq
  rw [twist_product, hf.inverse, twist_unit, LSeries_delta, Pi.one_apply] at he
  rw [G,Pi.mul_apply,he,← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul (hf.right_upper hx hs) (inverse_gap hf P hQ x hs)
    (norm_nonneg _) (weightTwo_nonneg _)

end TruthMines.Results.TwistClusters
