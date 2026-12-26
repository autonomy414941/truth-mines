module

public import TruthMines.Results.TwistClusters.Frequency
public import TruthMines.Results.HybridDensity.Completion

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Entire products and variation of the reciprocal factor -/

open HybridDensity.LogFree ArithmeticFunction

variable {d : ℕ} {F : Family d} {x : Twist} {Q : ℝ}

def M (F : Family d) (P : Cutoff) (Q u : ℝ) (x : Twist) :=
  moll (inverse F P (Real.log Q) u) x (Q ^ P.b)

def G (F : Family d) (P : Cutoff) (Q u : ℝ) (x : Twist) : ℂ → ℂ :=
  F.L x * M F P Q u x

theorem G_diff (hf : F.Admissible) (hx : x ∈ F.twists) (P : Cutoff) (Q u : ℝ) :
    Differentiable ℂ (G F P Q u x) :=
  (hf.differentiable_L hx).mul (differentiable_moll _ _ _)

theorem full_support (F : Family d) (P : Cutoff) (hQ : 1 < Q) (u : ℝ) :
    trunc (inverse F P (Real.log Q) u) (Q ^ P.b) = inverse F P (Real.log Q) u := by
  have hq : 0 < Q := by linarith
  ext n
  by_cases hn : (n:ℝ) ≤ Q ^ P.b
  · simp [trunc,hn]
  have hn0 : 0 < (n:ℝ) := (Real.rpow_pos_of_pos hq _).trans (not_le.mp hn)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hq _) (not_le.mp hn).le
  rw [Real.log_rpow hq] at hlog
  have hn' : n ≠ 0 := Nat.ne_of_gt (by exact_mod_cast hn0)
  simp [trunc,inverse,hn,P.window_zero (Real.log_pos hQ) hn' hlog]

theorem M_series (F : Family d) (P : Cutoff) (hQ : 1 < Q) (u : ℝ) (x : Twist) (s : ℂ) :
    LSeriesHasSum (twist x (inverse F P (Real.log Q) u)) s (M F P Q u x s) := by
  have hq : 0 < Q := by linarith
  have hm := series_moll (inverse F P (Real.log Q) u) x (by positivity : 0 ≤ Q ^ P.b) s
  rw [full_support F P hQ] at hm
  exact hm

theorem G_series (hf : F.Admissible) (hx : x ∈ F.twists) (P : Cutoff) (hQ : 1 < Q)
    (u : ℝ) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (twist x (combined F P (Real.log Q) u)) s (G F P Q u x s) := by
  rw [combined,mul_comm _ F.a,← twist_product]
  exact (show LSeriesHasSum (twist x F.a) s _ from hf.series _ hx s hs).convolution
    (M_series _ _ hQ _ _ _)

theorem M_translate (F : Family d) (P : Cutoff) (Q u : ℝ) (x : Twist) (s : ℂ) :
    M F P Q 0 x (s - u * I / Real.log Q) = M F P Q u x s := by
  unfold M moll
  refine sum_congr rfl fun n hn => ?_
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have he : (n:ℂ)^(↑u * I / Real.log Q) = phase (u / Real.log Q) n := by
    rw [← ofReal_natCast,cpow_def_of_ne_zero (ofReal_ne_zero.mpr hn0.ne'),
      ← ofReal_log hn0.le,phase,ofReal_mul,ofReal_div]
    congr 1
    ring
  rw [neg_sub,sub_eq_add_neg,cpow_add _ _ (by exact_mod_cast
    (show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1) : (n:ℂ) ≠ 0),he]
  simp [twist,inverse,phase]
  ring

theorem M_type (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (u : ℝ)
    (x : Twist) {s z : ℂ} (hs : 0 ≤ s.re) (hz : 0 ≤ z.re) :
    ‖M F P Q u x (s - z / (Real.log Q : ℂ))‖ ≤
      weightTwo F.b * (Q ^ P.b)^2 * Real.exp (P.b*z.re) := by
  have hq : 0 < Q := by linarith
  have hl := Real.log_pos hQ
  let X := Q ^ P.b
  have hx : 0 < X := by unfold X; positivity
  have h := (summable_weight_two hf.invMean).sum_le_tsum (Icc 1 ⌊X⌋₊)
    (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sq_nonneg X)) (Real.exp_pos _).le)
  rw [sum_mul,sum_mul]
  unfold M moll
  refine norm_sum_le_of_le _ fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  have hn0 : 0 < (n:ℝ) := by linarith
  have hnX : (n:ℝ) ≤ X := (Nat.le_floor_iff hx.le).mp h₂
  have ht : ‖twist x (inverse F P (Real.log Q) u) n‖ ≤ ‖F.b n‖ / (n:ℝ)^2 * X^2 := by
    refine ((norm_twist_le _ _ _).trans (inverse_le _ _ _ _ _)).trans ?_
    calc
      _ = ‖F.b n‖ / (n:ℝ)^2 * (n:ℝ)^2 := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := by gcongr
  rw [norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn0,neg_re,
    sub_re,div_ofReal_re]
  refine mul_le_mul ht ?_ (by positivity) (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le hn1
    (show -(s.re - z.re / Real.log Q) ≤ z.re / Real.log Q by linarith)).trans ?_
  refine (Real.rpow_le_rpow hn0.le hnX (by positivity : 0 ≤ z.re / Real.log Q)).trans ?_
  rw [Real.rpow_def_of_pos hx,show Real.log X = P.b * Real.log Q from Real.log_rpow hq _]
  exact le_of_eq (congrArg Real.exp (by field_simp))

theorem M_bound (hf : F.Admissible) (P : Cutoff) (hQ : 1 < Q) (u : ℝ)
    (x : Twist) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖M F P Q u x s‖ ≤ weightTwo F.b * (Q ^ P.b)^2 := by
  simpa using M_type hf P hQ u x hs (z := 0) (by simp)

end TruthMines.Results.TwistClusters
