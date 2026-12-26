module

public import TruthMines.Results.TwistDivisors.Degree.Multiplier

/-! # Vertical growth of the regularized series on each side of the strip -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma logNorm_conj (s : ℂ) : logNorm (conj s) = logNorm s := by simp [logNorm]
lemma logNorm_neg (s : ℂ) : logNorm (-s) = logNorm s := by simp [logNorm]

lemma line_minus (x : ℝ) (m : ℕ) :
    Rate (fun t => logNorm ((pt x t - 1)^m)) m := by
  refine ((line_rate (x-1) one_pos 0).smul m).congr (.of_forall fun t => ?_) (mul_one _)
  dsimp only
  rw [one_mul,add_zero,logNorm_pow,show pt x t - 1 = pt (x-1) t by apply Complex.ext <;> simp]

lemma left_ne {s : ℂ} (hx : s.re < 0) : s ≠ 0 := by intro h; simp [h] at hx

lemma off_one {s : ℂ} (hx : s.re ≠ 1) : s - 1 ≠ 0 :=
  sub_ne_zero.mpr fun h => hx (by rw [h,one_re])

variable {f : Coeff}

def absSum (f : Coeff) (x : ℝ) := ∑' n, ‖LSeries.term f x n‖

lemma series_bound {x : ℝ} (hf : LSeriesSummable f x) {s : ℂ} (hs : x ≤ s.re) :
    ‖LSeries f s‖ ≤ absSum f x :=
  tsum_of_norm_bounded (Summable.norm hf).hasSum
    (fun n => LSeries.norm_term_le_of_re_le_re f (show (x:ℂ).re ≤ s.re from hs) n)

lemma Euler.nonzero (h : Euler f) {s : ℂ} (hs : 1 < s.re) : LSeries f s ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hb⟩ := h
  rw [(hb s hs).2]
  exact exp_ne_zero _

lemma Euler.line (h : Euler f) {x : ℝ} (hx : 1 < x) :
    Rate (fun t => logNorm (LSeries f (pt x t))) 0 := by
  obtain ⟨_,b,_,_,_,_,_,_,hb⟩ := h
  refine Rate.bounded (C := absSum b x) (.of_forall fun t => ?_)
  rw [(hb _ (by rwa [pt_re] : 1 < (pt x t).re)).2,logNorm,norm_exp,Real.log_exp]
  exact (abs_re_le_norm _).trans (series_bound (hb x hx).1 (pt_re x t).ge)

namespace Continuation

variable (D : Continuation f) (hf : Euler f)

include hf in
lemma right_rate {x : ℝ} (hx : 1 < x) :
    Rate (fun t => logNorm (D.u (pt x t))) D.m := by
  refine ((line_minus x D.m).add (hf.line hx)).congr (.of_forall fun t => ?_) (add_zero _)
  have h₀ : 1 < (pt x t).re := by rwa [pt_re]
  dsimp only
  rw [(D.series _ h₀).2,logNorm_mul (pow_ne_zero _ (off_one h₀.ne')) (hf.nonzero h₀)]

/-- Substitution at the regular point on the right cancels the right
power of the pole denominator exactly. -/
lemma left_id {s : ℂ} (hs : s.re < 0) :
    D.u s * conj (inverse D.Q D.P (1-conj s)) =
      D.ε * (s-1)^D.m * conj (LSeries f (1-conj s)) * inverse D.Q D.P s := by
  have he := D.equation s
  rw [(D.series _ (by simp;linarith : 1 < (1-conj s).re)).2,map_mul,map_pow,map_sub,map_sub,
    map_one,conj_conj,show 1-s-1 = -s by ring] at he
  apply mul_left_cancel₀ (pow_ne_zero D.m (neg_ne_zero.mpr (left_ne hs)))
  linear_combination he

include hf in
lemma left_rate {x : ℝ} (hx : x < 0) :
    Rate (fun t => logNorm (D.u (pt x t))) (D.m + (1-2*x)*mass D.P) := by
  have h₁ : 1 < 1-x := by linarith
  have hε : D.ε ≠ 0 := norm_pos_iff.mp (by rw [D.unit];exact one_pos)
  refine (((line_minus x D.m).add (hf.line h₁)).add
    (inverse_rate D.positive D.P x (1-x))).congr ?_ (by ring)
  filter_upwards [high_ne D.positive D.P x] with t ht
  have h₀ : (pt x t).re < 0 := by rwa [pt_re]
  have he : 1-conj (pt x t) = pt (1-x) t := by apply Complex.ext <;> simp
  have hi := inverse_ne D.positive D.P (s := pt (1-x) t) (by rw [pt_re];linarith)
  have hn := pow_ne_zero D.m (off_one (by linarith : (pt x t).re ≠ 1))
  have hs := hf.nonzero (s := pt (1-x) t) (by rwa [pt_re])
  have hd := D.left_id h₀
  rw [he] at hd
  have hd' := congrArg logNorm ((eq_div_iff (by simpa using hi : conj (inverse D.Q D.P (pt (1-x) t)) ≠ 0)).mpr hd)
  rw [div_eq_mul_inv,logNorm_mul
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hε hn) (by simpa using hs)) ht)
    (inv_ne_zero (by simpa using hi)),
    logNorm_mul (mul_ne_zero (mul_ne_zero hε hn) (by simpa using hs)) ht,
    logNorm_mul (mul_ne_zero hε hn) (by simpa using hs),logNorm_mul hε hn,logNorm_conj] at hd'
  have hz : logNorm D.ε = 0 := by rw [logNorm,D.unit,Real.log_one]
  rw [hd',hz,show logNorm (conj (inverse D.Q D.P (pt (1-x) t)))⁻¹ =
    -logNorm (inverse D.Q D.P (pt (1-x) t)) by simp [logNorm]]
  ring

end Continuation

end TruthMines.Results.TwistDivisors.Selberg
