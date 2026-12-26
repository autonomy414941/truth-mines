module

public import TruthMines.Results.TwistDivisors.Degree.Rate

/-! # Arbitrary real shifts of the vertical gamma ratio -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE

def logNorm (z : ℂ) := Real.log ‖z‖

lemma logNorm_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    logNorm (z*w) = logNorm z + logNorm w := by
  rw [logNorm,norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw)]
  rfl

lemma logNorm_pow (z : ℂ) (n : ℕ) : logNorm (z^n) = n * logNorm z := by
  rw [logNorm,norm_pow,Real.log_pow];rfl

lemma high_scale {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ t : ℝ in high, 1 ≤ |a*t+b| := by
  filter_upwards [high_abs ((1+|b|)/a)] with t ht
  have h₀ := abs_sub (a*t+b) b
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ha] at h₀
  linarith [(div_le_iff₀' ha).mp ht]

lemma pt_ne {y : ℝ} (hy : 1 ≤ |y|) (x : ℝ) : pt x y ≠ 0 := by
  apply norm_pos_iff.mp
  have h := abs_im_le_norm (pt x y)
  rw [pt_im] at h
  linarith

lemma gamma_ne {y : ℝ} (hy : 1 ≤ |y|) (x : ℝ) : Gamma (pt x y) ≠ 0 := by
  rw [Ne, Gamma_eq_zero_iff]
  rintro ⟨m,hm⟩
  have hv := congrArg Complex.im hm
  simp at hv
  norm_num [hv] at hy

lemma line_rate (x : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Rate (fun t => logNorm (pt x (a*t+b))) 1 := by
  have h : Rate (fun t => logNorm (pt x (a*t+b)) - H (a*t+b)) 0 := by
    refine Rate.bounded (C := Real.log (2+|x|)) ?_
    filter_upwards [high_scale ha b] with t ht
    let y := a*t+b
    have h₀ : |y| ≤ ‖pt x y‖ := by simpa using abs_im_le_norm (pt x y)
    have h₁ : ‖pt x y‖ ≤ |x| + |y| := by
      simpa [pt,norm_mul,Complex.norm_real] using norm_add_le (x:ℂ) ((y:ℂ)*I)
    have hn := norm_pos_iff.mpr (pt_ne ht x)
    change 1 ≤ |y| at ht
    change |Real.log ‖pt x y‖ - Real.log (1+|y|)| ≤ _
    rw [abs_le, neg_le_sub_iff_le_add,add_comm _ (Real.log (2+|x|)),sub_le_iff_le_add,
      ← Real.log_mul (by positivity) hn.ne', ← Real.log_mul (by positivity) (by positivity)]
    exact ⟨Real.log_le_log (by positivity) (by nlinarith [abs_nonneg x]),
      Real.log_le_log hn (by nlinarith [abs_nonneg x])⟩
  exact (h.add (Rate.affine ha b)).congr (.of_forall fun _ => sub_add_cancel _ _) (zero_add _)

def γ (x y : ℝ) := logNorm (Gamma (pt x y))

lemma γ_upper {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    ∃ C : ℝ, ∀ y : ℝ, γ u y - γ x y - (u-x) * H y ≤ C := by
  obtain ⟨C,_,hC⟩ := gamma_ratio_vertical_strip (lt_min hx hu) (min_le_max)
  refine ⟨C*|u-x|,fun y => ?_⟩
  have h := hC x u y 0 (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  simp only [add_zero,abs_zero] at h
  have hx' := Gamma_ne_zero_of_re_pos (show 0 < (pt x y).re by rwa [pt_re])
  have hu' := Gamma_ne_zero_of_re_pos (show 0 < (pt u y).re by rwa [pt_re])
  have h₀ := Real.log_le_log (norm_pos_iff.mpr (div_ne_zero hu' hx')) h
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hu') (norm_ne_zero_iff.mpr hx'),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp, Real.log_rpow (by positivity)] at h₀
  exact sub_le_iff_le_add.mpr h₀

lemma γ_bound {x u : ℝ} (hx : 0 < x) (hu : 0 < u) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Rate (fun t => γ u (a*t+b) - γ x (a*t+b)) (u-x) := by
  obtain ⟨C,hC⟩ := γ_upper hx hu
  obtain ⟨D,hD⟩ := γ_upper hu hx
  have h : Rate (fun t => γ u (a*t+b) - γ x (a*t+b) - (u-x) * H (a*t+b)) 0 :=
    Rate.bounded (C := max C D) (.of_forall fun t => abs_le.mpr
      ⟨by linarith [hD (a*t+b), le_max_right C D], (hC _).trans (le_max_left _ _)⟩)
  exact (h.add ((Rate.affine ha b).smul (u-x))).congr
    (.of_forall fun _ => sub_add_cancel _ _) (by ring)

lemma γ_add {y : ℝ} (hy : 1 ≤ |y|) (x : ℝ) :
    γ (x+1) y = γ x y + logNorm (pt x y) := by
  rw [γ, γ, show pt (x+1) y = pt x y + 1 by apply Complex.ext <;> simp,
    Gamma_add_one _ (pt_ne hy _),logNorm_mul (pt_ne hy _) (gamma_ne hy _),add_comm]

lemma γ_rate (x u : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Rate (fun t => γ u (a*t+b) - γ x (a*t+b)) (u-x) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (-x) (-u))
  suffices step : ∀ n : ℕ, ∀ x u : ℝ, 0 < x + n → 0 < u + n →
      Rate (fun t => γ u (a*t+b) - γ x (a*t+b)) (u-x) by
    exact step n x u (by linarith [(max_lt_iff.mp hn).1]) (by linarith [(max_lt_iff.mp hn).2])
  intro k
  induction k with
  | zero =>
    intro x u hx hu
    exact γ_bound (by simpa using hx) (by simpa using hu) ha b
  | succ k ih =>
    intro x u hx hu
    push_cast at hx hu
    have hr := ih (x+1) (u+1) (by linarith) (by linarith)
    refine ((hr.add (line_rate x ha b)).sub (line_rate u ha b)).congr ?_ (by ring)
    filter_upwards [high_scale ha b] with t ht
    rw [γ_add ht,γ_add ht]
    ring

end TruthMines.Results.TwistDivisors.Selberg
