module

public import TruthMines.Results.Quantization.Tail
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# One-dimensional Gaussian calculus and strict log concavity of the CDF
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Results.Quantization

abbrev normal : Measure ℝ := gaussianReal 0 1

def bell : ℝ → ℝ := gaussianPDFReal 0 1

def Phi (x : ℝ) : ℝ := tail bell (-x)

theorem normal_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂normal) = ∫ x, bell x * f x :=
  integral_gaussianReal_eq_integral_smul one_ne_zero

theorem bell_eq (x : ℝ) : bell x = (√(2*π))⁻¹ * exp (-(x^2/2)) := by
  simp [bell, gaussianPDFReal, neg_div]

theorem bell_pos (x : ℝ) : 0 < bell x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb1

theorem bell_le (x : ℝ) : bell x ≤ 1 := by
  rw [bell_eq]
  exact unit_mul (inv_le_one_of_one_le₀ (le_sqrt_of_sq_le (by linarith [pi_gt_three])))
    (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith))

theorem bell_mul_le (x : ℝ) : |x * bell x| ≤ 1 := by
  rw [abs_mul, abs_of_pos (bell_pos _), bell_eq, mul_left_comm, exp_neg, ← div_eq_mul_inv]
  apply unit_mul (inv_le_one_of_one_le₀ (le_sqrt_of_sq_le (by linarith [pi_gt_three])))
    (by positivity)
  rw [div_le_one (exp_pos _)]
  nlinarith [add_one_le_exp (x^2/2), sq_nonneg (|x|-1), sq_abs x]

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x * bell x) x := by
  have hd : HasDerivAt (fun t : ℝ => -(t^2/2)) (-x) x := by
    convert (((hasDerivAt_id' x).pow 2).div_const 2).neg using 1
    ring
  rw [show bell = _ from funext bell_eq]
  convert hd.exp.const_mul (√(2*π))⁻¹ using 1
  ring

@[fun_prop] theorem continuous_bell : Continuous bell :=
  continuous_iff_continuousAt.mpr fun x => (bell_deriv x).continuousAt

theorem bell_even (x : ℝ) : bell (-x) = bell x := by simp [bell_eq]

theorem log_bell (x : ℝ) : log (bell x) = log (√(2*π))⁻¹ - x^2/2 := by
  rw [bell_eq, log_mul (by positivity) (exp_pos _).ne', log_exp, sub_eq_add_neg]

theorem bell_decay : Tendsto bell atTop (𝓝 0) := by
  have hp := tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  simpa only [Function.comp_def, mul_zero, ← bell_eq] using
    (tendsto_exp_atBot.comp hp).const_mul (√(2*π))⁻¹

theorem bell_down (x : ℝ) : Tendsto (fun s => bell (x-s)) atTop (𝓝 0) := by
  simp_rw [← neg_sub _ x, bell_even]
  exact bell_decay.comp (show Tendsto (fun s => s-x) atTop atTop from tendsto_atTop.mpr fun b => by filter_upwards [eventually_ge_atTop (b+x)] with s h; linarith)

theorem bell_int : Integrable bell := integrable_gaussianPDFReal _ _

theorem bell_mass : (∫ x, bell x) = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero

theorem bell_moment : Integrable (fun x => x * bell x) := by
  refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul
    (√(2*π))⁻¹).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [bell_eq]
  ring_nf

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  tail_pos bell_int.integrableOn (fun _ _ => bell_pos _)

theorem Phi_le (x : ℝ) : Phi x ≤ 1 :=
  (setIntegral_le_integral bell_int (ae_of_all _ fun u => (bell_pos u).le)).trans_eq bell_mass

theorem Phi_deriv (x : ℝ) : HasDerivAt Phi (bell x) x := by
  simpa only [bell_even, neg_mul_neg, mul_one, Function.comp_def] using!
    (tail_deriv_all bell_int continuous_bell (-x)).comp x (hasDerivAt_id' x).neg

@[fun_prop] theorem continuous_Phi : Continuous Phi :=
  continuous_iff_continuousAt.mpr fun x => (Phi_deriv x).continuousAt

theorem Phi_mono : Monotone Phi :=
  (strictMono_of_deriv_pos fun x => by rw [(Phi_deriv x).deriv]; exact bell_pos x).monotone

theorem Phi_down (x : ℝ) : Tendsto (fun s => Phi (x-s)) atTop (𝓝 0) := by
  simp only [Phi, neg_sub]
  exact (tail_zero bell).comp (show Tendsto (fun s => s-x) atTop atTop from tendsto_atTop.mpr fun b => by filter_upwards [eventually_ge_atTop (b+x)] with s h; linarith)

theorem gap_mass (x : ℝ) : (∫ s in Ioi (0 : ℝ), bell (x-s)) = Phi x := by
  have hd (s : ℝ) (_ : s ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => -Phi (x-t)) (bell (x-s)) s := by
    simpa using! ((Phi_deriv (x-s)).comp s ((hasDerivAt_id' s).const_sub x)).neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (bell_int.comp_sub_left x).integrableOn (Phi_down x).neg

theorem gap_moment_int (x : ℝ) : Integrable (fun s => s * bell (x-s)) := by
  refine (((bell_int.comp_sub_left x).const_mul x).sub
    (bell_moment.comp_sub_left x)).congr (ae_of_all _ fun s => ?_)
  simp only [Pi.sub_apply]
  ring

theorem gap_moment (x : ℝ) :
    (∫ s in Ioi (0:ℝ), s * bell (x-s)) = bell x + x * Phi x := by
  have hd (s : ℝ) (_ : s ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => bell (x-t)) ((x-s) * bell (x-s)) s := by
    simpa only [neg_mul, mul_neg, neg_neg, mul_one] using! (bell_deriv (x-s)).comp s ((hasDerivAt_id' s).const_sub x)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (bell_moment.comp_sub_left x).integrableOn (bell_down x)
  simp_rw [sub_mul] at he
  rw [integral_sub ((bell_int.comp_sub_left x).integrableOn.const_mul x)
    (gap_moment_int x).integrableOn, integral_const_mul, gap_mass, sub_zero] at he
  linarith

theorem Phi_strict : StrictConcaveOn ℝ univ (fun x => log (Phi x)) := by
  apply StrictAnti.strictConcaveOn_univ_of_deriv (continuous_Phi.log (fun x => (Phi_pos x).ne'))
  rw [show deriv (fun x => log (Phi x)) = (fun x => bell x / Phi x) from funext fun x =>
    ((Phi_deriv x).log (Phi_pos x).ne').deriv]
  apply strictAnti_of_deriv_neg
  intro x
  rw [((bell_deriv x).fun_div (Phi_deriv x) (Phi_pos x).ne').deriv]
  have hg := tail_pos (s := 0) (gap_moment_int x).integrableOn
    (fun s hs => mul_pos hs (bell_pos _))
  rw [tail, gap_moment] at hg
  apply div_neg_of_neg_of_pos _ (pow_pos (Phi_pos _) _)
  nlinarith [mul_pos (bell_pos x) hg]

end TruthMines.Results.Quantization
