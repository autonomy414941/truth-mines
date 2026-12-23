import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeConeMaskProbe
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Filter Set Complex Function
open scoped Topology ContDiff SchwartzMap BigOperators

namespace OSWForwardTubeExponentialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The full derivative is taken in real momentum coordinates. In
particular its bounds are on multilinear operator norms, not only on
coordinatewise values. -/
theorem iteratedFDeriv_linear_exp_apply (v : E→L[ℝ]ℂ) (n : ℕ) (p : E)
    (u : Fin n→E) :
    iteratedFDeriv ℝ n (fun x=>Complex.exp (v x)) p u =
      Complex.exp (v p) * ∏ j, v (u j) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hs : ContDiff ℝ ∞ (fun x=>Complex.exp (v x)) := v.contDiff.cexp
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n (fun x=>Complex.exp (v x))) p :=
      (ContDiff.differentiable_iteratedFDeriv (m:=n) (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)) hs) p
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih _ (Fin.tail u)]
    have hE := ((v.hasFDerivAt (x:=p)).cexp.mul_const (∏ j, v (Fin.tail u j))).fderiv
    rw [hE,Fin.prod_univ_succ]
    simp only [smul_apply,smul_eq_mul,
      Fin.tail]
    ring

theorem iteratedFDeriv_linear_exp_norm (v : E→L[ℝ]ℂ) (n : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ n (fun x=>Complex.exp (v x)) p‖ ≤
      Real.exp (v p).re * ‖v‖^n := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [iteratedFDeriv_linear_exp_apply,norm_mul,Complex.norm_exp,norm_prod]
  calc
    _ ≤ Real.exp (v p).re * ∏ j, (‖v‖*‖u j‖) := by
      gcongr with j
      exact v.le_opNorm _
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_assoc]

/-- A uniform polynomial against a strictly decaying real exponential. -/
theorem shifted_power_exp_decay {a : ℝ} (ha : 0<a) (m : ℕ) {r : ℝ} (hr : 0≤r) :
    (1+r)^m * Real.exp (-a*r) ≤ Real.exp a * (m.factorial:ℝ) / a^m := by
  have ht : 0≤ a*(1+r) := by positivity
  have h := Real.pow_div_factorial_le_exp (a*(1+r)) ht m
  have hf : 0<(m.factorial:ℝ) := by positivity
  have h' := (div_le_iff₀ hf).mp h
  rw [mul_pow] at h'
  apply (le_div_iff₀ (pow_pos ha _)).mpr
  calc
    _ = (a^m * (1+r)^m) * Real.exp (-a*r) := by ring
    _ ≤ (Real.exp (a*(1+r)) * (m.factorial:ℝ)) * Real.exp (-a*r) :=
      mul_le_mul_of_nonneg_right h' (Real.exp_nonneg _)
    _ = Real.exp a * (m.factorial:ℝ) := by
      have heq : a*(1+r)+(-a*r)=a := by ring
      rw [mul_comm _ (m.factorial:ℝ),mul_assoc,←Real.exp_add,heq,mul_comm]

#print axioms iteratedFDeriv_linear_exp_apply
#print axioms iteratedFDeriv_linear_exp_norm
#print axioms shifted_power_exp_decay
end OSWForwardTubeExponentialJets
