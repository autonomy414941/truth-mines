module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A bounded entire filter on a strip
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate


namespace Boundary

def filterC (z K : ℝ) (x : ℂ) := Complex.exp (-Complex.exp ((x-z)/K))

def gate (z K x : ℝ) := Real.exp (-Real.exp ((x-z)/K))

theorem coe_gate (z K x : ℝ) : filterC z K x = (gate z K x : ℂ) := by
  simp [filterC,gate]

theorem entire (z K : ℝ) : Differentiable ℂ (filterC z K) :=
  ((differentiable_id.sub_const (z : ℂ)).div_const (K : ℂ)).cexp.neg.cexp

theorem bounded (z x : ℝ) {K : ℝ} (hK : 0 < K) (u : ℂ) (hu : u ∈ Metric.sphere (x : ℂ) K) :
    ‖filterC z K u‖ ≤ 1 := by
  have hi : |u.im| ≤ K := by
    simpa [mem_sphere_iff_norm.mp hu] using Complex.abs_im_le_norm (u - (x : ℂ))
  have hu' : |((u - z) / K).im| ≤ 1 := by
    rw [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero,abs_div,
      abs_of_pos hK,div_le_iff₀ hK,one_mul]
    exact hi
  rw [filterC,Complex.norm_exp,Real.exp_le_one_iff,Complex.neg_re,neg_nonpos,
    Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · linarith [(abs_le.mp hu').1,Real.pi_gt_three]
  · linarith [(abs_le.mp hu').2,Real.pi_gt_three]

def coeff (z K : ℝ) (n : ℕ) (x : ℝ) :=
  (((n.factorial : ℂ)⁻¹ * iteratedDeriv n (filterC z K) (x : ℂ)).re)

theorem coeff_bound (z : ℝ) {K : ℝ} (hK : 0 < K) (n : ℕ) (x : ℝ) :
    |coeff z K n x| ≤ K⁻¹^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hK
    (entire z K).differentiableOn.diffContOnCl (bounded z x hK)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [inv_pow,inv_mul_le_iff₀ hn]
  simp only [mul_one,div_eq_mul_inv,le_refl]

theorem gate_sum (z K x d : ℝ) :
    HasSum (fun n : ℕ => d ^ n * coeff z K n x) (gate z K (x+d)) := by
  have h := Complex.hasSum_taylorSeries_of_entire (entire z K) (x : ℂ) ((x+d : ℝ) : ℂ)
  rw [coe_gate] at h
  have hr := h.map Complex.reCLM.toLinearMap Complex.reCLM.continuous
  rw [show Complex.reCLM.toLinearMap (gate z K (x+d) : ℂ) = gate z K (x+d) from rfl] at hr
  refine hr.congr_fun fun i => ?_
  symm
  change ( (( i.factorial : ℂ)⁻¹ • (((x+d : ℝ) : ℂ) - x) ^ i •
    iteratedDeriv i (filterC z K) (x : ℂ)) : ℂ).re = _
  rw [Complex.ofReal_add,add_sub_cancel_left,smul_eq_mul,smul_eq_mul,
    mul_left_comm,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  rfl

theorem gate_change (z K x d : ℝ) :
    HasSum (fun n : ℕ => d^(n+1) * ((-1 : ℝ)^(n+1) * coeff z K (n+1) x))
      (gate z K (x-d) - gate z K x) := by
  have hc : coeff z K 0 x = gate z K x := by
    simp [coeff,coe_gate]
  have ht := (hasSum_nat_add_iff' 1).mpr (gate_sum z K x (-d))
  simp only [sum_range_one,pow_zero,one_mul,hc,← sub_eq_add_neg] at ht
  refine ht.congr_fun fun i => ?_
  rw [neg_eq_neg_one_mul d,mul_pow]
  ring

end Boundary

end TruthMines.Results.StabilizerBarrier
