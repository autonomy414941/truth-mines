module

public import TruthMines.Results.Quantization.Normal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A Gaussian extreme-value scale and its Laplace envelope
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

open Quantization

structure Scale (a q : ℝ) : Prop where
  one : 1 ≤ a
  eq : q = a * exp (a^2/2)

theorem scale_exists {q : ℝ} (hq : 3 ≤ q) : ∃ a : ℝ, Scale a q := by
  let f (x : ℝ) := x * exp (x^2/2)
  have he : f 1 ≤ q := by
    have hh := exp_bound_div_one_sub_of_interval (x := 1^2/2) (by norm_num) (by norm_num)
    unfold f
    norm_num at *
    linarith
  have ht : q ≤ f q := le_mul_of_one_le_right (by linarith)
    (one_le_exp_iff.mpr (by positivity))
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ q by linarith)
    (show ContinuousOn f _ by unfold f; fun_prop) (show q ∈ Set.Icc (f 1) (f q) from ⟨he, ht⟩)
  exact ⟨a, ha.1, he.symm⟩

theorem laplace_mass {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => exp (-b * |x|)) ∧
      (∫ x : ℝ, exp (-b * |x|)) = 2/b := by
  have hn : -b < 0 := neg_neg_of_pos hb
  have hl : EqOn (fun x => exp (b*x)) (fun x => exp (-b * |x|)) (Iic 0) := by
    intro x hx
    dsimp only
    rw [abs_of_nonpos hx, neg_mul_neg]
  have hr : EqOn (fun x => exp (-b*x)) (fun x => exp (-b * |x|)) (Ioi 0) := by
    intro x hx
    dsimp only
    rw [abs_of_pos hx]
  have hi := ((integrableOn_exp_mul_Iic hb 0).congr_fun hl measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi hn 0).congr_fun hr measurableSet_Ioi)
  rw [Iic_union_Ioi, integrableOn_univ] at hi
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl (measurableSet_Iic (a := 0)) hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl.symm,
    setIntegral_congr_fun measurableSet_Ioi hr.symm, integral_exp_mul_Ioi hn,
    integral_exp_mul_Iic hb]
  simp
  ring

def envelope (a u : ℝ) := exp ((u^2-a^2)/2 - a/2 * |u-a|)

variable {a q : ℝ}

theorem Scale.pos (h : Scale a q) : 0 < a := lt_of_lt_of_le one_pos h.one
theorem Scale.qpos (h : Scale a q) : 0 < q := h.eq.symm ▸ mul_pos h.pos (exp_pos _)

theorem Scale.envelope_mean (h : Scale a q) :
    Integrable (envelope a) normal ∧ (∫ u, envelope a u ∂normal) ≤ 4/q := by
  have ha := h.pos
  have he (u) : bell u * envelope a u =
      bell 0 * exp (-(a^2/2)) * exp (-(a/2)*|u-a|) := by
    rw [bell_eq, bell_eq, envelope]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, exp_zero, mul_one, mul_assoc,
      ← exp_add]
    congr 2
    ring
  have hh : (∫ u, envelope a u ∂normal) = bell 0 * (4/q) := by
    rw [normal_integral]
    simp_rw [he]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => exp (-(a/2)*|x|)) a,
      (laplace_mass (half_pos ha)).2, exp_neg, h.eq]
    ring
  have hp := h.qpos
  refine ⟨?_, hh.le.trans (mul_le_of_le_one_left (by positivity) (bell_le _))⟩
  by_contra hn
  have := bell_pos 0
  exact (ne_of_gt (show 0 < bell 0 * (4/q) by positivity)) (hh.symm.trans (integral_undef hn))
