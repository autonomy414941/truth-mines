/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Exponential moment and trace limit bridges

The actual finite-measure implications used in (6.14)--(6.15).
All moment, convergence and integrability hypotheses are explicit.
The scaled potential follows by the elementary two-factor Young
bound (equivalently Hölder). The trace exponential is controlled
by a bounded-derivative truncation and a second-moment tail. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem exp_two_factor_bound (s : ℝ) (hs : 0<s) (P Q : ℝ) :
    (Real.exp (2*(Q-P)))^s≤(Real.exp (4*s*|P|)+Real.exp (4*s*|Q|))/2 := by
  rw [←Real.exp_mul]
  have e : 2*(Q-P)*s≤2*s*|P|+2*s*|Q| := by
    have A := mul_le_mul_of_nonneg_left (neg_le_abs P) (show 0≤2*s by positivity)
    have B := mul_le_mul_of_nonneg_left (le_abs_self Q) (show 0≤2*s by positivity)
    linarith
  apply (Real.exp_le_exp.mpr e).trans
  rw [Real.exp_add,show 4*s*|P|=2*s*|P|+2*s*|P| by ring,
    show 4*s*|Q|=2*s*|Q|+2*s*|Q| by ring,Real.exp_add,Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (2*s*|P|)-Real.exp (2*s*|Q|))]

section Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Actual scaled exponential potential in the underlying measure space. -/
def microscopicScaledPotential (ell : ℕ→ℝ) (Λ : ℝ)
    (P Q : ℕ→α→ℝ) (n : ℕ) (x : α) : ℝ :=
  2*ell n^2*Λ*Real.exp (2*(Q n x-P n x))

private theorem scaledPotential_measurable (ell : ℕ→ℝ) (Λ : ℝ) (P Q : ℕ→α→ℝ)
    (hP : ∀ n,Measurable (P n)) (hQ : ∀ n,Measurable (Q n)) (n : ℕ) :
    Measurable (microscopicScaledPotential ell Λ P Q n) :=
  measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul ((hQ n).sub (hP n))))

theorem microscopicScaledPotential_lp_zero (ell : ℕ→ℝ) {Λ s : ℝ}
    (hΛ : 0<Λ) (hs : 0<s) (hell : ∀ n,0<ell n) (hlim : Tendsto ell atTop (𝓝 0))
    (P Q : ℕ→α→ℝ) (hP : ∀ n,Measurable (P n)) (hQ : ∀ n,Measurable (Q n))
    (hMP : ∀ r>0,∃ C:ℝ,∀ᶠ n in atTop,
      Integrable (fun x=>Real.exp (r*|P n x|)) μ ∧ (∫ x,Real.exp (r*|P n x|) ∂μ)≤C)
    (hMQ : ∀ r>0,∃ C:ℝ,∀ᶠ n in atTop,
      Integrable (fun x=>Real.exp (r*|Q n x|)) μ ∧ (∫ x,Real.exp (r*|Q n x|) ∂μ)≤C) :
    (∀ᶠ n in atTop,MemLp (microscopicScaledPotential ell Λ P Q n) (ENNReal.ofReal s) μ) ∧
      Tendsto (fun n=>lpNorm (microscopicScaledPotential ell Λ P Q n) (ENNReal.ofReal s) μ) atTop (𝓝 0) := by
  obtain ⟨CP,hCP⟩ := hMP (4*s) (by positivity)
  obtain ⟨CQ,hCQ⟩ := hMQ (4*s) (by positivity)
  let V := microscopicScaledPotential ell Λ P Q
  let b := fun n=>(2*ell n^2*Λ)^s
  let M := fun n=>b n*((max 0 CP+max 0 CQ)/2)
  have vmeas (n : ℕ) : Measurable (V n) := scaledPotential_measurable ell Λ P Q hP hQ n
  have vb (n : ℕ) (x : α) : ‖V n x‖^s≤b n*((Real.exp (4*s*|P n x|)+Real.exp (4*s*|Q n x|))/2) := by
    unfold V microscopicScaledPotential b
    have hE : 0<2*ell n^2*Λ := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (pow_pos (hell n) 2)) hΛ
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos hE (Real.exp_pos _)),
      Real.mul_rpow (by positivity : 0≤2*ell n^2*Λ) (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (exp_two_factor_bound s hs _ _) (Real.rpow_nonneg (by positivity) _)
  have hB : ∀ᶠ n in atTop, Integrable (fun x=>‖V n x‖^s) μ ∧
      (∫ x,‖V n x‖^s ∂μ)≤M n := by
    filter_upwards [hCP,hCQ] with n hp hq
    let G := fun x=>b n*((Real.exp (4*s*|P n x|)+Real.exp (4*s*|Q n x|))/2)
    have gi : Integrable G μ := ((hp.1.add hq.1).div_const 2).const_mul _
    have hi : Integrable (fun x=>‖V n x‖^s) μ := by
      apply gi.mono' ((vmeas n).norm.pow_const s).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact vb n x
    refine ⟨hi,?_⟩
    apply (integral_mono hi gi (vb n)).trans
    unfold G M
    rw [integral_const_mul,integral_div,integral_add hp.1 hq.1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (add_le_add (hp.2.trans (le_max_right _ _)) (hq.2.trans (le_max_right _ _))) (by norm_num))
      (Real.rpow_nonneg (by positivity) _)
  have hp0 : ENNReal.ofReal s≠0 := by simp [hs]
  have hmem : ∀ᶠ n in atTop,MemLp (V n) (ENNReal.ofReal s) μ := by
    filter_upwards [hB] with n hn
    apply (integrable_norm_rpow_iff (vmeas n).aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal hs.le]
    exact hn.1
  have hbs : Tendsto b atTop (𝓝 0) := by
    have H : Tendsto (fun n=>2*ell n^2*Λ) atTop (𝓝 0) := by
      have E := ((tendsto_const_nhds (x:=(2:ℝ))).mul (hlim.pow 2)).mul (tendsto_const_nhds (x:=Λ))
      change Tendsto (fun n=>2*ell n^2*Λ) atTop (𝓝 (2*(0:ℝ)^2*Λ)) at E
      simpa using E
    have H' := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp H
    change Tendsto b atTop (𝓝 ((0:ℝ)^s)) at H'
    rwa [Real.zero_rpow hs.ne'] at H'
  have hMs : Tendsto M atTop (𝓝 0) := by
    simpa only [M,zero_mul] using hbs.mul (tendsto_const_nhds (x:=(max 0 CP+max 0 CQ)/2))
  have hmom : Tendsto (fun n=>∫ x,‖V n x‖^s ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMs
      (Eventually.of_forall fun n=>integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))
    exact hB.mono (fun _ hn=>hn.2)
  have H := (Real.continuousAt_rpow_const 0 s⁻¹ (Or.inr (inv_nonneg.mpr hs.le))).tendsto.comp hmom
  refine ⟨hmem,?_⟩
  have HE (n : ℕ) : lpNorm (V n) (ENNReal.ofReal s) μ=(∫ x,‖V n x‖^s ∂μ)^s⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 ENNReal.ofReal_ne_top (vmeas n).aestronglyMeasurable,
      ENNReal.toReal_ofReal hs.le]
  change Tendsto (fun n=>(∫ x,‖V n x‖^s ∂μ)^s⁻¹) atTop (𝓝 ((0:ℝ)^s⁻¹)) at H
  rw [Real.zero_rpow (inv_ne_zero hs.ne')] at H
  exact H.congr (fun n=>(HE n).symm)

private theorem exp_difference_clipped (x c R : ℝ) (hc : c≤R) :
    |Real.exp x-Real.exp c|≤Real.exp R*|x-c|+2*Real.exp (-R)*Real.exp (2*x) := by
  by_cases hx:x≤R
  · have H := (convex_Iic R).norm_image_sub_le_of_norm_deriv_le
      (f:=Real.exp) (C:=Real.exp R)
      (fun t _=>Real.differentiable_exp t)
      (fun t ht=>by rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr ht)
      hx hc
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm (Real.exp c) (Real.exp x),abs_sub_comm c x] at H
    exact H.trans (le_add_of_nonneg_right (show 0≤2*Real.exp (-R)*Real.exp (2*x) by positivity))
  · have hx' := le_of_not_ge hx
    have h : Real.exp c≤Real.exp x := Real.exp_le_exp.mpr (hc.trans hx')
    have e : Real.exp x≤Real.exp (-R)*Real.exp (2*x) := by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hc' := Real.exp_pos c
    have hnon : 0≤Real.exp R*|x-c| := by positivity
    linarith

/-- On a finite measure space, L¹ convergence of the actual
logarithms plus a bounded second exponential moment implies L¹
convergence of their exponentials. No almost-everywhere convergence
or uniform pointwise bound is assumed. -/
theorem microscopicExp_trace_L1 [IsFiniteMeasure μ] (q : ℕ→α→ℝ) (c : ℝ)
    (hq : ∀ n,Measurable (q n))
    (hL1 : ∀ᶠ n in atTop,Integrable (fun x=>|q n x-c|) μ)
    (hlim : Tendsto (fun n=>∫ x,|q n x-c| ∂μ) atTop (𝓝 0))
    {B : ℝ}
    (hM : ∀ᶠ n in atTop,Integrable (fun x=>Real.exp (2*q n x)) μ ∧
      (∫ x,Real.exp (2*q n x) ∂μ)≤B) :
    (∀ᶠ n in atTop,Integrable (fun x=>|Real.exp (q n x)-Real.exp c|) μ) ∧
      Tendsto (fun n=>∫ x,|Real.exp (q n x)-Real.exp c| ∂μ) atTop (𝓝 0) := by
  have hEst (R : ℝ) (hc : c≤R) :
      ∀ᶠ n in atTop,Integrable (fun x=>|Real.exp (q n x)-Real.exp c|) μ ∧
        (∫ x,|Real.exp (q n x)-Real.exp c| ∂μ)≤Real.exp R*(∫ x,|q n x-c| ∂μ)+2*Real.exp (-R)*B := by
    filter_upwards [hL1,hM] with n hI hE
    let G := fun x=>Real.exp R*|q n x-c|+2*Real.exp (-R)*Real.exp (2*q n x)
    have hi : Integrable G μ := (hI.const_mul _).add (hE.1.const_mul _)
    have hj : Integrable (fun x=>|Real.exp (q n x)-Real.exp c|) μ := by
      have hm : Measurable (fun x=>Real.exp (q n x)-Real.exp c) :=
        (Real.measurable_exp.comp (hq n)).sub measurable_const
      apply hi.mono' (continuous_abs.measurable.comp hm).aestronglyMeasurable
      filter_upwards with x
      change ‖|Real.exp (q n x)-Real.exp c|‖≤G x
      rw [Real.norm_eq_abs,abs_abs]
      exact exp_difference_clipped _ _ _ hc
    refine ⟨hj,?_⟩
    apply (integral_mono hj hi (fun x=>exp_difference_clipped _ _ _ hc)).trans
    unfold G
    rw [integral_add (hI.const_mul _) (hE.1.const_mul _),integral_const_mul,integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hE.2 (show 0≤2*Real.exp (-R) by positivity))
  refine ⟨(hEst c le_rfl).mono (fun _ hn=>hn.1),?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht : Tendsto (fun R:ℝ=>2*Real.exp (-R)*B) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=(2:ℝ))).mul
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).mul (tendsto_const_nhds (x:=B))
    simpa only [mul_zero,zero_mul,Function.comp_apply] using h
  obtain ⟨R,hR⟩ := ((ht.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))).and
    (Ici_mem_atTop c)).exists
  have htail : 2*Real.exp (-R)*B<ε/2 := hR.1
  have hl : Tendsto (fun n=>Real.exp R*(∫ x,|q n x-c| ∂μ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=Real.exp R)).mul hlim
  have H := (hEst R hR.2).and (hl.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  refine ⟨N,fun n hn=>?_⟩
  have A := (hN n hn).1.2
  have B' := (hN n hn).2
  have hnon : 0≤∫ x,|Real.exp (q n x)-Real.exp c| ∂μ := integral_nonneg (fun _=>abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon]
  linarith

end Measure
end TruthMines.Results.KerrDeSitterUniqueness
