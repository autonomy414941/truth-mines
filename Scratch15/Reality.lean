module

public import Scratch15.Leading
public import Mathlib.NumberTheory.LSeries.Injectivity

/-! The normalization is forced by the coefficients. -/
@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic

namespace Projection.Germ

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F}
  {L : ℂ → ℂ} {x : ℝ}

theorem real_series (W : WeierstrassCurve F) (x : ℝ) :
    (W.LSeries x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold WeierstrassCurve.LSeries LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term, ← Complex.ofReal_natCast n,
    ← Complex.ofReal_cpow (Nat.cast_nonneg n) x]
  split <;> simp

theorem RightBranch.real (h : RightBranch W L) (hx : 1 < x) :
    (L x).im = 0 := by
  let f (t : ℝ) := (L t).im
  have ha : AnalyticOnNhd ℝ f (Ioi 1) := by
    intro t ht
    have h₁ : AnalyticAt ℝ L (t:ℂ) := (h.2 t ht).1.restrictScalars
    exact (Complex.imCLM.analyticAt _).comp (h₁.comp (Complex.ofRealCLM.analyticAt _))
  have hz : f =ᶠ[𝓝 (2:ℝ)] 0 := by
    filter_upwards [lt_mem_nhds (show (3:ℝ)/2 < 2 by norm_num)] with t ht
    exact (congrArg Complex.im (h.1 t ht)).trans (real_series _ _)
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_Ioi (1:ℝ)).isPreconnected (by norm_num : (2:ℝ) ∈ Ioi 1) hz hx

theorem RightBranch.at_top (h : RightBranch W L) :
    Tendsto (fun t : ℝ => L t) atTop (𝓝 1) := by
  have ht := LSeries.tendsto_atTop ((LFunction.abscissaOfAbsConv_numberField_LFunction_le W).trans_lt
    (EReal.coe_lt_top _))
  simp only [Function.comp_apply,LFunction.numberField_LFunction_one,Int.cast_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop ((3:ℝ)/2)] with t ht
  exact (h.1 t ht).symm

theorem RightBranch.pos (h : RightBranch W L) (hx : 1 < x) : 0 < (L x).re := by
  obtain ⟨y,hxy,hy⟩ := ((eventually_ge_atTop x).and
    ((Complex.continuous_re.tendsto _ |>.comp h.at_top).eventually
      (lt_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re)))).exists
  let f (t : ℝ) := (L t).re
  have hc : ContinuousOn f (Icc x y) := by
    intro t ht
    exact Complex.continuous_re.continuousAt.comp
      ((h.2 t (hx.trans_le ht.1)).1.continuousAt.comp
        Complex.continuous_ofReal.continuousAt) |>.continuousWithinAt
  by_contra! hn
  have hh : 0 ∈ Icc (f x) (f y) := ⟨hn, le_of_lt hy⟩
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hxy hc hh
  have hp := hx.trans_le hz.1
  exact (h.2 z hp).2 (Complex.ext he (h.real hp))

theorem RightBranch.limit_positive (h : RightBranch W L) {r : ℕ} {c : ℂ}
    (hc : c ≠ 0) (ht : Tendsto (fun u : ℝ => L (1+u) / (u:ℂ)^r)
      (𝓝[>] 0) (𝓝 c)) : ∃ a : ℝ, 0 < a ∧ c = a := by
  have hr (u : ℝ) (hu : 0 < u) :
      L (1+u) / (u:ℂ)^r = ↑((L ((1+u:ℝ):ℂ)).re/u^r) := by
    have he : L ((1+u:ℝ):ℂ) = ((L ((1+u:ℝ):ℂ)).re:ℂ) :=
      Complex.ext rfl (h.real (by linarith))
    rw [Complex.ofReal_div, Complex.ofReal_pow, ← he]
    push_cast
    rfl
  have hi : c.im = 0 := by
    apply tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp ht)
    refine (tendsto_const_nhds (x:=(0:ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_apply,hr u hu,Complex.ofReal_im]
  have hp : 0 ≤ c.re := by
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    simp only [Function.comp_apply,hr u hu',Complex.ofReal_re]
    exact div_nonneg (h.pos (by linarith)).le (by positivity)
  exact ⟨c.re, hp.lt_of_ne (fun he => hc (Complex.ext he.symm hi)), Complex.ext rfl hi⟩

end Projection.Germ
