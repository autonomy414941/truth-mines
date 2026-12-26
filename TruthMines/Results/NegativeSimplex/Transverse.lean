module

public import TruthMines.Results.NegativeSimplex.Scale
public import TruthMines.Results.NegativeSimplex.Slice
public import TruthMines.Results.NegativeSimplex.Condition

/-!
# Controlling the centered transport cost for thin Gaussian cells
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

open Quantization

private def slope (a m : ℝ) := if m ≤ a then -4*m-4*a else -12*m

private theorem tilt {m a : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (u R : ℝ) :
    R - 1 - 6*(a^2-m^2) - slope a m * (u-m) ≤
      4*((R-(1+(u-m)^2))/4 + (u^2-a^2)/2 - a*|u-a|) + 24*envelope a u := by
  have hp : 0 < envelope a u := exp_pos _
  rcases le_total u a with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), slope]
    split
    next hx => nlinarith [mul_nonneg hm (sub_nonneg.mpr hx)]
    next hx =>
      have hz := mul_nonneg (show 0 ≤ 2*m-a by linarith) (sub_nonneg.mpr h)
      linarith [sq_nonneg (m-a), sq_nonneg (u-m)]
  · have hh : u*(u-a) ≤ 2*envelope a u := by
      rw [envelope, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [add_one_le_exp ((u^2-a^2)/2 - a/2 * (u-a))]
    rw [abs_of_nonneg (sub_nonneg.mpr h), slope]
    split
    next hx => linarith [mul_nonneg hm (sub_nonneg.mpr hx), sq_nonneg (u-a), sq_nonneg (u-m)]
    next => linarith [sq_nonneg (u-a), sq_nonneg (u-m)]

private theorem tilted_point {m a p : ℝ} (hm : 0 ≤ m) (ha : 0 < a) (u F G : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * (F + G - 1 - 6*(a^2-m^2) - slope a m * (u-m)) ≤
      envelope a u * (4*exp ((F-(1+(u-m)^2)+G)/4) + 24) := by
  let z := (F+G-(1+(u-m)^2))/4 + (u^2-a^2)/2 - a*|u-a|
  have he : p*z ≤ envelope a u * exp ((F-(1+(u-m)^2)+G)/4) := by
    refine le_trans (mul_le_mul_of_nonneg_left (show z ≤ exp z by
      linarith [add_one_le_exp z]) hp) ((mul_le_of_le_one_left (exp_pos z).le hp').trans ?_)
    rw [envelope, ← exp_add, exp_le_exp]
    unfold z
    linarith [mul_nonneg ha.le (abs_nonneg (u-a))]
  have hh := mul_le_mul_of_nonneg_left (tilt hm ha u (F+G)) hp
  have hw := mul_le_of_le_one_left (show 0 ≤ envelope a u from (exp_pos _).le) hp'
  unfold z at he
  linarith

variable {a q : ℝ}

private theorem slice_cost (h : Scale a q) {f A B : E → ℝ} (hf : Cell f)
    {C : ℝ} (hC : 0 ≤ C) (hA : Potential A C) (hB : Potential B C) {v : E} (hv : ‖v‖ = 1)
    {m : ℝ} (hm : 0 ≤ m) (hd : ∀ x y, A x + B y ≤ ‖y-x-m • v‖^2) (u : ℝ) :
    let F := ∫ x, A x ∂γ
    let T := fun y => f y * (F + B y - 1 - 6*(a^2-m^2) - slope a m * (⟪v,y⟫-m))
    (∫ y, T (slice v u y) ∂γ) ≤ 28 * envelope a u := by
  intro F T
  have hw := slice_test hC hA hB hv m u hd
  let g y := exp ((F-(1+(u-m)^2)+B (slice v u y))/4)
  have hi : Integrable g γ := hw.1
  have hle : (∫ y, g y ∂γ) ≤ 1 := hw.2
  by_cases hh : Integrable (fun y => T (slice v u y)) γ
  · have ht := integral_mono hh (((hi.const_mul 4).fun_add (integrable_const 24)).const_mul
      (envelope a u)) (fun y => by
        dsimp only [T,g]
        rw [slice_coord hv]
        exact tilted_point hm h.pos u _ _ (hf.nonneg _) (hf.le _))
    rw [integral_const_mul, integral_add (hi.const_mul 4) (integrable_const 24),
      integral_const_mul, integral_const, probReal_univ, one_smul] at ht
    linarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ envelope a u from (exp_pos _).le)]
  rw [integral_undef hh]
  exact mul_nonneg (by norm_num) (exp_pos _).le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem choose_direction [Nontrivial E] (x : E) :
    ∃ v : E, ‖v‖ = 1 ∧ x = ‖x‖ • v := by
  by_cases hx : x = 0
  · obtain ⟨y,hy⟩ := exists_ne (0:E)
    refine ⟨‖y‖⁻¹ • y, ?_, by simp [hx]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem Cell.centered_dual [Nontrivial E] (h : Scale a q) {f : E → ℝ} (hf : Cell f)
    (hp : 0 < mass f) :
    Dual γ (law f) (center f) (1 + 6*(a^2-‖center f‖^2) + 112 / q / mass f) := by
  intro C A B hC hA hB hd
  let m := ‖center f‖
  obtain ⟨v,hv,he⟩ := choose_direction (center f)
  have hc : ⟪v,center f⟫ = m := by
    conv_lhs => rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    simp [m]
  rw [he] at hd
  let F := ∫ x, A x ∂γ
  let T y := f y * (F + B y - 1 - 6*(a^2-m^2) - slope a m * (⟪v,y⟫-m))
  let K := F - 1 - 6*(a^2-m^2) + slope a m * m
  have hT : T = fun y => f y*K + f y*B y - slope a m * (f y*⟪v,y⟫) := by
    ext y
    unfold K T
    ring
  have hi := hf.weighted (hB.int (μ := γ))
  have hj := (hf.weighted (projection_int v)).const_mul (slope a m)
  have ti : Integrable T γ := by rw [hT]; exact ((hf.int.mul_const K).add hi).sub hj
  have tm : Measurable T := by
    have := hf.measurable
    have := hB.cont.measurable
    unfold T
    fun_prop
  have hh : (∫ y, T y ∂γ) ≤ 112/q := by
    have hs : Integrable (fun z : ℝ × E => T (slice v z.1 z.2)) (normal.prod γ) :=
      (slice_preserving hv).integrable_comp_of_integrable (g := T) ti
    rw [← expect_map (slice_preserving hv) tm, integral_prod _ hs]
    have hk := hs.integral_prod_left
    have hu := integral_mono hk (h.envelope_mean.1.const_mul 28)
      (fun u => slice_cost h hf hC hA hB hv (norm_nonneg _) hd u)
    rw [integral_const_mul] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left h.envelope_mean.2 (by norm_num : (0:ℝ) ≤ 28)).trans
      (le_of_eq (by ring)))
  rw [hT, integral_sub ((hf.int.mul_const K).fun_add hi) hj,
    integral_add (hf.int.mul_const K) hi, integral_mul_const, integral_const_mul,
    hf.first_mean, hf.moment_eq, real_inner_smul_right, hc, ← mass] at hh
  rw [hf.law_mean, ← sub_le_iff_le_add', le_div_iff₀ hp, sub_mul, add_mul, div_mul_cancel₀ _ hp.ne']
  unfold K F m at hh
  linarith
