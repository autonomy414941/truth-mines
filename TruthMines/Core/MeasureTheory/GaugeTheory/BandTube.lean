module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandProjection

/-!
# A perturbed finite-box criterion with explicit margins

Each test starts with one reference two-band law P. Q tilts the two
endpoints separately and R is the actual terminal two-band law. Only
P must have full support. After imposing the scalar bounds the remaining
log reserve at the even-period exit is 0.002.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory MidbandAffinity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {P Q R : X × Y → ℝ}

/-- Fixed budgets stated under a single positive reference on the short
torus. The posterior term can be supplied by the theorem "posterior". -/
structure Tube (μ : Measure X) (ν : Measure Y) (P Q R : X × Y → ℝ) : Prop where
  base : Law (μ.prod ν) P
  intermediate : Law (μ.prod ν) Q
  terminal : Law (μ.prod ν) R
  pos : ∀ z, 0 < P z
  shift : ∃ w : X × Y → ℝ, (∀ x, 0 ≤ w x) ∧ (∀ x, Q x = P x*w x) ∧
    twin w ∘ swapBand = twin w ∧ Integrable (fun x => P x*(w x)^2) (μ.prod ν) ∧
    (∫ x, P x*(w x)^2 ∂μ.prod ν) ≤ 1.024
  square : let m := (μ.prod ν).prod (μ.prod ν)
           let f := fun z => twin P z * stat P z
           Integrable f m ∧ (∫ z, f z ∂m) ≤ 0.026
  fourth : let m := (μ.prod ν).prod (μ.prod ν)
           let f := fun z => twin P z * (stat P z - 0.026)^2
           Integrable f m ∧ (∫ z, f z ∂m) ≤ 0.0022
  affinity_sq : 0.99765 ≤ affinity (μ.prod ν) Q R ^ 2

theorem Tube.centered (h : Tube μ ν P Q R) :
    gap μ ν Q ≤ 0.018169 := by
  obtain ⟨w,hw,hd,he,hi,hb⟩ := h.shift
  have hn : 0 ≤ ∫ x, P x*(w x)^2 ∂μ.prod ν :=
    integral_nonneg (fun x => mul_nonneg (h.pos x).le (sq_nonneg _))
  have hq := endpoint h.base h.intermediate h.pos hw hd he 0.026
    (by norm_num : (0:ℝ) < 0.106) hi h.square.1 h.fourth.1
  have hs := h.square.2
  have hf := h.fourth.2
  dsimp only at hs hf
  have g := add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (pow_le_pow_left₀ hn hb 2) 1) (by norm_num : (0:ℝ) ≤ 0.106)))
    (div_le_div_of_nonneg_right hf (by norm_num : (0:ℝ) ≤ 4*0.106))
  have e := hq.trans g
  norm_num at e
  linarith only [e]

theorem Tube.terminal_gap (h : Tube μ ν P Q R) :
    gap μ ν R ≤ 0.04136 :=
  stable_gap h.intermediate h.terminal (by norm_num : (0:ℝ) < 0.66) (by norm_num)
    h.centered (by linarith only [h.affinity_sq] :
      1-affinity (μ.prod ν) Q R ^ 2 ≤ 0.00235) (by norm_num)

omit [SFinite μ] [SFinite ν] in
theorem of_gap {U V : (X × Y) × (X × Y) → ℝ} {a b : ℝ}
    (hu : Law ((μ.prod ν).prod (μ.prod ν)) U) (hv : Law ((μ.prod ν).prod (μ.prod ν)) V)
    (ha : 0 < a) (hb : 0 < b)
    (rank : ∀ᵐ z ∂(μ.prod ν).prod (μ.prod ν),
      a^2 * (twin R z * twin R (swapBand z)) = b^2 * (U z * V z)) :
    a * (1-gap μ ν R) ≤ b := by
  have e := identity (p := twin R) (q := twin R ∘ swapBand) (r := U) (s := V)
    (sq_nonneg a) (sq_nonneg b) rank
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le] at e
  rw [gap, sub_sub_cancel, cross, e]
  exact mul_le_of_le_one_right hb.le (affinity_bounds hu hv).2

theorem Tube.exit {U V : (X × Y) × (X × Y) → ℝ} {a b : ℝ} (h : Tube μ ν P Q R)
    (hu : Law ((μ.prod ν).prod (μ.prod ν)) U) (hv : Law ((μ.prod ν).prod (μ.prod ν)) V)
    (ha : 0 < a) (hb : 0 < b)
    (rank : ∀ᵐ z ∂(μ.prod ν).prod (μ.prod ν),
      a^2 * (twin R z * twin R (swapBand z)) = b^2 * (U z * V z)) :
    Real.log (a / b) ≤ 0.0425 := by
  have g : a*0.95864 ≤ b := by
    apply le_trans _ (of_gap hu hv ha hb rank)
    exact mul_le_mul_of_nonneg_left (by linarith only [h.terminal_gap]) ha.le
  have h₁ : 1 ≤ Real.exp 0.0425 * 0.95864 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0425) 4) (by norm_num))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.log_le_iff_le_exp (div_pos ha hb), div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left g (Real.exp_pos 0.0425).le,
    mul_le_mul_of_nonneg_left h₁ ha.le]

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
