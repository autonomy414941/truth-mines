module

public import TruthMines.StrongCosmicCensorship.ReflectionExtension
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Euler–Poisson–Darboux Kernel Superpositions for Colliding Gravitational Waves

Unified two-parameter Euler–Poisson–Darboux integral representation on
`epdDomain2 = (-1, +∞)_u × (-3/2, 0)_v` (continuous up to `{v = 0}`) driving four-dimensional pure
Einstein vacuum colliding-plane-wave spacetimes with prescribed open (`[1, p_*)`, `p_* > 2`) and
closed (`[1, p_*]`, `p_* ≥ 2`, including critical `[1, 2]`) future continuous Sobolev extension
spectra:

* Spectral weights `epdWeight p_star α` and monotone power-logarithmic horizon envelopes
  `epdEnv p_star α` with subcritical `L^p` bounds (`p < p_*`), critical `L^{p_*}` integrability at
  `α = 2 / p_*`, and non-`L^p` curvature tail blow-up (`not_memLp_integral_epdRlowClamped`).
* Parametric Euler–Poisson–Darboux integral family `epdInt w a b u v`, joint `C^∞` smoothness,
  horizon continuity for `b = -1/2`, exact hyperbolic wave identity `epdInt_wave_eq`, and sharp
  upper/lower horizon asymptotics (`epdInt_half_le`, `epdInt_v1_le`, `epdInt_v2_ge`).
* Colliding-wave shear `psiEpd` with global cubic-vs-linear curvature domination
  (`psiEpd_cubic_le_half_d2v`) and Path-2 lapse exponent `etaEpd` with joint `C^∞` smoothness,
  continuity up to `{v = 0}`, and exact Einstein vacuum constraint derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

/-! ## Section 1: Power-Logarithmic EPD Weights and Horizon Sobolev Envelopes -/

private lemma Ioc_ae_eq_Ioo_local (a b : ℝ) :
    (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt => hx.2 ⟨hx.1.1, hlt⟩))
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    exact False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)

/-- `x ↦ x ^ r` is integrable on `(0, b)` whenever `b > 0` and `r > -1`. -/
lemma integrableOn_rpow_Ioo {b r : ℝ} (_hb : 0 < b) (hr : -1 < r) :
    IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioo 0 b) volume := by
  have hioc : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioc 0 b) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hr).1
  simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 b)] using hioc

/-- Truncated power envelope `x ↦ if 0 < x then x ^ r else 0` lies in `L^p(0, b)` whenever
`b > 0`, `p > 0`, and `r * p > -1`. -/
lemma memLp_pos_rpow_Ioo {b r p : ℝ} (hb : 0 < b) (hp : 0 < p) (hrp : -1 < r * p) :
    MemLp (fun x : ℝ => if 0 < x then x ^ r else 0)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 b)) := by
  let f : ℝ → ℝ := fun x => if 0 < x then x ^ r else 0
  have hf_meas : Measurable f :=
    Measurable.ite isOpen_Ioi.measurableSet (measurable_id.pow_const r) measurable_const
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hf_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hint : IntegrableOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 b) volume :=
    integrableOn_rpow_Ioo hb hrp
  have hfin : ∫⁻ x in Set.Ioo 0 b, ‖x ^ (r * p)‖ₑ ∂volume < ⊤ :=
    hint.hasFiniteIntegral
  have heq : ∫⁻ x in Set.Ioo 0 b, ‖f x‖ₑ ^ p ∂volume =
      ∫⁻ x in Set.Ioo 0 b, ‖x ^ (r * p)‖ₑ ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx => ?_
    dsimp only [f]
    simp only [hx.1, ↓reduceIte]
    have h1 : 0 ≤ x ^ r := Real.rpow_nonneg hx.1.le r
    have h2 : 0 ≤ x ^ (r * p) := Real.rpow_nonneg hx.1.le (r * p)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 hp.le, ← Real.rpow_mul hx.1.le]
  rwa [heq]

/-- `x ↦ x⁻¹` is not integrable on `(0, δ)` for any `δ > 0`. -/
lemma not_integrableOn_inv_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) volume := by
  intro hint
  let M : ℝ := ∫ x in Set.Ioo 0 δ, x⁻¹
  let L : ℝ := max 0 M + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let ε : ℝ := δ * Real.exp (-L)
  have hε_pos : 0 < ε := mul_pos hδ (Real.exp_pos _)
  have hε_lt : ε < δ := by
    have hexp_lt : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    calc ε = δ * Real.exp (-L) := rfl
      _ < δ * 1 := mul_lt_mul_of_pos_left hexp_lt hδ
      _ = δ := mul_one δ
  have hsub : Set.Ioo ε δ ⊆ Set.Ioo 0 δ := fun x hx => ⟨lt_trans hε_pos hx.1, hx.2⟩
  have hmono : ∫ x in Set.Ioo ε δ, x⁻¹ ≤ M := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    exact inv_nonneg.mpr hx.1.le
  have hftc : ∫ x in ε..δ, x⁻¹ = Real.log δ - Real.log ε := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.log) (f' := fun x => x⁻¹) (fun x hx => ?_) ?_
    · rw [Set.uIcc_of_le hε_lt.le] at hx
      exact Real.hasDerivAt_log (lt_of_lt_of_le hε_pos hx.1).ne'
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hε_lt.le]
      exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hε_pos hx.1).ne'
  have hint_eq : ∫ x in ε..δ, x⁻¹ = ∫ x in Set.Ioo ε δ, x⁻¹ := by
    rw [intervalIntegral.integral_of_le hε_lt.le, Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local _ _)]
  have hlog_val : Real.log δ - Real.log ε = L := by
    dsimp [ε]
    rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hint_eq] at hftc
  have hLM : L ≤ M := by linarith [hmono, hftc, hlog_val]
  have hML : M < L := by
    have : M ≤ max 0 M := le_max_right 0 M
    dsimp [L]; linarith
  linarith

/-- `x ↦ x ^ r` does not lie in `L^p(0, δ)` whenever `0 < δ ≤ 1`, `1 ≤ p`, and `r * p ≤ -1`. -/
lemma not_memLp_rpow_Ioo_of_le {δ r p : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hp1 : 1 ≤ p) (hrp : r * p ≤ -1) :
    ¬ MemLp (fun x : ℝ => x ^ r) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) := by
  intro hLp
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hLp.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hfin
  have heq : ∫⁻ x in Set.Ioo 0 δ, ‖x ^ (r * p)‖ₑ ∂volume =
      ∫⁻ x in Set.Ioo 0 δ, ‖x ^ r‖ₑ ^ p ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun x hx => ?_
    have h1 : 0 ≤ x ^ r := Real.rpow_nonneg hx.1.le r
    have h2 : 0 ≤ x ^ (r * p) := Real.rpow_nonneg hx.1.le (r * p)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      Real.rpow_mul hx.1.le, ← ENNReal.ofReal_rpow_of_nonneg h1 hp_pos.le]
  have hrp_int : IntegrableOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 δ) volume := by
    refine ⟨?_, ?_⟩
    · have hc : ContinuousOn (fun x : ℝ => x ^ (r * p)) (Set.Ioo 0 δ) :=
        fun x hx => (Real.continuousAt_rpow_const x (r * p) (Or.inl hx.1.ne')).continuousWithinAt
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet
    · change ∫⁻ x in Set.Ioo 0 δ, ‖x ^ (r * p)‖ₑ ∂volume < ⊤
      rwa [heq]
  have hinv_int : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) volume := by
    have hinv_c : ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 δ) :=
      continuousOn_inv₀.mono fun x hx => hx.1.ne'
    refine hrp_int.mono' (hinv_c.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
    have hx_le1 : x ≤ 1 := hx.2.le.trans hδ1
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1), ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx_le1 hrp
  exact not_integrableOn_inv_Ioo hδ0 hinv_int

/-- Antitonicity of `x ↦ x ^ b` on `(0, ∞)` when `b ≤ 0`. -/
lemma rpow_anti_of_nonpos {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb : b ≤ 0) :
    y ^ b ≤ x ^ b := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx_eq : x ^ b = (x ^ (-b))⁻¹ := by rw [← Real.rpow_neg hx.le, neg_neg]
  have hy_eq : y ^ b = (y ^ (-b))⁻¹ := by rw [← Real.rpow_neg hy.le, neg_neg]
  rw [hx_eq, hy_eq]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx _)
    (Real.rpow_le_rpow hx.le hxy (by linarith))

/-- Admissible `(p_*, α)` exponent pairs for the unified Euler–Poisson–Darboux colliding-wave
family:
* `2 < p_* ∧ α = 0` realizes the half-open future Sobolev spectrum `[1, p_*)`;
* `2 ≤ p_* ∧ α = 2 / p_*` realizes the closed future Sobolev spectrum `[1, p_*]` (including
  critical `[1, 2]`). -/
def ValidEpdParams (p_star α : ℝ) : Prop :=
  (2 < p_star ∧ α = 0) ∨ (2 ≤ p_star ∧ α = 2 / p_star)

namespace ValidEpdParams

lemma hp_ge2 {p_star α : ℝ} (h : ValidEpdParams p_star α) : 2 ≤ p_star := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

lemma hp_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) : 0 < p_star :=
  lt_of_lt_of_le (by norm_num) h.hp_ge2

lemma hα_nn {p_star α : ℝ} (h : ValidEpdParams p_star α) : 0 ≤ α := by
  rcases h with ⟨_, rfl⟩ | ⟨hp, rfl⟩
  · exact le_rfl
  · exact div_nonneg (by norm_num) (by linarith)

lemma hα_le {p_star α : ℝ} (h : ValidEpdParams p_star α) : α ≤ 2 / p_star := by
  rcases h with ⟨hp, rfl⟩ | ⟨_, rfl⟩
  · exact div_nonneg (by norm_num) (by linarith)
  · exact le_rfl

lemma hα_le1 {p_star α : ℝ} (h : ValidEpdParams p_star α) : α ≤ 1 := by
  refine h.hα_le.trans ?_
  rw [div_le_one h.hp_pos]
  exact h.hp_ge2

lemma hγ_nn {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    0 ≤ 1 / 2 - 1 / p_star := by
  have : 1 / p_star ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h.hp_ge2
  linarith

lemma hγ_lt {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    1 / 2 - 1 / p_star < 1 / 2 := by
  have : 0 < 1 / p_star := one_div_pos.mpr h.hp_pos
  linarith

end ValidEpdParams

/-- Spectral weight `w(c) = c^{1/2 - 1/p_*} (4 - log c)^{-α}` on `c ∈ (0, 1)`. -/
def epdWeight (p_star α c : ℝ) : ℝ :=
  if c ∈ Set.Ioo (0 : ℝ) 1 then
    c ^ (1 / 2 - 1 / p_star) * (4 - Real.log c) ^ (-α)
  else 0

lemma measurable_epdWeight (p_star α : ℝ) : Measurable (epdWeight p_star α) :=
  Measurable.ite isOpen_Ioo.measurableSet
    ((measurable_id.pow_const _).mul ((measurable_const.sub Real.measurable_log).pow_const _))
    measurable_const

lemma epdWeight_nonneg (p_star α c : ℝ) : 0 ≤ epdWeight p_star α c := by
  unfold epdWeight
  split_ifs with hc
  · have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
    exact mul_nonneg (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

lemma epdWeight_pos (p_star α : ℝ) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    0 < epdWeight p_star α c := by
  unfold epdWeight
  simp only [hc, ↓reduceIte]
  have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
  exact mul_pos (Real.rpow_pos_of_pos hc.1 _) (Real.rpow_pos_of_pos (by linarith) _)

lemma epdWeight_le_one {p_star α : ℝ} (h : ValidEpdParams p_star α) (c : ℝ) :
    epdWeight p_star α c ≤ 1 := by
  unfold epdWeight
  split_ifs with hc
  · have h1 : c ^ (1 / 2 - 1 / p_star) ≤ 1 :=
      Real.rpow_le_one hc.1.le hc.2.le h.hγ_nn
    have hlog : Real.log c ≤ 0 := Real.log_nonpos hc.1.le hc.2.le
    have h2 : (4 - Real.log c) ^ (-α) ≤ 1 := by
      simpa using rpow_anti_of_nonpos zero_lt_one (by linarith) (neg_nonpos.mpr h.hα_nn)
    nlinarith [Real.rpow_nonneg hc.1.le (1 / 2 - 1 / p_star),
      Real.rpow_nonneg (by linarith : 0 ≤ 4 - Real.log c) (-α)]
  · norm_num

lemma monotoneOn_epdWeight {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    MonotoneOn (epdWeight p_star α) (Set.Ioo 0 1) := by
  intro c₁ hc₁ c₂ hc₂ hle
  unfold epdWeight
  simp only [hc₁, hc₂, ↓reduceIte]
  have hrp : c₁ ^ (1 / 2 - 1 / p_star) ≤ c₂ ^ (1 / 2 - 1 / p_star) :=
    Real.rpow_le_rpow hc₁.1.le hle h.hγ_nn
  have hlog2 : Real.log c₂ ≤ 0 := Real.log_nonpos hc₂.1.le hc₂.2.le
  have hlog_le : Real.log c₁ ≤ Real.log c₂ := Real.log_le_log hc₁.1 hle
  have h4_2 : 0 < 4 - Real.log c₂ := by linarith
  have h4_1 : 0 < 4 - Real.log c₁ := by linarith
  have hlog_pow : (4 - Real.log c₁) ^ (-α) ≤ (4 - Real.log c₂) ^ (-α) :=
    rpow_anti_of_nonpos h4_2 (by linarith) (neg_nonpos.mpr h.hα_nn)
  exact mul_le_mul hrp hlog_pow (Real.rpow_nonneg h4_1.le _) (Real.rpow_nonneg hc₂.1.le _)

/-- Horizon singularity envelope `E(r) = r^{-1/p_*} (4 - log(min r 1))^{-α}` (`r > 0`). -/
def epdEnv (p_star α r : ℝ) : ℝ :=
  if 0 < r then
    r ^ (-1 / p_star) * (4 - Real.log (min r 1)) ^ (-α)
  else 0

lemma measurable_epdEnv (p_star α : ℝ) : Measurable (epdEnv p_star α) :=
  Measurable.ite isOpen_Ioi.measurableSet
    ((measurable_id.pow_const _).mul
      ((measurable_const.sub
        (Real.measurable_log.comp (measurable_id.min measurable_const))).pow_const _))
    measurable_const

lemma epdEnv_of_mem_Ioc (p_star α : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    epdEnv p_star α r = r ^ (-1 / p_star) * (4 - Real.log r) ^ (-α) := by
  unfold epdEnv
  simp only [hr.1, ↓reduceIte, min_eq_left hr.2]

lemma four_le_sub_log_min {r : ℝ} (hr : 0 < r) :
    4 ≤ 4 - Real.log (min r 1) := by
  have hpos : 0 < min r 1 := lt_min hr zero_lt_one
  have hle1 : min r 1 ≤ 1 := min_le_right r 1
  have hlog : Real.log (min r 1) ≤ 0 := Real.log_nonpos hpos.le hle1
  linarith

lemma epdEnv_nonneg (p_star α r : ℝ) : 0 ≤ epdEnv p_star α r := by
  unfold epdEnv
  split_ifs with hr
  · exact mul_nonneg (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg (by linarith [four_le_sub_log_min hr]) _)
  · exact le_rfl

lemma epdEnv_pos (p_star α : ℝ) {r : ℝ} (hr : 0 < r) : 0 < epdEnv p_star α r := by
  unfold epdEnv
  simp only [hr, ↓reduceIte]
  exact mul_pos (Real.rpow_pos_of_pos hr _)
    (Real.rpow_pos_of_pos (by linarith [four_le_sub_log_min hr]) _)

lemma epdEnv_le_rpow {p_star α : ℝ} (h : ValidEpdParams p_star α) {r : ℝ} (hr : 0 < r) :
    epdEnv p_star α r ≤ r ^ (-1 / p_star) := by
  unfold epdEnv
  simp only [hr, ↓reduceIte]
  have h4 := four_le_sub_log_min hr
  have hlog1 : (4 - Real.log (min r 1)) ^ (-α) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith) (neg_nonpos.mpr h.hα_nn)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) hlog1

lemma epdEnv_sq_le_inv {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (epdEnv p_star α r) ^ 2 ≤ r⁻¹ := by
  have hle := epdEnv_le_rpow h hr.1
  have hnn := epdEnv_nonneg p_star α r
  have hsq : (epdEnv p_star α r) ^ 2 ≤ r ^ (-2 / p_star) := by
    calc (epdEnv p_star α r) ^ 2
        ≤ (r ^ (-1 / p_star)) ^ 2 := sq_le_sq' (by linarith) hle
      _ = r ^ (-2 / p_star) := by
        rw [← Real.rpow_natCast (r ^ (-1 / p_star)) 2, ← Real.rpow_mul hr.1.le]
        have : -1 / p_star * ((2 : ℕ) : ℝ) = -2 / p_star := by push_cast; ring
        rw [this]
  refine hsq.trans ?_
  rw [← Real.rpow_neg_one]
  have hexp : -1 ≤ -2 / p_star := by
    have h1 : 2 / p_star ≤ 1 := (div_le_one h.hp_pos).mpr h.hp_ge2
    have h2 : -2 / p_star = -(2 / p_star) := by ring
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le hexp

/-- Key derivative of `-r^{-1/p_*} (4 - log r)^{-α}` on `(0, 1]`, driving both antitonicity of
`epdEnv` and the `c ∈ (r, 1)` integral bound for `∂_v ψ`. -/
lemma hasDerivAt_neg_rpow_log {p_star α r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => -(x ^ (-1 / p_star) * (4 - Real.log x) ^ (-α)))
      (r ^ (-1 - 1 / p_star) * (4 - Real.log r) ^ (-α) *
        (1 / p_star - α / (4 - Real.log r))) r := by
  have h4 : 0 < 4 - Real.log r := by
    have := Real.log_nonpos hr.1.le hr.2; linarith
  have hd1 : HasDerivAt (fun x : ℝ => x ^ (-1 / p_star))
      ((-1 / p_star) * r ^ (-1 / p_star - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')
  have hd_sub : HasDerivAt (fun x : ℝ => 4 - Real.log x) (-r⁻¹) r := by
    have h0 := (hasDerivAt_const r (4 : ℝ)).sub (Real.hasDerivAt_log hr.1.ne')
    change HasDerivAt (fun x : ℝ => 4 - Real.log x) (0 - r⁻¹) r at h0
    exact h0.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => (4 - Real.log x) ^ (-α))
      ((-α) * (4 - Real.log r) ^ (-α - 1) * (-r⁻¹)) r := by
    have h0 := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl h4.ne')).comp r hd_sub
    exact h0
  have hprod := (hd1.mul hd2).neg
  change HasDerivAt (fun x : ℝ => -(x ^ (-1 / p_star) * (4 - Real.log x) ^ (-α))) _ r at hprod
  refine hprod.congr_deriv ?_
  have hr1 : (-1 / p_star - 1 : ℝ) = -1 - 1 / p_star := by ring
  have hr2 : r ^ (-1 / p_star) * r⁻¹ = r ^ (-1 - 1 / p_star) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr.1]
    exact congrArg (Real.rpow r) (by ring)
  have hl1 : (4 - Real.log r) ^ (-α - 1) = (4 - Real.log r) ^ (-α) / (4 - Real.log r) := by
    rw [sub_eq_add_neg (-α) 1, Real.rpow_add h4, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hr1, hl1]
  calc -(-1 / p_star * r ^ (-1 - 1 / p_star) * (4 - Real.log r) ^ (-α) +
        r ^ (-1 / p_star) * (-α * ((4 - Real.log r) ^ (-α) / (4 - Real.log r)) * -r⁻¹))
      = (1 / p_star) * r ^ (-1 - 1 / p_star) * (4 - Real.log r) ^ (-α) -
        (r ^ (-1 / p_star) * r⁻¹) * (4 - Real.log r) ^ (-α) * (α / (4 - Real.log r)) := by ring
    _ = r ^ (-1 - 1 / p_star) * (4 - Real.log r) ^ (-α) *
        (1 / p_star - α / (4 - Real.log r)) := by rw [hr2]; ring

lemma antitoneOn_epdEnv {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    AntitoneOn (epdEnv p_star α) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun x => -(x ^ (-1 / p_star) * (4 - Real.log x) ^ (-α))
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_neg_rpow_log (p_star := p_star) (α := α)
        ⟨hx.1, hx.2.le⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_neg_rpow_log ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_neg_rpow_log ⟨hx.1, hx.2.le⟩).deriv]
      have h4 : 4 ≤ 4 - Real.log x := by
        have := Real.log_nonpos hx.1.le hx.2.le; linarith
      have hdiv : α / (4 - Real.log x) ≤ 1 / (2 * p_star) := by
        calc α / (4 - Real.log x)
            ≤ (2 / p_star) / 4 := div_le_div₀ (div_nonneg (by norm_num) h.hp_pos.le)
              h.hα_le (by norm_num) h4
          _ = 1 / (2 * p_star) := by ring
      have hpos_p : 0 < 1 / p_star := one_div_pos.mpr h.hp_pos
      have hdiff : 0 ≤ 1 / p_star - α / (4 - Real.log x) := by
        have : 1 / (2 * p_star) = (1 / p_star) / 2 := by ring
        linarith
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (by linarith) _)) hdiff
  intro r₁ hr₁ r₂ hr₂ hle
  rw [epdEnv_of_mem_Ioc p_star α ⟨hr₁.1, hr₁.2.le⟩,
    epdEnv_of_mem_Ioc p_star α ⟨hr₂.1, hr₂.2.le⟩]
  have := hg_mono hr₁ hr₂ hle
  dsimp only [g] at this
  linarith

lemma epdEnv_div_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) :
    epdEnv p_star α (r / L) ≤ L ^ (1 / p_star) * epdEnv p_star α r := by
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hrL_pos : 0 < r / L := div_pos hr hL_pos
  unfold epdEnv
  simp only [hr, hrL_pos, ↓reduceIte]
  have hrp : (r / L) ^ (-1 / p_star) = L ^ (1 / p_star) * r ^ (-1 / p_star) := by
    rw [Real.div_rpow hr.le hL_pos.le, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le]
    have : -(-1 / p_star) = 1 / p_star := by ring
    rw [this, mul_comm]
  have hmin_le : min (r / L) 1 ≤ min r 1 :=
    min_le_min_right 1 (div_le_self hr.le hL)
  have hmin_pos : 0 < min (r / L) 1 := lt_min hrL_pos zero_lt_one
  have h4_r : 4 ≤ 4 - Real.log (min r 1) := four_le_sub_log_min hr
  have h4_le : 4 - Real.log (min r 1) ≤ 4 - Real.log (min (r / L) 1) := by
    have := Real.log_le_log hmin_pos hmin_le; linarith
  have hlog_le : (4 - Real.log (min (r / L) 1)) ^ (-α) ≤
      (4 - Real.log (min r 1)) ^ (-α) :=
    rpow_anti_of_nonpos (by linarith) h4_le (neg_nonpos.mpr h.hα_nn)
  rw [hrp, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hr.le _))
    (Real.rpow_nonneg hL_pos.le _)

/-- Subcritical `L^p(0, b)` membership of `epdEnv p_star α` for every `0 < p < p_star`. -/
lemma memLp_epdEnv_Ioo_of_lt {p_star α b p : ℝ}
    (h : ValidEpdParams p_star α) (hb : 0 < b) (hp : 0 < p) (hp_lt : p < p_star) :
    MemLp (epdEnv p_star α) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 b)) := by
  have hrp : -1 < (-1 / p_star) * p := by
    have : p / p_star < 1 := (div_lt_one h.hp_pos).mpr hp_lt
    linarith [show (-1 / p_star) * p = -(p / p_star) by ring]
  have hdom := memLp_pos_rpow_Ioo (b := b) (r := -1 / p_star) (p := p) hb hp hrp
  refine hdom.mono' (measurable_epdEnv p_star α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (epdEnv_nonneg p_star α r)]
  simp only [hr.1, ↓reduceIte]
  exact epdEnv_le_rpow h hr.1

/-- Critical `L^1(0, 1)` integrability of `r ↦ r⁻¹ * (4 - log r)^{-2}`. -/
lemma integrableOn_inv_log_sq_Ioo :
    IntegrableOn (fun r : ℝ => r⁻¹ * (4 - Real.log r) ^ (-2 : ℝ)) (Set.Ioo 0 1) volume := by
  let f : ℝ → ℝ := fun r => r⁻¹ * (4 - Real.log r) ^ (-2 : ℝ)
  let a_seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have ha_pos : ∀ n : ℕ, 0 < a_seq n := fun n => by dsimp [a_seq]; positivity
  have ha_lt1 : ∀ n : ℕ, a_seq n < 1 := fun n => by
    dsimp [a_seq]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha_tendsto : Filter.Tendsto a_seq Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr fun n => by simp [a_seq, one_div]
  have hf_deriv : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (4 - Real.log s)⁻¹) (f x) x := by
    intro x hx
    have h4 : 0 < 4 - Real.log x := by
      have := Real.log_nonpos hx.1.le hx.2; linarith
    have hd_sub : HasDerivAt (fun s => 4 - Real.log s) (-x⁻¹) x := by
      have h0 := (hasDerivAt_const x (4 : ℝ)).sub (Real.hasDerivAt_log hx.1.ne')
      change HasDerivAt (fun s : ℝ => 4 - Real.log s) (0 - x⁻¹) x at h0
      exact h0.congr_deriv (by ring)
    have hd_inv := hd_sub.inv h4.ne'
    change HasDerivAt (fun s : ℝ => (4 - Real.log s)⁻¹) (-(-x⁻¹) / (4 - Real.log x) ^ 2) x at hd_inv
    refine hd_inv.congr_deriv ?_
    dsimp only [f]
    rw [neg_neg, div_eq_mul_inv, ← Real.rpow_natCast (4 - Real.log x) 2,
      ← Real.rpow_neg h4.le]
    push_cast; ring
  have hf_cont : ∀ n : ℕ, ContinuousOn f (Set.Icc (a_seq n) 1) := by
    intro n x hx
    have hx0 : 0 < x := lt_of_lt_of_le (ha_pos n) hx.1
    have h4 : 4 - Real.log x ≠ 0 := by
      have := Real.log_nonpos hx0.le hx.2; linarith
    have hc_sub : ContinuousAt (fun s => 4 - Real.log s) x :=
      (continuous_const.continuousAt (x := x)).sub (Real.continuousAt_log hx0.ne')
    exact ((continuousAt_inv₀ hx0.ne').mul
      (ContinuousAt.comp (g := fun y : ℝ => y ^ (-2 : ℝ)) (Real.continuousAt_rpow_const _ _ (Or.inl h4)) hc_sub)).continuousWithinAt
  have hf_hioc : IntegrableOn f (Set.Ioc 0 1) volume := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
      (I := 1 / 4) (a₀ := 0) (b := 1) (l := Filter.atTop) (a := a_seq)
      (fun n => (hf_cont n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ha_tendsto (Filter.Eventually.of_forall fun n => ?_)
    have hle : a_seq n ≤ 1 := (ha_lt1 n).le
    let F : ℝ → ℝ := fun x => (4 - Real.log x)⁻¹
    have hftc : (∫ x in (a_seq n)..1, f x) = F 1 - F (a_seq n) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := f)
        (fun x hx => ?_) ((hf_cont n).intervalIntegrable_of_Icc hle)
      rw [Set.uIcc_of_le hle] at hx
      exact hf_deriv x ⟨lt_of_lt_of_le (ha_pos n) hx.1, hx.2⟩
    have hnorm_eq : (∫ x in Set.Ioc (a_seq n) 1, ‖f x‖) = ∫ x in (a_seq n)..1, f x := by
      rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hx0 : 0 < x := lt_of_lt_of_le (ha_pos n) hx.1.le
      have h4 : 0 < 4 - Real.log x := by
        have := Real.log_nonpos hx0.le hx.2; linarith
      have hf_nn : 0 ≤ f x := mul_nonneg (inv_nonneg.mpr hx0.le) (Real.rpow_nonneg h4.le _)
      exact Real.norm_of_nonneg hf_nn
    rw [hnorm_eq, hftc]
    have hF1 : F 1 = 1 / 4 := by dsimp [F]; norm_num
    have hFan_nn : 0 ≤ F (a_seq n) := by
      dsimp [F]
      have := Real.log_nonpos (ha_pos n).le (ha_lt1 n).le
      exact inv_nonneg.mpr (by linarith)
    linarith
  simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1)] using hf_hioc

/-- Critical `L^{p_*}(0, 1)` membership of `epdEnv p_star (2 / p_star)` when `2 ≤ p_star`. -/
lemma memLp_epdEnv_Ioo_crit {p_star : ℝ} (hp_ge2 : 2 ≤ p_star) :
    MemLp (epdEnv p_star (2 / p_star)) (ENNReal.ofReal p_star)
      (volume.restrict (Set.Ioo 0 1)) := by
  have hp_pos : 0 < p_star := by linarith
  have hp0 : ENNReal.ofReal p_star ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hp_pos]
  have hp_top : ENNReal.ofReal p_star ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top
      (measurable_epdEnv p_star (2 / p_star)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le]
  have hfin := integrableOn_inv_log_sq_Ioo.hasFiniteIntegral
  have heq : (∫⁻ r in Set.Ioo 0 1, ‖epdEnv p_star (2 / p_star) r‖ₑ ^ p_star ∂volume) =
      ∫⁻ r in Set.Ioo 0 1, ‖r⁻¹ * (4 - Real.log r) ^ (-2 : ℝ)‖ₑ ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r hr => ?_
    have h4 : 0 < 4 - Real.log r := by
      have := Real.log_nonpos hr.1.le hr.2.le; linarith
    have h1 : 0 ≤ epdEnv p_star (2 / p_star) r := epdEnv_nonneg _ _ r
    have h2 : 0 ≤ r⁻¹ * (4 - Real.log r) ^ (-2 : ℝ) :=
      mul_nonneg (inv_nonneg.mpr hr.1.le) (Real.rpow_nonneg h4.le _)
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 hp_pos.le,
      epdEnv_of_mem_Ioc _ _ ⟨hr.1, hr.2.le⟩,
      Real.mul_rpow (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg h4.le _),
      ← Real.rpow_mul hr.1.le, ← Real.rpow_mul h4.le]
    have he1 : -1 / p_star * p_star = -1 := by field_simp [hp_pos.ne']
    have he2 : -(2 / p_star) * p_star = -2 := by field_simp [hp_pos.ne']
    rw [he1, he2, Real.rpow_neg_one]
  rwa [heq]

/-- `epdEnv p_star α` lies in `L^2(0, 1)` across ALL `ValidEpdParams p_star α` (including the
critical `p_* = 2, α = 1` case). -/
lemma memLp_epdEnv_Ioo_two {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    MemLp (epdEnv p_star α) (ENNReal.ofReal 2) (volume.restrict (Set.Ioo 0 1)) := by
  rcases h with ⟨hp_gt, hα⟩ | ⟨hp_ge, rfl⟩
  · exact memLp_epdEnv_Ioo_of_lt (Or.inl ⟨hp_gt, hα⟩) zero_lt_one (by norm_num) hp_gt
  · rcases lt_or_eq_of_le hp_ge with hp_gt | rfl
    · exact memLp_epdEnv_Ioo_of_lt (Or.inr ⟨hp_ge, rfl⟩) zero_lt_one (by norm_num) hp_gt
    · exact memLp_epdEnv_Ioo_crit le_rfl

/-- `(epdEnv p_star α r)²` is integrable on `r ∈ (0, 1)` across all `ValidEpdParams p_star α`. -/
lemma integrableOn_epdEnv_sq_Ioo {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    IntegrableOn (fun r : ℝ => (epdEnv p_star α r) ^ 2) (Set.Ioo 0 1) volume := by
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (by norm_num) ENNReal.ofReal_ne_top (memLp_epdEnv_Ioo_two h).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal (by norm_num)] at hfin
  refine ⟨((measurable_epdEnv p_star α).pow_const 2).aestronglyMeasurable, ?_⟩
  change ∫⁻ r in Set.Ioo 0 1, ‖(epdEnv p_star α r) ^ 2‖ₑ ∂volume < ⊤
  have heq : (∫⁻ r in Set.Ioo 0 1, ‖(epdEnv p_star α r) ^ 2‖ₑ ∂volume) =
      ∫⁻ r in Set.Ioo 0 1, ‖epdEnv p_star α r‖ₑ ^ (2 : ℝ) ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun r _hr => ?_
    have h1 : 0 ≤ epdEnv p_star α r := epdEnv_nonneg _ _ r
    have h2 : 0 ≤ (epdEnv p_star α r) ^ 2 := sq_nonneg _
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 (by norm_num),
      ← Real.rpow_natCast (epdEnv p_star α r) 2]
    push_cast; rfl
  rwa [heq]

/-- `v ↦ (epdEnv p_star α (-v))²` is integrable on `v ∈ (-1, 0)` across all
`ValidEpdParams p_star α`. -/
lemma integrableOn_neg_epdEnv_sq_Ioo {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    IntegrableOn (fun v : ℝ => (epdEnv p_star α (-v)) ^ 2) (Set.Ioo (-1) 0) volume := by
  have hpos := integrableOn_epdEnv_sq_Ioo h
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 1 = Set.Ioo (-1) 0 := by
    ext v; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [IntegrableOn, ← hpre]
  have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 1)) =
      volume.restrict (Set.Ioo 0 1) := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA,
      Measure.restrict_apply (measurable_neg hA),
      Measure.restrict_apply hA,
      ← Set.preimage_inter,
      hmp.measure_preimage (hA.inter isOpen_Ioo.measurableSet).nullMeasurableSet]
  have hint_map : Integrable (fun x : ℝ => (epdEnv p_star α x) ^ 2)
      (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo 0 1))) := by
    rwa [hmap]
  exact hint_map.comp_measurable measurable_neg

/-- Negative-side `L^2(-b, 0)` membership of `v ↦ epdEnv p_star α (-v)` for `b ≤ 1`. -/
lemma memLp_neg_epdEnv_Ioo_two {p_star α b : ℝ}
    (h : ValidEpdParams p_star α) (hb1 : b ≤ 1) :
    MemLp (fun v : ℝ => epdEnv p_star α (-v))
      (ENNReal.ofReal 2) (volume.restrict (Set.Ioo (-b) 0)) := by
  have hmeas : Measurable (fun v : ℝ => epdEnv p_star α (-v)) :=
    (measurable_epdEnv p_star α).comp measurable_neg
  have hp0 : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have hp_top : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hmeas.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num)]
  have hint : IntegrableOn (fun v : ℝ => (epdEnv p_star α (-v)) ^ 2) (Set.Ioo (-b) 0) volume :=
    (integrableOn_neg_epdEnv_sq_Ioo h).mono_set
      (fun v hv => ⟨lt_of_le_of_lt (neg_le_neg hb1) hv.1, hv.2⟩)
  have heq : (∫⁻ v in Set.Ioo (-b) 0, ‖epdEnv p_star α (-v)‖ₑ ^ (2 : ℝ) ∂volume) =
      ∫⁻ v in Set.Ioo (-b) 0, ‖(epdEnv p_star α (-v)) ^ 2‖ₑ ∂volume := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun v _hv => ?_
    have h1 : 0 ≤ epdEnv p_star α (-v) := epdEnv_nonneg _ _ _
    have h2 : 0 ≤ (epdEnv p_star α (-v)) ^ 2 := sq_nonneg _
    rw [Real.enorm_eq_ofReal h1, Real.enorm_eq_ofReal h2,
      ENNReal.ofReal_rpow_of_nonneg h1 (by norm_num),
      ← Real.rpow_natCast (epdEnv p_star α (-v)) 2]
    push_cast; rfl
  rw [heq]
  exact hint.hasFiniteIntegral

/-! ## Section 2: Parametric EPD Kernel Family `epdInt` and Exact Wave Equation -/

/-- Open domain `(-1, +∞)_u × (-3/2, 0)_v` on which the EPD integral family is `C^∞` (extending
smoothly across the past boundary `v = -1`). -/
def epdDomain2 : Set (ℝ × ℝ) :=
  Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-3 / 2 : ℝ) 0

lemma isOpen_epdDomain2 : IsOpen epdDomain2 :=
  isOpen_Ioi.prod isOpen_Ioo

/-- Parametric Euler–Poisson–Darboux integral family
`J_{a,b}(u, v) = ∫_{c ∈ (0, 1)} w(c) (3 + u + c)^a (c - v)^b dc`. -/
def epdInt (w : ℝ → ℝ) (a b u v : ℝ) : ℝ :=
  ∫ c in Set.Ioo (0 : ℝ) 1, w c * (3 + u + c) ^ a * (c - v) ^ b

private lemma isFiniteMeasure_Ioo01 :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨lt_of_le_of_lt
    ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).measure_lt_top⟩

private lemma rpow_le_const_on_Icc (a : ℝ) {m M x : ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc m M) :
    |x ^ a| ≤ max (m ^ a) (M ^ a) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hm hx.1
  rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos a)]
  by_cases ha : 0 ≤ a
  · exact (Real.rpow_le_rpow hx_pos.le hx.2 ha).trans (le_max_right _ _)
  · push Not at ha
    exact (rpow_anti_of_nonpos hm hx.1 ha.le).trans (le_max_left _ _)

/-- Fréchet differentiability of `epdInt w a b` on `epdDomain2` whenever `w` is measurable and
bounded by `1` on `(0, 1)`. -/
lemma hasFDerivAt_epdInt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => epdInt w a b p.1 p.2)
      ((a * epdInt w (a - 1) b p₀.1 p₀.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b * epdInt w a (b - 1) p₀.1 p₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have hU_bds : ∀ p ∈ S, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      3 + p.1 + c ∈ Set.Icc (2 : ℝ) (4 + u₀ + δ) := by
    intro p hp c hc
    have h1 : u₀ - (-1) ≥ 2 * δ := by
      have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _; linarith
    exact ⟨by linarith [hp.1.1, hc.1], by linarith [hp.1.2, hc.2]⟩
  have hV_bds : ∀ p ∈ S, ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      c - p.2 ∈ Set.Icc δ (3 + δ) := by
    intro p hp c hc
    have h1 : -v₀ ≥ 2 * δ := by
      have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have h2 : v₀ - (-3 / 2) ≥ 2 * δ := by
      have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    exact ⟨by linarith [hp.2.2, hc.1], by linarith [hp.2.1, hc.2, hδ_pos]⟩
  let C_U0 : ℝ := max ((2 : ℝ) ^ a) ((4 + u₀ + δ) ^ a)
  let C_U1 : ℝ := max ((2 : ℝ) ^ (a - 1)) ((4 + u₀ + δ) ^ (a - 1))
  let C_V0 : ℝ := max (δ ^ b) ((3 + δ) ^ b)
  let C_V1 : ℝ := max (δ ^ (b - 1)) ((3 + δ) ^ (b - 1))
  let F : ℝ × ℝ → ℝ → ℝ := fun p c => w c * (3 + p.1 + c) ^ a * (c - p.2) ^ b
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p c =>
    (a * (w c * (3 + p.1 + c) ^ (a - 1) * (c - p.2) ^ b)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-b * (w c * (3 + p.1 + c) ^ a * (c - p.2) ^ (b - 1))) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_bnd : ℝ := |a| * C_U1 * C_V0 * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    |b| * C_U0 * C_V1 * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_bnd)
    hS_nhds
    (Filter.Eventually.of_forall fun _ =>
      ((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const M_bnd) ?_
  · have hint1 : IntegrableOn (fun c => w c * (3 + u₀ + c) ^ (a - 1) * (c - v₀) ^ b)
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (C_U1 * C_V0)).mono'
        (((hw_meas.mul ((measurable_const.add measurable_id).pow_const (a - 1))).mul
          ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hw_le c hc
      have h2 := rpow_le_const_on_Icc (a - 1) (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
      have h3 := rpow_le_const_on_Icc b hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
      calc |w c| * |(3 + u₀ + c) ^ (a - 1)| * |(c - v₀) ^ b|
          ≤ 1 * C_U1 * C_V0 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
        _ = C_U1 * C_V0 := by ring
    have hint2 : IntegrableOn (fun c => w c * (3 + u₀ + c) ^ a * (c - v₀) ^ (b - 1))
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (C_U0 * C_V1)).mono'
        (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
          ((measurable_id.sub measurable_const).pow_const (b - 1))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hw_le c hc
      have h2 := rpow_le_const_on_Icc a (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
      have h3 := rpow_le_const_on_Icc (b - 1) hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
      calc |w c| * |(3 + u₀ + c) ^ a| * |(c - v₀) ^ (b - 1)|
          ≤ 1 * C_U0 * C_V1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
            h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
        _ = C_U0 * C_V1 := by ring
    have heval : (∫ c in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) c) =
        (a * epdInt w (a - 1) b u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b * epdInt w a (b - 1) u₀ v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F', epdInt]
      rw [integral_add ((hint1.const_mul a).smul_const _) ((hint2.const_mul (-b)).smul_const _),
        integral_smul_const, integral_smul_const,
        integral_const_mul, integral_const_mul]
    rwa [heval] at hmain
  · refine (integrable_const (C_U0 * C_V0)).mono'
      (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hw_le c hc
    have h2 := rpow_le_const_on_Icc a (by norm_num) (hU_bds (u₀, v₀) hp₀_S c hc)
    have h3 := rpow_le_const_on_Icc b hδ_pos (hV_bds (u₀, v₀) hp₀_S c hc)
    calc |w c| * |(3 + u₀ + c) ^ a| * |(c - v₀) ^ b|
        ≤ 1 * C_U0 * C_V0 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
      _ = C_U0 * C_V0 := by ring
  · exact ((((hw_meas.mul ((measurable_const.add measurable_id).pow_const (a - 1))).mul
        ((measurable_id.sub measurable_const).pow_const b)).const_mul a).smul_const _
      |>.add
      ((((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const (b - 1))).const_mul (-b)).smul_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc p hp
    dsimp only [F', M_bnd]
    have h1 := hw_le c hc
    have hU0 := rpow_le_const_on_Icc a (by norm_num) (hU_bds p hp c hc)
    have hU1 := rpow_le_const_on_Icc (a - 1) (by norm_num) (hU_bds p hp c hc)
    have hV0 := rpow_le_const_on_Icc b hδ_pos (hV_bds p hp c hc)
    have hV1 := rpow_le_const_on_Icc (b - 1) hδ_pos (hV_bds p hp c hc)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hprod : |a| * (|w c| * |(3 + p.1 + c) ^ (a - 1)| * |(c - p.2) ^ b|) ≤ |a| * C_U1 * C_V0 := by
        calc |a| * (|w c| * |(3 + p.1 + c) ^ (a - 1)| * |(c - p.2) ^ b|)
            ≤ |a| * (1 * C_U1 * C_V0) := mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul h1 hU1 (abs_nonneg _) zero_le_one) hV0 (abs_nonneg _)
                (mul_nonneg zero_le_one (le_trans (abs_nonneg _) hU1))) (abs_nonneg a)
          _ = |a| * C_U1 * C_V0 := by ring
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul]
      have hprod : |b| * (|w c| * |(3 + p.1 + c) ^ a| * |(c - p.2) ^ (b - 1)|) ≤ |b| * C_U0 * C_V1 := by
        calc |b| * (|w c| * |(3 + p.1 + c) ^ a| * |(c - p.2) ^ (b - 1)|)
            ≤ |b| * (1 * C_U0 * C_V1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul h1 hU0 (abs_nonneg _) zero_le_one) hV1 (abs_nonneg _)
                (mul_nonneg zero_le_one (le_trans (abs_nonneg _) hU0))) (abs_nonneg b)
          _ = |b| * C_U0 * C_V1 := by ring
      exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc p hp
    dsimp only [F, F']
    have hU_pos : 0 < 3 + p.1 + c := lt_of_lt_of_le (by norm_num) (hU_bds p hp c hc).1
    have hV_pos : 0 < c - p.2 := lt_of_lt_of_le hδ_pos (hV_bds p hp c hc).1
    have hd_u : HasFDerivAt (fun q : ℝ × ℝ => (3 + q.1 + c) ^ a)
        ((a * (3 + p.1 + c) ^ (a - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hlin0 := (((hasFDerivAt_const (3 : ℝ) p).add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))).add (hasFDerivAt_const c p))
      change HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 + c) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 + c)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      have hcomp := (Real.hasDerivAt_rpow_const (p := a) (Or.inl hU_pos.ne')).comp_hasFDerivAt p hlin
      change HasFDerivAt (fun q : ℝ × ℝ => (3 + q.1 + c) ^ a) _ p at hcomp
      exact hcomp
    have hd_v : HasFDerivAt (fun q : ℝ × ℝ => (c - q.2) ^ b)
        ((-b * (c - p.2) ^ (b - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hlin0 := (hasFDerivAt_const c p).sub ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      change HasFDerivAt (fun q : ℝ × ℝ => c - q.2) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => c - q.2)
          (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      have hcomp := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hV_pos.ne')).comp_hasFDerivAt p hlin
      change HasFDerivAt (fun q : ℝ × ℝ => (c - q.2) ^ b) _ p at hcomp
      refine hcomp.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨du, dv⟩
      simp
    have hprod := (hd_u.const_mul (w c)).mul hd_v
    change HasFDerivAt (fun q : ℝ × ℝ => w c * (3 + q.1 + c) ^ a * (c - q.2) ^ b) _ p at hprod
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp; ring

/-- Joint `C^∞` smoothness of `epdInt w a b` on `epdDomain2` for all `a, b : ℝ`. -/
lemma contDiffOn_epdInt {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => epdInt w a b p.1 p.2) epdDomain2 := by
  have hnat : ∀ (n : ℕ) (a' b' : ℝ),
      ContDiffOn ℝ n (fun p : ℝ × ℝ => epdInt w a' b' p.1 p.2) epdDomain2 := by
    intro n
    induction n with
    | zero =>
      intro a' b'
      simp only [CharP.cast_eq_zero, contDiffOn_zero]
      exact fun p hp =>
        (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).continuousAt.continuousWithinAt
    | succ k ih =>
      intro a' b'
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_epdDomain2]
      refine ⟨fun p hp =>
        (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).differentiableAt.differentiableWithinAt,
        ⟨fun hω => by simp at hω, ?_⟩⟩
      let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
        (a' * epdInt w (a' - 1) b' p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b' * epdInt w a' (b' - 1) p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hL_sm : ContDiffOn ℝ k L epdDomain2 :=
        ((contDiffOn_const.mul (ih (a' - 1) b')).smul contDiffOn_const).add
          ((contDiffOn_const.mul (ih a' (b' - 1))).smul contDiffOn_const)
      refine hL_sm.congr fun p hp => ?_
      exact (hasFDerivAt_epdInt hw_meas hw_le a' b' hp).fderiv
  exact contDiffOn_infty.mpr fun n => hnat n a b

lemma hasDerivAt_epdInt_u {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t : ℝ => epdInt w a b t v) (a * epdInt w (a - 1) b u v) u := by
  have hf := hasFDerivAt_epdInt hw_meas hw_le a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hemb : HasDerivAt (fun t : ℝ => (t, v)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  have hcomp := hf.comp_hasDerivAt u hemb
  change HasDerivAt (fun t : ℝ => epdInt w a b t v) _ u at hcomp
  refine hcomp.congr_deriv ?_
  simp

lemma hasDerivAt_epdInt_v {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    (a b : ℝ) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun s : ℝ => epdInt w a b u s) (-b * epdInt w a (b - 1) u v) v := by
  have hf := hasFDerivAt_epdInt hw_meas hw_le a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hemb : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  have hcomp := hf.comp_hasDerivAt v hemb
  change HasDerivAt (fun s : ℝ => epdInt w a b u s) _ v at hcomp
  refine hcomp.congr_deriv ?_
  simp

/-- Exact Euler–Poisson–Darboux wave identity for `epdInt w (-1/2) (-1/2)` on
`(-1, +∞)_u × (-3/2, 0)_v`. -/
lemma epdInt_wave_eq {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u + v) * (-(1 / 4 : ℝ) * epdInt w (-3 / 2) (-3 / 2) u v) +
      (-(1 / 2 : ℝ) * epdInt w (-3 / 2) (-1 / 2) u v) +
      ((1 / 2 : ℝ) * epdInt w (-1 / 2) (-3 / 2) u v) = 0 := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  have hint_bnd : ∀ (a' b' : ℝ),
      IntegrableOn (fun c => w c * (3 + u + c) ^ a' * (c - v) ^ b') (Set.Ioo 0 1) volume := by
    intro a' b'
    let CU := max ((2 : ℝ) ^ a') ((4 + u) ^ a')
    let CV := max ((-v) ^ b') ((3 : ℝ) ^ b')
    refine (integrable_const (CU * CV)).mono'
      (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a')).mul
        ((measurable_id.sub measurable_const).pow_const b')).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hw_le c hc
    have h2 := rpow_le_const_on_Icc a' (by norm_num : (0 : ℝ) < 2)
      (show 3 + u + c ∈ Set.Icc (2 : ℝ) (4 + u) from ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    have h3 := rpow_le_const_on_Icc b' (show 0 < -v by linarith [hv.2])
      (show c - v ∈ Set.Icc (-v) 3 from ⟨by linarith [hc.1], by linarith [hc.2, hv.1]⟩)
    calc |w c| * |(3 + u + c) ^ a'| * |(c - v) ^ b'|
        ≤ 1 * CU * CV := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
      _ = CU * CV := by ring
  let g1 : ℝ → ℝ := fun c => (-(1 / 2 : ℝ) * (3 + u + v)) *
      (w c * (3 + u + c) ^ (-3 / 2 : ℝ) * (c - v) ^ (-3 / 2 : ℝ))
  let g2 : ℝ → ℝ := fun c => (-(1 / 2 : ℝ)) *
      (w c * (3 + u + c) ^ (-3 / 2 : ℝ) * (c - v) ^ (-1 / 2 : ℝ))
  let g3 : ℝ → ℝ := fun c => (1 / 2 : ℝ) *
      (w c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c - v) ^ (-3 / 2 : ℝ))
  have hg1 : IntegrableOn g1 (Set.Ioo 0 1) volume := (hint_bnd (-3 / 2) (-3 / 2)).const_mul _
  have hg2 : IntegrableOn g2 (Set.Ioo 0 1) volume := (hint_bnd (-3 / 2) (-1 / 2)).const_mul _
  have hg3 : IntegrableOn g3 (Set.Ioo 0 1) volume := (hint_bnd (-1 / 2) (-3 / 2)).const_mul _
  have hzero : (∫ c in Set.Ioo (0 : ℝ) 1, (g1 c + g2 c) + g3 c) = 0 := by
    have hpt : ∀ c ∈ Set.Ioo (0 : ℝ) 1, (g1 c + g2 c) + g3 c = 0 := by
      intro c hc
      dsimp only [g1, g2, g3]
      have hU_pos : 0 < 3 + u + c := by linarith [hc.1]
      have hV_pos : 0 < c - v := by linarith [hc.1, hv.2]
      have hU_split : (3 + u + c) ^ (-1 / 2 : ℝ) = (3 + u + c) * (3 + u + c) ^ (-3 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2) by norm_num, Real.rpow_add hU_pos, Real.rpow_one]
      have hV_split : (c - v) ^ (-1 / 2 : ℝ) = (c - v) * (c - v) ^ (-3 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = 1 + (-3 / 2) by norm_num, Real.rpow_add hV_pos, Real.rpow_one]
      rw [hU_split, hV_split]
      ring
    rw [setIntegral_congr_fun isOpen_Ioo.measurableSet hpt, integral_zero]
  rw [integral_add (f := fun c => g1 c + g2 c) (g := g3) (hg1.add hg2) hg3,
    integral_add hg1 hg2] at hzero
  dsimp only [g1, g2, g3] at hzero
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at hzero
  dsimp only [epdInt]
  linarith [hzero]

/-- Continuity of `epdInt w a (-1/2)` up to and including the future horizon `v = 0`
(`(-1, +∞)_u × [-1, 0]_v`), covering `ψ`, `∂_u ψ`, and `∂_u² ψ` simultaneously. -/
lemma continuousOn_epdInt_half {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_le : ∀ c ∈ Set.Ioo (0 : ℝ) 1, |w c| ≤ 1) (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => epdInt w a (-1 / 2) p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
  intro p₀ hp₀
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Icc (-1 : ℝ) 0 at hv₀
  let u₁ : ℝ := (u₀ + (-1)) / 2
  let u₂ : ℝ := u₀ + 1
  have hu₁ : -1 < u₁ := by dsimp [u₁]; linarith
  have hu₁₀ : u₁ < u₀ := by dsimp [u₁]; linarith
  have hu₀₂ : u₀ < u₂ := by dsimp [u₂]; linarith
  let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
  let CU : ℝ := max ((2 : ℝ) ^ a) ((4 + u₂) ^ a)
  have hCU_nn : 0 ≤ CU := le_trans (Real.rpow_nonneg (by norm_num) a) (le_max_left _ _)
  have hdom_int : Integrable (fun c : ℝ => CU * c ^ (-1 / 2 : ℝ))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (integrableOn_rpow_Ioo (b := 1) (r := -1 / 2) zero_lt_one (by norm_num)).const_mul CU
  have hcont_K : ContinuousOn (fun p : ℝ × ℝ => epdInt w a (-1 / 2) p.1 p.2) K := by
    refine MeasureTheory.continuousOn_of_dominated
      (F := fun (p : ℝ × ℝ) (c : ℝ) => w c * (3 + p.1 + c) ^ a * (c - p.2) ^ (-1 / 2 : ℝ))
      (bound := fun c : ℝ => CU * c ^ (-1 / 2 : ℝ))
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (s := K)
      (fun _ _ => (((hw_meas.mul ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const (-1 / 2 : ℝ))).aestronglyMeasurable))
      (fun p hp => ?_) hdom_int ?_
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hw_le c hc
      have h2 := rpow_le_const_on_Icc a (by norm_num : (0 : ℝ) < 2)
        (show 3 + p.1 + c ∈ Set.Icc (2 : ℝ) (4 + u₂) from
          ⟨by linarith [hp.1.1, hu₁, hc.1], by linarith [hp.1.2, hc.2]⟩)
      have hcv_pos : 0 < c - p.2 := by linarith [hc.1, hp.2.2]
      have h3 : |(c - p.2) ^ (-1 / 2 : ℝ)| ≤ c ^ (-1 / 2 : ℝ) := by
        rw [abs_of_pos (Real.rpow_pos_of_pos hcv_pos _)]
        exact rpow_anti_of_nonpos hc.1 (by linarith [hp.2.2]) (by norm_num)
      calc |w c| * |(3 + p.1 + c) ^ a| * |(c - p.2) ^ (-1 / 2 : ℝ)|
          ≤ 1 * CU * c ^ (-1 / 2 : ℝ) :=
            mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
              h3 (abs_nonneg _) (mul_nonneg zero_le_one hCU_nn)
        _ = CU * c ^ (-1 / 2 : ℝ) := by ring
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
      intro p hp
      have hU_ne : 3 + p.1 + c ≠ 0 := by linarith [hp.1.1, hu₁, hc.1]
      have hV_ne : c - p.2 ≠ 0 := by linarith [hc.1, hp.2.2]
      have hcU : ContinuousAt (fun q : ℝ × ℝ => (3 + q.1 + c) ^ a) p :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ a)
          (Real.continuousAt_rpow_const _ a (Or.inl hU_ne))
          (((continuous_const.add continuous_fst).add continuous_const).continuousAt (x := p))
      have hcV : ContinuousAt (fun q : ℝ × ℝ => (c - q.2) ^ (-1 / 2 : ℝ)) p :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ (-1 / 2 : ℝ))
          (Real.continuousAt_rpow_const _ _ (Or.inl hV_ne))
          ((continuous_const.sub continuous_snd).continuousAt (x := p))
      exact (((continuous_const.continuousAt (x := p)).mul hcU).mul hcV).continuousWithinAt
  have hnhds : K ∈ 𝓝[Set.Ioi (-1) ×ˢ Set.Icc (-1) 0] (u₀, v₀) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo u₁ u₂ ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨hu₁₀, hu₀₂⟩, trivial⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨⟨hu_in, _⟩, ⟨_, hv_in⟩⟩
    exact ⟨⟨hu_in.1.le, hu_in.2.le⟩, hv_in⟩
  exact (hcont_K (u₀, v₀) ⟨⟨hu₁₀.le, hu₀₂.le⟩, hv₀⟩).mono_of_mem_nhdsWithin hnhds

/-- Strict positivity of `epdInt (epdWeight p_star α) a b u v` on `epdDomain2`. -/
lemma epdInt_pos {p_star α : ℝ} (h : ValidEpdParams p_star α)
    (a b : ℝ) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    0 < epdInt (epdWeight p_star α) a b u v := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  let f : ℝ → ℝ := fun c => epdWeight p_star α c * (3 + u + c) ^ a * (c - v) ^ b
  have hf_int : IntegrableOn f (Set.Ioo 0 1) volume := by
    let CU := max ((2 : ℝ) ^ a) ((4 + u) ^ a)
    let CV := max ((-v) ^ b) ((3 : ℝ) ^ b)
    refine (integrable_const (CU * CV)).mono'
      ((((measurable_epdWeight p_star α).mul
        ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (epdWeight_nonneg p_star α c)]
    have h1 := epdWeight_le_one h c
    have h2 := rpow_le_const_on_Icc a (by norm_num : (0 : ℝ) < 2)
      (show 3 + u + c ∈ Set.Icc (2 : ℝ) (4 + u) from ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    have h3 := rpow_le_const_on_Icc b (show 0 < -v by linarith [hv.2])
      (show c - v ∈ Set.Icc (-v) 3 from ⟨by linarith [hc.1], by linarith [hc.2, hv.1]⟩)
    calc epdWeight p_star α c * |(3 + u + c) ^ a| * |(c - v) ^ b|
        ≤ 1 * CU * CV := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one)
          h3 (abs_nonneg _) (mul_nonneg zero_le_one (le_trans (abs_nonneg _) h2))
      _ = CU * CV := by ring
  have hf_pos : ∀ c ∈ Set.Ioo (0 : ℝ) 1, 0 < f c := fun c hc =>
    mul_pos (mul_pos (epdWeight_pos p_star α hc)
      (Real.rpow_pos_of_pos (by linarith [hc.1]) a))
      (Real.rpow_pos_of_pos (by linarith [hc.1, hv.2]) b)
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun c => by
      by_cases hc : c ∈ Set.Ioo (0 : ℝ) 1
      · exact (hf_pos c hc).le
      · dsimp [f, epdWeight]; simp [hc])
    hf_int).mpr (by
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support f :=
        fun c hc => (hf_pos c hc).ne'
      exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1))
        (measure_mono (Set.subset_inter hsub Subset.rfl)))

/-- Global `u`-decay bound on `epdInt (epdWeight p_star α) a (-1/2) u v` for `a ≤ 0` and
`(u, v) ∈ (-1, +∞) × [-1, 0]`: bounded by `2 * (2 + u)^a` uniformly up to `v = 0`. -/
lemma epdInt_half_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {a : ℝ} (ha : a ≤ 0) {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    epdInt (epdWeight p_star α) a (-1 / 2) u v ≤ 2 * (2 + u) ^ a := by
  have h2u_pos : 0 < 2 + u := by linarith
  have hdom_int : IntegrableOn (fun c : ℝ => (2 + u) ^ a * c ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1) volume :=
    (integrableOn_rpow_Ioo (b := 1) (r := -1 / 2) zero_lt_one (by norm_num)).const_mul ((2 + u) ^ a)
  have hpt : ∀ c ∈ Set.Ioo (0 : ℝ) 1,
      epdWeight p_star α c * (3 + u + c) ^ a * (c - v) ^ (-1 / 2 : ℝ) ≤
        (2 + u) ^ a * c ^ (-1 / 2 : ℝ) := by
    intro c hc
    have hU_pos : 0 < 3 + u + c := by linarith [hc.1]
    have hV_pos : 0 < c - v := by linarith [hc.1, hv.2]
    have hw1 := epdWeight_le_one h c
    have hU_le : (3 + u + c) ^ a ≤ (2 + u) ^ a :=
      rpow_anti_of_nonpos h2u_pos (by linarith [hc.1]) ha
    have hV_le : (c - v) ^ (-1 / 2 : ℝ) ≤ c ^ (-1 / 2 : ℝ) :=
      rpow_anti_of_nonpos hc.1 (by linarith [hv.2]) (by norm_num)
    calc epdWeight p_star α c * (3 + u + c) ^ a * (c - v) ^ (-1 / 2 : ℝ)
        ≤ 1 * (2 + u) ^ a * c ^ (-1 / 2 : ℝ) :=
          mul_le_mul (mul_le_mul hw1 hU_le (Real.rpow_nonneg hU_pos.le _) zero_le_one)
            hV_le (Real.rpow_nonneg hV_pos.le _) (mul_nonneg zero_le_one (Real.rpow_nonneg h2u_pos.le _))
      _ = (2 + u) ^ a * c ^ (-1 / 2 : ℝ) := by ring
  have hf_int : IntegrableOn
      (fun c : ℝ => epdWeight p_star α c * (3 + u + c) ^ a * (c - v) ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1) volume := by
    refine hdom_int.mono'
      ((((measurable_epdWeight p_star α).mul
        ((measurable_const.add measurable_id).pow_const a)).mul
        ((measurable_id.sub measurable_const).pow_const (-1 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    have hU_pos : 0 < 3 + u + c := by linarith [hc.1]
    have hV_pos : 0 < c - v := by linarith [hc.1, hv.2]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c) (Real.rpow_nonneg hU_pos.le _))
        (Real.rpow_nonneg hV_pos.le _))]
    exact hpt c hc
  refine (setIntegral_mono_on hf_int hdom_int isOpen_Ioo.measurableSet hpt).trans ?_
  rw [integral_const_mul]
  have hc_int : (∫ c in Set.Ioo (0 : ℝ) 1, c ^ (-1 / 2 : ℝ)) = 2 := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    norm_num
  rw [hc_int]
  linarith

/-- Horizon upper bound on `epdInt (epdWeight p_star α) (-1/2) (-3/2) u v` across
`(-1, +∞)_u × (-1, 0)_v`: bounded by
`(1 + 2 * p_star) * (3 + u + v)^{-1/2} * epdEnv p_star α (-v)`. -/
lemma epdInt_v1_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v ≤
      (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v) := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  let r : ℝ := -v
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith [hv.2], by dsimp [r]; linarith [hv.1]⟩
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  let f : ℝ → ℝ := fun c =>
    epdWeight p_star α c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c - v) ^ (-3 / 2 : ℝ)
  let g_dom : ℝ → ℝ := fun c =>
    (3 + u + v) ^ (-1 / 2 : ℝ) * (epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ))
  have hcr_eq : ∀ c : ℝ, c - v = c + r := fun c => by dsimp [r]; ring
  have hg_int : IntegrableOn g_dom (Set.Ioo 0 1) volume := by
    refine (integrable_const ((3 + u + v) ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ))).mono'
      ((measurable_const.mul ((measurable_epdWeight p_star α).mul
        ((measurable_id.add measurable_const).pow_const (-3 / 2 : ℝ)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    dsimp only [g_dom]
    have hcr_pos : 0 < c + r := by linarith [hc.1, hr.1]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hU_pos.le _)
        (mul_nonneg (epdWeight_nonneg _ _ c) (Real.rpow_nonneg hcr_pos.le _)))]
    have hw1 := epdWeight_le_one h c
    have hcr_le : (c + r) ^ (-3 / 2 : ℝ) ≤ r ^ (-3 / 2 : ℝ) :=
      rpow_anti_of_nonpos hr.1 (by linarith [hc.1]) (by norm_num)
    calc (3 + u + v) ^ (-1 / 2 : ℝ) * (epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ))
        ≤ (3 + u + v) ^ (-1 / 2 : ℝ) * (1 * r ^ (-3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hw1 hcr_le (Real.rpow_nonneg hcr_pos.le _) zero_le_one)
            (Real.rpow_nonneg hU_pos.le _)
      _ = (3 + u + v) ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ) := by ring
  have hf_le_g : ∀ c ∈ Set.Ioo (0 : ℝ) 1, f c ≤ g_dom c := by
    intro c hc
    dsimp only [f, g_dom]
    rw [hcr_eq c]
    have hcr_pos : 0 < c + r := by linarith [hc.1, hr.1]
    have hU_le : (3 + u + c) ^ (-1 / 2 : ℝ) ≤ (3 + u + v) ^ (-1 / 2 : ℝ) :=
      rpow_anti_of_nonpos hU_pos (by linarith [hc.1, hv.2]) (by norm_num)
    calc epdWeight p_star α c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c + r) ^ (-3 / 2 : ℝ)
        ≤ epdWeight p_star α c * (3 + u + v) ^ (-1 / 2 : ℝ) * (c + r) ^ (-3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hU_le (epdWeight_nonneg _ _ c))
            (Real.rpow_nonneg hcr_pos.le _)
      _ = (3 + u + v) ^ (-1 / 2 : ℝ) * (epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ)) := by ring
  have hf_int : IntegrableOn f (Set.Ioo 0 1) volume := by
    refine hg_int.mono'
      ((((measurable_epdWeight p_star α).mul
        ((measurable_const.add measurable_id).pow_const (-1 / 2 : ℝ))).mul
        ((measurable_id.sub measurable_const).pow_const (-3 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    have hf_nn : 0 ≤ f c :=
      mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c)
        (Real.rpow_nonneg (by linarith [hc.1]) _))
        (Real.rpow_nonneg (by linarith [hc.1, hv.2]) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
    exact hf_le_g c hc
  have hstep1 : epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v ≤
      (3 + u + v) ^ (-1 / 2 : ℝ) *
        ∫ c in Set.Ioo (0 : ℝ) 1, epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ) := by
    calc epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v
        ≤ ∫ c in Set.Ioo (0 : ℝ) 1, g_dom c :=
          setIntegral_mono_on hf_int hg_int isOpen_Ioo.measurableSet hf_le_g
      _ = (3 + u + v) ^ (-1 / 2 : ℝ) *
          ∫ c in Set.Ioo (0 : ℝ) 1, epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ) := by
          dsimp only [g_dom]; rw [integral_const_mul]
  let k : ℝ → ℝ := fun c => epdWeight p_star α c * (c + r) ^ (-3 / 2 : ℝ)
  have hk_int : IntegrableOn k (Set.Ioo 0 1) volume := by
    have hmul : IntegrableOn (fun c => (3 + u + v) ^ (1 / 2 : ℝ) * g_dom c) (Set.Ioo 0 1) volume :=
      hg_int.const_mul ((3 + u + v) ^ (1 / 2 : ℝ))
    refine hmul.congr_fun (fun c _ => ?_) isOpen_Ioo.measurableSet
    dsimp only [g_dom, k]
    rw [← mul_assoc, ← Real.rpow_add hU_pos]
    norm_num
  have hsplit : (∫ c in Set.Ioo (0 : ℝ) 1, k c) =
      (∫ c in Set.Ioo (0 : ℝ) r, k c) + (∫ c in Set.Ioo r 1, k c) := by
    have hk_ioc : IntegrableOn k (Set.Ioc 0 1) volume := by
      simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1)] using hk_int
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
      ← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 r),
      ← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local r 1),
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le hr.1.le,
      ← intervalIntegral.integral_of_le hr.2.le]
    have hemp1 : IntegrableOn k (Set.Ioc r 0) volume := by
      rw [Set.Ioc_eq_empty (not_lt.mpr hr.1.le)]; exact integrableOn_empty
    have hemp2 : IntegrableOn k (Set.Ioc 1 r) volume := by
      rw [Set.Ioc_eq_empty (not_lt.mpr hr.2.le)]; exact integrableOn_empty
    exact (intervalIntegral.integral_add_adjacent_intervals
      ⟨hk_ioc.mono_set (Set.Ioc_subset_Ioc_right hr.2.le), hemp1⟩
      ⟨hk_ioc.mono_set (Set.Ioc_subset_Ioc_left hr.1.le), hemp2⟩).symm
  have hpart1 : (∫ c in Set.Ioo (0 : ℝ) r, k c) ≤ epdEnv p_star α r := by
    let C1 : ℝ := epdWeight p_star α r * r ^ (-3 / 2 : ℝ)
    have hle1 : (∫ c in Set.Ioo (0 : ℝ) r, k c) ≤ ∫ _c in Set.Ioo (0 : ℝ) r, C1 := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) r)) :=
        ⟨lt_of_le_of_lt ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
          (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) r)).measure_lt_top⟩
      refine setIntegral_mono_on (hk_int.mono_set (Set.Ioo_subset_Ioo_right hr.2.le))
        (integrable_const C1) isOpen_Ioo.measurableSet fun c hc => ?_
      dsimp only [k, C1]
      have hcr_pos : 0 < c + r := by linarith [hc.1, hr.1]
      have hw_le : epdWeight p_star α c ≤ epdWeight p_star α r :=
        monotoneOn_epdWeight h ⟨hc.1, lt_trans hc.2 hr.2⟩ hr hc.2.le
      have hrp_le : (c + r) ^ (-3 / 2 : ℝ) ≤ r ^ (-3 / 2 : ℝ) :=
        rpow_anti_of_nonpos hr.1 (by linarith [hc.1]) (by norm_num)
      exact mul_le_mul hw_le hrp_le (Real.rpow_nonneg hcr_pos.le _) (epdWeight_nonneg _ _ r)
    refine hle1.trans ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]
    dsimp only [C1, epdWeight]
    simp only [hr, ↓reduceIte, epdEnv_of_mem_Ioc p_star α ⟨hr.1, hr.2.le⟩]
    have hr_comb : r * (r ^ (1 / 2 - 1 / p_star) * r ^ (-3 / 2 : ℝ)) = r ^ (-1 / p_star) := by
      rw [show (-1 / p_star : ℝ) = 1 + ((1 / 2 - 1 / p_star) + (-3 / 2)) by ring,
        Real.rpow_add hr.1, Real.rpow_one, Real.rpow_add hr.1]
    calc r * (r ^ (1 / 2 - 1 / p_star) * (4 - Real.log r) ^ (-α) * r ^ (-3 / 2 : ℝ))
        = (r * (r ^ (1 / 2 - 1 / p_star) * r ^ (-3 / 2 : ℝ))) * (4 - Real.log r) ^ (-α) := by ring
      _ = r ^ (-1 / p_star) * (4 - Real.log r) ^ (-α) := by rw [hr_comb]
      _ ≤ r ^ (-1 / p_star) * (4 - Real.log r) ^ (-α) := le_rfl
  have hpart2 : (∫ c in Set.Ioo r 1, k c) ≤ 2 * p_star * epdEnv p_star α r := by
    let G : ℝ → ℝ := fun c => -2 * p_star * (c ^ (-1 / p_star) * (4 - Real.log c) ^ (-α))
    let g' : ℝ → ℝ := fun c =>
      2 * p_star * (c ^ (-1 - 1 / p_star) * (4 - Real.log c) ^ (-α) *
        (1 / p_star - α / (4 - Real.log c)))
    have hg'_deriv : ∀ c ∈ Set.Icc r 1, HasDerivAt G (g' c) c := by
      intro c hc
      have hc_ioc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hr.1 hc.1, hc.2⟩
      have hd := (hasDerivAt_neg_rpow_log (p_star := p_star) (α := α) hc_ioc).const_mul (2 * p_star)
      have hG_eq : G = fun x => 2 * p_star * -(x ^ (-1 / p_star) * (4 - Real.log x) ^ (-α)) := by
        ext x; dsimp [G]; ring
      rw [hG_eq]
      exact hd
    have hg'_cont : ContinuousOn g' (Set.Icc r 1) := by
      intro c hc
      have hc0 : 0 < c := lt_of_lt_of_le hr.1 hc.1
      have h4 : 4 - Real.log c ≠ 0 := by
        have := Real.log_nonpos hc0.le hc.2; linarith
      have hc_log : ContinuousAt (fun s => 4 - Real.log s) c :=
        (continuous_const.continuousAt (x := c)).sub (Real.continuousAt_log hc0.ne')
      exact ((continuous_const.continuousAt (x := c)).mul
        (((Real.continuousAt_rpow_const c _ (Or.inl hc0.ne')).mul
          (ContinuousAt.comp (g := fun y : ℝ => y ^ (-α)) (Real.continuousAt_rpow_const _ _ (Or.inl h4)) hc_log)).mul
          ((continuous_const.continuousAt (x := c)).sub
            ((continuous_const.continuousAt (x := c)).div hc_log h4)))).continuousWithinAt
    have hle2 : (∫ c in Set.Ioo r 1, k c) ≤ ∫ c in Set.Ioo r 1, g' c := by
      refine setIntegral_mono_on (hk_int.mono_set (Set.Ioo_subset_Ioo_left hr.1.le))
        (hg'_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        isOpen_Ioo.measurableSet fun c hc => ?_
      have hc_all : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr.1 hc.1, hc.2⟩
      dsimp only [k, epdWeight, g']
      simp only [hc_all, ↓reduceIte]
      have hcr_le : (c + r) ^ (-3 / 2 : ℝ) ≤ c ^ (-3 / 2 : ℝ) :=
        rpow_anti_of_nonpos hc_all.1 (by linarith [hr.1]) (by norm_num)
      have hc_comb : c ^ (1 / 2 - 1 / p_star) * c ^ (-3 / 2 : ℝ) = c ^ (-1 - 1 / p_star) := by
        rw [← Real.rpow_add hc_all.1]
        exact congrArg (Real.rpow c) (by ring)
      have h4 : 4 ≤ 4 - Real.log c := by
        have := Real.log_nonpos hc_all.1.le hc_all.2.le; linarith
      have hdiv : α / (4 - Real.log c) ≤ 1 / (2 * p_star) := by
        calc α / (4 - Real.log c)
            ≤ (2 / p_star) / 4 := div_le_div₀ (div_nonneg (by norm_num) h.hp_pos.le)
              h.hα_le (by norm_num) h4
          _ = 1 / (2 * p_star) := by ring
      have hfactor : 1 ≤ 2 * p_star * (1 / p_star - α / (4 - Real.log c)) := by
        have h1 : 2 * p_star * (1 / p_star - 1 / (2 * p_star)) = 1 := by
          field_simp [h.hp_pos.ne']; ring
        have hp_nn : 0 ≤ 2 * p_star := by linarith [h.hp_pos]
        nlinarith
      have hbase_nn : 0 ≤ c ^ (-1 - 1 / p_star) * (4 - Real.log c) ^ (-α) :=
        mul_nonneg (Real.rpow_nonneg hc_all.1.le _) (Real.rpow_nonneg (by linarith) _)
      calc c ^ (1 / 2 - 1 / p_star) * (4 - Real.log c) ^ (-α) * (c + r) ^ (-3 / 2 : ℝ)
          ≤ c ^ (1 / 2 - 1 / p_star) * (4 - Real.log c) ^ (-α) * c ^ (-3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hcr_le
              (mul_nonneg (Real.rpow_nonneg hc_all.1.le _) (Real.rpow_nonneg (by linarith) _))
        _ = (c ^ (1 / 2 - 1 / p_star) * c ^ (-3 / 2 : ℝ)) * (4 - Real.log c) ^ (-α) := by ring
        _ = 1 * (c ^ (-1 - 1 / p_star) * (4 - Real.log c) ^ (-α)) := by rw [hc_comb, one_mul]
        _ ≤ (2 * p_star * (1 / p_star - α / (4 - Real.log c))) *
              (c ^ (-1 - 1 / p_star) * (4 - Real.log c) ^ (-α)) :=
            mul_le_mul_of_nonneg_right hfactor hbase_nn
        _ = 2 * p_star * (c ^ (-1 - 1 / p_star) * (4 - Real.log c) ^ (-α) *
              (1 / p_star - α / (4 - Real.log c))) := by ring
    refine hle2.trans ?_
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local r 1),
      ← intervalIntegral.integral_of_le hr.2.le]
    have hftc : (∫ c in r..1, g' c) = G 1 - G r := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G) (f' := g')
        (fun c hc => ?_) (hg'_cont.intervalIntegrable_of_Icc hr.2.le)
      rw [Set.uIcc_of_le hr.2.le] at hc
      exact hg'_deriv c hc
    rw [hftc]
    dsimp only [G]
    rw [epdEnv_of_mem_Ioc p_star α ⟨hr.1, hr.2.le⟩]
    have hG1_neg : -2 * p_star * ((1 : ℝ) ^ (-1 / p_star) * (4 - Real.log 1) ^ (-α)) ≤ 0 := by
      rw [Real.one_rpow, Real.log_one, sub_zero, one_mul]
      have h4p : 0 ≤ (4 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
      nlinarith [h.hp_pos, h4p]
    linarith
  have hsum : (∫ c in Set.Ioo (0 : ℝ) 1, k c) ≤ (1 + 2 * p_star) * epdEnv p_star α r := by
    rw [hsplit]
    linarith [hpart1, hpart2]
  refine hstep1.trans ?_
  calc (3 + u + v) ^ (-1 / 2 : ℝ) * ∫ c in Set.Ioo (0 : ℝ) 1, k c
      ≤ (3 + u + v) ^ (-1 / 2 : ℝ) * ((1 + 2 * p_star) * epdEnv p_star α r) :=
        mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hU_pos.le _)
    _ = (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v) := by
        dsimp [r]; ring

/-- Horizon lower bound on `epdInt (epdWeight p_star α) (-1/2) (-5/2) u v` across
`(-1, +∞)_u × (-1, 0)_v`: bounded below by
`(√3 / 96) * (3 + u + v)^{-1/2} * ((-v)⁻¹ * epdEnv p_star α (-v))`. -/
lemma epdInt_v2_ge {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (Real.sqrt 3 / 96) * (3 + u + v) ^ (-1 / 2 : ℝ) * ((-v)⁻¹ * epdEnv p_star α (-v)) ≤
      epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) u v := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  let r : ℝ := -v
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [r]; linarith [hv.2], by dsimp [r]; linarith [hv.1]⟩
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  let f : ℝ → ℝ := fun c =>
    epdWeight p_star α c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c - v) ^ (-5 / 2 : ℝ)
  have hf_int : IntegrableOn f (Set.Ioo 0 1) volume := by
    let CU := (2 : ℝ) ^ (-1 / 2 : ℝ)
    let CV := r ^ (-5 / 2 : ℝ)
    refine (integrable_const (CU * CV)).mono'
      ((((measurable_epdWeight p_star α).mul
        ((measurable_const.add measurable_id).pow_const (-1 / 2 : ℝ))).mul
        ((measurable_id.sub measurable_const).pow_const (-5 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    dsimp only [f]
    have hUc_pos : 0 < 3 + u + c := by linarith [hc.1]
    have hVc_pos : 0 < c - v := by linarith [hc.1, hv.2]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c) (Real.rpow_nonneg hUc_pos.le _))
        (Real.rpow_nonneg hVc_pos.le _))]
    have hw1 := epdWeight_le_one h c
    have h2 : (3 + u + c) ^ (-1 / 2 : ℝ) ≤ CU :=
      rpow_anti_of_nonpos (by norm_num) (by linarith [hc.1]) (by norm_num)
    have h3 : (c - v) ^ (-5 / 2 : ℝ) ≤ CV :=
      rpow_anti_of_nonpos hr.1 (by dsimp [r]; linarith [hc.1]) (by norm_num)
    calc epdWeight p_star α c * (3 + u + c) ^ (-1 / 2 : ℝ) * (c - v) ^ (-5 / 2 : ℝ)
        ≤ 1 * CU * CV := mul_le_mul (mul_le_mul hw1 h2 (Real.rpow_nonneg hUc_pos.le _) zero_le_one)
          h3 (Real.rpow_nonneg hVc_pos.le _)
          (mul_nonneg zero_le_one (Real.rpow_nonneg (by norm_num) _))
      _ = CU * CV := by ring
  let S_sub : Set ℝ := Set.Ioo (r / 2) r
  have hS_sub : S_sub ⊆ Set.Ioo 0 1 := fun c hc =>
    ⟨lt_trans (half_pos hr.1) hc.1, lt_trans hc.2 hr.2⟩
  have hsub_le : (∫ c in S_sub, f c) ≤ epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) u v := by
    refine setIntegral_mono_set hf_int ?_ hS_sub.eventuallyLE
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with c hc
    exact mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c)
      (Real.rpow_nonneg (by linarith [hc.1]) _))
      (Real.rpow_nonneg (by linarith [hc.1, hv.2]) _)
  let C_low : ℝ :=
    ((2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (1 / 2 - 1 / p_star) *
      ((2 : ℝ)⁻¹ * (4 - Real.log r) ^ (-α))) *
      ((Real.sqrt 3 / 3) * (3 + u + v) ^ (-1 / 2 : ℝ)) *
      ((2 : ℝ) ^ (-5 / 2 : ℝ) * r ^ (-5 / 2 : ℝ))
  have hconst_le : (∫ _c in S_sub, C_low) ≤ ∫ c in S_sub, f c := by
    have : IsFiniteMeasure (volume.restrict S_sub) :=
      ⟨lt_of_le_of_lt ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
        (isCompact_Icc : IsCompact (Set.Icc (r / 2) r)).measure_lt_top⟩
    refine setIntegral_mono_on (integrable_const C_low) (hf_int.mono_set hS_sub)
      isOpen_Ioo.measurableSet fun c hc => ?_
    have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := hS_sub hc
    dsimp only [C_low, f, epdWeight]
    simp only [hc01, ↓reduceIte]
    have hw_c1 : (2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (1 / 2 - 1 / p_star) ≤
        c ^ (1 / 2 - 1 / p_star) := by
      have h1 : (r / 2) ^ (1 / 2 - 1 / p_star) ≤ c ^ (1 / 2 - 1 / p_star) :=
        Real.rpow_le_rpow (half_pos hr.1).le hc.1.le h.hγ_nn
      rw [Real.div_rpow hr.1.le (by norm_num), div_eq_inv_mul,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h1
      have h2_le : (2 : ℝ) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 - 1 / p_star)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h.hγ_lt])
      exact (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hr.1.le _)).trans h1
    have hw_c2 : (2 : ℝ)⁻¹ * (4 - Real.log r) ^ (-α) ≤ (4 - Real.log c) ^ (-α) := by
      have hlog_r : Real.log r ≤ 0 := Real.log_nonpos hr.1.le hr.2.le
      have hlog_c : Real.log (r / 2) ≤ Real.log c := Real.log_le_log (half_pos hr.1) hc.1.le
      have hlog2_lt : Real.log 2 < 4 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h4c_pos : 0 < 4 - Real.log c := by
        have := Real.log_nonpos hc01.1.le hc01.2.le; linarith
      have h4r_pos : 0 < 4 - Real.log r := by linarith
      have h4c_le : 4 - Real.log c ≤ 2 * (4 - Real.log r) := by
        rw [Real.log_div hr.1.ne' (by norm_num)] at hlog_c
        linarith
      have hpow_le : (4 - Real.log c) ^ α ≤ (2 * (4 - Real.log r)) ^ α :=
        Real.rpow_le_rpow h4c_pos.le h4c_le h.hα_nn
      rw [Real.mul_rpow (by norm_num) h4r_pos.le] at hpow_le
      have h2α_le : (2 : ℝ) ^ α ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h.hα_le1
      have hpow_le2 : (4 - Real.log c) ^ α ≤ 2 * (4 - Real.log r) ^ α :=
        hpow_le.trans (mul_le_mul_of_nonneg_right h2α_le (Real.rpow_nonneg h4r_pos.le _))
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos h4c_pos α) hpow_le2
      rwa [mul_inv, ← Real.rpow_neg h4r_pos.le, ← Real.rpow_neg h4c_pos.le] at hinv
    have hw_low : (2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (1 / 2 - 1 / p_star) *
        ((2 : ℝ)⁻¹ * (4 - Real.log r) ^ (-α)) ≤
        c ^ (1 / 2 - 1 / p_star) * (4 - Real.log c) ^ (-α) :=
      mul_le_mul hw_c1 hw_c2
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith [Real.log_nonpos hr.1.le hr.2.le]) _))
        (Real.rpow_nonneg hc01.1.le _)
    have hUc_pos : 0 < 3 + u + c := by linarith [hc01.1]
    have hU_ge : (Real.sqrt 3 / 3) * (3 + u + v) ^ (-1 / 2 : ℝ) ≤ (3 + u + c) ^ (-1 / 2 : ℝ) := by
      have h3U : 3 + u + c ≤ 3 * (3 + u + v) := by linarith [hc01.2, hu, hv.1]
      have hinv : (3 * (3 + u + v)) ^ (-1 / 2 : ℝ) ≤ (3 + u + c) ^ (-1 / 2 : ℝ) :=
        rpow_anti_of_nonpos hUc_pos h3U (by norm_num)
      rw [Real.mul_rpow (by norm_num) hU_pos.le] at hinv
      have h3_eq : (3 : ℝ) ^ (-1 / 2 : ℝ) = Real.sqrt 3 / 3 := by
        have : (-1 / 2 : ℝ) = -(1 / 2 : ℝ) := by ring
        rw [this, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [hne]; linarith
      rwa [h3_eq] at hinv
    have hVc_pos : 0 < c - v := by linarith [hc01.1, hv.2]
    have hV_ge : (2 : ℝ) ^ (-5 / 2 : ℝ) * r ^ (-5 / 2 : ℝ) ≤ (c - v) ^ (-5 / 2 : ℝ) := by
      have h2r : c - v ≤ 2 * r := by dsimp [r] at hc ⊢; linarith [hc.2]
      have hinv : (2 * r) ^ (-5 / 2 : ℝ) ≤ (c - v) ^ (-5 / 2 : ℝ) :=
        rpow_anti_of_nonpos hVc_pos h2r (by norm_num)
      rwa [Real.mul_rpow (by norm_num) hr.1.le] at hinv
    exact mul_le_mul (mul_le_mul hw_low hU_ge
      (mul_nonneg (by positivity) (Real.rpow_nonneg hU_pos.le _))
      (mul_nonneg (Real.rpow_nonneg hc01.1.le _)
        (Real.rpow_nonneg (by linarith [Real.log_nonpos hc01.1.le hc01.2.le]) _)))
      hV_ge (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hr.1.le _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hc01.1.le _)
        (Real.rpow_nonneg (by linarith [Real.log_nonpos hc01.1.le hc01.2.le]) _))
        (Real.rpow_nonneg hUc_pos.le _))
  refine le_trans ?_ (hconst_le.trans hsub_le)
  rw [setIntegral_const, Measure.real, Real.volume_Ioo]
  have hr_sub : r - r / 2 = r / 2 := by ring
  rw [hr_sub, ENNReal.toReal_ofReal (half_pos hr.1).le, smul_eq_mul]
  dsimp only [C_low]
  rw [show epdEnv p_star α (-v) = epdEnv p_star α r from rfl,
    epdEnv_of_mem_Ioc p_star α ⟨hr.1, hr.2.le⟩,
    show (-v)⁻¹ = r⁻¹ from rfl]
  have h2_comb : (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (-5 / 2 : ℝ) = 1 / 8 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : (-1 / 2 : ℝ) + (-5 / 2) = -((3 : ℕ) : ℝ) := by push_cast; norm_num
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hr_comb : r * (r ^ (1 / 2 - 1 / p_star) * r ^ (-5 / 2 : ℝ)) =
      r⁻¹ * r ^ (-1 / p_star) := by
    have h1 : (1 / 2 - 1 / p_star : ℝ) + (-5 / 2) = -1 + (-1 + (-1 / p_star)) := by ring
    rw [← Real.rpow_add hr.1, h1, Real.rpow_add hr.1, Real.rpow_add hr.1,
      Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul]
  have halg : (r / 2) *
      (((2 : ℝ) ^ (-1 / 2 : ℝ) * r ^ (1 / 2 - 1 / p_star) *
        ((2 : ℝ)⁻¹ * (4 - Real.log r) ^ (-α))) *
      ((Real.sqrt 3 / 3) * (3 + u + v) ^ (-1 / 2 : ℝ)) *
      ((2 : ℝ) ^ (-5 / 2 : ℝ) * r ^ (-5 / 2 : ℝ))) =
      ((1 / 12 : ℝ) * ((2 : ℝ) ^ (-1 / 2 : ℝ) * (2 : ℝ) ^ (-5 / 2 : ℝ)) * Real.sqrt 3) *
      (3 + u + v) ^ (-1 / 2 : ℝ) *
      ((r * (r ^ (1 / 2 - 1 / p_star) * r ^ (-5 / 2 : ℝ))) * (4 - Real.log r) ^ (-α)) := by
    ring
  rw [halg, h2_comb, hr_comb]
  exact le_of_eq (by ring)


/-! ## Section 3: Colliding-Wave Shear `psiEpd`, Lapse Exponent `etaEpd`, and Curvature Tail -/

/-- Horizon lower-bound density
`R_low(V) = (-V)^{-1 - 1/p_*} (4 - log(-V / (V_max + 1)))^{-α}` on `V ∈ (-V_max, 0)`. -/
def epdRlow (p_star α V_max V : ℝ) : ℝ :=
  if V < 0 then
    (-V) ^ (-1 - 1 / p_star) * (4 - Real.log (-V / (V_max + 1))) ^ (-α)
  else 0

lemma epdRlow_nonneg {p_star α V_max : ℝ} (hV_max : 0 < V_max) (V : ℝ)
    (hV_gt : -V_max ≤ V ∨ 0 ≤ V) :
    0 ≤ epdRlow p_star α V_max V := by
  unfold epdRlow
  split_ifs with hV
  · rcases hV_gt with hgt | hge
    · have hratio_pos : 0 < -V / (V_max + 1) := div_pos (by linarith) (by linarith)
      have hratio_le : -V / (V_max + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hlog : Real.log (-V / (V_max + 1)) ≤ 0 := Real.log_nonpos hratio_pos.le hratio_le
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    · linarith
  · exact le_rfl

/-- Version of `epdRlow` clamped to `(-V_max, 0)` so it is globally non-negative for all `V : ℝ`. -/
def epdRlowClamped (p_star α V_max V : ℝ) : ℝ :=
  if V ∈ Set.Ioo (-V_max) 0 then
    (-V) ^ (-1 - 1 / p_star) * (4 - Real.log (-V / (V_max + 1))) ^ (-α)
  else 0

lemma epdRlowClamped_nonneg (p_star α : ℝ) {V_max : ℝ} (hV_max : 0 < V_max) (V : ℝ) :
    0 ≤ epdRlowClamped p_star α V_max V := by
  unfold epdRlowClamped
  split_ifs with hV
  · have hratio_pos : 0 < -V / (V_max + 1) := div_pos (by linarith [hV.2]) (by linarith)
    have hratio_le : -V / (V_max + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [hV.1]
    have hlog : Real.log (-V / (V_max + 1)) ≤ 0 := Real.log_nonpos hratio_pos.le hratio_le
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hV.2]) _) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

lemma continuousOn_epdRlowClamped (p_star α : ℝ) {V_max : ℝ} (hV_max : 0 < V_max) :
    ContinuousOn (epdRlowClamped p_star α V_max) (Set.Ioo (-V_max) 0) := by
  intro V hV
  have hnv_ne : -V ≠ 0 := by linarith [hV.2]
  have hratio_pos : 0 < -V / (V_max + 1) := div_pos (by linarith [hV.2]) (by linarith)
  have hratio_le : -V / (V_max + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [hV.1]
  have h4_ne : 4 - Real.log (-V / (V_max + 1)) ≠ 0 := by
    have := Real.log_nonpos hratio_pos.le hratio_le; linarith
  have hc1 : ContinuousAt (fun s : ℝ => (-s) ^ (-1 - 1 / p_star)) V :=
    ContinuousAt.comp (g := fun y : ℝ => y ^ (-1 - 1 / p_star))
      (Real.continuousAt_rpow_const _ _ (Or.inl hnv_ne))
      (continuous_neg.continuousAt (x := V))
  have hc_log : ContinuousAt (fun s : ℝ => 4 - Real.log (-s / (V_max + 1))) V :=
    (continuous_const.continuousAt (x := V)).sub
      (ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hratio_pos.ne')
        ((continuous_neg.div_const (V_max + 1)).continuousAt (x := V)))
  have hc2 : ContinuousAt (fun s : ℝ => (4 - Real.log (-s / (V_max + 1))) ^ (-α)) V :=
    ContinuousAt.comp (g := fun y : ℝ => y ^ (-α))
      (Real.continuousAt_rpow_const _ _ (Or.inl h4_ne)) hc_log
  have hev : epdRlowClamped p_star α V_max =ᶠ[𝓝 V]
      fun s : ℝ => (-s) ^ (-1 - 1 / p_star) * (4 - Real.log (-s / (V_max + 1))) ^ (-α) := by
    filter_upwards [isOpen_Ioo.mem_nhds hV] with s hs
    simp [epdRlowClamped, hs]
  exact ((hc1.mul hc2).congr hev.symm).continuousWithinAt

/-- Bi-Lipschitz comparison from `(-v)⁻¹ * epdEnv p_star α (-v)` down to
`epdRlowClamped p_star α V_max V` when `m_0 * (-v) ≤ -V ≤ M_0 * (-v)`. -/
lemma epdRlowClamped_le_inv_mul_epdEnv {p_star α V_max m_0 M_0 v V : ℝ}
    (h : ValidEpdParams p_star α) (hV_max : 0 < V_max) (hm_0 : 0 < m_0) (_hM_0 : 0 < M_0)
    (hv : v ∈ Set.Ioo (-1 : ℝ) 0) (hV : V ∈ Set.Ioo (-V_max) 0)
    (hlow : m_0 * (-v) ≤ -V) (hhigh : -V ≤ M_0 * (-v)) :
    let K₀ : ℝ := max 1 (M_0 / (V_max + 1))
    (m_0 ^ (1 + 1 / p_star) * (1 + Real.log K₀ / 4) ^ (-α)) *
      epdRlowClamped p_star α V_max V ≤ (-v)⁻¹ * epdEnv p_star α (-v) := by
  intro K₀
  have hnv : -v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hnV_pos : 0 < -V := by linarith [hV.2]
  unfold epdRlowClamped
  simp only [hV, ↓reduceIte, epdEnv_of_mem_Ioc p_star α ⟨hnv.1, hnv.2.le⟩]
  have hrhs_eq : (-v)⁻¹ * ((-v) ^ (-1 / p_star) * (4 - Real.log (-v)) ^ (-α)) =
      (-v) ^ (-1 - 1 / p_star) * (4 - Real.log (-v)) ^ (-α) := by
    rw [← mul_assoc, ← Real.rpow_neg_one (-v), ← Real.rpow_add hnv.1]
    exact congrArg (· * (4 - Real.log (-v)) ^ (-α)) (congrArg (Real.rpow (-v)) (by ring))
  rw [hrhs_eq]
  -- 1. Power factor: m_0^(1 + 1/p_star) * (-V)^(-1 - 1/p_star) ≤ (-v)^(-1 - 1/p_star)
  have hpow_cmp : m_0 ^ (1 + 1 / p_star) * (-V) ^ (-1 - 1 / p_star) ≤
      (-v) ^ (-1 - 1 / p_star) := by
    have hv_le : -v ≤ (-V) / m_0 := (le_div_iff₀ hm_0).mpr (by linarith)
    have h1 := rpow_anti_of_nonpos hnv.1 hv_le (by linarith [one_div_pos.mpr h.hp_pos])
      (b := -1 - 1 / p_star)
    rw [Real.div_rpow hnV_pos.le hm_0.le, div_eq_inv_mul, ← Real.rpow_neg hm_0.le] at h1
    have hexp : -(-1 - 1 / p_star) = 1 + 1 / p_star := by ring
    rwa [hexp] at h1
  -- 2. Log factor
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge1
  have hlogK_nn : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀_ge1
  have hratio_pos : 0 < -V / (V_max + 1) := div_pos hnV_pos (by linarith)
  have hratio_le1 : -V / (V_max + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [hV.1]
  have hLV_ge4 : 4 ≤ 4 - Real.log (-V / (V_max + 1)) := by
    have := Real.log_nonpos hratio_pos.le hratio_le1; linarith
  have hLv_pos : 0 < 4 - Real.log (-v) := by
    have := Real.log_nonpos hnv.1.le hnv.2.le; linarith
  have hratio_v : (-V / (V_max + 1)) / K₀ ≤ -v := by
    rw [div_le_iff₀ hK₀_pos]
    have h1 : -V / (V_max + 1) ≤ (M_0 / (V_max + 1)) * (-v) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hhigh (by linarith)
    exact h1.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 (M_0 / (V_max + 1))) hnv.1.le).trans (le_of_eq (mul_comm _ _)))
  have hLv_le : 4 - Real.log (-v) ≤
      (1 + Real.log K₀ / 4) * (4 - Real.log (-V / (V_max + 1))) := by
    have hlog_cmp := Real.log_le_log (div_pos hratio_pos hK₀_pos) hratio_v
    rw [Real.log_div hratio_pos.ne' hK₀_pos.ne'] at hlog_cmp
    nlinarith [hlog_cmp, hLV_ge4, hlogK_nn]
  have hlog_cmp2 : (1 + Real.log K₀ / 4) ^ (-α) *
      (4 - Real.log (-V / (V_max + 1))) ^ (-α) ≤ (4 - Real.log (-v)) ^ (-α) := by
    have h1 := rpow_anti_of_nonpos hLv_pos hLv_le (neg_nonpos.mpr h.hα_nn)
    rwa [Real.mul_rpow (by positivity) (by linarith)] at h1
  calc (m_0 ^ (1 + 1 / p_star) * (1 + Real.log K₀ / 4) ^ (-α)) *
        ((-V) ^ (-1 - 1 / p_star) * (4 - Real.log (-V / (V_max + 1))) ^ (-α))
      = (m_0 ^ (1 + 1 / p_star) * (-V) ^ (-1 - 1 / p_star)) *
        ((1 + Real.log K₀ / 4) ^ (-α) * (4 - Real.log (-V / (V_max + 1))) ^ (-α)) := by ring
    _ ≤ (-v) ^ (-1 - 1 / p_star) * (4 - Real.log (-v)) ^ (-α) :=
      mul_le_mul hpow_cmp hlog_cmp2
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hnv.1.le _)

/-- Non-`L^p(0, δ)` blow-up of `σ ↦ ∫_{V ∈ (-δ, -σ)} epdRlowClamped p_star α V_max V` whenever
`(α = 0 ∧ p_star ≤ p)` or `p_star < p`. -/
lemma not_memLp_integral_epdRlowClamped {p_star α V_max p δ : ℝ}
    (h : ValidEpdParams p_star α) (hV_max : 0 < V_max)
    (hp_cond : (α = 0 ∧ p_star ≤ p) ∨ p_star < p)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (min 1 V_max)) :
    ¬ MemLp (fun σ : ℝ => ∫ V in Set.Ioo (-δ) (-σ), epdRlowClamped p_star α V_max V)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) := by
  have hδ_lt1 : δ < 1 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδ_ltV : δ < V_max := lt_of_lt_of_le hδ.2 (min_le_right _ _)
  have hp1 : 1 ≤ p := by
    rcases hp_cond with ⟨_, hle⟩ | hlt
    · linarith [h.hp_ge2]
    · linarith [h.hp_ge2]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  -- Unified power-law lower bound c_r * (-V)^(q - 1) ≤ epdRlowClamped on V ∈ (-δ, 0)
  have hexists_q : ∃ (q c_r : ℝ), q < 0 ∧ q * p ≤ -1 ∧ 0 < c_r ∧
      ∀ V ∈ Set.Ioo (-δ) 0, c_r * (-V) ^ (q - 1) ≤ epdRlowClamped p_star α V_max V := by
    rcases hp_cond with ⟨rfl, hle⟩ | hlt
    · refine ⟨-1 / p_star, 1, ?_, ?_, zero_lt_one, ?_⟩
      · have hpos1 : 0 < 1 / p_star := one_div_pos.mpr h.hp_pos
        linarith [show (-1 / p_star : ℝ) = -(1 / p_star) by ring]
      · have h1 : 1 ≤ p / p_star := (one_le_div h.hp_pos).mpr hle
        linarith [show (-1 / p_star) * p = -(p / p_star) by ring]
      · intro V hV
        have hV_all : V ∈ Set.Ioo (-V_max) 0 := ⟨lt_trans (neg_lt_neg hδ_ltV) hV.1, hV.2⟩
        unfold epdRlowClamped
        simp only [hV_all, ↓reduceIte, neg_zero, Real.rpow_zero, mul_one, one_mul]
        exact le_of_eq (congrArg (Real.rpow (-V)) (by ring))
    · let q : ℝ := -(1 / p_star + 1 / p) / 2
      let ε : ℝ := (1 / p_star - 1 / p) / 2
      have hε_pos : 0 < ε := by
        have : 1 / p < 1 / p_star := one_div_lt_one_div_of_lt h.hp_pos hlt
        dsimp [ε]; linarith
      have hq_neg : q < 0 := by
        dsimp [q]
        have h1 := one_div_pos.mpr h.hp_pos
        have h2 := one_div_pos.mpr hp_pos
        linarith
      have hqp_le : q * p ≤ -1 := by
        have h1 : q * p = -1 - ε * p := by
          dsimp [q, ε]; field_simp [hp_pos.ne']; ring
        have h2 : 0 < ε * p := mul_pos hε_pos hp_pos
        linarith
      by_cases hα0 : α = 0
      · refine ⟨q, 1, hq_neg, hqp_le, zero_lt_one, fun V hV => ?_⟩
        have hV_all : V ∈ Set.Ioo (-V_max) 0 := ⟨lt_trans (neg_lt_neg hδ_ltV) hV.1, hV.2⟩
        have hnV0 : 0 < -V := by linarith [hV.2]
        have hnV1 : -V ≤ 1 := by linarith [hV.1, hδ_lt1]
        unfold epdRlowClamped
        simp only [hV_all, ↓reduceIte, hα0, neg_zero, Real.rpow_zero, mul_one, one_mul]
        have hexp : q - 1 ≥ -1 - 1 / p_star := by dsimp [q, ε] at hε_pos ⊢; linarith
        exact Real.rpow_le_rpow_of_exponent_ge hnV0 hnV1 hexp
      · have hα_pos : 0 < α := lt_of_le_of_ne h.hα_nn (Ne.symm hα0)
        let c_r : ℝ := (V_max + 1) ^ (-ε) * (4 + α / ε) ^ (-α)
        have hc_r_pos : 0 < c_r :=
          mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by positivity) _)
        refine ⟨q, c_r, hq_neg, hqp_le, hc_r_pos, fun V hV => ?_⟩
        have hV_all : V ∈ Set.Ioo (-V_max) 0 := ⟨lt_trans (neg_lt_neg hδ_ltV) hV.1, hV.2⟩
        have hnV0 : 0 < -V := by linarith [hV.2]
        unfold epdRlowClamped
        simp only [hV_all, ↓reduceIte]
        let t : ℝ := -V / (V_max + 1)
        have ht_pos : 0 < t := div_pos hnV0 (by linarith)
        have ht_lt1 : t < 1 := by
          dsimp [t]; rw [div_lt_one (by linarith)]; linarith [hV_all.1]
        let y : ℝ := -Real.log t
        have hy_pos : 0 < y := neg_pos.mpr (Real.log_neg ht_pos ht_lt1)
        have hexp_t : t ^ (-ε / α) = Real.exp ((ε / α) * y) := by
          dsimp [y]
          rw [Real.rpow_def_of_pos ht_pos]
          exact congrArg Real.exp (by ring)
        have hlin_exp : 4 + y ≤ (4 + α / ε) * t ^ (-ε / α) := by
          rw [hexp_t]
          have h1 := Real.add_one_le_exp ((ε / α) * y)
          have h2 : (4 + α / ε) * ((ε / α) * y + 1) =
              4 + y + α / ε + (4 * (ε / α)) * y := by
            have h3 : (α / ε) * ((ε / α) * y) = y := by
              field_simp [hα_pos.ne', hε_pos.ne']
            linarith
          have hpos_extra : 0 ≤ α / ε + (4 * (ε / α)) * y := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 + α / ε)
          linarith
        have hpow_α : (4 + α / ε) ^ (-α) * (4 - Real.log t) ^ α ≤ t ^ (-ε) := by
          have hdiv_le : (4 + y) / (4 + α / ε) ≤ t ^ (-ε / α) :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          have hrp := Real.rpow_le_rpow (by positivity) hdiv_le hα_pos.le
          rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul,
            ← Real.rpow_neg (by positivity), ← Real.rpow_mul ht_pos.le] at hrp
          have he1 : -ε / α * α = -ε := by field_simp [hα_pos.ne']
          have hy_eq : 4 + y = 4 - Real.log t := by dsimp [y]; ring
          rwa [he1, hy_eq] at hrp
        have hlog_pos : 0 < 4 - Real.log t := by dsimp [y] at hy_pos; linarith
        have ht_bound : (4 + α / ε) ^ (-α) ≤ t ^ (-ε) * (4 - Real.log t) ^ (-α) := by
          have hmul := mul_le_mul_of_nonneg_right hpow_α (Real.rpow_nonneg hlog_pos.le (-α))
          rwa [mul_assoc, ← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
        have hnV_eq : -V = (V_max + 1) * t := by
          dsimp [t]; field_simp [(show V_max + 1 ≠ 0 by linarith)]
        have hsplit_V : (-V) ^ (-1 - 1 / p_star) =
            (-V) ^ (q - 1) * ((V_max + 1) ^ (-ε) * t ^ (-ε)) := by
          have hexp : -1 - 1 / p_star = (q - 1) + (-ε) := by dsimp [q, ε]; ring
          rw [hexp, Real.rpow_add hnV0]
          congr 1
          conv_lhs => rw [hnV_eq]
          exact Real.mul_rpow (by linarith) ht_pos.le
        rw [hsplit_V]
        change c_r * (-V) ^ (q - 1) ≤
          (-V) ^ (q - 1) * ((V_max + 1) ^ (-ε) * t ^ (-ε)) * (4 - Real.log t) ^ (-α)
        calc c_r * (-V) ^ (q - 1)
            = (-V) ^ (q - 1) * (V_max + 1) ^ (-ε) * (4 + α / ε) ^ (-α) := by
                dsimp [c_r]; ring
          _ ≤ (-V) ^ (q - 1) * (V_max + 1) ^ (-ε) * (t ^ (-ε) * (4 - Real.log t) ^ (-α)) :=
              mul_le_mul_of_nonneg_left ht_bound
                (mul_nonneg (Real.rpow_nonneg hnV0.le _) (Real.rpow_nonneg (by linarith) _))
          _ = (-V) ^ (q - 1) * ((V_max + 1) ^ (-ε) * t ^ (-ε)) * (4 - Real.log t) ^ (-α) := by
              ring
  obtain ⟨q, c_r, hq_neg, hqp_le, hc_r_pos, hV_bound⟩ := hexists_q
  intro hLp
  have hnq_pos : 0 < -q := neg_pos.mpr hq_neg
  have hint_lower : ∀ σ ∈ Set.Ioo (0 : ℝ) δ,
      (c_r / (-q)) * (σ ^ q - δ ^ q) ≤
        ∫ V in Set.Ioo (-δ) (-σ), epdRlowClamped p_star α V_max V := by
    intro σ hσ
    have hlt : -δ < -σ := by linarith [hσ.2]
    have hsub_V : Set.Icc (-δ) (-σ) ⊆ Set.Ioo (-V_max) 0 := fun V hV =>
      ⟨lt_of_lt_of_le (neg_lt_neg hδ_ltV) hV.1, lt_of_le_of_lt hV.2 (neg_lt_zero.mpr hσ.1)⟩
    have hR_int : IntegrableOn (epdRlowClamped p_star α V_max) (Set.Ioo (-δ) (-σ)) volume :=
      ((continuousOn_epdRlowClamped p_star α hV_max).mono hsub_V).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hlow_cont : ContinuousOn (fun V : ℝ => c_r * (-V) ^ (q - 1)) (Set.Icc (-δ) (-σ)) := by
      intro V hV
      have hnV_ne : -V ≠ 0 := by linarith [hV.2, hσ.1]
      exact ((continuous_const.continuousAt (x := V)).mul
        (ContinuousAt.comp (g := fun y : ℝ => y ^ (q - 1))
          (Real.continuousAt_rpow_const _ _ (Or.inl hnV_ne))
          (continuous_neg.continuousAt (x := V)))).continuousWithinAt
    have hmono : (∫ V in Set.Ioo (-δ) (-σ), c_r * (-V) ^ (q - 1)) ≤
        ∫ V in Set.Ioo (-δ) (-σ), epdRlowClamped p_star α V_max V :=
      setIntegral_mono_on (hlow_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
        hR_int isOpen_Ioo.measurableSet fun V hV =>
          hV_bound V ⟨hV.1, lt_trans hV.2 (neg_lt_zero.mpr hσ.1)⟩
    refine le_trans ?_ hmono
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local (-δ) (-σ)),
      ← intervalIntegral.integral_of_le hlt.le]
    let F_q : ℝ → ℝ := fun V => (c_r / (-q)) * (-V) ^ q
    have hftc : (∫ V in (-δ)..(-σ), c_r * (-V) ^ (q - 1)) = F_q (-σ) - F_q (-δ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F_q)
        (f' := fun V => c_r * (-V) ^ (q - 1)) (fun V hV => ?_)
        (hlow_cont.intervalIntegrable_of_Icc hlt.le)
      rw [Set.uIcc_of_le hlt.le] at hV
      have hnV_pos : 0 < -V := by linarith [hV.2, hσ.1]
      have hd := ((Real.hasDerivAt_rpow_const (p := q) (Or.inl hnV_pos.ne')).comp V
        (hasDerivAt_neg V)).const_mul (c_r / (-q))
      change HasDerivAt F_q ((c_r / (-q)) * (q * (-V) ^ (q - 1) * (-1))) V at hd
      refine hd.congr_deriv ?_
      field_simp [hq_neg.ne]
    rw [hftc]
    dsimp [F_q]
    rw [neg_neg, neg_neg]
    exact le_of_eq (by ring)
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) δ)) :=
    ⟨lt_of_le_of_lt ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) δ)).measure_lt_top⟩
  have hdom_Lp : MemLp
      (fun σ : ℝ => ((-q) / c_r) *
        (∫ V in Set.Ioo (-δ) (-σ), epdRlowClamped p_star α V_max V) + δ ^ q)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) :=
    (hLp.const_mul ((-q) / c_r)).add (memLp_const (δ ^ q))
  have hrpow_Lp : MemLp (fun σ : ℝ => σ ^ q)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ)) := by
    have hc_meas : ContinuousOn (fun σ : ℝ => σ ^ q) (Set.Ioo 0 δ) :=
      fun σ hσ => (Real.continuousAt_rpow_const σ q (Or.inl hσ.1.ne')).continuousWithinAt
    refine hdom_Lp.mono' (hc_meas.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with σ hσ
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hσ.1 q)]
    have hlow := hint_lower σ hσ
    have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg hnq_pos.le hc_r_pos.le)
    have hsimp : ((-q) / c_r) * ((c_r / (-q)) * (σ ^ q - δ ^ q)) = σ ^ q - δ ^ q := by
      field_simp [hq_neg.ne, hnq_pos.ne', hc_r_pos.ne']
    rw [hsimp] at hmul
    linarith
  exact not_memLp_rpow_Ioo_of_le hδ.1 hδ_lt1.le hp1 hqp_le hrpow_Lp

/-- Small explicit shear amplitude `a_0(p_*) = min(1/1000, 1/(8(1 + 2 p_*)²)) > 0`. -/
def aEpd (p_star : ℝ) : ℝ :=
  min (1 / 1000 : ℝ) (1 / (8 * (1 + 2 * p_star) ^ 2))

lemma aEpd_pos {p_star α : ℝ} (h : ValidEpdParams p_star α) : 0 < aEpd p_star := by
  unfold aEpd
  have hp := h.hp_pos
  exact lt_min (by norm_num) (by positivity)

lemma aEpd_le_thousandth (p_star : ℝ) : aEpd p_star ≤ 1 / 1000 :=
  min_le_left _ _

lemma aEpd_le_quad (p_star : ℝ) : aEpd p_star ≤ 1 / (8 * (1 + 2 * p_star) ^ 2) :=
  min_le_right _ _

/-- Shear wave profile `ψ(u, v) = a_0(p_*) J_{-1/2, -1/2}(u, v)` and its exact first and second
partial derivatives on `epdDomain2`. -/
def psiEpd (p_star α u v : ℝ) : ℝ :=
  aEpd p_star * epdInt (epdWeight p_star α) (-1 / 2) (-1 / 2) u v

def dpsiEpd_u (p_star α u v : ℝ) : ℝ :=
  -(aEpd p_star / 2) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v

def dpsiEpd_v (p_star α u v : ℝ) : ℝ :=
  (aEpd p_star / 2) * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v

def d2psiEpd_uu (p_star α u v : ℝ) : ℝ :=
  (3 * aEpd p_star / 4) * epdInt (epdWeight p_star α) (-5 / 2) (-1 / 2) u v

def d2psiEpd_uv (p_star α u v : ℝ) : ℝ :=
  -(aEpd p_star / 4) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v

def d2psiEpd_vv (p_star α u v : ℝ) : ℝ :=
  (3 * aEpd p_star / 4) * epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) u v

private lemma epdWeight_abs_le_one {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, |epdWeight p_star α c| ≤ 1 := fun c _hc => by
  rw [abs_of_nonneg (epdWeight_nonneg p_star α c)]
  exact epdWeight_le_one h c

lemma contDiffOn_psiEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => psiEpd p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-1 / 2) (-1 / 2))

lemma contDiffOn_dpsiEpd_u {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiEpd_u p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-3 / 2) (-1 / 2))

lemma contDiffOn_dpsiEpd_v {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiEpd_v p_star α p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-1 / 2) (-3 / 2))

lemma continuousOn_psiEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (fun p : ℝ × ℝ => psiEpd p_star α p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul
    (continuousOn_epdInt_half (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-1 / 2))

lemma continuousOn_dpsiEpd_u {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (fun p : ℝ × ℝ => dpsiEpd_u p_star α p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul
    (continuousOn_epdInt_half (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-3 / 2))

lemma continuousOn_d2psiEpd_uu {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (fun p : ℝ × ℝ => d2psiEpd_uu p_star α p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul
    (continuousOn_epdInt_half (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-5 / 2))

lemma hasDerivAt_psiEpd_u {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => psiEpd p_star α t v) (dpsiEpd_u p_star α u v) u := by
  have hd := (hasDerivAt_epdInt_u (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-1 / 2) (-1 / 2) hu hv).const_mul (aEpd p_star)
  change HasDerivAt (fun t => psiEpd p_star α t v) _ u at hd
  refine hd.congr_deriv ?_
  unfold dpsiEpd_u
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring

lemma hasDerivAt_psiEpd_v {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (psiEpd p_star α u) (dpsiEpd_v p_star α u v) v := by
  have hd := (hasDerivAt_epdInt_v (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-1 / 2) (-1 / 2) hu hv).const_mul (aEpd p_star)
  change HasDerivAt (psiEpd p_star α u) _ v at hd
  refine hd.congr_deriv ?_
  unfold dpsiEpd_v
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring

lemma hasDerivAt_dpsiEpd_uu {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiEpd_u p_star α t v) (d2psiEpd_uu p_star α u v) u := by
  have hd := (hasDerivAt_epdInt_u (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-3 / 2) (-1 / 2) hu hv).const_mul (-(aEpd p_star / 2))
  change HasDerivAt (fun t => dpsiEpd_u p_star α t v) _ u at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uu
  have : (-3 / 2 - 1 : ℝ) = -5 / 2 := by norm_num
  rw [this]; ring

lemma hasDerivAt_dpsiEpd_uv {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (dpsiEpd_u p_star α u) (d2psiEpd_uv p_star α u v) v := by
  have hd := (hasDerivAt_epdInt_v (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-3 / 2) (-1 / 2) hu hv).const_mul (-(aEpd p_star / 2))
  change HasDerivAt (dpsiEpd_u p_star α u) _ v at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uv
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring

lemma hasDerivAt_dpsiEpd_vu {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiEpd_v p_star α t v) (d2psiEpd_uv p_star α u v) u := by
  have hd := (hasDerivAt_epdInt_u (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-1 / 2) (-3 / 2) hu hv).const_mul (aEpd p_star / 2)
  change HasDerivAt (fun t => dpsiEpd_v p_star α t v) _ u at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_uv
  have : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
  rw [this]; ring

lemma hasDerivAt_dpsiEpd_vv {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (dpsiEpd_v p_star α u) (d2psiEpd_vv p_star α u v) v := by
  have hd := (hasDerivAt_epdInt_v (measurable_epdWeight p_star α) (epdWeight_abs_le_one h)
    (-1 / 2) (-3 / 2) hu hv).const_mul (aEpd p_star / 2)
  change HasDerivAt (dpsiEpd_v p_star α u) _ v at hd
  refine hd.congr_deriv ?_
  unfold d2psiEpd_vv
  have : (-3 / 2 - 1 : ℝ) = -5 / 2 := by norm_num
  rw [this]; ring

/-- Exact Euler–Poisson–Darboux wave equation for `psiEpd`:
`2 * (3 + u + v) * ∂_u ∂_v ψ + ∂_u ψ + ∂_v ψ = 0`. -/
lemma psiEpd_wave_eq {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u + v) * d2psiEpd_uv p_star α u v +
      dpsiEpd_u p_star α u v + dpsiEpd_v p_star α u v = 0 := by
  have hw := epdInt_wave_eq (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) hu hv
  unfold d2psiEpd_uv dpsiEpd_u dpsiEpd_v
  have : 2 * (3 + u + v) * (-(aEpd p_star / 4) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v) +
      -(aEpd p_star / 2) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v +
      aEpd p_star / 2 * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v =
      aEpd p_star * (2 * (3 + u + v) * (-(1 / 4 : ℝ) * epdInt (epdWeight p_star α) (-3 / 2) (-3 / 2) u v) +
        (-(1 / 2 : ℝ) * epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v) +
        ((1 / 2 : ℝ) * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v)) := by ring
  rw [this, hw, mul_zero]

lemma dpsiEpd_u_neg {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    dpsiEpd_u p_star α u v < 0 := by
  unfold dpsiEpd_u
  have ha := aEpd_pos h
  have hI := epdInt_pos h (-3 / 2) (-1 / 2) hu hv
  nlinarith

lemma dpsiEpd_v_pos {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    0 < dpsiEpd_v p_star α u v := by
  unfold dpsiEpd_v
  exact mul_pos (half_pos (aEpd_pos h)) (epdInt_pos h (-1 / 2) (-3 / 2) hu hv)

lemma dpsiEpd_u_abs_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    |dpsiEpd_u p_star α u v| ≤ aEpd p_star * (2 + u) ^ (-3 / 2 : ℝ) := by
  unfold dpsiEpd_u
  have ha := (aEpd_pos h).le
  have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-3 / 2) (-1 / 2) u v :=
    setIntegral_nonneg isOpen_Ioo.measurableSet fun c hc =>
      mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c)
        (Real.rpow_nonneg (by linarith [hc.1]) _))
        (Real.rpow_nonneg (by linarith [hc.1, hv.2]) _)
  have hI_le := epdInt_half_le h (by norm_num : (-3 / 2 : ℝ) ≤ 0) hu hv
  rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
  nlinarith

lemma d2psiEpd_uu_abs_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    |d2psiEpd_uu p_star α u v| ≤ (3 * aEpd p_star / 2) * (2 + u) ^ (-5 / 2 : ℝ) := by
  unfold d2psiEpd_uu
  have ha := (aEpd_pos h).le
  have hI_nn : 0 ≤ epdInt (epdWeight p_star α) (-5 / 2) (-1 / 2) u v :=
    setIntegral_nonneg isOpen_Ioo.measurableSet fun c hc =>
      mul_nonneg (mul_nonneg (epdWeight_nonneg _ _ c)
        (Real.rpow_nonneg (by linarith [hc.1]) _))
        (Real.rpow_nonneg (by linarith [hc.1, hv.2]) _)
  have hI_le := epdInt_half_le h (by norm_num : (-5 / 2 : ℝ) ≤ 0) hu hv
  rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hI_nn]
  nlinarith

lemma dpsiEpd_v_le {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    dpsiEpd_v p_star α u v ≤
      (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) *
        epdEnv p_star α (-v) := by
  unfold dpsiEpd_v
  have ha := half_pos (aEpd_pos h)
  have hI := epdInt_v1_le h hu hv
  calc (aEpd p_star / 2) * epdInt (epdWeight p_star α) (-1 / 2) (-3 / 2) u v
      ≤ (aEpd p_star / 2) * ((1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) * epdEnv p_star α (-v)) :=
        mul_le_mul_of_nonneg_left hI ha.le
    _ = (aEpd p_star / 2) * (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) *
        epdEnv p_star α (-v) := by ring

lemma d2psiEpd_vv_ge {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (aEpd p_star * Real.sqrt 3 / 128) * (3 + u + v) ^ (-1 / 2 : ℝ) *
        ((-v)⁻¹ * epdEnv p_star α (-v)) ≤
      d2psiEpd_vv p_star α u v := by
  unfold d2psiEpd_vv
  have ha : 0 ≤ 3 * aEpd p_star / 4 := by linarith [aEpd_pos h]
  have hI := epdInt_v2_ge h hu hv
  calc (aEpd p_star * Real.sqrt 3 / 128) * (3 + u + v) ^ (-1 / 2 : ℝ) *
          ((-v)⁻¹ * epdEnv p_star α (-v))
      = (3 * aEpd p_star / 4) *
          ((Real.sqrt 3 / 96) * (3 + u + v) ^ (-1 / 2 : ℝ) * ((-v)⁻¹ * epdEnv p_star α (-v))) := by
        ring
    _ ≤ (3 * aEpd p_star / 4) * epdInt (epdWeight p_star α) (-1 / 2) (-5 / 2) u v :=
        mul_le_mul_of_nonneg_left hI ha

/-- Global cubic-vs-linear domination on `(-1, +∞)_u × (-1, 0)_v`:
`2 * (3 + u + v) * (∂_v ψ(u, v))³ ≤ (1/2) * ∂_v² ψ(u, v)`. -/
lemma psiEpd_cubic_le_half_d2v {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    2 * (3 + u + v) * (dpsiEpd_v p_star α u v) ^ 3 ≤
      (1 / 2 : ℝ) * d2psiEpd_vv p_star α u v := by
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hr : -v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hdv_pos := dpsiEpd_v_pos h hu ⟨by linarith [hv.1], hv.2⟩
  have hdv_le := dpsiEpd_v_le h hu hv
  have hd2_ge := d2psiEpd_vv_ge h hu hv
  have hcub : (dpsiEpd_v p_star α u v) ^ 3 ≤
      ((aEpd p_star / 2) * (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) *
        epdEnv p_star α (-v)) ^ 3 :=
    pow_le_pow_left₀ hdv_pos.le hdv_le 3
  have hU_cub : (3 + u + v) * ((3 + u + v) ^ (-1 / 2 : ℝ)) ^ 3 =
      (3 + u + v) ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast ((3 + u + v) ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul hU_pos.le]
    conv_lhs => rw [show (3 + u + v) * (3 + u + v) ^ (-1 / 2 * ((3 : ℕ) : ℝ)) =
      (3 + u + v) ^ (1 : ℝ) * (3 + u + v) ^ (-1 / 2 * ((3 : ℕ) : ℝ)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hU_pos]
    exact congrArg (Real.rpow (3 + u + v)) (by push_cast; ring)
  have hE_cub : (epdEnv p_star α (-v)) ^ 3 ≤ (-v)⁻¹ * epdEnv p_star α (-v) := by
    have hsq := epdEnv_sq_le_inv h hr
    have hE_nn := epdEnv_nonneg p_star α (-v)
    calc (epdEnv p_star α (-v)) ^ 3
        = (epdEnv p_star α (-v)) ^ 2 * epdEnv p_star α (-v) := by ring
      _ ≤ (-v)⁻¹ * epdEnv p_star α (-v) := mul_le_mul_of_nonneg_right hsq hE_nn
  -- Coefficient bound: (a₀^3 / 4) * (1 + 2 p_star)^3 ≤ a₀ * √3 / 256
  have ha_pos := aEpd_pos h
  have ha_quad := aEpd_le_quad p_star
  have h12p_ge5 : 5 ≤ 1 + 2 * p_star := by linarith [h.hp_ge2]
  have hcoeff : (aEpd p_star ^ 3 / 4) * (1 + 2 * p_star) ^ 3 ≤
      aEpd p_star * Real.sqrt 3 / 256 := by
    have ha_sq : aEpd p_star ^ 2 * (1 + 2 * p_star) ^ 3 ≤ 1 / 320 := by
      have h1 : aEpd p_star ^ 2 ≤ (1 / (8 * (1 + 2 * p_star) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ ha_pos.le ha_quad 2
      have h2 : (1 / (8 * (1 + 2 * p_star) ^ 2)) ^ 2 * (1 + 2 * p_star) ^ 3 =
          1 / (64 * (1 + 2 * p_star)) := by
        field_simp [(show 1 + 2 * p_star ≠ 0 by linarith)]
        ring
      calc aEpd p_star ^ 2 * (1 + 2 * p_star) ^ 3
          ≤ (1 / (8 * (1 + 2 * p_star) ^ 2)) ^ 2 * (1 + 2 * p_star) ^ 3 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 / (64 * (1 + 2 * p_star)) := h2
        _ ≤ 1 / 320 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsq3_gt1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc (aEpd p_star ^ 3 / 4) * (1 + 2 * p_star) ^ 3
        = (aEpd p_star / 4) * (aEpd p_star ^ 2 * (1 + 2 * p_star) ^ 3) := by ring
      _ ≤ (aEpd p_star / 4) * (1 / 320) :=
          mul_le_mul_of_nonneg_left ha_sq (by linarith)
      _ ≤ aEpd p_star * 1 / 256 := by linarith
      _ ≤ aEpd p_star * Real.sqrt 3 / 256 := by nlinarith
  calc 2 * (3 + u + v) * (dpsiEpd_v p_star α u v) ^ 3
      ≤ 2 * (3 + u + v) *
          (((aEpd p_star / 2) * (1 + 2 * p_star) * (3 + u + v) ^ (-1 / 2 : ℝ) *
            epdEnv p_star α (-v)) ^ 3) :=
        mul_le_mul_of_nonneg_left hcub (by positivity)
    _ = ((aEpd p_star ^ 3 / 4) * (1 + 2 * p_star) ^ 3) *
          ((3 + u + v) * ((3 + u + v) ^ (-1 / 2 : ℝ)) ^ 3) *
          (epdEnv p_star α (-v)) ^ 3 := by ring
    _ = ((aEpd p_star ^ 3 / 4) * (1 + 2 * p_star) ^ 3) *
          (3 + u + v) ^ (-1 / 2 : ℝ) * (epdEnv p_star α (-v)) ^ 3 := by rw [hU_cub]
    _ ≤ (aEpd p_star * Real.sqrt 3 / 256) *
          (3 + u + v) ^ (-1 / 2 : ℝ) * ((-v)⁻¹ * epdEnv p_star α (-v)) := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hU_pos.le (-1 / 2 : ℝ))
        exact mul_le_mul h1 hE_cub (pow_nonneg (epdEnv_nonneg _ _ _) 3)
          (mul_nonneg (by positivity) (Real.rpow_nonneg hU_pos.le _))
    _ = (1 / 2 : ℝ) * ((aEpd p_star * Real.sqrt 3 / 128) *
          (3 + u + v) ^ (-1 / 2 : ℝ) * ((-v)⁻¹ * epdEnv p_star α (-v))) := by ring
    _ ≤ (1 / 2 : ℝ) * d2psiEpd_vv p_star α u v :=
        mul_le_mul_of_nonneg_left hd2_ge (by norm_num)

/-- Quadratic energy densities `P_epd(u, v) = (3 + u + v) (∂_u ψ)²` and
`Q_epd(u, v) = (3 + u + v) (∂_v ψ)²` for the lapse exponent `etaEpd`. -/
def P_epd (p_star α u v : ℝ) : ℝ :=
  (3 + u + v) * (dpsiEpd_u p_star α u v) ^ 2

def Q_epd (p_star α u v : ℝ) : ℝ :=
  (3 + u + v) * (dpsiEpd_v p_star α u v) ^ 2

lemma contDiffOn_P_epd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P_epd p_star α p.1 p.2) epdDomain2 :=
  ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).mul
    ((contDiffOn_dpsiEpd_u h).pow 2)

lemma contDiffOn_Q_epd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Q_epd p_star α p.1 p.2) epdDomain2 :=
  ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd).mul
    ((contDiffOn_dpsiEpd_v h).pow 2)

lemma continuousOn_P_epd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (fun p : ℝ × ℝ => P_epd p_star α p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  ((continuousOn_const.add continuousOn_fst).add continuousOn_snd).mul
    ((continuousOn_dpsiEpd_u h).pow 2)

/-- Exact mixed-partial compatibility `∂_v P_epd = -∂_u ψ * ∂_v ψ` and
`∂_u Q_epd = -∂_u ψ * ∂_v ψ` on `epdDomain2`. -/
lemma hasDerivAt_P_epd_v {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (P_epd p_star α u)
      (-dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v) v := by
  unfold P_epd
  have h1 : HasDerivAt (fun s => 3 + u + s) 1 v :=
    ((hasDerivAt_const v (3 + u)).add (hasDerivAt_id v)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => (dpsiEpd_u p_star α u s) ^ 2)
      (2 * dpsiEpd_u p_star α u v * d2psiEpd_uv p_star α u v) v := by
    have hp := (hasDerivAt_dpsiEpd_uv h hu hv).pow 2
    change HasDerivAt (fun s => (dpsiEpd_u p_star α u s) ^ 2) _ v at hp
    exact hp.congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun s => (3 + u + s) * (dpsiEpd_u p_star α u s) ^ 2) _ v at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiEpd_u p_star α u v * x) (psiEpd_wave_eq h hu hv)
  rw [mul_zero] at hw
  linarith [hw]

lemma hasDerivAt_Q_epd_u {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => Q_epd p_star α t v)
      (-dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v) u := by
  unfold Q_epd
  have h1 : HasDerivAt (fun t => 3 + t + v) 1 u :=
    (((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
      (hasDerivAt_const u v)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => (dpsiEpd_v p_star α t v) ^ 2)
      (2 * dpsiEpd_v p_star α u v * d2psiEpd_uv p_star α u v) u := by
    have hp := (hasDerivAt_dpsiEpd_vu h hu hv).pow 2
    change HasDerivAt (fun t => (dpsiEpd_v p_star α t v) ^ 2) _ u at hp
    exact hp.congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun t => (3 + t + v) * (dpsiEpd_v p_star α t v) ^ 2) _ u at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiEpd_v p_star α u v * x) (psiEpd_wave_eq h hu hv)
  rw [mul_zero] at hw
  linarith [hw]

/-- Path-2 lapse exponent
`η(u, v) = -(1/4) log(3 + u + v) + ∫_{-1/2}^v Q(0, s) ds + ∫_0^u P(t, v) dt`.
Separating the `v`-singular integral at `u = 0` ensures the `u`-dependent part is continuous and
`C^∞` in `u` all the way up to `v = 0`. -/
def etaEpd (p_star α u v : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (3 + u + v) +
    (∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s) +
    (∫ t in (0 : ℝ)..u, P_epd p_star α t v)

/-- Affine rescaling identity `∫_0^u g(t) dt = ∫_{τ ∈ (0, 1)} u * g(τ * u) dτ`. -/
private lemma intervalIntegral_zero_eq_setIntegral_Ioo01 (g : ℝ → ℝ) (u : ℝ) :
    (∫ t in (0 : ℝ)..u, g t) = ∫ τ in Set.Ioo (0 : ℝ) 1, u * g (τ * u) := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  by_cases hu : u = 0
  · simp [hu]
  · rw [intervalIntegral.integral_comp_mul_right (f := g) hu, zero_mul, one_mul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- Integrability of `s ↦ Q_epd p_star α 0 s` on `(-1, 0)`. -/
lemma integrableOn_Q_epd_zero {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    IntegrableOn (Q_epd p_star α 0) (Set.Ioo (-1) 0) volume := by
  let C_Q : ℝ := 3 * ((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2
  have hdom : IntegrableOn (fun s : ℝ => C_Q * (epdEnv p_star α (-s)) ^ 2)
      (Set.Ioo (-1) 0) volume :=
    (integrableOn_neg_epdEnv_sq_Ioo h).const_mul C_Q
  have hQ_cont : ContinuousOn (Q_epd p_star α 0) (Set.Ioo (-1) 0) :=
    (contDiffOn_Q_epd h).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨by norm_num, by dsimp; linarith [hs.1], hs.2⟩)
  refine hdom.mono' (hQ_cont.aestronglyMeasurable isOpen_Ioo.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with s hs
  have hU_pos : 0 < 3 + (0 : ℝ) + s := by linarith [hs.1]
  have hQ_nn : 0 ≤ Q_epd p_star α 0 s :=
    mul_nonneg hU_pos.le (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hQ_nn]
  unfold Q_epd
  have hdv_pos := dpsiEpd_v_pos h (u := 0) (by norm_num) ⟨by linarith [hs.1], hs.2⟩
  have hdv_le := dpsiEpd_v_le h (u := 0) (by norm_num) hs
  have hsq : (dpsiEpd_v p_star α 0 s) ^ 2 ≤
      (((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 * (3 + 0 + s)⁻¹) *
        (epdEnv p_star α (-s)) ^ 2 := by
    have h1 := pow_le_pow_left₀ hdv_pos.le hdv_le 2
    have hU_sq : ((3 + (0 : ℝ) + s) ^ (-1 / 2 : ℝ)) ^ 2 = (3 + 0 + s)⁻¹ := by
      rw [← Real.rpow_natCast ((3 + (0 : ℝ) + s) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul hU_pos.le]
      have : (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by push_cast; norm_num
      rw [this, Real.rpow_neg_one]
    calc (dpsiEpd_v p_star α 0 s) ^ 2
        ≤ ((aEpd p_star / 2) * (1 + 2 * p_star) * (3 + 0 + s) ^ (-1 / 2 : ℝ) *
            epdEnv p_star α (-s)) ^ 2 := h1
      _ = ((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 *
            ((3 + (0 : ℝ) + s) ^ (-1 / 2 : ℝ)) ^ 2 * (epdEnv p_star α (-s)) ^ 2 := by ring
      _ = (((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 * (3 + 0 + s)⁻¹) *
            (epdEnv p_star α (-s)) ^ 2 := by rw [hU_sq]
  calc (3 + 0 + s) * (dpsiEpd_v p_star α 0 s) ^ 2
      ≤ (3 + 0 + s) * ((((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 * (3 + 0 + s)⁻¹) *
          (epdEnv p_star α (-s)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hU_pos.le
    _ = ((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 *
          ((3 + 0 + s) * (3 + 0 + s)⁻¹) * (epdEnv p_star α (-s)) ^ 2 := by ring
    _ = ((aEpd p_star / 2) * (1 + 2 * p_star)) ^ 2 * (epdEnv p_star α (-s)) ^ 2 := by
        rw [mul_inv_cancel₀ hU_pos.ne', mul_one]
    _ ≤ C_Q * (epdEnv p_star α (-s)) ^ 2 := by
        dsimp only [C_Q]
        nlinarith [sq_nonneg ((aEpd p_star / 2) * (1 + 2 * p_star)),
          sq_nonneg (epdEnv p_star α (-s))]

/-- Continuity of `etaEpd p_star α` on `(-1, +∞)_u × [-1, 0]_v` (all the way up to `v = 0`). -/
lemma continuousOn_etaEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContinuousOn (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
  -- Term 1: -(1/4) * log(3 + u + v)
  have h1 : ContinuousOn (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 + p.2))
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_const.mul
      (((continuousOn_const.add continuousOn_fst).add continuousOn_snd).log
        fun p hp => by dsimp; have hp1 : -1 < p.1 := hp.1; have hp2 : -1 ≤ p.2 := hp.2.1; linarith)
  -- Term 2: ∫ s in (-1/2)..v, Q_epd p_star α 0 s
  have hQ_ii : IntervalIntegrable (Q_epd p_star α 0) volume (-1) 0 := by
    have hemp : IntegrableOn (Q_epd p_star α 0) (Set.Ioc 0 (-1)) volume := by
      rw [Set.Ioc_eq_empty (by norm_num)]; exact integrableOn_empty
    refine ⟨?_, hemp⟩
    simpa only [IntegrableOn, Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local (-1) 0)] using
      integrableOn_Q_epd_zero h
  have h2_1d : ContinuousOn (fun v : ℝ => ∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s)
      (Set.Icc (-1) 0) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hQ_ii
      (a := (-1 / 2 : ℝ)) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩)
    rwa [Set.uIcc_of_le (by norm_num)] at hprim
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_epd p_star α 0 s)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    h2_1d.comp continuousOn_snd (fun _ hp => hp.2)
  -- Term 3: ∫ t in 0..u, P_epd p_star α t v = ∫ τ in Ioo 0 1, u * P_epd p_star α (τ * u) v
  have h3 : ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
    intro p₀ hp₀
    rcases p₀ with ⟨u₀, v₀⟩
    rcases hp₀ with ⟨hu₀, hv₀⟩
    change -1 < u₀ at hu₀
    change v₀ ∈ Set.Icc (-1 : ℝ) 0 at hv₀
    let u₁ : ℝ := min 0 ((u₀ + (-1)) / 2)
    let u₂ : ℝ := max 0 (u₀ + 1)
    have hu₁ : -1 < u₁ := lt_min (by norm_num) (by linarith)
    have hu₁_le0 : u₁ ≤ 0 := min_le_left _ _
    have hu₂_ge0 : 0 ≤ u₂ := le_max_left _ _
    have hu₁₀ : (u₀ + (-1)) / 2 < u₀ := by linarith
    have hu₀_in : u₀ ∈ Set.Ioo ((u₀ + (-1)) / 2) (u₀ + 1) :=
      ⟨hu₁₀, by linarith⟩
    let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hP_K : ContinuousOn (fun p : ℝ × ℝ => P_epd p_star α p.1 p.2) K :=
      (continuousOn_P_epd h).mono fun p hp => ⟨lt_of_lt_of_le hu₁ hp.1.1, hp.2⟩
    obtain ⟨M_P, hM_P⟩ := hK_comp.exists_bound_of_continuousOn hP_K
    let M_bnd : ℝ := max |u₁| |u₂| * |M_P|
    have htau_in : ∀ p ∈ K, ∀ τ ∈ Set.Ioo (0 : ℝ) 1, (τ * p.1, p.2) ∈ K := by
      intro p hp τ hτ
      refine ⟨⟨?_, ?_⟩, hp.2⟩
      · rcases le_total 0 p.1 with hp_nn | hp_np
        · exact le_trans hu₁_le0 (mul_nonneg hτ.1.le hp_nn)
        · nlinarith [hp.1.1, hτ.1, hτ.2, hp_np]
      · rcases le_total 0 p.1 with hp_nn | hp_np
        · exact (mul_le_of_le_one_left hp_nn hτ.2.le).trans hp.1.2
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.1.le hp_np) hu₂_ge0
    have hcont_K : ContinuousOn
        (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2) K := by
      have heq_K : ∀ p : ℝ × ℝ,
          (∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2) =
            ∫ τ in Set.Ioo (0 : ℝ) 1, p.1 * P_epd p_star α (τ * p.1) p.2 :=
        fun p => intervalIntegral_zero_eq_setIntegral_Ioo01 (fun t => P_epd p_star α t p.2) p.1
      simp_rw [heq_K]
      refine MeasureTheory.continuousOn_of_dominated
        (F := fun (p : ℝ × ℝ) (τ : ℝ) => p.1 * P_epd p_star α (τ * p.1) p.2)
        (bound := fun _ => M_bnd) (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (s := K)
        (fun p hp => ?_) (fun p hp => ?_) (integrable_const M_bnd) ?_
      · have hc_tau : ContinuousOn (fun τ : ℝ => p.1 * P_epd p_star α (τ * p.1) p.2)
            (Set.Ioo 0 1) :=
          continuousOn_const.mul
            (ContinuousOn.comp (f := fun τ : ℝ => (τ * p.1, p.2)) hP_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
              (fun τ hτ => htau_in p hp τ hτ))
        exact hc_tau.aestronglyMeasurable isOpen_Ioo.measurableSet
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ
        rw [Real.norm_eq_abs, abs_mul]
        have hu_abs : |p.1| ≤ max |u₁| |u₂| := by
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · have : -|u₁| ≤ u₁ := neg_abs_le u₁
            linarith [hp.1.1, le_max_left |u₁| |u₂|]
          · have : u₂ ≤ |u₂| := le_abs_self u₂
            linarith [hp.1.2, le_max_right |u₁| |u₂|]
        have hP_abs : |P_epd p_star α (τ * p.1) p.2| ≤ |M_P| :=
          (Real.norm_eq_abs _ ▸ hM_P (τ * p.1, p.2) (htau_in p hp τ hτ)).trans (le_abs_self _)
        exact mul_le_mul hu_abs hP_abs (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ
        exact continuousOn_fst.mul
          (ContinuousOn.comp (f := fun p : ℝ × ℝ => (τ * p.1, p.2)) hP_K ((continuousOn_const.mul continuousOn_fst).prodMk continuousOn_snd)
            (fun p hp => htau_in p hp τ hτ))
    have hnhds : K ∈ 𝓝[Set.Ioi (-1) ×ˢ Set.Icc (-1) 0] (u₀, v₀) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioo ((u₀ + (-1)) / 2) (u₀ + 1) ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
        ⟨hu₀_in, trivial⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨⟨hu_in, _⟩, ⟨_, hv_in⟩⟩
      exact ⟨⟨le_trans (min_le_right _ _) hu_in.1.le,
        le_trans hu_in.2.le (le_max_right _ _)⟩, hv_in⟩
    exact (hcont_K (u₀, v₀)
      ⟨⟨le_trans (min_le_right _ _) hu₀_in.1.le,
        le_trans hu₀_in.2.le (le_max_right _ _)⟩, hv₀⟩).mono_of_mem_nhdsWithin hnhds
  exact (h1.add h2).add h3

/-- Exact `u`-derivative of `etaEpd`:
`∂_u η(u, v) = -1 / (4(3 + u + v)) + (3 + u + v) (∂_u ψ(u, v))²` on `epdDomain2` (and up to
`v = 0` on `(-1, +∞)_u × [-1, 0]_v`). -/
lemma hasDerivAt_etaEpd_u {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 ∨ v ∈ Set.Icc (-1 : ℝ) 0) :
    HasDerivAt (fun t => etaEpd p_star α t v)
      (-1 / (4 * (3 + u + v)) + P_epd p_star α u v) u := by
  have hU_pos : 0 < 3 + u + v := by
    rcases hv with hv1 | hv2
    · linarith [hv1.1]
    · linarith [hv2.1]
  have hd_log : HasDerivAt (fun t => -(1 / 4 : ℝ) * Real.log (3 + t + v))
      (-1 / (4 * (3 + u + v))) u := by
    have hlin : HasDerivAt (fun t => 3 + t + v) 1 u :=
      (((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
        (hasDerivAt_const u v)).congr_deriv (by ring)
    have h1 := (hlin.log hU_pos.ne').const_mul (-(1 / 4 : ℝ))
    change HasDerivAt (fun t => -(1 / 4 : ℝ) * Real.log (3 + t + v)) _ u at h1
    exact h1.congr_deriv (by field_simp [hU_pos.ne'])
  have hP_cont : ContinuousOn (fun t => P_epd p_star α t v) (Set.Ioi (-1)) := by
    rcases hv with hv1 | hv2
    · exact (contDiffOn_P_epd h).continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hv1⟩)
    · exact (continuousOn_P_epd h).comp
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, hv2⟩)
  have huIcc_sub : Set.uIcc 0 u ⊆ Set.Ioi (-1) := by
    intro t ht
    rcases le_total 0 u with hu_nn | hu_np
    · rw [Set.uIcc_of_le hu_nn] at ht; show -1 < t; linarith [ht.1]
    · rw [Set.uIcc_of_ge hu_np] at ht; show -1 < t; linarith [ht.1, hu]
  have hd_P : HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, P_epd p_star α r v)
      (P_epd p_star α u v) u :=
    intervalIntegral.integral_hasDerivAt_right
      ((hP_cont.mono huIcc_sub).intervalIntegrable)
      (hP_cont.stronglyMeasurableAtFilter isOpen_Ioi _ hu)
      (hP_cont.continuousAt (isOpen_Ioi.mem_nhds hu))
  have hsum := (hd_log.add (hasDerivAt_const u (∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s))).add hd_P
  change HasDerivAt (fun t => etaEpd p_star α t v) _ u at hsum
  exact hsum.congr_deriv (by ring)

/-- Joint Fréchet derivative of `etaEpd p_star α` on `epdDomain2`. -/
lemma hasFDerivAt_etaEpd {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2)
      ((-1 / (4 * (3 + p₀.1 + p₀.2)) + P_epd p_star α p₀.1 p₀.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-1 / (4 * (3 + p₀.1 + p₀.2)) + Q_epd p_star α p₀.1 p₀.2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  have hU_pos : 0 < 3 + u₀ + v₀ := by linarith [hv₀.1]
  -- Term 1: -(1/4) * log(3 + u + v)
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 + p.2))
      ((-1 / (4 * (3 + u₀ + v₀))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (-1 / (4 * (3 + u₀ + v₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hlin0 := ((hasFDerivAt_const (3 : ℝ) (u₀, v₀)).add
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => 3 + p.1 + p.2) _ (u₀, v₀) at hlin0
    have hlog := ((Real.hasDerivAt_log hU_pos.ne').comp_hasFDerivAt (u₀, v₀) hlin0).const_mul
      (-(1 / 4 : ℝ))
    change HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 + p.2)) _ (u₀, v₀) at hlog
    refine hlog.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]
    field_simp [hU_pos.ne']
  -- Term 2: ∫ s in (-1/2)..p.2, Q_epd p_star α 0 s
  have hQ0_cont : ContinuousOn (Q_epd p_star α 0) (Set.Ioo (-3 / 2) 0) :=
    (contDiffOn_Q_epd h).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id)
      (fun s hs => ⟨by norm_num, hs⟩)
  have hvIcc_sub : Set.uIcc (-1 / 2 : ℝ) v₀ ⊆ Set.Ioo (-3 / 2) 0 := by
    intro s hs
    rcases le_total (-1 / 2 : ℝ) v₀ with hle | hge
    · rw [Set.uIcc_of_le hle] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv₀.2⟩
    · rw [Set.uIcc_of_ge hge] at hs; exact ⟨lt_of_lt_of_le hv₀.1 hs.1, by linarith [hs.2]⟩
  have hd2_1d : HasDerivAt (fun v => ∫ s in (-1 / 2 : ℝ)..v, Q_epd p_star α 0 s)
      (Q_epd p_star α 0 v₀) v₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hQ0_cont.mono hvIcc_sub).intervalIntegrable)
      (hQ0_cont.stronglyMeasurableAtFilter isOpen_Ioo _ hv₀)
      (hQ0_cont.continuousAt (isOpen_Ioo.mem_nhds hv₀))
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_epd p_star α 0 s)
      ((Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hc := hd2_1d.comp_hasFDerivAt (u₀, v₀)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_epd p_star α 0 s) _ (u₀, v₀) at hc
    exact hc
  -- Term 3: ∫ t in 0..p.1, P_epd p_star α t p.2 = ∫ τ in Ioo 0 1, p.1 * P_epd p_star α (τ * p.1) p.2
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  let u₁ : ℝ := min 0 (u₀ - δ)
  let u₂ : ℝ := max 0 (u₀ + δ)
  have hu₁ : -1 < u₁ := by
    have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _
    exact lt_min (by norm_num) (by linarith)
  have hv₁ : -3 / 2 < v₀ - δ := by
    have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hv₂ : v₀ + δ < 0 := by
    have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ epdDomain2 := fun q hq =>
    ⟨lt_of_lt_of_le hu₁ hq.1.1, lt_of_lt_of_le hv₁ hq.2.1, lt_of_le_of_lt hq.2.2 hv₂⟩
  have htau_K : ∀ p ∈ S, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (τ * p.1, p.2) ∈ K := by
    intro p hp τ hτ
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact le_trans (min_le_left _ _) (mul_nonneg hτ.1 hp_nn)
      · have : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
        nlinarith [hτ.1, hτ.2, hp_np]
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact (mul_le_of_le_one_left hp_nn hτ.2).trans (le_trans hp.1.2 (le_max_right _ _))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.1 hp_np) (le_max_left _ _)
  let dP_u : ℝ → ℝ → ℝ := fun u v =>
    (dpsiEpd_u p_star α u v) ^ 2 +
      2 * (3 + u + v) * dpsiEpd_u p_star α u v * d2psiEpd_uu p_star α u v
  let dP_v : ℝ → ℝ → ℝ := fun u v =>
    -dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v
  have hdP_fderiv : ∀ q ∈ epdDomain2,
      HasFDerivAt (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2)
        ((dP_u q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (dP_v q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q hq
    have hP_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2) q :=
      ((contDiffOn_P_epd h).contDiffAt (isOpen_epdDomain2.mem_nhds hq)).differentiableAt (by simp)
    have hdu_q : HasDerivAt (fun t => P_epd p_star α t q.2) (dP_u q.1 q.2) q.1 := by
      unfold P_epd dP_u
      have h1 : HasDerivAt (fun t => 3 + t + q.2) 1 q.1 :=
        (((hasDerivAt_const q.1 (3 : ℝ)).add (hasDerivAt_id q.1)).add
          (hasDerivAt_const q.1 q.2)).congr_deriv (by ring)
      have h2 := (hasDerivAt_dpsiEpd_uu h hq.1 hq.2).pow 2
      have hm := h1.mul h2
      change HasDerivAt (fun t => (3 + t + q.2) * (dpsiEpd_u p_star α t q.2) ^ 2) _ q.1 at hm
      exact hm.congr_deriv (by dsimp; ring)
    have hdv_q : HasDerivAt (P_epd p_star α q.1) (dP_v q.1 q.2) q.2 :=
      hasDerivAt_P_epd_v h hq.1 hq.2
    let L := fderiv ℝ (fun r : ℝ × ℝ => P_epd p_star α r.1 r.2) q
    have hL10 : L (1, 0) = dP_u q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      change HasDerivAt (fun t => P_epd p_star α t q.2) (L (1, 0)) q.1 at hc
      exact hc.unique hdu_q
    have hL01 : L (0, 1) = dP_v q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      change HasDerivAt (P_epd p_star α q.1) (L (0, 1)) q.2 at hc
      exact hc.unique hdv_q
    refine hP_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    have hd : ((du, dv) : ℝ × ℝ) = du • ((1 : ℝ), (0 : ℝ)) + dv • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, hL10, hL01]
    simp [smul_eq_mul]; ring
  have hP_cont_K : ContinuousOn (fun q : ℝ × ℝ => P_epd p_star α q.1 q.2) K :=
    (contDiffOn_P_epd h).continuousOn.mono hK_sub
  have hdPu_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) epdDomain2 :=
      ((contDiffOn_dpsiEpd_u h).continuousOn.pow 2).add
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_fst).add continuousOn_snd)).mul
          (contDiffOn_dpsiEpd_u h).continuousOn)).mul
          ((contDiffOn_const.mul
            (contDiffOn_epdInt (measurable_epdWeight p_star α) (epdWeight_abs_le_one h) (-5 / 2) (-1 / 2))).continuousOn))
    exact hsm.mono hK_sub
  have hdPv_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) epdDomain2 :=
      ((contDiffOn_dpsiEpd_u h).continuousOn.neg).mul (contDiffOn_dpsiEpd_v h).continuousOn
    exact hsm.mono hK_sub
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hP_cont_K
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hdPu_cont_K
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdPv_cont_K
  let U_abs : ℝ := max |u₁| |u₂|
  let F : ℝ × ℝ → ℝ → ℝ := fun p τ => p.1 * P_epd p_star α (τ * p.1) p.2
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p τ =>
    (P_epd p_star α (τ * p.1) p.2 + p.1 * τ * dP_u (τ * p.1) p.2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (p.1 * dP_v (τ * p.1) p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_F' : ℝ := (|M0| + U_abs * |M1|) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    (U_abs * |M2|) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hu_abs_S : ∀ p ∈ S, |p.1| ≤ U_abs := by
    intro p hp
    rw [abs_le]
    have h1 : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
    have h2 : p.1 ≤ u₂ := le_trans hp.1.2 (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le u₁, le_max_left |u₁| |u₂|]
    · linarith [le_abs_self u₂, le_max_right |u₁| |u₂|]
  have hd3_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_F')
    hS_nhds
    (Filter.eventually_of_mem hS_nhds fun p hp => by
      have hc : ContinuousOn (F p) (Set.Ioo 0 1) :=
        continuousOn_const.mul (ContinuousOn.comp (f := fun τ : ℝ => (τ * p.1, p.2)) hP_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩))
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet)
    ?_ ?_ ?_ (integrable_const M_F') ?_
  · -- Evaluate ∫ τ in Ioo 0 1, F' (u₀, v₀) τ = P_epd u₀ v₀ • fst + (Q_epd u₀ v₀ - Q_epd 0 v₀) • snd
    have hg_u_cont : ContinuousOn
        (fun τ : ℝ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
        (Set.Icc 0 1) :=
      (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))
    have hg_v_cont : ContinuousOn
        (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Icc 0 1) :=
      continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    have hint_u : IntegrableOn
        (fun τ : ℝ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
        (Set.Ioo 0 1) volume :=
      hg_u_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_v : IntegrableOn (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Ioo 0 1) volume :=
      hg_v_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval_u : (∫ τ in Set.Ioo (0 : ℝ) 1,
        (P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) =
        P_epd p_star α u₀ v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_u : ℝ → ℝ := fun τ => τ * P_epd p_star α (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1,
          (P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) = H_u 1 - H_u 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_u)
          (f' := fun τ => P_epd p_star α (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_u_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hd_comp := (hdP_fderiv (τ * u₀, v₀) hq_in).comp_hasDerivAt τ
          (((hasDerivAt_id τ).mul_const u₀).prodMk (hasDerivAt_const τ v₀))
        change HasDerivAt (fun s => P_epd p_star α (s * u₀) v₀) _ τ at hd_comp
        have hm := (hasDerivAt_id τ).mul hd_comp
        change HasDerivAt H_u _ τ at hm
        refine hm.congr_deriv ?_
        simp [smul_eq_mul]; ring
      rw [hftc]; dsimp [H_u]; rw [one_mul, one_mul, zero_mul, sub_zero]
    have heval_v : (∫ τ in Set.Ioo (0 : ℝ) 1, u₀ * dP_v (τ * u₀) v₀) =
        Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_local 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_v : ℝ → ℝ := fun τ => Q_epd p_star α (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1, u₀ * dP_v (τ * u₀) v₀) = H_v 1 - H_v 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_v)
          (f' := fun τ => u₀ * dP_v (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_v_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hdQ := (hasDerivAt_Q_epd_u h hq_in.1 hq_in.2).comp τ
          ((hasDerivAt_id τ).mul_const u₀)
        change HasDerivAt H_v _ τ at hdQ
        refine hdQ.congr_deriv ?_
        dsimp [dP_v]; ring
      rw [hftc]; dsimp [H_v]; rw [one_mul, zero_mul]
    have heval_F' : (∫ τ in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) τ) =
        (P_epd p_star α u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F']
      rw [integral_add (hint_u.smul_const _) (hint_v.smul_const _),
        integral_smul_const, integral_smul_const, heval_u, heval_v]
    rw [heval_F'] at hd3_int
    have hd3 : HasFDerivAt (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2)
        ((P_epd p_star α u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (Q_epd p_star α u₀ v₀ - Q_epd p_star α 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (u₀, v₀) := by
      have heq : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_epd p_star α t p.2) =
          (fun p : ℝ × ℝ => ∫ τ in Set.Ioo (0 : ℝ) 1, F p τ) := by
        ext p; exact intervalIntegral_zero_eq_setIntegral_Ioo01 _ p.1
      rwa [heq]
    have htot := (hd1.add hd2).add hd3
    change HasFDerivAt (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2) _ (u₀, v₀) at htot
    refine htot.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]; ring
  · have hc : ContinuousOn (F (u₀, v₀)) (Set.Icc 0 1) :=
      continuousOn_const.mul (hP_cont_K.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · have hc : ContinuousOn (F' (u₀, v₀)) (Set.Icc 0 1) :=
      (((ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))).smul continuousOn_const).add
      ((continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))).smul continuousOn_const)
    exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F', M_F']
    have hqK := htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩
    have h0_le : |P_epd p_star α (τ * p.1) p.2| ≤ |M0| :=
      (Real.norm_eq_abs _ ▸ hM0 _ hqK).trans (le_abs_self _)
    have h1_le : |dP_u (τ * p.1) p.2| ≤ |M1| :=
      (Real.norm_eq_abs _ ▸ hM1 _ hqK).trans (le_abs_self _)
    have h2_le : |dP_v (τ * p.1) p.2| ≤ |M2| :=
      (Real.norm_eq_abs _ ▸ hM2 _ hqK).trans (le_abs_self _)
    have hu_le := hu_abs_S p hp
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add h0_le ?_)
      rw [abs_mul, abs_mul]
      have hpτ : |p.1| * |τ| ≤ U_abs := by
        calc |p.1| * |τ| ≤ U_abs * 1 :=
              mul_le_mul hu_le hτ1 (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
          _ = U_abs := mul_one _
      exact mul_le_mul hpτ h1_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul hu_le h2_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F, F']
    have hq_in : (τ * p.1, p.2) ∈ epdDomain2 := hK_sub (htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩)
    have hmap : HasFDerivAt (fun q : ℝ × ℝ => (τ * q.1, q.2))
        ((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul τ).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
    have hcomp := (hdP_fderiv (τ * p.1, p.2) hq_in).comp p hmap
    change HasFDerivAt (fun q : ℝ × ℝ => P_epd p_star α (τ * q.1) q.2) _ p at hcomp
    have hm := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).mul hcomp
    change HasFDerivAt (fun q : ℝ × ℝ => q.1 * P_epd p_star α (τ * q.1) q.2) _ p at hm
    refine hm.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp [smul_eq_mul]; ring

/-- Joint `C^∞` smoothness of `etaEpd p_star α` on `epdDomain2`. -/
lemma contDiffOn_etaEpd {p_star α : ℝ} (h : ValidEpdParams p_star α) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => etaEpd p_star α p.1 p.2) epdDomain2 := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_epdDomain2]
  refine ⟨fun p hp => (hasFDerivAt_etaEpd h hp).differentiableAt.differentiableWithinAt, ?_⟩
  have hinv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -1 / (4 * (3 + p.1 + p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).add contDiffOn_snd))
      (fun p hp => by have hp1 : -1 < p.1 := hp.1; have hp2 : -3 / 2 < p.2 := hp.2.1; linarith)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    ((-1 / (4 * (3 + p.1 + p.2)) + P_epd p_star α p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((-1 / (4 * (3 + p.1 + p.2)) + Q_epd p_star α p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_sm : ContDiffOn ℝ (⊤ : ℕ∞) L epdDomain2 :=
    ((hinv_sm.add (contDiffOn_P_epd h)).smul contDiffOn_const).add
      ((hinv_sm.add (contDiffOn_Q_epd h)).smul contDiffOn_const)
  exact hL_sm.congr fun p hp => (hasFDerivAt_etaEpd h hp).fderiv

/-- Exact `v`-derivative of `etaEpd`:
`∂_v η(u, v) = -1 / (4(3 + u + v)) + (3 + u + v) (∂_v ψ(u, v))²` on `epdDomain2`. -/
lemma hasDerivAt_etaEpd_v {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (etaEpd p_star α u)
      (-1 / (4 * (3 + u + v)) + Q_epd p_star α u v) v := by
  have hf := hasFDerivAt_etaEpd h (p₀ := (u, v)) ⟨hu, hv⟩
  have hcomp := hf.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  change HasDerivAt (etaEpd p_star α u) _ v at hcomp
  refine hcomp.congr_deriv ?_
  simp

/-- Exact mixed partial `∂_u ∂_v η(u, v) = 1 / (4(3 + u + v)²) - ∂_u ψ(u, v) * ∂_v ψ(u, v)` on
`epdDomain2`. -/
lemma hasDerivAt_detaEpd_vu {p_star α : ℝ} (h : ValidEpdParams p_star α)
    {u v : ℝ} (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => deriv (etaEpd p_star α t) v)
      (1 / (4 * (3 + u + v) ^ 2) - dpsiEpd_u p_star α u v * dpsiEpd_v p_star α u v) u := by
  have hev : (fun t => deriv (etaEpd p_star α t) v) =ᶠ[𝓝 u]
      fun t => -1 / (4 * (3 + t + v)) + Q_epd p_star α t v := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_etaEpd_v h ht hv).deriv
  have hU_pos : 0 < 3 + u + v := by linarith [hv.1]
  have hd1 : HasDerivAt (fun t => -1 / (4 * (3 + t + v))) (1 / (4 * (3 + u + v) ^ 2)) u := by
    have hlin : HasDerivAt (fun t => 4 * (3 + t + v)) 4 u :=
      ((((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).add
        (hasDerivAt_const u v)).const_mul 4).congr_deriv (by ring)
    have hinv := (hlin.inv (by positivity)).const_mul (-1 : ℝ)
    change HasDerivAt (fun t => -1 * (4 * (3 + t + v))⁻¹) _ u at hinv
    have heq_fn : (fun t => -1 / (4 * (3 + t + v))) = fun t => -1 * (4 * (3 + t + v))⁻¹ := by
      ext t; ring
    rw [heq_fn]
    refine hinv.congr_deriv ?_
    field_simp [hU_pos.ne']
  have hsum := hd1.add (hasDerivAt_Q_epd_u h hu hv)
  refine (hsum.congr_deriv (by ring)).congr_of_eventuallyEq hev

end TruthMines.StrongCosmicCensorship
