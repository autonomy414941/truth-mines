module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Spin2HarmonicMeasure
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.CollarTidalBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Symmetry-Free Pointwise Null Shear `L^p(dv)` (`p > 1`) Blow-Up Along Incoming Generators

Combines `ae_pointwise_weyl_blowup` (`Spin2HarmonicMeasure.lean`) with the coordinate-free null
tidal shear propagation ODE and Koszul–Clairaut collar bridge (`CollarTidalBridge.lean`) to prove
**Part 1 (`ae_pointwise_weyl_and_chi_Lp_blowup`)** of
`Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`:

1. **Backward `flow_bv` Horizon Shooting**: For every `u ∈ (u_min, u_f)` and every limiting horizon
   sphere point `ϑ_lim ∈ (e_chart i).source` (`y_lim = e_chart i ϑ_lim`), uniform shift bounds and
   first-order `y`-derivative bounds on `K_ang = closedBall y_lim r₀` produce `v₁ ∈ (-δ₀, 0)` and an
   incoming null generator `s ↦ ϑ_gen(s) = flow_bv u v₁ s ϑ_init` (`s ∈ [v₁, 0)`) staying inside
   `closedBall y_lim (r₀ / 4) ⊆ K_ang` and converging linearly to `y_lim`:
   `‖e_chart i (ϑ_gen s) - y_lim‖ ≤ C_H |s|`.
2. **Integrating-Factor Damping & Weighted Young-Inequality ODE Integration by Parts**:
   Reparameterizing by `v(s) = vOfUBar κ_- s`, choosing `u₁` so `C_damp ∫_{v₁}^0 h_env ≤ 1/10`
   keeps the integrating factor `M(s) = exp(∫_{u₁}^s g_damp)` strictly coercive (`Re M(s) ≥ 4/5`,
   `‖M(s)‖ ≤ 6/5`). Pairing `Z'(s)` against `W(s) = -s^{q_tilde} e^{-2 κ_- s} conj(f_CH i u s ϑ_lim)`
   cancels the `e^{± 2 κ_- s}` weights on the main spin-`2` Weyl term while leaving exponential
   decay `e^{-2 κ_- s}` on the angular shift error (`‖y_gen(v s) - y_lim‖ ≤ C_H |v s|`), the Ricci
   trace remainder `R_sub(v s)`, and the `W^{1,p'}` Young-conjugate test weight (`1 < p ≤ 2`).
3. **Fixed-Angle Transfer & `p > 2` Finite-Measure Promotion**:
   Pointwise Gram–Schmidt dominance transfers `L^{p₀}` (`p₀ = min p 2 ∈ (1, 2]`) blow-up of `Ψ_χ`
   along `ϑ_gen(v)` to some coordinate component `χ_c u v (y_gen v) A B`, the `|v| h_env(v)^2 ∈ L¹`
   envelope transfers blow-up to fixed `y_lim`, and `r^2 ≤ 1 + r^p` promotes `p₀ = 2` blow-up to
   all `p > 2`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle FiberBundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.AsymptoticallyKasnerInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Transverse Coordinate `vOfUBar` Calculus & Elementary `rpow` Estimates -/

section TransverseCalculus

private lemma ennnorm_sq_eq_ofReal {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    (‖z‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

private lemma ofReal_norm_le_enorm {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    ENNReal.ofReal ‖z‖ ≤ (‖z‖₊ : ℝ≥0∞) := by
  rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

private lemma lintegral_const_mul_le_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (f : α → ℝ≥0∞) :
    (∫⁻ x, r * f x ∂μ) ≤ r * ∫⁻ x, f x ∂μ := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · have h1 := mul_le_mul_of_nonneg_left
      (lintegral_const_mul_le (μ := μ) r⁻¹ (fun x => r * f x)) (a := r) zero_le
    have hlhs : r * (r⁻¹ * ∫⁻ x, r * f x ∂μ) = ∫⁻ x, r * f x ∂μ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hr, one_mul]
    have hrhs : (fun x => r⁻¹ * (r * f x)) = f := by
      funext x; rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hr, one_mul]
    rwa [hlhs, hrhs] at h1

private lemma norm_sub_le_of_norm_fderiv_le_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec2 → F} {y₀ : Vec2} {r C : ℝ}
    (hdiff : ∀ y ∈ Metric.closedBall y₀ r, DifferentiableAt ℝ f y)
    (hbound : ∀ y ∈ Metric.closedBall y₀ r, ‖fderiv ℝ f y‖ ≤ C)
    {a b : Vec2} (ha : a ∈ Metric.closedBall y₀ r) (hb : b ∈ Metric.closedBall y₀ r) :
    ‖f b - f a‖ ≤ C * ‖b - a‖ := by
  let seg : ℝ → Vec2 := fun t => a + t • (b - a)
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.closedBall y₀ r := by
    intro t ht
    have heq : seg t = (1 - t) • a + t • b := by
      dsimp [seg]; ext j; simp; ring
    rw [heq]
    exact convex_closedBall y₀ r ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hhd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun τ => f (seg τ)) (fderiv ℝ f (seg t) (b - a)) (Set.Icc 0 1) t := by
    intro t ht
    have hseg_hd : HasDerivAt seg (b - a) t := by
      have h1 : HasDerivAt (fun τ : ℝ => a + τ • (b - a)) (0 + (1 : ℝ) • (b - a)) t :=
        (hasDerivAt_const t a).add ((hasDerivAt_id t).smul_const (b - a))
      simpa only [zero_add, one_smul] using h1
    exact ((hdiff (seg t) (hseg_mem t ht)).hasFDerivAt.comp_hasDerivAt t hseg_hd).hasDerivWithinAt
  have hbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fderiv ℝ f (seg t) (b - a)‖ ≤ C * ‖b - a‖ := by
    intro t ht
    exact le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (hbound (seg t) (hseg_mem t ht)) (norm_nonneg _))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hhd hbnd
    (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : seg 0 = a := by simp [seg]
  have h1 : seg 1 = b := by simp [seg]
  simpa [h0, h1] using hm

lemma vOfUBar_neg {κ_minus : ℝ} (hκ : 0 < κ_minus) (u_bar : ℝ) :
    vOfUBar κ_minus u_bar < 0 := by
  unfold vOfUBar
  have h1 : 0 < (2 * κ_minus)⁻¹ := inv_pos.mpr (by linarith)
  have h2 : 0 < Real.exp (-2 * κ_minus * u_bar) := Real.exp_pos _
  nlinarith

lemma abs_vOfUBar {κ_minus : ℝ} (hκ : 0 < κ_minus) (u_bar : ℝ) :
    |vOfUBar κ_minus u_bar| = (2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar) := by
  rw [abs_of_neg (vOfUBar_neg hκ u_bar)]
  unfold vOfUBar
  ring

lemma hasDerivAt_vOfUBar (κ_minus : ℝ) (hκ : 0 < κ_minus) (u_bar : ℝ) :
    HasDerivAt (vOfUBar κ_minus) (Real.exp (-2 * κ_minus * u_bar)) u_bar := by
  unfold vOfUBar
  have hlin : HasDerivAt (fun s : ℝ => -2 * κ_minus * s) (-2 * κ_minus) u_bar := by
    simpa using (hasDerivAt_id u_bar).const_mul (-2 * κ_minus)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-2 * κ_minus * s))
      (Real.exp (-2 * κ_minus * u_bar) * (-2 * κ_minus)) u_bar :=
    (Real.hasDerivAt_exp _).comp u_bar hlin
  have hmul := hexp.const_mul (-(2 * κ_minus)⁻¹)
  refine hmul.congr_deriv ?_
  have hne : 2 * κ_minus ≠ 0 := by linarith
  field_simp [hne]

lemma contDiff_vOfUBar (κ_minus : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (vOfUBar κ_minus) := by
  unfold vOfUBar
  exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

lemma strictMono_vOfUBar {κ_minus : ℝ} (hκ : 0 < κ_minus) :
    StrictMono (vOfUBar κ_minus) := by
  refine strictMono_of_deriv_pos ?_
  intro s
  rw [(hasDerivAt_vOfUBar κ_minus hκ s).deriv]
  exact Real.exp_pos _

lemma tendsto_vOfUBar_atTop {κ_minus : ℝ} (hκ : 0 < κ_minus) :
    Tendsto (vOfUBar κ_minus) atTop (𝓝 0) := by
  unfold vOfUBar
  have hlin : Tendsto (fun s : ℝ => -2 * κ_minus * s) atTop atBot := by
    have h1 : Tendsto (fun s : ℝ => (2 * κ_minus) * s) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith) tendsto_id
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun s => by dsimp; ring
  have hexp : Tendsto (fun s : ℝ => Real.exp (-2 * κ_minus * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul (-(2 * κ_minus)⁻¹)

lemma image_vOfUBar_Ioi {κ_minus : ℝ} (hκ : 0 < κ_minus) (u₁ : ℝ) :
    vOfUBar κ_minus '' Set.Ioi u₁ = Set.Ioo (vOfUBar κ_minus u₁) 0 := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨strictMono_vOfUBar hκ hs, vOfUBar_neg hκ s⟩
  · rintro ⟨hv_gt, hv_lt⟩
    have h_ev : ∀ᶠ S : ℝ in atTop, v < vOfUBar κ_minus S :=
      (tendsto_vOfUBar_atTop hκ).eventually (lt_mem_nhds hv_lt)
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp h_ev
    let S := max (u₁ + 1) S₀
    have hu₁_lt_S : u₁ < S := lt_of_lt_of_le (lt_add_one u₁) (le_max_left _ _)
    have hv_lt_S : v < vOfUBar κ_minus S := hS₀ S (le_max_right _ _)
    obtain ⟨s, hs_mem, hfs⟩ := intermediate_value_Ioo hu₁_lt_S.le
      (contDiff_vOfUBar κ_minus).continuous.continuousOn ⟨hv_gt, hv_lt_S⟩
    exact ⟨s, hs_mem.1, hfs⟩

/-- Exact Lebesgue lower-integral change of variables `v = vOfUBar κ_minus s` (`dv = e^{-2 κ_- s} ds`)
from `Set.Ici u₁` to `Set.Ico (vOfUBar κ_minus u₁) 0`. -/
lemma lintegral_Ico_vOfUBar_eq {κ_minus : ℝ} (hκ : 0 < κ_minus) (u₁ : ℝ)
    (G : ℝ → ℝ≥0∞) :
    ∫⁻ v in Set.Ico (vOfUBar κ_minus u₁) 0, G v =
      ∫⁻ s in Set.Ici u₁,
        ENNReal.ofReal (Real.exp (-2 * κ_minus * s)) * G (vOfUBar κ_minus s) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico,
      ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := u₁))]
  have himg := image_vOfUBar_Ioi hκ u₁
  have hdiff : ∀ s ∈ Set.Ioi u₁,
      HasDerivWithinAt (vOfUBar κ_minus) (Real.exp (-2 * κ_minus * s)) (Set.Ioi u₁) s :=
    fun s _ => (hasDerivAt_vOfUBar κ_minus hκ s).hasDerivWithinAt
  change ∫⁻ v in Set.Ioo (vOfUBar κ_minus u₁) 0, G v = _
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hdiff
    (strictMono_vOfUBar hκ).injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [abs_of_pos (Real.exp_pos _)]

/-- For any `1 < p ≤ 2` and `r ≥ 0`, `r^p ≤ 1 + r^2`. -/
lemma rpow_le_one_add_sq_of_le_two {r p : ℝ} (hr : 0 ≤ r) (hp_pos : 0 < p) (hp_le : p ≤ 2) :
    Real.rpow r p ≤ 1 + r ^ 2 := by
  by_cases hr1 : r ≤ 1
  · have h1 : Real.rpow r p ≤ 1 := Real.rpow_le_one hr hr1 hp_pos.le
    nlinarith [sq_nonneg r]
  · push Not at hr1
    have h1 : Real.rpow r p ≤ Real.rpow r 2 := Real.rpow_le_rpow_of_exponent_le hr1.le hp_le
    simp only [Real.rpow_eq_pow, Real.rpow_two] at h1 ⊢
    linarith

/-- For any `2 ≤ p` and `r ≥ 0`, `r^2 ≤ 1 + r^p`. -/
lemma sq_le_one_add_rpow_of_two_le {r p : ℝ} (hr : 0 ≤ r) (hp : 2 ≤ p) :
    r ^ 2 ≤ 1 + Real.rpow r p := by
  by_cases hr1 : r ≤ 1
  · have h1 : r ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ Real.rpow r p := Real.rpow_nonneg hr p
    linarith
  · push Not at hr1
    have h1 : Real.rpow r 2 ≤ Real.rpow r p := Real.rpow_le_rpow_of_exponent_le hr1.le hp
    simp only [Real.rpow_eq_pow, Real.rpow_two] at h1 ⊢
    linarith

/-- Elementary two-term `rpow` subadditivity `(a + b)^p ≤ 2^p * (a^p + b^p)` for `a, b ≥ 0, p > 0`. -/
lemma rpow_add_le_mul_rpow_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    Real.rpow (a + b) p ≤ Real.rpow 2 p * (Real.rpow a p + Real.rpow b p) := by
  by_cases hab : a ≤ b
  · have h1 : Real.rpow (a + b) p ≤ Real.rpow (2 * b) p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp.le
    have hm := Real.mul_rpow zero_le_two hb (z := p)
    simp only [← Real.rpow_eq_pow] at hm
    rw [hm] at h1
    have h2 : 0 ≤ Real.rpow 2 p * Real.rpow a p :=
      mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg ha p)
    linarith
  · push Not at hab
    have h1 : Real.rpow (a + b) p ≤ Real.rpow (2 * a) p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp.le
    have hm := Real.mul_rpow zero_le_two ha (z := p)
    simp only [← Real.rpow_eq_pow] at hm
    rw [hm] at h1
    have h2 : 0 ≤ Real.rpow 2 p * Real.rpow b p :=
      mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg hb p)
    linarith

/-- Elementary four-term `rpow` subadditivity `(x₀ + x₁ + x₂ + x₃)^p ≤ 4^p * (x₀^p + x₁^p + x₂^p + x₃^p)`. -/
lemma rpow_four_sum_le {x0 x1 x2 x3 p : ℝ}
    (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hp : 0 < p) :
    Real.rpow (x0 + x1 + x2 + x3) p ≤
      Real.rpow 4 p * (Real.rpow x0 p + Real.rpow x1 p + Real.rpow x2 p + Real.rpow x3 p) := by
  have ha := rpow_add_le_mul_rpow_add_rpow (add_nonneg h0 h1) (add_nonneg h2 h3) hp
  have hb := rpow_add_le_mul_rpow_add_rpow h0 h1 hp
  have hc := rpow_add_le_mul_rpow_add_rpow h2 h3 hp
  have h2p_nn : 0 ≤ Real.rpow 2 p := Real.rpow_nonneg zero_le_two p
  have h4_eq : Real.rpow 2 p * Real.rpow 2 p = Real.rpow 4 p := by
    have hm := Real.mul_rpow zero_le_two zero_le_two (z := p)
    simp only [← Real.rpow_eq_pow] at hm
    rw [← hm]; norm_num
  have hsum : x0 + x1 + x2 + x3 = (x0 + x1) + (x2 + x3) := by ring
  rw [hsum]
  calc Real.rpow ((x0 + x1) + (x2 + x3)) p
      ≤ Real.rpow 2 p * (Real.rpow (x0 + x1) p + Real.rpow (x2 + x3) p) := ha
    _ ≤ Real.rpow 2 p * (Real.rpow 2 p * (Real.rpow x0 p + Real.rpow x1 p) +
          Real.rpow 2 p * (Real.rpow x2 p + Real.rpow x3 p)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb hc) h2p_nn
    _ = (Real.rpow 2 p * Real.rpow 2 p) *
          (Real.rpow x0 p + Real.rpow x1 p + Real.rpow x2 p + Real.rpow x3 p) := by ring
    _ = Real.rpow 4 p *
          (Real.rpow x0 p + Real.rpow x1 p + Real.rpow x2 p + Real.rpow x3 p) := by rw [h4_eq]

/-- Weighted Young's inequality for `1 < p`: for `a, b ≥ 0` and `p' = p / (p - 1)`,
`a * b ≤ a^p / p + b^{p'} / p'`. -/
lemma young_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    let p' := p / (p - 1)
    a * b ≤ Real.rpow a p / p + Real.rpow b p' / p' := by
  intro p'
  have hp_pos : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp [p']
    field_simp [hp_pos.ne', hp_sub.ne']
    ring
  simpa only [← Real.rpow_eq_pow] using Real.young_inequality_of_nonneg ha hb hpq

/-- Explicit closed-form uniform upper bound on `s^β * exp(-α * s)` for `s ≥ 1, α > 0`. -/
lemma rpow_mul_exp_neg_le_const {α β : ℝ} (hα : 0 < α) :
    ∃ C_pow : ℝ, 0 < C_pow ∧
      ∀ s : ℝ, 1 ≤ s → Real.rpow s β * Real.exp (-α * s) ≤ C_pow := by
  obtain ⟨m, hm⟩ := exists_nat_gt β
  let C_pow : ℝ := ((Nat.factorial m : ℝ) * α⁻¹ ^ m) + 1
  refine ⟨C_pow, by positivity, fun s hs => ?_⟩
  have hs_nn : 0 ≤ s := by linarith
  have hrp : Real.rpow s β ≤ s ^ m := by
    have hnat : Real.rpow s (m : ℝ) = s ^ m := by
      simpa only [← Real.rpow_eq_pow] using Real.rpow_natCast s m
    rw [← hnat]
    exact Real.rpow_le_rpow_of_exponent_le hs hm.le
  have hterm_le : (α * s) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (α * s) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le hs_nn) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hsingle : (α * s) ^ m / (Nat.factorial m : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (α * s) ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => (α * s) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) hmem
    exact le_trans hsingle hsum
  have hpow_exp : s ^ m * Real.exp (-α * s) ≤ (Nat.factorial m : ℝ) * α⁻¹ ^ m := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hαm_pos : 0 < α ^ m := pow_pos hα m
    have h1 : (α ^ m * s ^ m) * Real.exp (-α * s) ≤ (Nat.factorial m : ℝ) := by
      have hle_mul : (α * s) ^ m ≤ Real.exp (α * s) * (Nat.factorial m : ℝ) :=
        (div_le_iff₀ hfac_pos).mp hterm_le
      have hmul := mul_le_mul_of_nonneg_right hle_mul (Real.exp_pos (-α * s)).le
      have hrhs : (Real.exp (α * s) * (Nat.factorial m : ℝ)) * Real.exp (-α * s) =
          (Nat.factorial m : ℝ) := by
        calc (Real.exp (α * s) * (Nat.factorial m : ℝ)) * Real.exp (-α * s)
            = (Real.exp (α * s) * Real.exp (-α * s)) * (Nat.factorial m : ℝ) := by ring
          _ = Real.exp (α * s + -α * s) * (Nat.factorial m : ℝ) := by rw [← Real.exp_add]
          _ = (Nat.factorial m : ℝ) := by
              rw [show α * s + -α * s = 0 by ring, Real.exp_zero, one_mul]
      rw [mul_pow, hrhs] at hmul
      exact hmul
    calc s ^ m * Real.exp (-α * s)
        = (α ^ m)⁻¹ * ((α ^ m * s ^ m) * Real.exp (-α * s)) := by
          have hne : α ^ m ≠ 0 := hαm_pos.ne'
          field_simp [hne]
      _ ≤ (α ^ m)⁻¹ * (Nat.factorial m : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (Nat.factorial m : ℝ) * α⁻¹ ^ m := by rw [inv_pow, mul_comm]
  calc Real.rpow s β * Real.exp (-α * s)
      ≤ s ^ m * Real.exp (-α * s) := mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le
    _ ≤ (Nat.factorial m : ℝ) * α⁻¹ ^ m := hpow_exp
    _ ≤ C_pow := by dsimp [C_pow]; linarith

/-- Exponential `L¹(Set.Ici u₁)` integrability via elementary FTC + monotone convergence. -/
lemma lintegral_exp_neg_lt_top {γ : ℝ} (hγ : 0 < γ) (u₁ : ℝ) :
    ∫⁻ s in Set.Ici u₁, ENNReal.ofReal (Real.exp (-γ * s)) < ⊤ := by
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := u₁))]
  let g_e : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (-γ * s))
  let seq_e : ℕ → ℝ → ℝ≥0∞ := fun n => (Set.Ioc u₁ (u₁ + (n : ℝ))).indicator g_e
  have hge_meas : AEMeasurable g_e (volume.restrict (Set.Ioi u₁)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).aemeasurable
  have hseq_meas : ∀ n : ℕ, AEMeasurable (seq_e n) (volume.restrict (Set.Ioi u₁)) :=
    fun n => hge_meas.indicator measurableSet_Ioc
  have hseq_mono : ∀ᵐ s ∂(volume.restrict (Set.Ioi u₁)), Monotone (fun n => seq_e n s) := by
    refine Filter.Eventually.of_forall fun s m n hmn => ?_
    dsimp [seq_e]
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) s
    exact Set.Ioc_subset_Ioc_right (by linarith [(Nat.cast_le.mpr hmn : (m : ℝ) ≤ (n : ℝ))])
  have hseq_supr : ∀ s ∈ Set.Ioi u₁, (⨆ n : ℕ, seq_e n s) = g_e s := by
    intro s hs
    refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ s) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (s - u₁)
    have hmem : s ∈ Set.Ioc u₁ (u₁ + (N : ℝ)) := ⟨hs, by linarith⟩
    calc g_e s = seq_e N s := by simp [seq_e, Set.indicator_of_mem hmem]
      _ ≤ ⨆ n : ℕ, seq_e n s := le_iSup (fun n => seq_e n s) N
  have hcongr : ∫⁻ s in Set.Ioi u₁, g_e s = ∫⁻ s in Set.Ioi u₁, (⨆ n : ℕ, seq_e n s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs => (hseq_supr s hs).symm
  rw [hcongr, lintegral_iSup' hseq_meas hseq_mono]
  let B_e : ℝ := γ⁻¹ * Real.exp (-γ * u₁)
  have hle_B : (⨆ n : ℕ, ∫⁻ s in Set.Ioi u₁, seq_e n s) ≤ ENNReal.ofReal B_e := by
    refine iSup_le fun n => ?_
    dsimp [seq_e]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    let U := u₁ + (n : ℝ)
    have hu_le : u₁ ≤ U := by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) n]
    let F_ant : ℝ → ℝ := fun s => -γ⁻¹ * Real.exp (-γ * s)
    have hF_hd : ∀ s ∈ Set.uIcc u₁ U, HasDerivAt F_ant (Real.exp (-γ * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun τ : ℝ => -γ * τ) (-γ) s := by
        simpa using (hasDerivAt_id s).const_mul (-γ)
      have h2 := ((Real.hasDerivAt_exp _).comp s h1).const_mul (-γ⁻¹)
      refine h2.congr_deriv ?_
      field_simp [hγ.ne']
    have hint_int : IntervalIntegrable (fun s => Real.exp (-γ * s)) volume u₁ U :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable u₁ U
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_hd hint_int
    rw [intervalIntegral.integral_of_le hu_le] at hftc
    have hint_on : IntegrableOn (fun s => Real.exp (-γ * s)) (Set.Ioc u₁ U) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have heq := ofReal_integral_eq_lintegral_ofReal hint_on
      (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
    rw [← heq, hftc]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [F_ant, B_e]
    have hexp_pos : 0 < γ⁻¹ * Real.exp (-γ * U) := mul_pos (inv_pos.mpr hγ) (Real.exp_pos _)
    linarith
  exact lt_of_le_of_lt hle_B ENNReal.ofReal_lt_top

/-- Real-power-times-exponential `L¹(Set.Ici u₁)` integrability: for any `α > 0`, `β : ℝ`, and
`u₁ ≥ 1`, `∫⁻ s in Set.Ici u₁, ENNReal.ofReal (Real.rpow s β * Real.exp (-α * s)) < ⊤`. -/
lemma lintegral_rpow_mul_exp_neg_lt_top {α β u₁ : ℝ} (hα : 0 < α) (hu₁ : 1 ≤ u₁) :
    ∫⁻ s in Set.Ici u₁, ENNReal.ofReal (Real.rpow s β * Real.exp (-α * s)) < ⊤ := by
  obtain ⟨C_pow, hC_pos, hC_bound⟩ :=
    rpow_mul_exp_neg_le_const (α := α / 2) (β := β) (half_pos hα)
  have hle : ∀ᵐ s ∂(volume.restrict (Set.Ici u₁)),
      ENNReal.ofReal (Real.rpow s β * Real.exp (-α * s)) ≤
        ENNReal.ofReal C_pow * ENNReal.ofReal (Real.exp (-(α / 2) * s)) := by
    rw [ae_restrict_iff' measurableSet_Ici]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hs1 : (1 : ℝ) ≤ s := le_trans hu₁ hs
    rw [← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit : Real.exp (-α * s) = Real.exp (-(α / 2) * s) * Real.exp (-(α / 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.rpow s β * Real.exp (-α * s)
        = (Real.rpow s β * Real.exp (-(α / 2) * s)) * Real.exp (-(α / 2) * s) := by
          rw [hsplit]; ring
      _ ≤ C_pow * Real.exp (-(α / 2) * s) :=
          mul_le_mul_of_nonneg_right (hC_bound s hs1) (Real.exp_pos _).le
  refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
  refine lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lintegral_exp_neg_lt_top (half_pos hα) u₁)

/-- Small-tail lemma for an integrable non-negative function on `Set.Ico v₀ 0`: for any `ε > 0`,
there exists `u₁ ≥ u_bar0 + 1` such that `∫⁻ v in Set.Ico (vOfUBar κ_minus u₁) 0, ENNReal.ofReal (h v) < ENNReal.ofReal ε`. -/
lemma exists_tail_lintegral_lt_of_integrableOn
    {κ_minus u_bar0 : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ_minus)
    (_hh_nn : ∀ v ∈ Set.Ico (vOfUBar κ_minus u_bar0) 0, 0 ≤ h v)
    (hh_int : IntegrableOn h (Set.Ico (vOfUBar κ_minus u_bar0) 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ : ℝ, u_bar0 + 1 ≤ u₁ ∧
      (∫⁻ v in Set.Ico (vOfUBar κ_minus u₁) 0, ENNReal.ofReal (h v)) < ENNReal.ofReal ε := by
  let v₀ := vOfUBar κ_minus u_bar0
  let μ₀ := volume.restrict (Set.Ico v₀ 0)
  let seq_u : ℕ → ℝ := fun n => u_bar0 + 1 + (n : ℝ)
  let g_seq : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (Set.Ico (vOfUBar κ_minus (seq_u n)) 0).indicator (fun v => ENNReal.ofReal (h v))
  have hsub : ∀ n : ℕ, Set.Ico (vOfUBar κ_minus (seq_u n)) 0 ⊆ Set.Ico v₀ 0 := by
    intro n v hv
    have hu_le : u_bar0 ≤ seq_u n := by
      dsimp [seq_u]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨le_trans ((strictMono_vOfUBar hκ).monotone hu_le) hv.1, hv.2⟩
  have hg_meas : ∀ n : ℕ, AEMeasurable (g_seq n) μ₀ := by
    intro n
    have hm : AEMeasurable (fun v => ENNReal.ofReal (h v)) μ₀ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hh_int.1.aemeasurable
    exact hm.indicator measurableSet_Ico
  have hg_anti : ∀ᵐ v ∂μ₀, Antitone (fun n => g_seq n v) := by
    refine Filter.Eventually.of_forall fun v m n hmn => ?_
    dsimp [g_seq]
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) v
    intro w hw
    have hu_le : seq_u m ≤ seq_u n := by
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      dsimp [seq_u]; linarith
    exact ⟨le_trans ((strictMono_vOfUBar hκ).monotone hu_le) hw.1, hw.2⟩
  have hg0_fin : ∫⁻ v, g_seq 0 v ∂μ₀ < ⊤ := by
    have hle : ∀ v, g_seq 0 v ≤ ENNReal.ofReal ‖h v‖ := fun v => by
      dsimp [g_seq]
      by_cases hv : v ∈ Set.Ico (vOfUBar κ_minus (seq_u 0)) 0
      · rw [Set.indicator_of_mem hv]
        exact ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
      · rw [Set.indicator_of_notMem hv]; exact zero_le
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    refine lt_of_le_of_lt ?_ hh_int.2
    exact lintegral_mono fun v => ofReal_norm_le_enorm (h v)
  have hpt_zero : ∀ v : ℝ, Tendsto (fun n => g_seq n v) atTop (𝓝 0) := by
    intro v
    by_cases hv_lt : v < 0
    · have h_ev : ∀ᶠ s : ℝ in atTop, v < vOfUBar κ_minus s :=
        (tendsto_vOfUBar_atTop hκ).eventually (lt_mem_nhds hv_lt)
      obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp h_ev
      obtain ⟨N, hN⟩ := exists_nat_gt (S - (u_bar0 + 1))
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici N, Filter.mem_atTop N, fun n hn => ?_⟩
      have hsn : S < seq_u n := by
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [seq_u]; linarith
      have hv_not : v ∉ Set.Ico (vOfUBar κ_minus (seq_u n)) 0 := fun hmem =>
        not_lt_of_ge hmem.1 (hS (seq_u n) hsn.le)
      simp [g_seq, Set.indicator_of_notMem hv_not]
    · have hv_not : ∀ n : ℕ, v ∉ Set.Ico (vOfUBar κ_minus (seq_u n)) 0 :=
        fun n hmem => hv_lt hmem.2
      simp [g_seq, hv_not]
  have htend : Tendsto (fun n => ∫⁻ v, g_seq n v ∂μ₀) atTop (𝓝 (∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂μ₀)) :=
    lintegral_tendsto_of_tendsto_of_antitone hg_meas hg_anti hg0_fin.ne
      (Filter.Eventually.of_forall hpt_zero)
  simp only [lintegral_zero] at htend
  have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε_pos)).exists
  refine ⟨seq_u N, ?_, ?_⟩
  · dsimp [seq_u]; linarith [Nat.cast_nonneg (α := ℝ) N]
  · have heq : ∫⁻ v, g_seq N v ∂μ₀ =
        ∫⁻ v in Set.Ico (vOfUBar κ_minus (seq_u N)) 0, ENNReal.ofReal (h v) := by
      dsimp [g_seq, μ₀]
      rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        Set.inter_eq_left.mpr (hsub N)]
    rwa [← heq]

/-- Complex exponential coercivity near `0`: if `‖z‖ ≤ 1 / 10`, then `4 / 5 ≤ (Complex.exp z).re`
and `‖Complex.exp z‖ ≤ 6 / 5`. -/
lemma complex_exp_re_ge_and_norm_le_of_norm_le_tenth {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    (4 / 5 : ℝ) ≤ (Complex.exp z).re ∧ ‖Complex.exp z‖ ≤ 6 / 5 := by
  have hdist : ‖Complex.exp z - 1‖ ≤ 1 / 5 := by
    have h1 : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ :=
      Complex.norm_exp_sub_one_le (by linarith : ‖z‖ ≤ 1)
    linarith
  have hre : |(Complex.exp z - 1).re| ≤ 1 / 5 :=
    le_trans (Complex.abs_re_le_norm _) hdist
  have hre_ge : (4 / 5 : ℝ) ≤ (Complex.exp z).re := by
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith [(abs_le.mp hre).1]
  have hnorm_le : ‖Complex.exp z‖ ≤ 6 / 5 := by
    have h1 : ‖Complex.exp z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp z - 1‖ := by
      simpa using norm_add_le (1 : ℂ) (Complex.exp z - 1)
    rw [norm_one] at h1
    linarith
  exact ⟨hre_ge, hnorm_le⟩

end TransverseCalculus

/-! ## Section 2: Backward `flow_bv` Horizon Shooting and Incoming Null Generator Curve -/

section BackwardHorizonShooting

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
variable {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
variable {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Smoothness of `s ↦ H.flow_bv u v_ref s ϑ` on `Set.Ioo (-H.δ₀) 0`. -/
lemma contMDiffAt_flow_bv_time
    (H : SphericalOpticalCollar4 g T h_S2)
    {u v_ref s : ℝ} (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hv_ref : v_ref ∈ Set.Ioo (-H.δ₀) 0) (hs : s ∈ Set.Ioo (-H.δ₀) 0) (ϑ : S2) :
    ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ (fun τ => H.flow_bv u v_ref τ ϑ) s := by
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  let p_map : ℝ → Vec2 × S2 := fun τ =>
    (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
     τ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ϑ)
  have hp_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ I₂) ∞ p_map s :=
    ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt).prodMk
      contMDiffAt_const
  have hp_mem : p_map s ∈ U_uv ×ˢ Set.univ := ⟨⟨by simp [p_map, hu], by simp [p_map, hs]⟩, trivial⟩
  have hfl := (H.hflow_bv_smooth v_ref hv_ref).contMDiffAt
    ((hU_open.prod isOpen_univ).mem_nhds hp_mem)
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞
      (fun τ : ℝ => H.flow_bv ((p_map τ).1 0) v_ref ((p_map τ).1 1) (p_map τ).2) s :=
    hfl.comp s hp_cm
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by simp [p_map])

/-- Smoothness of `z ↦ H.flow_bv u v_ref s z` on `S2`. -/
lemma contMDiff_flow_bv_space
    (H : SphericalOpticalCollar4 g T h_S2)
    {u v_ref s : ℝ} (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hv_ref : v_ref ∈ Set.Ioo (-H.δ₀) 0) (hs : s ∈ Set.Ioo (-H.δ₀) 0) :
    ContMDiff I₂ I₂ ∞ (fun z : S2 => H.flow_bv u v_ref s z) := by
  intro z
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  let uv_s : Vec2 :=
    u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let p_z : S2 → Vec2 × S2 := fun z' => (uv_s, z')
  have hp_mem : p_z z ∈ U_uv ×ˢ Set.univ := ⟨⟨by simp [p_z, uv_s, hu], by simp [p_z, uv_s, hs]⟩, trivial⟩
  have hfl := (H.hflow_bv_smooth v_ref hv_ref).contMDiffAt
    ((hU_open.prod isOpen_univ).mem_nhds hp_mem)
  have hcomp : ContMDiffAt I₂ I₂ ∞
      (fun z' : S2 => H.flow_bv ((p_z z').1 0) v_ref ((p_z z').1 1) (p_z z').2) z :=
    hfl.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z' => by simp [p_z, uv_s])

/-- Chart-coordinate velocity of `τ ↦ H.e_chart i (H.flow_bv u v_ref τ ϑ)` whenever the trajectory
passes through `(H.e_chart i).source`. -/
lemma hasDerivAt_e_chart_flow_bv
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u v_ref s : ℝ} {ϑ : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hv_ref : v_ref ∈ Set.Ioo (-H.δ₀) 0) (hs : s ∈ Set.Ioo (-H.δ₀) 0)
    (hsrc : H.flow_bv u v_ref s ϑ ∈ (H.e_chart i).source) :
    let y_s := H.e_chart i (H.flow_bv u v_ref s ϑ)
    HasDerivAt (fun τ => H.e_chart i (H.flow_bv u v_ref τ ϑ))
      (mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y_s)
        (H.b_v u s ((H.e_chart i).symm y_s))) s := by
  intro y_s
  let α : ℝ → S2 := fun τ => H.flow_bv u v_ref τ ϑ
  have hα_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞ α s := contMDiffAt_flow_bv_time H hu hv_ref hs ϑ
  have he_cm : ContMDiffAt I₂ I₂ ∞ (H.e_chart i) (α s) :=
    contMDiffAt_of_mem_maximalAtlas (H.he_chart_atlas i) hsrc
  have hcomp_md := (he_cm.mdifferentiableAt (by simp)).comp s (hα_cm.mdifferentiableAt (by simp))
  have hcomp_mf := mfderiv_comp s (he_cm.mdifferentiableAt (by simp))
    (hα_cm.mdifferentiableAt (by simp))
  let one_s : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
  have happ := congrArg (fun L => L one_s) hcomp_mf
  change mfderiv 𝓘(ℝ, ℝ) I₂ (fun τ => H.e_chart i (α τ)) s one_s =
    mfderiv I₂ I₂ (H.e_chart i) (α s) (curveVelocity (I := I₂) α s) at happ
  rw [H.hflow_bv_vel u hu v_ref hv_ref s hs ϑ] at happ
  have hsymm : (H.e_chart i).symm y_s = α s := (H.e_chart i).left_inv hsrc
  have hdiff : DifferentiableAt ℝ (fun τ => H.e_chart i (α τ)) s :=
    mdifferentiableAt_iff_differentiableAt.mp hcomp_md
  have hhd := hdiff.hasDerivAt
  have hmf_eq : mfderiv 𝓘(ℝ, ℝ) I₂ (fun τ => H.e_chart i (α τ)) s one_s =
      deriv (fun τ => H.e_chart i (α τ)) s := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun τ => H.e_chart i (α τ)) s (1 : ℝ) = _
    rw [hhd.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  rw [← hmf_eq, happ] at hhd
  refine hhd.congr_deriv ?_
  exact congrArg (fun z' : S2 => mfderiv I₂ I₂ (H.e_chart i) z' (H.b_v u s z')) hsymm.symm

/-- Backward `flow_bv` horizon shooting: given `y_lim = H.e_chart i ϑ_lim`, `closedBall y_lim r₀ ⊆ target`,
and uniform bounds `‖bv_c u s y‖ ≤ C_H` and `‖fderiv_y (bv_c u s) y‖ ≤ C_H` for `s ∈ [v₁, 0)` and
`y ∈ closedBall y_lim r₀`, if `|v₁| * C_H ≤ min (r₀ / 4) (1 / 2)` (`-H.δ₀ < v₁ < 0`), there exists
`ϑ_init ∈ (H.e_chart i).source` such that `ϑ_gen(s) := H.flow_bv u v₁ s ϑ_init` stays inside
`(H.e_chart i).source` for all `s ∈ Set.Ico v₁ 0`, `H.e_chart i (ϑ_gen s) ∈ closedBall y_lim (r₀ / 4)`,
and `‖H.e_chart i (ϑ_gen s) - y_lim‖ ≤ C_H * |s|`. -/
lemma exists_incoming_generator_to_horizon
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u v₁ r₀ C_H : ℝ} {ϑ_lim : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hv₁ : v₁ ∈ Set.Ioo (-H.δ₀) 0)
    (hr₀ : 0 < r₀) (hC_H : 0 < C_H)
    (hϑ_lim : ϑ_lim ∈ (H.e_chart i).source)
    (hball_sub : Metric.closedBall (H.e_chart i ϑ_lim) r₀ ⊆ (H.e_chart i).target)
    (hbv_norm : ∀ s ∈ Set.Ico v₁ 0, ∀ y ∈ Metric.closedBall (H.e_chart i ϑ_lim) r₀,
      ‖(show Vec2 from mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y)
        (H.b_v u s ((H.e_chart i).symm y)))‖ ≤ C_H)
    (hbv_fderiv : ∀ s ∈ Set.Ico v₁ 0, ∀ y ∈ Metric.closedBall (H.e_chart i ϑ_lim) r₀,
      ‖fderiv ℝ (fun y' : Vec2 =>
        (show Vec2 from mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y')
          (H.b_v u s ((H.e_chart i).symm y')))) y‖ ≤ C_H)
    (hv₁_small_r : |v₁| * C_H ≤ r₀ / 4)
    (hv₁_small_half : |v₁| * C_H ≤ 1 / 2) :
    let y_lim := H.e_chart i ϑ_lim
    ∃ ϑ_init ∈ (H.e_chart i).source,
      ∀ s ∈ Set.Ico v₁ 0,
        let ϑ_s := H.flow_bv u v₁ s ϑ_init
        ϑ_s ∈ (H.e_chart i).source ∧
        H.e_chart i ϑ_s ∈ Metric.closedBall y_lim (r₀ / 4) ∧
        ‖H.e_chart i ϑ_s - y_lim‖ ≤ C_H * |s| := by
  intro y_lim
  let bv_c : ℝ → Vec2 → Vec2 := fun s y =>
    mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y) (H.b_v u s ((H.e_chart i).symm y))
  have hy_lim_tgt : y_lim ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ_lim
  have hhalf_sub : Metric.closedBall y_lim (r₀ / 2) ⊆ Metric.closedBall y_lim r₀ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hquarter_sub : Metric.closedBall y_lim (r₀ / 4) ⊆ Metric.closedBall y_lim r₀ :=
    Metric.closedBall_subset_closedBall (by linarith)
  let K_half : Set S2 := (H.e_chart i).symm '' Metric.closedBall y_lim (r₀ / 2)
  have hK_half_compact : IsCompact K_half :=
    (isCompact_closedBall y_lim (r₀ / 2)).image_of_continuousOn
      ((H.e_chart i).continuousOn_symm.mono (hhalf_sub.trans hball_sub))
  have hK_half_closed : IsClosed K_half := hK_half_compact.isClosed
  have hmem_K_half_iff : ∀ z : S2,
      z ∈ K_half ↔ z ∈ (H.e_chart i).source ∧ H.e_chart i z ∈ Metric.closedBall y_lim (r₀ / 2) := by
    intro z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy_tgt : y ∈ (H.e_chart i).target := hball_sub (hhalf_sub hy)
      exact ⟨(H.e_chart i).map_target hy_tgt, by rwa [(H.e_chart i).right_inv hy_tgt]⟩
    · rintro ⟨hz_src, hz_ball⟩
      exact ⟨H.e_chart i z, hz_ball, (H.e_chart i).left_inv hz_src⟩
  -- Step 1: For every `v ∈ (v₁, 0)`, backward trajectory `s ↦ flow_bv u v s ϑ_lim` stays in `closedBall y_lim (r₀ / 4)`
  have hback_stay : ∀ v ∈ Set.Ioo v₁ 0, ∀ s ∈ Set.Icc v₁ v,
      H.flow_bv u v s ϑ_lim ∈ (H.e_chart i).source ∧
      ‖H.e_chart i (H.flow_bv u v s ϑ_lim) - y_lim‖ ≤ C_H * (v - s) ∧
      H.e_chart i (H.flow_bv u v s ϑ_lim) ∈ Metric.closedBall y_lim (r₀ / 4) := by
    intro v hv
    have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_trans hv₁.1 hv.1, hv.2⟩
    let φ_v : ℝ → S2 := fun s => H.flow_bv u v s ϑ_lim
    have hφ_cont : ∀ τ ∈ Set.Ioo (-H.δ₀) 0, ContinuousAt φ_v τ :=
      fun τ hτ => (contMDiffAt_flow_bv_time H hu hv_col hτ ϑ_lim).continuousAt
    have hφ_v_eq : φ_v v = ϑ_lim := H.hflow_bv_id u hu v hv_col ϑ_lim
    let S_exit : Set ℝ := {s ∈ Set.Icc v₁ v | φ_v s ∉ K_half}
    have hS_empty : S_exit = ∅ := by
      by_contra hne
      have hne' : S_exit.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
      have hS_bdd : BddAbove S_exit := ⟨v, fun s hs => hs.1.2⟩
      let s_star : ℝ := sSup S_exit
      have hs_ge : v₁ ≤ s_star := le_csSup_of_le hS_bdd hne'.some_mem (hne'.some_mem).1.1
      have hs_le : s_star ≤ v := csSup_le hne' fun s hs => hs.1.2
      have hs_col : s_star ∈ Set.Ioo (-H.δ₀) 0 :=
        ⟨lt_of_lt_of_le hv₁.1 hs_ge, lt_of_le_of_lt hs_le hv.2⟩
      -- Near `v`, `φ_v τ ∈ K_half`, so `s_star < v`
      have hopen_ball_pre : ∀ᶠ τ in 𝓝 v, φ_v τ ∈ K_half := by
        have h1 : ∀ᶠ τ in 𝓝 v, φ_v τ ∈ (H.e_chart i).source :=
          (hφ_cont v hv_col).eventually
            (by rw [hφ_v_eq]; exact (H.e_chart i).open_source.mem_nhds hϑ_lim)
        have he_cont : ContinuousAt (fun τ => H.e_chart i (φ_v τ)) v :=
          ((H.e_chart i).continuousAt (by rw [hφ_v_eq]; exact hϑ_lim)).comp (hφ_cont v hv_col)
        have h2 : ∀ᶠ τ in 𝓝 v, H.e_chart i (φ_v τ) ∈ Metric.ball y_lim (r₀ / 2) := by
          have hball_y : (fun τ => H.e_chart i (φ_v τ)) v ∈ Metric.ball y_lim (r₀ / 2) := by
            dsimp [y_lim]; rw [hφ_v_eq]; exact Metric.mem_ball_self (by linarith)
          exact he_cont.eventually (Metric.isOpen_ball.mem_nhds hball_y)
        filter_upwards [h1, h2] with τ hτ1 hτ2
        exact (hmem_K_half_iff (φ_v τ)).mpr ⟨hτ1, Metric.ball_subset_closedBall hτ2⟩
      obtain ⟨δ_v, hδ_v_pos, hδ_v_ball⟩ := Metric.eventually_nhds_iff.mp hopen_ball_pre
      have hs_lt_v : s_star < v := by
        refine lt_of_le_of_ne hs_le fun heq => ?_
        obtain ⟨s', hs'_mem, hs'_gt⟩ := exists_lt_of_lt_csSup hne' (show v - δ_v < s_star by linarith)
        have hdist : dist s' v < δ_v := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hs'_mem.1.2])]
          linarith
        exact hs'_mem.2 (hδ_v_ball hdist)
      -- For `τ ∈ (s_star, v]`, `φ_v τ ∈ K_half`; by closedness of `K_half`, `φ_v s_star ∈ K_half`
      have hIoc_in : ∀ τ ∈ Set.Ioc s_star v, φ_v τ ∈ K_half := by
        intro τ hτ
        by_contra hnot
        have hmem : τ ∈ S_exit := ⟨⟨le_trans hs_ge hτ.1.le, hτ.2⟩, hnot⟩
        exact not_lt_of_ge (le_csSup hS_bdd hmem) hτ.1
      have hstar_in : φ_v s_star ∈ K_half := by
        have hnhds_ne : (nhdsWithin s_star (Set.Ioc s_star v)).NeBot := by
          refine Filter.neBot_iff.mpr fun hemp => ?_
          have hmem : (∅ : Set ℝ) ∈ nhdsWithin s_star (Set.Ioc s_star v) :=
            Filter.empty_mem_iff_bot.mpr hemp
          rw [mem_nhdsWithin] at hmem
          obtain ⟨U, hU_open, hs_U, hsub_empty⟩ := hmem
          obtain ⟨δ_s, hδ_s_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open s_star hs_U
          let t_mid := s_star + min (v - s_star) (δ_s / 2) / 2
          have hpos_m : 0 < min (v - s_star) (δ_s / 2) :=
            lt_min (by linarith) (half_pos hδ_s_pos)
          have ht_U : t_mid ∈ U := by
            apply hball_U
            rw [Metric.mem_ball, Real.dist_eq]
            have hle_d : min (v - s_star) (δ_s / 2) ≤ δ_s / 2 := min_le_right _ _
            have hdiff_pos : 0 < t_mid - s_star := by dsimp [t_mid]; linarith
            rw [abs_of_pos hdiff_pos]
            dsimp [t_mid]; linarith
          have ht_Ioc : t_mid ∈ Set.Ioc s_star v := by
            have hle_v : min (v - s_star) (δ_s / 2) ≤ v - s_star := min_le_left _ _
            dsimp [t_mid]
            exact ⟨by linarith, by linarith⟩
          exact Set.notMem_empty t_mid (hsub_empty ⟨ht_U, ht_Ioc⟩)
        have hev : ∀ᶠ τ in nhdsWithin s_star (Set.Ioc s_star v), φ_v τ ∈ K_half :=
          eventually_nhdsWithin_of_forall hIoc_in
        exact hK_half_closed.mem_of_tendsto ((hφ_cont s_star hs_col).tendsto.mono_left nhdsWithin_le_nhds) hev
      have hIcc_in : ∀ τ ∈ Set.Icc s_star v,
          φ_v τ ∈ (H.e_chart i).source ∧
          H.e_chart i (φ_v τ) ∈ Metric.closedBall y_lim (r₀ / 2) := by
        intro τ hτ
        rcases eq_or_lt_of_le hτ.1 with rfl | hgt
        · exact (hmem_K_half_iff _).mp hstar_in
        · exact (hmem_K_half_iff _).mp (hIoc_in τ ⟨hgt, hτ.2⟩)
      -- Mean value inequality on `[s_star, v]` gives `‖H.e_chart i (φ_v s_star) - y_lim‖ ≤ r₀ / 4 < r₀ / 2`
      have hdiff_on : ∀ τ ∈ Set.Icc s_star v,
          HasDerivWithinAt (fun t => H.e_chart i (φ_v t)) (bv_c τ (H.e_chart i (φ_v τ)))
            (Set.Icc s_star v) τ := by
        intro τ hτ
        have hτ_col : τ ∈ Set.Ioo (-H.δ₀) 0 :=
          ⟨lt_of_lt_of_le hs_col.1 hτ.1, lt_of_le_of_lt hτ.2 hv.2⟩
        exact (hasDerivAt_e_chart_flow_bv H i hu hv_col hτ_col (hIcc_in τ hτ).1).hasDerivWithinAt
      have hbound_on : ∀ τ ∈ Set.Icc s_star v, ‖bv_c τ (H.e_chart i (φ_v τ))‖ ≤ C_H := by
        intro τ hτ
        exact hbv_norm τ ⟨le_trans hs_ge hτ.1, lt_of_le_of_lt hτ.2 hv.2⟩
          (H.e_chart i (φ_v τ)) (hhalf_sub (hIcc_in τ hτ).2)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hdiff_on hbound_on
        (convex_Icc s_star v) (Set.left_mem_Icc.mpr hs_lt_v.le) (Set.right_mem_Icc.mpr hs_lt_v.le)
      rw [hφ_v_eq] at hmvt
      have hv_sub_le : v - s_star ≤ |v₁| := by
        rw [abs_of_neg hv₁.2]; linarith [hs_ge, hv.2]
      have hstar_quarter : ‖H.e_chart i (φ_v s_star) - y_lim‖ ≤ r₀ / 4 := by
        have h1 : ‖y_lim - H.e_chart i (φ_v s_star)‖ ≤ C_H * |v₁| := by
          calc ‖y_lim - H.e_chart i (φ_v s_star)‖
              ≤ C_H * ‖v - s_star‖ := hmvt
            _ = C_H * (v - s_star) := by rw [Real.norm_of_nonneg (by linarith)]
            _ ≤ C_H * |v₁| := mul_le_mul_of_nonneg_left hv_sub_le hC_H.le
        rw [norm_sub_rev] at h1
        linarith
      -- Openness around `s_star` contradicts `s_star = sSup S_exit`
      have hstar_open : ∀ᶠ τ in 𝓝 s_star, φ_v τ ∈ K_half := by
        have hsrc_star := (hIcc_in s_star (Set.left_mem_Icc.mpr hs_lt_v.le)).1
        have h1 : ∀ᶠ τ in 𝓝 s_star, φ_v τ ∈ (H.e_chart i).source :=
          (hφ_cont s_star hs_col).eventually ((H.e_chart i).open_source.mem_nhds hsrc_star)
        have he_cont : ContinuousAt (fun τ => H.e_chart i (φ_v τ)) s_star :=
          ((H.e_chart i).continuousAt hsrc_star).comp (hφ_cont s_star hs_col)
        have hball_mem : H.e_chart i (φ_v s_star) ∈ Metric.ball y_lim (r₀ / 2) := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have h2 : ∀ᶠ τ in 𝓝 s_star, H.e_chart i (φ_v τ) ∈ Metric.ball y_lim (r₀ / 2) :=
          he_cont.eventually (Metric.isOpen_ball.mem_nhds hball_mem)
        filter_upwards [h1, h2] with τ hτ1 hτ2
        exact (hmem_K_half_iff (φ_v τ)).mpr ⟨hτ1, Metric.ball_subset_closedBall hτ2⟩
      obtain ⟨η, hη_pos, hη_ball⟩ := Metric.eventually_nhds_iff.mp hstar_open
      obtain ⟨s', hs'_mem, hs'_gt⟩ := exists_lt_of_lt_csSup hne' (sub_lt_self s_star hη_pos)
      have hs'_le : s' ≤ s_star := le_csSup hS_bdd hs'_mem
      have hdist : dist s' s_star < η := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      exact hs'_mem.2 (hη_ball hdist)
    -- Now `S_exit = ∅`, so `φ_v τ ∈ K_half` on all `[v₁, v]`
    have hAll_in : ∀ τ ∈ Set.Icc v₁ v,
        φ_v τ ∈ (H.e_chart i).source ∧
        H.e_chart i (φ_v τ) ∈ Metric.closedBall y_lim (r₀ / 2) := by
      intro τ hτ
      have hnot : τ ∉ S_exit := by rw [hS_empty]; exact Set.notMem_empty τ
      have hk : φ_v τ ∈ K_half := by
        by_contra hnk; exact hnot ⟨hτ, hnk⟩
      exact (hmem_K_half_iff _).mp hk
    intro s hs
    have hsrc_s := (hAll_in s hs).1
    rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt_v
    · rw [hs_eq] at hsrc_s ⊢
      have hflow_vv : H.flow_bv u v v ϑ_lim = ϑ_lim := hφ_v_eq
      rw [hflow_vv]
      exact ⟨hϑ_lim, by simp [y_lim], Metric.mem_closedBall_self (by linarith)⟩
    · have hdiff_on : ∀ τ ∈ Set.Icc s v,
          HasDerivWithinAt (fun t => H.e_chart i (φ_v t)) (bv_c τ (H.e_chart i (φ_v τ)))
            (Set.Icc s v) τ := by
        intro τ hτ
        have hτ_Icc : τ ∈ Set.Icc v₁ v := ⟨le_trans hs.1 hτ.1, hτ.2⟩
        have hτ_col : τ ∈ Set.Ioo (-H.δ₀) 0 :=
          ⟨lt_of_lt_of_le hv₁.1 hτ_Icc.1, lt_of_le_of_lt hτ.2 hv.2⟩
        exact (hasDerivAt_e_chart_flow_bv H i hu hv_col hτ_col (hAll_in τ hτ_Icc).1).hasDerivWithinAt
      have hbound_on : ∀ τ ∈ Set.Icc s v, ‖bv_c τ (H.e_chart i (φ_v τ))‖ ≤ C_H := by
        intro τ hτ
        have hτ_Icc : τ ∈ Set.Icc v₁ v := ⟨le_trans hs.1 hτ.1, hτ.2⟩
        exact hbv_norm τ ⟨hτ_Icc.1, lt_of_le_of_lt hτ.2 hv.2⟩ _
          (hhalf_sub (hAll_in τ hτ_Icc).2)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        hdiff_on hbound_on
        (convex_Icc s v) (Set.left_mem_Icc.mpr hs_lt_v.le) (Set.right_mem_Icc.mpr hs_lt_v.le)
      rw [hφ_v_eq, norm_sub_rev, Real.norm_of_nonneg (by linarith)] at hmvt
      have hv_sub_le : v - s ≤ |v₁| := by
        rw [abs_of_neg hv₁.2]; linarith [hs.1, hv.2]
      have hquarter : H.e_chart i (φ_v s) ∈ Metric.closedBall y_lim (r₀ / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : C_H * (v - s) ≤ C_H * |v₁| := mul_le_mul_of_nonneg_left hv_sub_le hC_H.le
        linarith
      exact ⟨hsrc_s, hmvt, hquarter⟩
  -- Step 2: Contraction Cauchy estimate `‖y_v(v₁) - y_{v'}(v₁)‖ ≤ 2 * C_H * |v - v'|` for `v, v' ∈ (v₁, 0)`
  let y_shoot : ℝ → Vec2 := fun v => H.e_chart i (H.flow_bv u v v₁ ϑ_lim)
  have hshoot_lip : ∀ v_a ∈ Set.Ioo v₁ 0, ∀ v_b ∈ Set.Ioo v₁ 0, v_a ≤ v_b →
      ‖y_shoot v_b - y_shoot v_a‖ ≤ 2 * C_H * (v_b - v_a) := by
    intro v_a hva v_b hvb hv_ab
    rcases eq_or_lt_of_le hv_ab with rfl | hv_lt
    · simp
    let y_a : ℝ → Vec2 := fun s => H.e_chart i (H.flow_bv u v_a s ϑ_lim)
    let y_b : ℝ → Vec2 := fun s => H.e_chart i (H.flow_bv u v_b s ϑ_lim)
    let diff_ab : ℝ → Vec2 := fun s => y_b s - y_a s
    have hva_col : v_a ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_trans hv₁.1 hva.1, hva.2⟩
    have hvb_col : v_b ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_trans hv₁.1 hvb.1, hvb.2⟩
    have hdiff_cont : ContinuousOn (fun s => ‖diff_ab s‖) (Set.Icc v₁ v_a) := by
      intro s hs
      have hs_col : s ∈ Set.Ioo (-H.δ₀) 0 :=
        ⟨lt_of_lt_of_le hv₁.1 hs.1, lt_of_le_of_lt hs.2 hva.2⟩
      have ha_d := hasDerivAt_e_chart_flow_bv H i hu hva_col hs_col (hback_stay v_a hva s hs).1
      have hb_d := hasDerivAt_e_chart_flow_bv H i hu hvb_col hs_col
        (hback_stay v_b hvb s ⟨hs.1, le_trans hs.2 hv_ab⟩).1
      exact ((hb_d.sub ha_d).continuousAt.norm).continuousWithinAt
    have hIcc_ne : (Set.Icc v₁ v_a).Nonempty := Set.nonempty_Icc.mpr hva.1.le
    obtain ⟨s_max, hs_max_mem, hs_max_sup⟩ :=
      isCompact_Icc.exists_isMaxOn hIcc_ne hdiff_cont
    let M_ab : ℝ := ‖diff_ab s_max‖
    have hM_nn : 0 ≤ M_ab := norm_nonneg _
    have hM_bound : ∀ τ ∈ Set.Icc v₁ v_a, ‖diff_ab τ‖ ≤ M_ab :=
      fun τ hτ => isMaxOn_iff.mp hs_max_sup τ hτ
    -- Bound at `s_max` via MVT on `[s_max, v_a]`
    have hdiff_va : ‖diff_ab v_a‖ ≤ C_H * (v_b - v_a) := by
      have hya_va : y_a v_a = y_lim := by
        dsimp [y_a]; rw [H.hflow_bv_id u hu v_a hva_col ϑ_lim]
      dsimp [diff_ab]
      rw [hya_va]
      exact (hback_stay v_b hvb v_a ⟨hva.1.le, hv_ab⟩).2.1
    have hM_le : M_ab ≤ 2 * C_H * (v_b - v_a) := by
      rcases eq_or_lt_of_le hs_max_mem.2 with hs_eq | hs_lt_va
      · dsimp [M_ab]; rw [hs_eq]
        have : 0 ≤ C_H * (v_b - v_a) := mul_nonneg hC_H.le (by linarith)
        linarith
      · have hderiv_diff : ∀ τ ∈ Set.Icc s_max v_a,
            HasDerivWithinAt diff_ab (bv_c τ (y_b τ) - bv_c τ (y_a τ))
              (Set.Icc s_max v_a) τ := by
          intro τ hτ
          have hτ_a : τ ∈ Set.Icc v₁ v_a := ⟨le_trans hs_max_mem.1 hτ.1, hτ.2⟩
          have hτ_b : τ ∈ Set.Icc v₁ v_b := ⟨hτ_a.1, le_trans hτ.2 hv_ab⟩
          have hτ_col : τ ∈ Set.Ioo (-H.δ₀) 0 :=
            ⟨lt_of_lt_of_le hv₁.1 hτ_a.1, lt_of_le_of_lt hτ.2 hva.2⟩
          have ha_d := hasDerivAt_e_chart_flow_bv H i hu hva_col hτ_col
            (hback_stay v_a hva τ hτ_a).1
          have hb_d := hasDerivAt_e_chart_flow_bv H i hu hvb_col hτ_col
            (hback_stay v_b hvb τ hτ_b).1
          exact (hb_d.sub ha_d).hasDerivWithinAt
        have hbv_lip_step : ∀ τ ∈ Set.Icc s_max v_a,
            ‖bv_c τ (y_b τ) - bv_c τ (y_a τ)‖ ≤ C_H * M_ab := by
          intro τ hτ
          have hτ_a : τ ∈ Set.Icc v₁ v_a := ⟨le_trans hs_max_mem.1 hτ.1, hτ.2⟩
          have hτ_b : τ ∈ Set.Icc v₁ v_b := ⟨hτ_a.1, le_trans hτ.2 hv_ab⟩
          have hτ_Ico : τ ∈ Set.Ico v₁ 0 := ⟨hτ_a.1, lt_of_le_of_lt hτ.2 hva.2⟩
          have hya_mem : y_a τ ∈ Metric.closedBall y_lim r₀ :=
            hquarter_sub (hback_stay v_a hva τ hτ_a).2.2
          have hyb_mem : y_b τ ∈ Metric.closedBall y_lim r₀ :=
            hquarter_sub (hback_stay v_b hvb τ hτ_b).2.2
          have hbv_diff_at : ∀ y' ∈ Metric.closedBall y_lim r₀, DifferentiableAt ℝ (bv_c τ) y' := by
            intro y' hy'
            have hz' : mkCollarVec4 u τ y' ∈ (collarChart4 H i).target :=
              ⟨hu, ⟨lt_of_lt_of_le hv₁.1 hτ_Ico.1, hτ_Ico.2⟩,
               by simpa [angProj4_mkCollarVec4] using hball_sub hy'⟩
            let L_ι : Vec2 →L[ℝ] Vec4 :=
              (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 2) +
              (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (basisVec4 3)
            have hι_fd : HasFDerivAt (fun y'' : Vec2 => mkCollarVec4 u τ y'') L_ι y' :=
              ((L_ι.hasFDerivAt (x := y')).const_add (mkCollarVec4 u τ 0)).congr_of_eventuallyEq
                (Filter.Eventually.of_forall fun y'' => by
                  ext μ; fin_cases μ <;> simp [L_ι, mkCollarVec4, mkVec4, basisVec4_apply])
            have hcD : ∀ D : Fin 2,
                HasFDerivAt (fun y'' => bv_chart H i (mkCollarVec4 u τ y'') D)
                  ((fderiv ℝ (fun w => bv_chart H i w D) (mkCollarVec4 u τ y')).comp L_ι) y' := by
              intro D
              have hdD := ((contDiffAt_bv_chart_coord H i D hz').differentiableAt (by simp)).hasFDerivAt
              exact hdD.comp y' hι_fd
            let S_bv : ℝ × ℝ →L[ℝ] Vec2 :=
              (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
            have hcomp := (S_bv.hasFDerivAt
              (x := (bv_chart H i (mkCollarVec4 u τ y') 0,
                     bv_chart H i (mkCollarVec4 u τ y') 1))).comp y' ((hcD 0).prodMk (hcD 1))
            have hfd : HasFDerivAt (bv_c τ) _ y' :=
              hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y'' => by
                have h1 : bv_c τ y'' = bv_chart H i (mkCollarVec4 u τ y'') := by
                  unfold bv_chart
                  dsimp only [bv_c]
                  rw [mkCollarVec4_zero, mkCollarVec4_one]
                  exact congrArg
                    (fun w : Vec2 =>
                      mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm w)
                        (H.b_v u τ ((H.e_chart i).symm w)))
                    (angProj4_mkCollarVec4 u τ y'').symm
                rw [h1]
                ext D; fin_cases D <;> simp [S_bv])
            exact hfd.differentiableAt
          have hmvt_y := norm_sub_le_of_norm_fderiv_le_closedBall
            hbv_diff_at (fun y' hy' => hbv_fderiv τ hτ_Ico y' hy') hya_mem hyb_mem
          calc ‖bv_c τ (y_b τ) - bv_c τ (y_a τ)‖
              ≤ C_H * ‖diff_ab τ‖ := hmvt_y
            _ ≤ C_H * M_ab := mul_le_mul_of_nonneg_left (hM_bound τ hτ_a) hC_H.le
        have hmvt_s := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          hderiv_diff hbv_lip_step
          (convex_Icc s_max v_a)
          (Set.left_mem_Icc.mpr hs_lt_va.le) (Set.right_mem_Icc.mpr hs_lt_va.le)
        rw [Real.norm_of_nonneg (by linarith)] at hmvt_s
        have hlen : v_a - s_max ≤ |v₁| := by
          rw [abs_of_neg hv₁.2]; linarith [hs_max_mem.1, hva.2]
        have hsub_le : ‖diff_ab v_a - diff_ab s_max‖ ≤ (1 / 2 : ℝ) * M_ab := by
          calc ‖diff_ab v_a - diff_ab s_max‖
              ≤ (C_H * M_ab) * (v_a - s_max) := hmvt_s
            _ ≤ (C_H * M_ab) * |v₁| := mul_le_mul_of_nonneg_left hlen (mul_nonneg hC_H.le hM_nn)
            _ = (|v₁| * C_H) * M_ab := by ring
            _ ≤ (1 / 2 : ℝ) * M_ab := mul_le_mul_of_nonneg_right hv₁_small_half hM_nn
        have htri : M_ab ≤ ‖diff_ab v_a‖ + ‖diff_ab s_max - diff_ab v_a‖ := by
          dsimp [M_ab]
          simpa using norm_add_le (diff_ab v_a) (diff_ab s_max - diff_ab v_a)
        rw [norm_sub_rev] at hsub_le
        linarith
    calc ‖y_shoot v_b - y_shoot v_a‖
        = ‖diff_ab v₁‖ := rfl
      _ ≤ M_ab := hM_bound v₁ ⟨le_rfl, hva.1.le⟩
      _ ≤ 2 * C_H * (v_b - v_a) := hM_le
  -- Step 3: Extract `y_init = lim_{v → 0⁻} y_shoot v ∈ closedBall y_lim (r₀ / 4)` via Cauchy completeness
  have hnhds_ne : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot := by
    refine Filter.neBot_iff.mpr fun hemp => ?_
    have hmem : (∅ : Set ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
      Filter.empty_mem_iff_bot.mpr hemp
    rw [mem_nhdsWithin] at hmem
    obtain ⟨U, hU_open, h0_U, hsub_empty⟩ := hmem
    obtain ⟨δ_u, hδ_u_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
    have hx_U : -(δ_u / 2) ∈ U := by
      apply hball_U
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ_u_pos)]
      linarith
    have hx_neg : -(δ_u / 2) ∈ Set.Iio (0 : ℝ) := by
      change -(δ_u / 2) < 0; linarith
    exact Set.notMem_empty (-(δ_u / 2)) (hsub_empty ⟨hx_U, hx_neg⟩)
  have hcauchy : Cauchy (Filter.map y_shoot (nhdsWithin (0 : ℝ) (Set.Iio 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let δ_c : ℝ := min (|v₁| / 2) (ε / (4 * C_H))
    have hδ_c_pos : 0 < δ_c := lt_min (by rw [abs_of_neg hv₁.2]; linarith [hv₁.2])
      (div_pos hε (by linarith))
    have hmem_nhds : Set.Ioo (-δ_c) 0 ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioo (-δ_c) δ_c, isOpen_Ioo, ⟨by linarith, hδ_c_pos⟩, ?_⟩
      intro v hv
      exact ⟨hv.1.1, hv.2⟩
    refine ⟨y_shoot '' Set.Ioo (-δ_c) 0, Filter.image_mem_map hmem_nhds, ?_⟩
    rintro _ ⟨v_a, hva, rfl⟩ _ ⟨v_b, hvb, rfl⟩
    have hv1_lt : v₁ < -δ_c := by
      have : δ_c ≤ |v₁| / 2 := min_le_left _ _
      rw [abs_of_neg hv₁.2] at this; linarith [hv₁.2]
    have hva_Ioo : v_a ∈ Set.Ioo v₁ 0 := ⟨lt_trans hv1_lt hva.1, hva.2⟩
    have hvb_Ioo : v_b ∈ Set.Ioo v₁ 0 := ⟨lt_trans hv1_lt hvb.1, hvb.2⟩
    have hdist_le : ‖y_shoot v_a - y_shoot v_b‖ ≤ 2 * C_H * |v_a - v_b| := by
      rcases le_total v_a v_b with hab | hba
      · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]
        exact hshoot_lip v_a hva_Ioo v_b hvb_Ioo hab
      · rw [abs_of_nonneg (by linarith)]
        exact hshoot_lip v_b hvb_Ioo v_a hva_Ioo hba
    have habs_lt : |v_a - v_b| < δ_c := by
      rw [abs_lt]; constructor <;> linarith [hva.1, hva.2, hvb.1, hvb.2]
    have hδ_le : δ_c ≤ ε / (4 * C_H) := min_le_right _ _
    rw [dist_eq_norm]
    calc ‖y_shoot v_a - y_shoot v_b‖
        ≤ 2 * C_H * |v_a - v_b| := hdist_le
      _ < 2 * C_H * (ε / (4 * C_H)) := by
          refine mul_lt_mul_of_pos_left (lt_of_lt_of_le habs_lt hδ_le) (by linarith)
      _ = ε / 2 := by field_simp [hC_H.ne']; ring
      _ < ε := by linarith
  obtain ⟨y_init, hy_init_lim⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  have hy_init_ball : y_init ∈ Metric.closedBall y_lim (r₀ / 4) := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hy_init_lim ?_
    have hev : ∀ᶠ v in nhdsWithin (0 : ℝ) (Set.Iio 0), v ∈ Set.Ioo v₁ 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hv₁.2] with v hv_gt hv_lt
      exact ⟨hv_gt, hv_lt⟩
    filter_upwards [hev] with v hv
    exact (hback_stay v hv v₁ ⟨le_rfl, hv.1.le⟩).2.2
  have hy_init_tgt : y_init ∈ (H.e_chart i).target := hball_sub (hquarter_sub hy_init_ball)
  let ϑ_init : S2 := (H.e_chart i).symm y_init
  have hϑ_init_src : ϑ_init ∈ (H.e_chart i).source := (H.e_chart i).map_target hy_init_tgt
  have hϑ_shoot_lim : Tendsto (fun v => H.flow_bv u v v₁ ϑ_lim)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 ϑ_init) := by
    have hcont_symm : ContinuousAt (H.e_chart i).symm y_init :=
      (H.e_chart i).continuousAt_symm hy_init_tgt
    have hcomp := hcont_symm.tendsto.comp hy_init_lim
    refine hcomp.congr' ?_
    have hev : ∀ᶠ v in nhdsWithin (0 : ℝ) (Set.Iio 0), v ∈ Set.Ioo v₁ 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hv₁.2] with v hv_gt hv_lt
      exact ⟨hv_gt, hv_lt⟩
    filter_upwards [hev] with v hv
    dsimp [Function.comp, y_shoot]
    exact (H.e_chart i).left_inv (hback_stay v hv v₁ ⟨le_rfl, hv.1.le⟩).1
  -- Step 4: Verify `ϑ_gen(s) = flow_bv u v₁ s ϑ_init` satisfies the uniform linear bound for all `s ∈ [v₁, 0)`
  refine ⟨ϑ_init, hϑ_init_src, fun s hs => ?_⟩
  have hs_col : s ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁.1 hs.1, hs.2⟩
  let ϑ_s := H.flow_bv u v₁ s ϑ_init
  have hflow_s_cont : Continuous (fun z : S2 => H.flow_bv u v₁ s z) :=
    (contMDiff_flow_bv_space H hu hv₁ hs_col).continuous
  have hlim_s : Tendsto (fun v => H.flow_bv u v s ϑ_lim)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 ϑ_s) := by
    have h1 := (hflow_s_cont.tendsto ϑ_init).comp hϑ_shoot_lim
    refine h1.congr' ?_
    have hev : ∀ᶠ v in nhdsWithin (0 : ℝ) (Set.Iio 0), v ∈ Set.Ioo s 0 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hs.2] with v hv_gt hv_lt
      exact ⟨hv_gt, hv_lt⟩
    filter_upwards [hev] with v hv
    dsimp [Function.comp]
    have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_trans hs_col.1 hv.1, hv.2⟩
    exact H.hflow_bv_trans u hu v hv_col v₁ hv₁ s hs_col ϑ_lim
  let K_quarter : Set S2 := (H.e_chart i).symm '' Metric.closedBall y_lim (r₀ / 4)
  have hK_quarter_closed : IsClosed K_quarter :=
    ((isCompact_closedBall y_lim (r₀ / 4)).image_of_continuousOn
      ((H.e_chart i).continuousOn_symm.mono (hquarter_sub.trans hball_sub))).isClosed
  have hev_vs : ∀ᶠ v in nhdsWithin (0 : ℝ) (Set.Iio 0),
      v ∈ Set.Ioo v₁ 0 ∧ s ≤ v := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_Ioi.mem_nhds hs.2] with v hv_gt hv_lt
    exact ⟨⟨lt_of_le_of_lt hs.1 hv_gt, hv_lt⟩, hv_gt.le⟩
  have hϑ_s_in_K : ϑ_s ∈ K_quarter := by
    refine hK_quarter_closed.mem_of_tendsto hlim_s ?_
    filter_upwards [hev_vs] with v ⟨hv_Ioo, hs_le_v⟩
    obtain ⟨hsrc_vs, _, hball_vs⟩ := hback_stay v hv_Ioo s ⟨hs.1, hs_le_v⟩
    exact ⟨H.e_chart i (H.flow_bv u v s ϑ_lim), hball_vs, (H.e_chart i).left_inv hsrc_vs⟩
  rcases hϑ_s_in_K with ⟨y_s, hy_s_ball, hy_s_eq⟩
  have hy_s_tgt : y_s ∈ (H.e_chart i).target := hball_sub (hquarter_sub hy_s_ball)
  have hϑ_s_src : ϑ_s ∈ (H.e_chart i).source := by
    rw [← hy_s_eq]; exact (H.e_chart i).map_target hy_s_tgt
  have he_ϑ_s : H.e_chart i ϑ_s = y_s := by
    rw [← hy_s_eq]; exact (H.e_chart i).right_inv hy_s_tgt
  have hnorm_lim : Tendsto (fun v => ‖H.e_chart i (H.flow_bv u v s ϑ_lim) - y_lim‖)
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 ‖H.e_chart i ϑ_s - y_lim‖) :=
    ((((H.e_chart i).continuousAt hϑ_s_src).tendsto.comp hlim_s).sub tendsto_const_nhds).norm
  have hrhs_lim : Tendsto (fun v : ℝ => C_H * (v - s))
      (nhdsWithin (0 : ℝ) (Set.Iio 0)) (𝓝 (C_H * (0 - s))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds).const_mul C_H
  have hbound_s : ‖H.e_chart i ϑ_s - y_lim‖ ≤ C_H * |s| := by
    have hle0 : ‖H.e_chart i ϑ_s - y_lim‖ ≤ C_H * (0 - s) := by
      refine le_of_tendsto_of_tendsto hnorm_lim hrhs_lim ?_
      filter_upwards [hev_vs] with v ⟨hv_Ioo, hs_le_v⟩
      exact (hback_stay v hv_Ioo s ⟨hs.1, hs_le_v⟩).2.1
    rwa [zero_sub, ← abs_of_neg hs.2] at hle0
  dsimp only
  exact ⟨hϑ_s_src, by rwa [he_ϑ_s], hbound_s⟩

/-- Incoming generator velocity in any smooth parametrization. -/
lemma incoming_generator_velocity
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u v₁ s speed : ℝ} {ϑ_init : S2} {V : ℝ → ℝ}
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hder : HasDerivAt V speed s)
    (hv₁_col : v₁ ∈ Set.Ioo (-H.δ₀) 0) (hvs_col : V s ∈ Set.Ioo (-H.δ₀) 0)
    (hsrc : H.flow_bv u v₁ (V s) ϑ_init ∈ (H.e_chart i).source) :
    let σ_u : ℝ → M := fun τ =>
      H.Φ u (V τ) (H.flow_bv u v₁ (V τ) ϑ_init)
    let v_s := V s
    let ϑ_s := H.flow_bv u v₁ v_s ϑ_init
    ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ_u s ∧
    curveVelocity (I := I₄) σ_u s =
      (speed * H.Ω_sq u v_s ϑ_s) • E₄_field H i (σ_u s) := by
  intro σ_u v_s ϑ_s
  let U_uv : Set Vec2 := {uv : Vec2 | uv 0 ∈ Set.Ioo H.u_min H.u_f ∧ uv 1 ∈ Set.Ioo (-H.δ₀) 0}
  have hU_open : IsOpen U_uv :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : _ →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : _ →L[ℝ] ℝ).continuous)
  -- Smoothness of `σ_u` at `s`
  have hfl_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₂ ∞
      (fun τ => H.flow_bv u v₁ (V τ) ϑ_init) s :=
    (contMDiffAt_flow_bv_time H hu hv₁_col hvs_col ϑ_init).comp s
      hV.contMDiff.contMDiffAt
  let p_Φ : ℝ → Vec2 × S2 := fun τ =>
    (u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
     (V τ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
     H.flow_bv u v₁ (V τ) ϑ_init)
  have hp_Φ_cm : ContMDiffAt 𝓘(ℝ, ℝ) (ModelWithCorners.prod I₂ I₂) ∞ p_Φ s :=
    ((contDiff_const.add ((hV.smul contDiff_const))).contMDiff.contMDiffAt).prodMk
      hfl_cm
  have hp_Φ_mem : p_Φ s ∈ U_uv ×ˢ Set.univ :=
    ⟨⟨by simp [p_Φ, hu], by simp [p_Φ]; exact hvs_col⟩, trivial⟩
  have hΦ_at := H.hΦ_smooth.contMDiffAt ((hU_open.prod isOpen_univ).mem_nhds hp_Φ_mem)
  have hσ_cm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ_u s :=
    (hΦ_at.comp s hp_Φ_cm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by simp [σ_u, p_Φ])
  refine ⟨hσ_cm, ?_⟩
  -- Velocity via `collarChart4 H i` pushforward
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hq : σ_u s ∈ c.source := collarChart4_mem_source_of_Φ H i hu hvs_col hsrc
  have hc_md : MDifferentiableAt I₄ I₄ c (σ_u s) :=
    (contMDiffAt_of_mem_maximalAtlas hc hq).mdifferentiableAt (by simp)
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ_u s := hσ_cm.mdifferentiableAt (by simp)
  let z_s : Vec4 := c (σ_u s)
  have hz_eq : z_s = mkCollarVec4 u v_s (H.e_chart i ϑ_s) :=
    collarChart4_apply_Φ H i hu hvs_col
  -- Chart curve `c ∘ σ_u` agrees eventually near `s` with `τ ↦ mkCollarVec4 u (vOfUBar τ) (e_chart i (flow_bv ...))`
  have hev_chart : (c ∘ σ_u) =ᶠ[𝓝 s] fun τ =>
      mkCollarVec4 u (V τ)
        (H.e_chart i (H.flow_bv u v₁ (V τ) ϑ_init)) := by
    have hv_nhds : ∀ᶠ τ in 𝓝 s, V τ ∈ Set.Ioo (-H.δ₀) 0 :=
      hV.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hvs_col)
    filter_upwards [hv_nhds] with τ hτ
    exact collarChart4_apply_Φ H i hu hτ
  let y_u : ℝ → Vec2 := fun τ => H.e_chart i (H.flow_bv u v₁ (V τ) ϑ_init)
  have hy_u_hd : HasDerivAt y_u
      (speed • bv_chart H i z_s) s := by
    have h1 := hasDerivAt_e_chart_flow_bv H i hu hv₁_col hvs_col hsrc
    dsimp only at h1
    have h2 := hder
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s h1 h2
    refine hcomp.congr_deriv ?_
    congr 1
    unfold bv_chart
    rw [hz_eq, mkCollarVec4_zero, mkCollarVec4_one]
    exact congrArg
      (fun w : Vec2 =>
        mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm w)
          (H.b_v u v_s ((H.e_chart i).symm w)))
      (angProj4_mkCollarVec4 u v_s (H.e_chart i ϑ_s)).symm
  let L_σ : ℝ × Vec2 →L[ℝ] Vec4 :=
    (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (basisVec4 1) +
    ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 2) +
    ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 3)
  let L_pair : ℝ →L[ℝ] ℝ × Vec2 :=
    (ContinuousLinearMap.toSpanSingleton ℝ (speed)).prod
      (ContinuousLinearMap.toSpanSingleton ℝ
        (speed • bv_chart H i z_s))
  have hpair_fd : HasFDerivAt (fun τ : ℝ => (V τ, y_u τ)) L_pair s :=
    (hder).hasFDerivAt.prodMk hy_u_hd.hasFDerivAt
  have hlin_fd : HasFDerivAt (fun p : ℝ × Vec2 => mkCollarVec4 u 0 0 + L_σ p)
      L_σ (V s, y_u s) :=
    (L_σ.hasFDerivAt (x := (V s, y_u s))).const_add (mkCollarVec4 u 0 0)
  have hchart_fd : HasFDerivAt (c ∘ σ_u) (L_σ.comp L_pair) s := by
    refine (hlin_fd.comp s hpair_fd).congr_of_eventuallyEq ?_
    filter_upwards [hev_chart] with τ hτ
    rw [hτ]
    ext μ; fin_cases μ <;> simp [L_σ, y_u, mkCollarVec4, mkVec4, basisVec4_apply]
  have hpush_vel : mfderiv I₄ I₄ c (σ_u s) (curveVelocity (I := I₄) σ_u s) =
      speed •
        (basisVec4 1 + bv_chart H i z_s 0 • basisVec4 2 + bv_chart H i z_s 1 • basisVec4 3) := by
    unfold curveVelocity
    let one_s : TangentSpace 𝓘(ℝ, ℝ) s := (1 : ℝ)
    have hcomp := congrArg (fun L => L one_s) (mfderiv_comp s hc_md hσ_md)
    change mfderiv 𝓘(ℝ, ℝ) I₄ (c ∘ σ_u) s one_s =
      mfderiv I₄ I₄ c (σ_u s) (mfderiv 𝓘(ℝ, ℝ) I₄ σ_u s (1 : ℝ)) at hcomp
    rw [← hcomp, mfderiv_eq_fderiv]
    change fderiv ℝ (c ∘ σ_u) s (1 : ℝ) = _
    rw [hchart_fd.fderiv]
    ext μ; fin_cases μ <;> simp [L_σ, L_pair, basisVec4_apply, mul_comm]
  have hpush_E4 : mfderiv I₄ I₄ c (σ_u s)
      ((speed * H.Ω_sq u v_s ϑ_s) • E₄_field H i (σ_u s)) =
      speed •
        (basisVec4 1 + bv_chart H i z_s 0 • basisVec4 2 + bv_chart H i z_s 1 • basisVec4 3) := by
    have hΩ_eq : Ω_chart H i z_s = H.Ω_sq u v_s ϑ_s := by
      unfold Ω_chart
      rw [hz_eq, mkCollarVec4_zero, mkCollarVec4_one]
      refine congrArg (H.Ω_sq u v_s) ?_
      rw [angProj4_mkCollarVec4]
      exact (H.e_chart i).left_inv hsrc
    have hΩ_ne : H.Ω_sq u v_s ϑ_s ≠ 0 := (H.hΩ_pos u hu v_s hvs_col ϑ_s).ne'
    have hE4_L : (speed * H.Ω_sq u v_s ϑ_s) • E₄_field H i (σ_u s) =
        speed • L_field H i (σ_u s) := by
      unfold E₄_field
      change (speed * H.Ω_sq u v_s ϑ_s) •
          ((Ω_chart H i z_s)⁻¹ • L_field H i (σ_u s)) = _
      rw [hΩ_eq, smul_smul, mul_assoc, mul_inv_cancel₀ hΩ_ne, mul_one]
    rw [hE4_L, map_smul]
    congr 1
    unfold L_field
    change mfderiv I₄ I₄ c (σ_u s)
        (AtlasChart.field c (basisVec4 1) (σ_u s) +
         bv_chart H i z_s 0 • AtlasChart.field c (basisVec4 2) (σ_u s) +
         bv_chart H i z_s 1 • AtlasChart.field c (basisVec4 3) (σ_u s)) = _
    rw [map_add, map_add, map_smul, map_smul,
        AtlasChart.push_field c hc (basisVec4 1) hq,
        AtlasChart.push_field c hc (basisVec4 2) hq,
        AtlasChart.push_field c hc (basisVec4 3) hq]
  exact (AtlasChart.deriv_invertible c hc hq).injective (hpush_vel.trans hpush_E4.symm)


/-- Smoothness and curve velocity of the `u̲`-reparameterized incoming null generator
`σ_u(s) = H.Φ u (vOfUBar H.κ_minus s) (H.flow_bv u v₁ (vOfUBar H.κ_minus s) ϑ_init)`:
`curveVelocity σ_u s = (e^{-2 κ_- s} * H.Ω_sq u (v s) (ϑ_gen (v s))) • E₄_field H i (σ_u s)`. -/
lemma contMDiffAt_and_velocity_incoming_generator_uBar
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {u u₁ s : ℝ} {ϑ_init : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hu₁_ge : H.u_bar0 ≤ u₁) (hs_ge : u₁ ≤ s)
    (hsrc : H.flow_bv u (vOfUBar H.κ_minus u₁) (vOfUBar H.κ_minus s) ϑ_init ∈ (H.e_chart i).source) :
    let v₁ := vOfUBar H.κ_minus u₁
    let σ_u : ℝ → M := fun τ =>
      H.Φ u (vOfUBar H.κ_minus τ) (H.flow_bv u v₁ (vOfUBar H.κ_minus τ) ϑ_init)
    let v_s := vOfUBar H.κ_minus s
    let ϑ_s := H.flow_bv u v₁ v_s ϑ_init
    ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ_u s ∧
    curveVelocity (I := I₄) σ_u s =
      (Real.exp (-2 * H.κ_minus * s) * H.Ω_sq u v_s ϑ_s) • E₄_field H.toSphericalOpticalCollar4 i (σ_u s) := by
  intro v₁ σ_u v_s ϑ_s
  have hv₀_gt : -H.δ₀ < vOfUBar H.κ_minus H.u_bar0 := by
    unfold vOfUBar; linarith [H.hv_in_collar]
  have hv₁_col : v₁ ∈ Set.Ioo (-H.δ₀) 0 :=
    ⟨lt_of_lt_of_le hv₀_gt ((strictMono_vOfUBar H.hκ_pos).monotone hu₁_ge),
     vOfUBar_neg H.hκ_pos u₁⟩
  have hvs_col : v_s ∈ Set.Ioo (-H.δ₀) 0 :=
    ⟨lt_of_lt_of_le hv₁_col.1 ((strictMono_vOfUBar H.hκ_pos).monotone hs_ge),
     vOfUBar_neg H.hκ_pos s⟩
  exact incoming_generator_velocity H.toSphericalOpticalCollar4 i hu
    (contDiff_vOfUBar H.κ_minus) (hasDerivAt_vOfUBar H.κ_minus H.hκ_pos s) hv₁_col hvs_col hsrc
end BackwardHorizonShooting

/-! ## Section 3: Integrating-Factor & Weighted Young-Inequality 1D ODE Blow-Up Lemma -/

section IntegratingFactorODE

/-- Standalone 1D integrating-factor + Young-inequality ODE blow-up lemma on `[u₁, ∞)`:
if `ψ_chi' = F_rhs - g_damp * ψ_chi` on `(u₁, ∞)` with `∫_{u₁}^∞ ‖g_damp‖ ≤ 1/10`, and pairing
`M(s) * F_rhs(s)` against `W(s) = -s^{q_tilde} e^{-2 κ_- s} conj(f_lim s)` controls
`c_main * s^{q_tilde} ‖f_lim s‖²` up to an `L¹([u₁, ∞))` error `E_err`, then divergence
`∫⁻_{s ≥ u₁} s^{q_tilde} ‖f_lim s‖² = ⊤` forces
`∫⁻_{s ≥ u₁} e^{-2 κ_- s} ‖ψ_chi s‖^p = ⊤` for every `p > 1`. -/
lemma ode_blowup_contradiction_of_weyl_divergence
    {κ_minus q_tilde u₁ c_main C_ab p : ℝ}
    (hκ : 0 < κ_minus) (hq : 0 < q_tilde) (hu₁ : 1 ≤ u₁)
    (hc_main : 0 < c_main) (hC_ab : 0 < C_ab) (hp : 1 < p)
    {ψ_chi g_damp F_rhs f_lim : ℝ → ℂ} {E_err : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ_chi (Set.Ici u₁))
    (hg_cont : ContinuousOn g_damp (Set.Ici u₁))
    (hF_cont : ContinuousOn F_rhs (Set.Ici u₁))
    (hf_c1 : ContDiffOn ℝ 1 f_lim (Set.Ici u₁))
    (hg_small : (∫⁻ s in Set.Ici u₁, ENNReal.ofReal ‖g_damp s‖) ≤ ENNReal.ofReal (1 / 10))
    (hf_bound : ∀ s ≥ u₁, ‖f_lim s‖ ≤ C_ab ∧ ‖deriv f_lim s‖ ≤ C_ab)
    (hE_nn : ∀ s ≥ u₁, 0 ≤ E_err s)
    (hE_fin : ∫⁻ s in Set.Ici u₁, ENNReal.ofReal (E_err s) < ⊤)
    (hψ_ode : ∀ s > u₁, HasDerivAt ψ_chi (F_rhs s - g_damp s * ψ_chi s) s)
    (hcoercive : ∀ s > u₁, ∀ M_val : ℂ,
      (4 / 5 : ℝ) ≤ M_val.re → ‖M_val‖ ≤ 6 / 5 →
      let W_s : ℂ := -((Real.rpow s q_tilde * Real.exp (-2 * κ_minus * s) : ℝ) : ℂ) *
        starRingEnd ℂ (f_lim s)
      c_main * Real.rpow s q_tilde * ‖f_lim s‖ ^ 2 - ((M_val * F_rhs s) * W_s).re ≤ E_err s)
    (hf_blowup : ∫⁻ s in Set.Ici u₁,
      ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 = ⊤) :
    ∫⁻ s in Set.Ici u₁,
      ENNReal.ofReal (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) = ⊤ := by
  by_contra hnot_top
  have hψ_Lp : ∫⁻ s in Set.Ici u₁,
      ENNReal.ofReal (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) < ⊤ :=
    lt_top_iff_ne_top.mpr hnot_top
  -- Work on the strict interior half-line `[u₂, ∞)` with `u₂ := u₁ + 1`
  let u₂ : ℝ := u₁ + 1
  have hu₁_lt_u₂ : u₁ < u₂ := lt_add_one u₁
  have hu₂_ge1 : 1 ≤ u₂ := by linarith
  have hsub_u₂ : Set.Ici u₂ ⊆ Set.Ici u₁ := Set.Ici_subset_Ici.mpr hu₁_lt_u₂.le
  -- Divergence of `s^{q_tilde} ‖f_lim s‖²` persists on `Set.Ici u₂`
  have hf_blowup_u₂ : ∫⁻ s in Set.Ici u₂,
      ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
    have hsplit : Set.Ici u₁ = Set.Ico u₁ u₂ ∪ Set.Ici u₂ := (Set.Ico_union_Ici_eq_Ici hu₁_lt_u₂.le).symm
    have hhead_lt : ∫⁻ s in Set.Ico u₁ u₂,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
      let B_head : ℝ := Real.rpow u₂ q_tilde * C_ab ^ 2
      have hle : ∀ᵐ s ∂(volume.restrict (Set.Ico u₁ u₂)),
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 ≤
            ENNReal.ofReal B_head := by
        rw [ae_restrict_iff' measurableSet_Ico]
        refine Filter.Eventually.of_forall fun s hs => ?_
        have hs_nn : 0 ≤ s := by linarith [hu₁, hs.1]
        have hrp : Real.rpow s q_tilde ≤ Real.rpow u₂ q_tilde :=
          Real.rpow_le_rpow hs_nn hs.2.le hq.le
        have hfn : ‖f_lim s‖ ^ 2 ≤ C_ab ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (f_lim s), (hf_bound s hs.1).1]) (hf_bound s hs.1).1
        have hrp_nn : 0 ≤ Real.rpow s q_tilde := Real.rpow_nonneg hs_nn _
        rw [ennnorm_sq_eq_ofReal (f_lim s), ← ENNReal.ofReal_mul hrp_nn]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul hrp hfn (sq_nonneg _) (Real.rpow_nonneg (by linarith) _))
      refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    by_contra htail_ne
    have htail_lt : ∫⁻ s in Set.Ici u₂,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 < ⊤ :=
      lt_top_iff_ne_top.mpr htail_ne
    have hunion_le : (∫⁻ s in Set.Ici u₁,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2) ≤
        (∫⁻ s in Set.Ico u₁ u₂,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2) +
        (∫⁻ s in Set.Ici u₂,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2) := by
      rw [hsplit]
      exact lintegral_union_le _ _ _
    exact (lt_of_le_of_lt hunion_le (ENNReal.add_lt_top.mpr ⟨hhead_lt, htail_lt⟩)).ne hf_blowup
  -- Integrating factor `M(s) = exp(∫ t in u₁..s, g_damp t)` and coercivity on `[u₂, ∞)`
  let G_int : ℝ → ℂ := fun s => ∫ t in u₁..s, g_damp t
  let M : ℝ → ℂ := fun s => Complex.exp (G_int s)
  have hG_bound : ∀ s ≥ u₁, ‖G_int s‖ ≤ 1 / 10 := by
    intro s hs
    have hint_on : IntegrableOn (fun t => ‖g_damp t‖) (Set.Icc u₁ s) :=
      (hg_cont.norm.mono Set.Icc_subset_Ici_self).integrableOn_Icc
    have h1 : ‖G_int s‖ ≤ ∫ t in u₁..s, ‖g_damp t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hs
    have h2 : ENNReal.ofReal (∫ t in u₁..s, ‖g_damp t‖) ≤ ENNReal.ofReal (1 / 10) := by
      rw [intervalIntegral.integral_of_le hs]
      have heq := ofReal_integral_eq_lintegral_ofReal
        (hint_on.mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun t => norm_nonneg (g_damp t))
      rw [heq]
      exact le_trans
        (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)) hg_small
    have h3 : ∫ t in u₁..s, ‖g_damp t‖ ≤ 1 / 10 :=
      (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h2
    linarith
  have hM_bounds : ∀ s ≥ u₁, (4 / 5 : ℝ) ≤ (M s).re ∧ ‖M s‖ ≤ 6 / 5 :=
    fun s hs => complex_exp_re_ge_and_norm_le_of_norm_le_tenth (hG_bound s hs)
  have hM_deriv : ∀ s ≥ u₂, HasDerivAt M (g_damp s * M s) s := by
    intro s hs
    have hs_gt : u₁ < s := lt_of_lt_of_le hu₁_lt_u₂ hs
    have hIcc_sub : Set.uIcc u₁ s ⊆ Set.Ici u₁ := by
      rw [Set.uIcc_of_le hs_gt.le]; exact Set.Icc_subset_Ici_self
    have hg_int : IntervalIntegrable g_damp volume u₁ s :=
      (hg_cont.mono hIcc_sub).intervalIntegrable
    have hg_at : ContinuousAt g_damp s := hg_cont.continuousAt (Ici_mem_nhds hs_gt)
    have hg_meas : StronglyMeasurableAtFilter g_damp (𝓝 s) volume :=
      ⟨Set.Ici u₁, Ici_mem_nhds hs_gt, hg_cont.aestronglyMeasurable measurableSet_Ici⟩
    have hG_hd : HasDerivAt G_int (g_damp s) s :=
      (intervalIntegral.integral_hasStrictDerivAt_right hg_int hg_meas hg_at).hasDerivAt
    have hexp_hd := (Complex.hasDerivAt_exp (G_int s)).comp s hG_hd
    refine hexp_hd.congr_deriv ?_
    ring
  -- `Z(s) = M(s) * ψ_chi(s)` satisfies `Z'(s) = M(s) * F_rhs(s)` for all `s ≥ u₂`
  let Z : ℝ → ℂ := fun s => M s * ψ_chi s
  let Z_prime : ℝ → ℂ := fun s => M s * F_rhs s
  have hZ_deriv : ∀ s ≥ u₂, HasDerivAt Z (Z_prime s) s := by
    intro s hs
    have hs_gt : u₁ < s := lt_of_lt_of_le hu₁_lt_u₂ hs
    have hprod := (hM_deriv s hs).mul (hψ_ode s hs_gt)
    refine hprod.congr_deriv ?_
    dsimp [Z_prime]
    ring
  have hM_cont : ContinuousOn M (Set.Ici u₂) := fun s hs =>
    (hM_deriv s hs).continuousAt.continuousWithinAt
  have hZp_cont : ContinuousOn Z_prime (Set.Ici u₂) :=
    hM_cont.mul (hF_cont.mono hsub_u₂)
  -- Test weight `W(s) = -s^{q_tilde} e^{-2 κ_- s} conj(f_lim s)` and its derivative on `[u₂, ∞)`
  let w_real : ℝ → ℝ := fun s => Real.rpow s q_tilde * Real.exp (-2 * κ_minus * s)
  let w_real_prime : ℝ → ℝ := fun s =>
    (q_tilde * Real.rpow s (q_tilde - 1) - 2 * κ_minus * Real.rpow s q_tilde) *
      Real.exp (-2 * κ_minus * s)
  have hw_deriv : ∀ s ≥ u₂, HasDerivAt w_real (w_real_prime s) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hu₂_ge1, hs]
    have h1 : HasDerivAt (fun τ : ℝ => Real.rpow τ q_tilde)
        (q_tilde * Real.rpow s (q_tilde - 1)) s :=
      Real.hasDerivAt_rpow_const (p := q_tilde) (Or.inl hs_pos.ne')
    have hlin : HasDerivAt (fun τ : ℝ => -2 * κ_minus * τ) (-2 * κ_minus) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * κ_minus)
    have h2 : HasDerivAt (fun τ : ℝ => Real.exp (-2 * κ_minus * τ))
        (Real.exp (-2 * κ_minus * s) * (-2 * κ_minus)) s :=
      (Real.hasDerivAt_exp _).comp s hlin
    refine (h1.mul h2).congr_deriv ?_
    dsimp [w_real_prime]; ring
  let W : ℝ → ℂ := fun s => -((w_real s : ℝ) : ℂ) * starRingEnd ℂ (f_lim s)
  let W_prime : ℝ → ℂ := fun s =>
    -((w_real_prime s : ℝ) : ℂ) * starRingEnd ℂ (f_lim s) -
      ((w_real s : ℝ) : ℂ) * starRingEnd ℂ (deriv f_lim s)
  have hW_deriv : ∀ s ≥ u₂, HasDerivAt W (W_prime s) s := by
    intro s hs
    have hs_gt : u₁ < s := lt_of_lt_of_le hu₁_lt_u₂ hs
    have hf_d : DifferentiableAt ℝ f_lim s :=
      (hf_c1.contDiffAt (Ici_mem_nhds hs_gt)).differentiableAt one_ne_zero
    have hconj_hd : HasDerivAt (fun τ => starRingEnd ℂ (f_lim τ))
        (starRingEnd ℂ (deriv f_lim s)) s :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hf_d.hasDerivAt
    have hw_c : HasDerivAt (fun τ => -((w_real τ : ℝ) : ℂ)) (-((w_real_prime s : ℝ) : ℂ)) s :=
      ((hw_deriv s hs).ofReal_comp).neg
    refine (hw_c.mul hconj_hd).congr_deriv ?_
    dsimp [W_prime]; ring
  have hWp_cont : ContinuousOn W_prime (Set.Ici u₂) := by
    have hwp_r : ContinuousOn w_real_prime (Set.Ici u₂) := by
      refine ContinuousOn.mul ?_ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      refine ContinuousOn.sub ?_ ?_
      · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs => ?_)
        change u₂ ≤ s at hs; exact Or.inl (show s ≠ 0 by linarith)
      · refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs => ?_)
        change u₂ ≤ s at hs; exact Or.inl (show s ≠ 0 by linarith)
    have hwr_c : ContinuousOn w_real (Set.Ici u₂) :=
      (ContinuousOn.rpow_const continuousOn_id fun s hs => by
        change u₂ ≤ s at hs; exact Or.inl (show s ≠ 0 by linarith)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hf_cont : ContinuousOn f_lim (Set.Ici u₂) := hf_c1.continuousOn.mono hsub_u₂
    have hdf_cont : ContinuousOn (deriv f_lim) (Set.Ici u₂) := by
      have h1 : ContinuousOn (derivWithin f_lim (Set.Ici u₁)) (Set.Ici u₁) :=
        hf_c1.continuousOn_derivWithin (uniqueDiffOn_Ici u₁) le_rfl
      refine (h1.mono hsub_u₂).congr fun s hs => ?_
      have hs_gt : u₁ < s := lt_of_lt_of_le hu₁_lt_u₂ hs
      exact (derivWithin_of_mem_nhds (Ici_mem_nhds hs_gt)).symm
    exact ((Complex.continuous_ofReal.continuousOn.comp hwp_r (Set.mapsTo_univ _ _)).neg.mul
      (Complex.continuous_conj.continuousOn.comp hf_cont (Set.mapsTo_univ _ _))).sub
      ((Complex.continuous_ofReal.continuousOn.comp hwr_c (Set.mapsTo_univ _ _)).mul
        (Complex.continuous_conj.continuousOn.comp hdf_cont (Set.mapsTo_univ _ _)))
  -- Uniform pointwise envelope `‖W s‖ ≤ C_W * w_real s` and `‖W_prime s‖ ≤ C_W * w_real s` on `[u₂, ∞)`
  let C_W : ℝ := (1 + q_tilde + 2 * κ_minus) * C_ab
  have hCW_pos : 0 < C_W := mul_pos (by linarith) hC_ab
  have hW_bounds : ∀ s ≥ u₂,
      ‖W s‖ ≤ C_W * w_real s ∧ ‖W_prime s‖ ≤ C_W * w_real s := by
    intro s hs
    have hs1 : u₁ ≤ s := le_trans hu₁_lt_u₂.le hs
    have hs_ge1 : (1 : ℝ) ≤ s := le_trans hu₂_ge1 hs
    have hw_nn : 0 ≤ w_real s :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
    obtain ⟨hf_le, hdf_le⟩ := hf_bound s hs1
    have hW_le : ‖W s‖ ≤ C_W * w_real s := by
      dsimp [W]
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hw_nn, RingHomIsometric.norm_map]
      have hC_ab_le_CW : C_ab ≤ C_W := by
        dsimp [C_W]
        exact le_mul_of_one_le_left hC_ab.le (by linarith)
      calc w_real s * ‖f_lim s‖
          ≤ w_real s * C_ab := mul_le_mul_of_nonneg_left hf_le hw_nn
        _ ≤ w_real s * C_W := mul_le_mul_of_nonneg_left hC_ab_le_CW hw_nn
        _ = C_W * w_real s := mul_comm _ _
    have hrp_sub : Real.rpow s (q_tilde - 1) ≤ Real.rpow s q_tilde :=
      Real.rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
    have hwp_abs : |w_real_prime s| ≤ (q_tilde + 2 * κ_minus) * w_real s := by
      dsimp [w_real_prime, w_real]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs1 : |q_tilde * Real.rpow s (q_tilde - 1) - 2 * κ_minus * Real.rpow s q_tilde| ≤
          (q_tilde + 2 * κ_minus) * Real.rpow s q_tilde := by
        have h_a : 0 ≤ q_tilde * Real.rpow s (q_tilde - 1) :=
          mul_nonneg hq.le (Real.rpow_nonneg (by linarith) _)
        have h_b : 0 ≤ 2 * κ_minus * Real.rpow s q_tilde :=
          mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
        have h_ab : q_tilde * Real.rpow s (q_tilde - 1) ≤ q_tilde * Real.rpow s q_tilde :=
          mul_le_mul_of_nonneg_left hrp_sub hq.le
        rw [abs_le]
        constructor <;> linarith
      calc |q_tilde * Real.rpow s (q_tilde - 1) - 2 * κ_minus * Real.rpow s q_tilde| *
              Real.exp (-2 * κ_minus * s)
          ≤ ((q_tilde + 2 * κ_minus) * Real.rpow s q_tilde) * Real.exp (-2 * κ_minus * s) :=
            mul_le_mul_of_nonneg_right habs1 (Real.exp_pos _).le
        _ = (q_tilde + 2 * κ_minus) * (Real.rpow s q_tilde * Real.exp (-2 * κ_minus * s)) := by ring
    have hWp_le : ‖W_prime s‖ ≤ C_W * w_real s := by
      dsimp [W_prime]
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, RingHomIsometric.norm_map,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, RingHomIsometric.norm_map]
      have h1 : |w_real_prime s| * ‖f_lim s‖ ≤ ((q_tilde + 2 * κ_minus) * w_real s) * C_ab :=
        mul_le_mul hwp_abs hf_le (norm_nonneg _)
          (mul_nonneg (by linarith) hw_nn)
      have h2 : w_real s * ‖deriv f_lim s‖ ≤ w_real s * C_ab :=
        mul_le_mul_of_nonneg_left hdf_le hw_nn
      dsimp [C_W]
      linarith
    exact ⟨hW_le, hWp_le⟩
  -- Weighted Young's inequality puts `w_real * ‖Z‖` in `L¹(Set.Ici u₂)`
  let p' : ℝ := p / (p - 1)
  have hp_pos : 0 < p := by linarith
  have hp_sub : 0 < p - 1 := by linarith
  have hp'_pos : 0 < p' := div_pos hp_pos hp_sub
  have hyoung_fin : ∫⁻ s in Set.Ici u₂,
      ENNReal.ofReal (w_real s * ‖Z s‖) < ⊤ := by
    let term1 : ℝ → ℝ≥0∞ := fun s =>
      ENNReal.ofReal ((Real.rpow (6 / 5 : ℝ) p / p) *
        (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p))
    let term2 : ℝ → ℝ≥0∞ := fun s =>
      ENNReal.ofReal ((1 / p') * (Real.rpow s (q_tilde * p') * Real.exp (-2 * κ_minus * s)))
    have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ici u₂)),
        ENNReal.ofReal (w_real s * ‖Z s‖) ≤ term1 s + term2 s := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun s hs => ?_
      change u₂ ≤ s at hs
      have hs1 : u₁ ≤ s := le_trans hu₁_lt_u₂.le hs
      have hs_pos : 0 < s := by linarith [hu₂_ge1, hs]
      let a_y : ℝ := Real.exp (-(2 * κ_minus / p) * s) * ‖Z s‖
      let b_y : ℝ := Real.rpow s q_tilde * Real.exp (-(2 * κ_minus * ((p - 1) / p)) * s)
      have ha_nn : 0 ≤ a_y := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
      have hb_nn : 0 ≤ b_y :=
        mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le
      have hab_eq : w_real s * ‖Z s‖ = a_y * b_y := by
        dsimp [w_real, a_y, b_y]
        have hexp_add : Real.exp (-(2 * κ_minus / p) * s) *
            Real.exp (-(2 * κ_minus * ((p - 1) / p)) * s) =
            Real.exp (-2 * κ_minus * s) := by
          rw [← Real.exp_add]
          congr 1
          field_simp [hp_pos.ne']
          ring
        calc Real.rpow s q_tilde * Real.exp (-2 * κ_minus * s) * ‖Z s‖
            = Real.rpow s q_tilde *
                (Real.exp (-(2 * κ_minus / p) * s) *
                  Real.exp (-(2 * κ_minus * ((p - 1) / p)) * s)) * ‖Z s‖ := by
                rw [hexp_add]
          _ = (Real.exp (-(2 * κ_minus / p) * s) * ‖Z s‖) *
                (Real.rpow s q_tilde * Real.exp (-(2 * κ_minus * ((p - 1) / p)) * s)) := by ring
      have hy : a_y * b_y ≤ Real.rpow a_y p / p + Real.rpow b_y p' / p' :=
        young_rpow_le ha_nn hb_nn hp
      have hap : Real.rpow a_y p ≤
          Real.rpow (6 / 5 : ℝ) p * (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) := by
        dsimp [a_y]
        rw [Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _), ← Real.exp_mul]
        have hexp_p : -(2 * κ_minus / p) * s * p = -2 * κ_minus * s := by
          field_simp [hp_pos.ne']
        rw [hexp_p]
        have hZ_le : ‖Z s‖ ≤ (6 / 5 : ℝ) * ‖ψ_chi s‖ := by
          dsimp [Z]; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM_bounds s hs1).2 (norm_nonneg _)
        have hZp_le : ‖Z s‖ ^ p ≤ (6 / 5 : ℝ) ^ p * ‖ψ_chi s‖ ^ p := by
          rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hZ_le hp_pos.le
        calc Real.exp (-2 * κ_minus * s) * ‖Z s‖ ^ p
            ≤ Real.exp (-2 * κ_minus * s) * ((6 / 5 : ℝ) ^ p * ‖ψ_chi s‖ ^ p) :=
              mul_le_mul_of_nonneg_left hZp_le (Real.exp_pos _).le
          _ = (6 / 5 : ℝ) ^ p * (Real.exp (-2 * κ_minus * s) * ‖ψ_chi s‖ ^ p) := by ring
      have hbp : Real.rpow b_y p' =
          Real.rpow s (q_tilde * p') * Real.exp (-2 * κ_minus * s) := by
        dsimp [b_y]
        rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le,
            ← Real.rpow_mul hs_pos.le, ← Real.exp_mul]
        congr 2
        dsimp [p']
        field_simp [hp_pos.ne', hp_sub.ne']
      have htot : w_real s * ‖Z s‖ ≤
          (Real.rpow (6 / 5 : ℝ) p / p) * (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) +
          (1 / p') * (Real.rpow s (q_tilde * p') * Real.exp (-2 * κ_minus * s)) := by
        rw [hab_eq]
        have h1 : Real.rpow a_y p / p ≤
            (Real.rpow (6 / 5 : ℝ) p / p) *
              (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
          exact mul_le_mul_of_nonneg_right hap (inv_nonneg.mpr hp_pos.le)
        have h2 : Real.rpow b_y p' / p' =
            (1 / p') * (Real.rpow s (q_tilde * p') * Real.exp (-2 * κ_minus * s)) := by
          rw [hbp]; ring
        linarith
      have hnn1 : 0 ≤ (Real.rpow (6 / 5 : ℝ) p / p) *
          (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) hp_pos.le)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _))
      have hnn2 : 0 ≤ (1 / p') *
          (Real.rpow s (q_tilde * p') * Real.exp (-2 * κ_minus * s)) :=
        mul_nonneg (div_nonneg zero_le_one hp'_pos.le)
          (mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.exp_pos _).le)
      refine le_trans (ENNReal.ofReal_le_ofReal htot) ?_
      rw [ENNReal.ofReal_add hnn1 hnn2]
    have hm1 : AEMeasurable term1 (volume.restrict (Set.Ici u₂)) := by
      have hc : ContinuousOn (fun s => (Real.rpow (6 / 5 : ℝ) p / p) *
          (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p)) (Set.Ici u₂) :=
        continuousOn_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            (ContinuousOn.rpow_const (hψ_cont.mono hsub_u₂).norm fun _ _ => Or.inr hp_pos.le))
      exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ici
    refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
    rw [lintegral_add_left' hm1]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have h1 : ∫⁻ s in Set.Ici u₂, term1 s ≤
          ENNReal.ofReal (Real.rpow (6 / 5 : ℝ) p / p) *
            ∫⁻ s in Set.Ici u₁,
              ENNReal.ofReal (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) := by
        have hmul : ∀ s, term1 s = ENNReal.ofReal (Real.rpow (6 / 5 : ℝ) p / p) *
            ENNReal.ofReal (Real.exp (-2 * κ_minus * s) * Real.rpow ‖ψ_chi s‖ p) := fun s =>
          ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by norm_num) _) hp_pos.le)
        simp_rw [hmul]
        refine le_trans (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
        exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_u₂) zero_le
      exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ_Lp)
    · have h2 : ∫⁻ s in Set.Ici u₂, term2 s ≤
          ENNReal.ofReal (1 / p') *
            ∫⁻ s in Set.Ici u₂,
              ENNReal.ofReal (Real.rpow s (q_tilde * p') * Real.exp (-(2 * κ_minus) * s)) := by
        have hmul : ∀ s, term2 s = ENNReal.ofReal (1 / p') *
            ENNReal.ofReal (Real.rpow s (q_tilde * p') * Real.exp (-(2 * κ_minus) * s)) := by
          intro s
          rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hp'_pos.le)]
          dsimp [term2]; ring_nf
        simp_rw [hmul]
        exact lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _
      exact lt_of_le_of_lt h2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lintegral_rpow_mul_exp_neg_lt_top (by linarith) hu₂_ge1))
  -- Both `‖Z * W‖` and `‖Z * W_prime‖` have finite lintegral on `Set.Ici u₂`
  have hZW_fin : ∫⁻ s in Set.Ici u₂, ENNReal.ofReal ‖Z s * W s‖ < ⊤ := by
    have hle : ∀ᵐ s ∂(volume.restrict (Set.Ici u₂)),
        ENNReal.ofReal ‖Z s * W s‖ ≤ ENNReal.ofReal C_W * ENNReal.ofReal (w_real s * ‖Z s‖) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [← ENNReal.ofReal_mul hCW_pos.le, norm_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖Z s‖ * ‖W s‖
          ≤ ‖Z s‖ * (C_W * w_real s) :=
            mul_le_mul_of_nonneg_left (hW_bounds s hs).1 (norm_nonneg _)
        _ = C_W * (w_real s * ‖Z s‖) := by ring
    exact lt_of_le_of_lt (lintegral_mono_ae hle)
      (lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hyoung_fin))
  have hZWp_fin : ∫⁻ s in Set.Ici u₂, ENNReal.ofReal ‖Z s * W_prime s‖ < ⊤ := by
    have hle : ∀ᵐ s ∂(volume.restrict (Set.Ici u₂)),
        ENNReal.ofReal ‖Z s * W_prime s‖ ≤
          ENNReal.ofReal C_W * ENNReal.ofReal (w_real s * ‖Z s‖) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [← ENNReal.ofReal_mul hCW_pos.le, norm_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖Z s‖ * ‖W_prime s‖
          ≤ ‖Z s‖ * (C_W * w_real s) :=
            mul_le_mul_of_nonneg_left (hW_bounds s hs).2 (norm_nonneg _)
        _ = C_W * (w_real s * ‖Z s‖) := by ring
    exact lt_of_le_of_lt (lintegral_mono_ae hle)
      (lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _)
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hyoung_fin))
  -- Continuous non-negative ODE defect `D_err(s) = max 0 (c_main s^{q_tilde} ‖f_lim s‖² - Re(Z'(s) W(s)))`
  let D_err : ℝ → ℝ := fun s =>
    max 0 (c_main * Real.rpow s q_tilde * ‖f_lim s‖ ^ 2 - (Z_prime s * W s).re)
  have hD_cont : ContinuousOn D_err (Set.Ici u₂) := by
    have h1 : ContinuousOn (fun s => c_main * Real.rpow s q_tilde * ‖f_lim s‖ ^ 2) (Set.Ici u₂) :=
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun s hs => by
        change u₂ ≤ s at hs; exact Or.inl (show s ≠ 0 by linarith))).mul
        ((hf_c1.continuousOn.mono hsub_u₂).norm.pow 2)
    have hW_cont : ContinuousOn W (Set.Ici u₂) := fun s hs =>
      (hW_deriv s hs).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun s => (Z_prime s * W s).re) (Set.Ici u₂) :=
      Complex.continuous_re.continuousOn.comp (hZp_cont.mul hW_cont) (Set.mapsTo_univ _ _)
    exact continuousOn_const.sup (h1.sub h2)
  have hD_fin : ∫⁻ s in Set.Ici u₂, ENNReal.ofReal (D_err s) < ⊤ := by
    have hle : ∀ᵐ s ∂(volume.restrict (Set.Ici u₂)),
        ENNReal.ofReal (D_err s) ≤ ENNReal.ofReal (E_err s) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun s hs => ?_
      have hs_gt : u₁ < s := lt_of_lt_of_le hu₁_lt_u₂ hs
      refine ENNReal.ofReal_le_ofReal (max_le (hE_nn s hs_gt.le) ?_)
      exact hcoercive s hs_gt (M s) (hM_bounds s hs_gt.le).1 (hM_bounds s hs_gt.le).2
    exact lt_of_le_of_lt (lintegral_mono_ae hle)
      (lt_of_le_of_lt (lintegral_mono_set hsub_u₂) hE_fin)
  -- Sequence of upper endpoints `U ≥ N` with `‖Z U * W U‖ ≤ 1`
  have hexists_small_endpoint : ∀ N ≥ u₂, ∃ U ≥ N, ‖Z U * W U‖ ≤ 1 := by
    intro N hN
    by_contra hall
    push Not at hall
    have hge1 : ∀ᵐ s ∂(volume.restrict (Set.Ici N)),
        (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖Z s * W s‖ := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun s hs => ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hall s hs).le
    have hinf : (⊤ : ℝ≥0∞) ≤ ∫⁻ s in Set.Ici N, ENNReal.ofReal ‖Z s * W s‖ := by
      have hvol : ∫⁻ _ : ℝ in Set.Ici N, (1 : ℝ≥0∞) = ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici, one_mul]
      rw [← hvol]
      exact lintegral_mono_ae hge1
    have hlt : ∫⁻ s in Set.Ici N, ENNReal.ofReal ‖Z s * W s‖ < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Set.Ici_subset_Ici.mpr hN)) hZW_fin
    exact hlt.ne (top_le_iff.mp hinf)
  -- Uniform finite bound on `∫⁻ s in Set.Ioc u₂ N, s^{q_tilde} ‖f_lim s‖²` for every `N ≥ u₂`
  let I_ZWp : ℝ := (∫⁻ s in Set.Ici u₂, ENNReal.ofReal ‖Z s * W_prime s‖).toReal
  let I_D : ℝ := (∫⁻ s in Set.Ici u₂, ENNReal.ofReal (D_err s)).toReal
  let B_unif : ℝ := c_main⁻¹ * (1 + ‖Z u₂ * W u₂‖ + I_ZWp + I_D)
  have hZ_cont : ContinuousOn Z (Set.Ici u₂) := fun s hs =>
    (hZ_deriv s hs).continuousAt.continuousWithinAt
  have hIoc_bound : ∀ N ≥ u₂,
      (∫⁻ s in Set.Ioc u₂ N,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2) ≤
        ENNReal.ofReal B_unif := by
    intro N hN
    obtain ⟨U, hU_ge_N, hU_small⟩ := hexists_small_endpoint N hN
    have hU_ge : u₂ ≤ U := le_trans hN hU_ge_N
    have hsub_Icc : Set.Icc u₂ U ⊆ Set.Ici u₂ := Set.Icc_subset_Ici_self
    -- Fundamental Theorem of Calculus on `[u₂, U]` for `s ↦ (Z s * W s).re`
    let F_re : ℝ → ℝ := fun s => (Z s * W s).re
    let F_re_prime : ℝ → ℝ := fun s => (Z_prime s * W s + Z s * W_prime s).re
    have hFre_hd : ∀ s ∈ Set.uIcc u₂ U, HasDerivAt F_re (F_re_prime s) s := by
      intro s hs
      rw [Set.uIcc_of_le hU_ge] at hs
      have hprod := (hZ_deriv s hs.1).mul (hW_deriv s hs.1)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hprod)
    have hW_cont : ContinuousOn W (Set.Ici u₂) := fun s hs =>
      (hW_deriv s hs).continuousAt.continuousWithinAt
    have hFrep_int : IntervalIntegrable F_re_prime volume u₂ U := by
      have hc : ContinuousOn F_re_prime (Set.Icc u₂ U) :=
        (Complex.continuous_re.continuousOn.comp
          ((hZp_cont.mul hW_cont).add (hZ_cont.mul hWp_cont)) (Set.mapsTo_univ _ _)).mono hsub_Icc
      exact (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hU_ge]))
    have hftc : ∫ s in u₂..U, F_re_prime s = F_re U - F_re u₂ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hFre_hd hFrep_int
    -- Continuous integrands on `[u₂, U]`
    let g_main : ℝ → ℝ := fun s => c_main * (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2)
    let g_ZWp : ℝ → ℝ := fun s => ‖Z s * W_prime s‖
    have hg_main_cont : ContinuousOn g_main (Set.Icc u₂ U) :=
      (continuousOn_const.mul
        ((ContinuousOn.rpow_const continuousOn_id fun s hs =>
          Or.inl (show s ≠ 0 by linarith [hu₂_ge1, hs.1])).mul
          ((hf_c1.continuousOn.mono (hsub_Icc.trans hsub_u₂)).norm.pow 2)))
    have hg_ZWp_cont : ContinuousOn g_ZWp (Set.Icc u₂ U) :=
      ((hZ_cont.mul hWp_cont).norm).mono hsub_Icc
    have hD_Icc_cont : ContinuousOn D_err (Set.Icc u₂ U) := hD_cont.mono hsub_Icc
    have hint_main : IntervalIntegrable g_main volume u₂ U :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hU_ge])
    have hint_ZWp : IntervalIntegrable g_ZWp volume u₂ U :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hU_ge])
    have hint_D : IntervalIntegrable D_err volume u₂ U :=
      ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hU_ge])
    have hpt_ineq : ∀ s ∈ Set.Icc u₂ U,
        g_main s ≤ F_re_prime s + g_ZWp s + D_err s := by
      intro s hs
      have h1 : c_main * Real.rpow s q_tilde * ‖f_lim s‖ ^ 2 - (Z_prime s * W s).re ≤
          max 0 (c_main * Real.rpow s q_tilde * ‖f_lim s‖ ^ 2 - (Z_prime s * W s).re) :=
        le_max_right _ _
      have h2 : -(Z s * W_prime s).re ≤ ‖Z s * W_prime s‖ := by
        have := abs_le.mp (Complex.abs_re_le_norm (Z s * W_prime s))
        linarith
      dsimp [g_main, F_re_prime, g_ZWp, D_err] at h1 ⊢
      linarith
    have hint_le : ∫ s in u₂..U, g_main s ≤
        ∫ s in u₂..U, (F_re_prime s + g_ZWp s + D_err s) :=
      intervalIntegral.integral_mono_on hU_ge hint_main
        ((hFrep_int.add hint_ZWp).add hint_D) hpt_ineq
    rw [intervalIntegral.integral_add (hFrep_int.add hint_ZWp) hint_D,
        intervalIntegral.integral_add hFrep_int hint_ZWp, hftc] at hint_le
    -- Bound each right-hand piece uniformly
    have hFre_le : F_re U - F_re u₂ ≤ 1 + ‖Z u₂ * W u₂‖ := by
      have hU_re : F_re U ≤ ‖Z U * W U‖ :=
        le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
      have hu₂_re : -‖Z u₂ * W u₂‖ ≤ F_re u₂ :=
        (abs_le.mp (Complex.abs_re_le_norm _)).1
      linarith
    have hZWp_le : ∫ s in u₂..U, g_ZWp s ≤ I_ZWp := by
      rw [intervalIntegral.integral_of_le hU_ge]
      have heq := ofReal_integral_eq_lintegral_ofReal
        ((hg_ZWp_cont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun s => norm_nonneg _)
      have hle_enn : ENNReal.ofReal (∫ s in Set.Ioc u₂ U, g_ZWp s) ≤
          ∫⁻ s in Set.Ici u₂, ENNReal.ofReal (g_ZWp s) := by
        rw [heq]
        exact lintegral_mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
      exact (ENNReal.ofReal_le_iff_le_toReal hZWp_fin.ne).mp hle_enn
    have hD_le : ∫ s in u₂..U, D_err s ≤ I_D := by
      rw [intervalIntegral.integral_of_le hU_ge]
      have heq := ofReal_integral_eq_lintegral_ofReal
        ((hD_Icc_cont.integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun s => le_max_left 0 _)
      have hle_enn : ENNReal.ofReal (∫ s in Set.Ioc u₂ U, D_err s) ≤
          ∫⁻ s in Set.Ici u₂, ENNReal.ofReal (D_err s) := by
        rw [heq]
        exact lintegral_mono_set (Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
      exact (ENNReal.ofReal_le_iff_le_toReal hD_fin.ne).mp hle_enn
    have hmain_int_le : ∫ s in Set.Ioc u₂ U, (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2) ≤ B_unif := by
      have htot : ∫ s in u₂..U, g_main s ≤ 1 + ‖Z u₂ * W u₂‖ + I_ZWp + I_D := by linarith
      rw [intervalIntegral.integral_of_le hU_ge] at htot
      have hcmul : ∫ s in Set.Ioc u₂ U, g_main s =
          c_main * ∫ s in Set.Ioc u₂ U, (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2) := by
        dsimp [g_main]; exact integral_const_mul c_main _
      rw [hcmul] at htot
      dsimp [B_unif]
      calc ∫ s in Set.Ioc u₂ U, (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2)
          = c_main⁻¹ * (c_main * ∫ s in Set.Ioc u₂ U, (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2)) := by
            rw [inv_mul_cancel_left₀ hc_main.ne']
        _ ≤ c_main⁻¹ * (1 + ‖Z u₂ * W u₂‖ + I_ZWp + I_D) :=
            mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hc_main.le)
    have hU_enn : (∫⁻ s in Set.Ioc u₂ U,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2) ≤
        ENNReal.ofReal B_unif := by
      have hinner_cont : ContinuousOn (fun s => Real.rpow s q_tilde * ‖f_lim s‖ ^ 2)
          (Set.Icc u₂ U) :=
        (ContinuousOn.rpow_const continuousOn_id fun s hs =>
          Or.inl (show s ≠ 0 by linarith [hu₂_ge1, hs.1])).mul
          ((hf_c1.continuousOn.mono (hsub_Icc.trans hsub_u₂)).norm.pow 2)
      have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc u₂ U)]
          fun s => Real.rpow s q_tilde * ‖f_lim s‖ ^ 2 := by
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun s hs => ?_
        exact mul_nonneg (Real.rpow_nonneg (by linarith [hu₂_ge1, hs.1]) _) (sq_nonneg _)
      have heq' := ofReal_integral_eq_lintegral_ofReal
        (hinner_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hae_nn
      have hcongr : ∫⁻ s in Set.Ioc u₂ U,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2 =
          ∫⁻ s in Set.Ioc u₂ U, ENNReal.ofReal (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs_nn : 0 ≤ s := by linarith [hu₂_ge1, hs.1]
        have hrp_nn : 0 ≤ Real.rpow s q_tilde := Real.rpow_nonneg hs_nn _
        rw [ENNReal.ofReal_mul hrp_nn, ennnorm_sq_eq_ofReal (f_lim s)]
      rw [hcongr, ← heq']
      exact ENNReal.ofReal_le_ofReal hmain_int_le
    exact le_trans (lintegral_mono_set (Set.Ioc_subset_Ioc_right hU_ge_N)) hU_enn
  -- Exhaust `Set.Ioi u₂ = ⋃ n : ℕ, Set.Ioc u₂ (u₂ + n)` by monotone convergence
  let g_weyl : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.rpow s q_tilde) * (‖f_lim s‖₊ : ℝ≥0∞) ^ 2
  let seq_g : ℕ → ℝ → ℝ≥0∞ := fun n =>
    (Set.Ioc u₂ (u₂ + (n : ℝ))).indicator g_weyl
  have hg_weyl_meas : AEMeasurable g_weyl (volume.restrict (Set.Ioi u₂)) := by
    have h1 : ContinuousOn (fun s => Real.rpow s q_tilde) (Set.Ioi u₂) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs => by
        change u₂ < s at hs; exact Or.inl (show s ≠ 0 by linarith)
    have h2 : ContinuousOn (fun s => ‖f_lim s‖ ^ 2) (Set.Ioi u₂) :=
      ((hf_c1.continuousOn.mono (Set.Ioi_subset_Ici_self.trans hsub_u₂)).norm.pow 2)
    have hcongr : ∀ s ∈ Set.Ioi u₂,
        g_weyl s = ENNReal.ofReal (Real.rpow s q_tilde * ‖f_lim s‖ ^ 2) := by
      intro s hs
      change u₂ < s at hs
      dsimp only [g_weyl]
      have hrp_nn : 0 ≤ Real.rpow s q_tilde := Real.rpow_nonneg (by linarith) _
      rw [ENNReal.ofReal_mul hrp_nn, ennnorm_sq_eq_ofReal (f_lim s)]
    have hc : ContinuousOn g_weyl (Set.Ioi u₂) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (h1.mul h2)).congr hcongr
    exact hc.aemeasurable measurableSet_Ioi
  have hseq_meas : ∀ n : ℕ, AEMeasurable (seq_g n) (volume.restrict (Set.Ioi u₂)) :=
    fun n => hg_weyl_meas.indicator measurableSet_Ioc
  have hseq_mono : ∀ᵐ s ∂(volume.restrict (Set.Ioi u₂)), Monotone (fun n => seq_g n s) := by
    refine Filter.Eventually.of_forall fun s m n hmn => ?_
    dsimp [seq_g]
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) s
    exact Set.Ioc_subset_Ioc_right (by linarith [(Nat.cast_le.mpr hmn : (m : ℝ) ≤ (n : ℝ))])
  have hseq_supr : ∀ s ∈ Set.Ioi u₂, (⨆ n : ℕ, seq_g n s) = g_weyl s := by
    intro s hs
    refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ s) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (s - u₂)
    have hmem : s ∈ Set.Ioc u₂ (u₂ + (N : ℝ)) := ⟨hs, by linarith⟩
    calc g_weyl s = seq_g N s := by simp [seq_g, Set.indicator_of_mem hmem]
      _ ≤ ⨆ n : ℕ, seq_g n s := le_iSup (fun n => seq_g n s) N
  have hsup_eq : ∫⁻ s in Set.Ioi u₂, g_weyl s =
      ⨆ n : ℕ, ∫⁻ s in Set.Ioi u₂, seq_g n s := by
    have hcongr : ∫⁻ s in Set.Ioi u₂, g_weyl s =
        ∫⁻ s in Set.Ioi u₂, (⨆ n : ℕ, seq_g n s) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s hs => (hseq_supr s hs).symm
    rw [hcongr, lintegral_iSup' hseq_meas hseq_mono]
  have hIoi_le : ∫⁻ s in Set.Ioi u₂, g_weyl s ≤ ENNReal.ofReal B_unif := by
    rw [hsup_eq]
    refine iSup_le fun n => ?_
    dsimp [seq_g]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact hIoc_bound (u₂ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici] at hIoi_le
  exact (lt_of_le_of_lt hIoi_le ENNReal.ofReal_lt_top).ne hf_blowup_u₂

end IntegratingFactorODE

/-! ## Section 4: Collar Damping Bounds, Fixed-Angle Transfer, and Main `L^p(dv)` Blow-Up Theorem -/

section MainShearBlowup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
variable {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
  [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold I₂ ∞ S2]
  [MeasurableSpace S2] [BorelSpace S2]
variable {h_S2 : PseudoRiemannianMetric I₂ S2}

/-- Pure chart-coordinate Koszul expression for `g(∇_{∂_A} E₄_field, ∂_B)` on `(collarChart4 H i).target`. -/
private def coord_chi_chart
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (A B : Fin 2) (z : Vec4) : ℝ :=
  (2 * Ω_chart H i z)⁻¹ *
    (pderiv4 1 (fun w => γ_chart H i w A B) z +
     bv_chart H i z 0 * pderiv4 2 (fun w => γ_chart H i w A B) z +
     bv_chart H i z 1 * pderiv4 3 (fun w => γ_chart H i w A B) z +
     (pderiv4 (angIdx4 A) (fun w => bv_chart H i w 0) z * γ_chart H i z 0 B +
      pderiv4 (angIdx4 A) (fun w => bv_chart H i w 1) z * γ_chart H i z 1 B) +
     (pderiv4 (angIdx4 B) (fun w => bv_chart H i w 0) z * γ_chart H i z A 0 +
      pderiv4 (angIdx4 B) (fun w => bv_chart H i w 1) z * γ_chart H i z A 1))

private lemma coord_chi_eq_coord_chi_chart
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {q : M} (hq : q ∈ (collarChart4 H i).source) (A B : Fin 2) :
    let c := collarChart4 H i
    g.form q (along H.C_LC (AtlasChart.field c (basisVec4 (angIdx4 A))) (E₄_field H i) q)
      (AtlasChart.field c (basisVec4 (angIdx4 B)) q) =
      coord_chi_chart H i A B (c q) := by
  intro c
  have hz : c q ∈ c.target := c.map_source hq
  have h2Ω_ne : 2 * Ω_chart H i (c q) ≠ 0 := mul_ne_zero two_ne_zero (Ω_chart_pos H i hz).ne'
  have hmul := two_mul_Ω_mul_coord_chi_eq H i hq A B
  dsimp only [c] at hmul
  unfold coord_chi_chart
  rw [← hmul, inv_mul_cancel_left₀ h2Ω_ne]

private lemma contDiffAt_pderiv4_of_target
    {F : Vec4 → ℝ} {U : Set Vec4} (_hU : IsOpen U)
    (hF : ∀ w ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) F w)
    (k : Fin 4) {z : Vec4} (hz : z ∈ U) :
    ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 k F) z := by
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F z := hF z hz
  have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) z :=
    hcd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact hfd.clm_apply contDiffAt_const

private lemma contDiffAt_coord_chi_chart
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    (A B : Fin 2) {z : Vec4} (hz : z ∈ (collarChart4 H i).target) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coord_chi_chart H i A B) z := by
  have hU : IsOpen (collarChart4 H i).target := (collarChart4 H i).open_target
  have h2Ω_ne : 2 * Ω_chart H i z ≠ 0 := mul_ne_zero two_ne_zero (Ω_chart_pos H i hz).ne'
  have hγ_p : ∀ (k : Fin 4) (C D : Fin 2),
      ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 k (fun w => γ_chart H i w C D)) z :=
    fun k C D => contDiffAt_pderiv4_of_target hU (fun _ hw => contDiffAt_γ_chart H i C D hw) k hz
  have hbv_p : ∀ (k : Fin 4) (D : Fin 2),
      ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 k (fun w => bv_chart H i w D)) z :=
    fun k D => contDiffAt_pderiv4_of_target hU (fun _ hw => contDiffAt_bv_chart_coord H i D hw) k hz
  unfold coord_chi_chart
  refine ((contDiffAt_const.mul (contDiffAt_Ω_chart H i hz)).inv h2Ω_ne).mul ?_
  refine ((((hγ_p 1 A B).add ((contDiffAt_bv_chart_coord H i 0 hz).mul (hγ_p 2 A B))).add
    ((contDiffAt_bv_chart_coord H i 1 hz).mul (hγ_p 3 A B))).add ?_).add ?_
  · exact ((hbv_p (angIdx4 A) 0).mul (contDiffAt_γ_chart H i 0 B hz)).add
      ((hbv_p (angIdx4 A) 1).mul (contDiffAt_γ_chart H i 1 B hz))
  · exact ((hbv_p (angIdx4 B) 0).mul (contDiffAt_γ_chart H i A 0 hz)).add
      ((hbv_p (angIdx4 B) 1).mul (contDiffAt_γ_chart H i A 1 hz))

/-- Smoothness of `q ↦ chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) A B q`
on `(collarChart4 H i).source`. -/
lemma contMDiffOn_chiScreen4_collar
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts) (A B : Fin 2) :
    ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞
      (chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) A B)
      (collarChart4 H i).source := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hc_cm : ContMDiffAt I₄ I₄ ∞ c q := contMDiffAt_of_mem_maximalAtlas hc hq
  have hc10 := contDiffAt_gsCoeff10 H i hz
  have hc20 := contDiffAt_gsCoeff20 H i hz
  have hc21 := contDiffAt_gsCoeff21 H i hz
  have hχ00 := contDiffAt_coord_chi_chart H i 0 0 hz
  have hχ01 := contDiffAt_coord_chi_chart H i 0 1 hz
  have hχ10 := contDiffAt_coord_chi_chart H i 1 0 hz
  have hχ11 := contDiffAt_coord_chi_chart H i 1 1 hz
  fin_cases A <;> fin_cases B
  · let F00 : Vec4 → ℝ := fun w => gsCoeff10 H i w ^ 2 * coord_chi_chart H i 0 0 w
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F00 (c q) := (hc10.pow 2).mul hχ00
    have hcm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (F00 ∘ c) q := hcd.contMDiffAt.comp q hc_cm
    refine (hcm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    dsimp [F00, Function.comp]
    rw [(chiScreen4_collar_expand H i hr).1]
    dsimp only
    rw [coord_chi_eq_coord_chi_chart H i hr 0 0]
  · let F01 : Vec4 → ℝ := fun w =>
      gsCoeff10 H i w * gsCoeff20 H i w * coord_chi_chart H i 0 0 w +
      gsCoeff10 H i w * gsCoeff21 H i w * coord_chi_chart H i 0 1 w
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F01 (c q) :=
      ((hc10.mul hc20).mul hχ00).add ((hc10.mul hc21).mul hχ01)
    have hcm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (F01 ∘ c) q := hcd.contMDiffAt.comp q hc_cm
    refine (hcm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    dsimp [F01, Function.comp]
    rw [(chiScreen4_collar_expand H i hr).2.1]
    dsimp only
    rw [coord_chi_eq_coord_chi_chart H i hr 0 0, coord_chi_eq_coord_chi_chart H i hr 0 1]
  · let F10 : Vec4 → ℝ := fun w =>
      gsCoeff20 H i w * gsCoeff10 H i w * coord_chi_chart H i 0 0 w +
      gsCoeff21 H i w * gsCoeff10 H i w * coord_chi_chart H i 1 0 w
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F10 (c q) :=
      ((hc20.mul hc10).mul hχ00).add ((hc21.mul hc10).mul hχ10)
    have hcm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (F10 ∘ c) q := hcd.contMDiffAt.comp q hc_cm
    refine (hcm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    dsimp [F10, Function.comp]
    rw [(chiScreen4_collar_expand H i hr).2.2.1]
    dsimp only
    rw [coord_chi_eq_coord_chi_chart H i hr 0 0, coord_chi_eq_coord_chi_chart H i hr 1 0]
  · let F11 : Vec4 → ℝ := fun w =>
      gsCoeff20 H i w ^ 2 * coord_chi_chart H i 0 0 w +
      gsCoeff20 H i w * gsCoeff21 H i w * (coord_chi_chart H i 0 1 w + coord_chi_chart H i 1 0 w) +
      gsCoeff21 H i w ^ 2 * coord_chi_chart H i 1 1 w
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F11 (c q) :=
      (((hc20.pow 2).mul hχ00).add ((hc20.mul hc21).mul (hχ01.add hχ10))).add ((hc21.pow 2).mul hχ11)
    have hcm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (F11 ∘ c) q := hcd.contMDiffAt.comp q hc_cm
    refine (hcm.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    dsimp [F11, Function.comp]
    rw [(chiScreen4_collar_expand H i hr).2.2.2]
    dsimp only
    rw [coord_chi_eq_coord_chi_chart H i hr 0 0, coord_chi_eq_coord_chi_chart H i hr 0 1,
        coord_chi_eq_coord_chi_chart H i hr 1 0, coord_chi_eq_coord_chi_chart H i hr 1 1]

/-- Smoothness of `q ↦ omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q`
on `(collarChart4 H i).source`. -/
lemma contMDiffOn_omegaSpin4_collar
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts) :
    ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞
      (omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i))
      (collarChart4 H i).source := by
  let c := collarChart4 H i
  have hc := collarChart4_mem_maximalAtlas H i
  have hU : IsOpen c.target := c.open_target
  intro q hq
  have hz : c q ∈ c.target := c.map_source hq
  have hΩ_ne : Ω_chart H i (c q) ≠ 0 := (Ω_chart_pos H i hz).ne'
  have hbv0_p2 : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 2 (fun w => bv_chart H i w 0)) (c q) :=
    contDiffAt_pderiv4_of_target hU (fun _ hw => contDiffAt_bv_chart_coord H i 0 hw) 2 hz
  have hbv1_p2 : ContDiffAt ℝ (⊤ : ℕ∞) (pderiv4 2 (fun w => bv_chart H i w 1)) (c q) :=
    contDiffAt_pderiv4_of_target hU (fun _ hw => contDiffAt_bv_chart_coord H i 1 hw) 2 hz
  let F_om : Vec4 → ℝ := fun w =>
    (Ω_chart H i w)⁻¹ *
      (gsCoeff10 H i w * gsCoeff20 H i w *
        (Ω_chart H i w * coord_chi_chart H i 0 0 w -
          pderiv4 2 (fun x => bv_chart H i x 0) w * γ_chart H i w 0 0 -
          pderiv4 2 (fun x => bv_chart H i x 1) w * γ_chart H i w 1 0) +
       gsCoeff10 H i w * gsCoeff21 H i w *
        (Ω_chart H i w * coord_chi_chart H i 0 1 w -
          pderiv4 2 (fun x => bv_chart H i x 0) w * γ_chart H i w 0 1 -
          pderiv4 2 (fun x => bv_chart H i x 1) w * γ_chart H i w 1 1))
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) F_om (c q) := by
    refine ((contDiffAt_Ω_chart H i hz).inv hΩ_ne).mul (ContDiffAt.add ?_ ?_)
    · refine ((contDiffAt_gsCoeff10 H i hz).mul (contDiffAt_gsCoeff20 H i hz)).mul ?_
      exact (((contDiffAt_Ω_chart H i hz).mul (contDiffAt_coord_chi_chart H i 0 0 hz)).sub
        (hbv0_p2.mul (contDiffAt_γ_chart H i 0 0 hz))).sub
        (hbv1_p2.mul (contDiffAt_γ_chart H i 1 0 hz))
    · refine ((contDiffAt_gsCoeff10 H i hz).mul (contDiffAt_gsCoeff21 H i hz)).mul ?_
      exact (((contDiffAt_Ω_chart H i hz).mul (contDiffAt_coord_chi_chart H i 0 1 hz)).sub
        (hbv0_p2.mul (contDiffAt_γ_chart H i 0 1 hz))).sub
        (hbv1_p2.mul (contDiffAt_γ_chart H i 1 1 hz))
  have hcm : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (F_om ∘ c) q :=
    hcd.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas hc hq)
  refine (hcm.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [c.open_source.mem_nhds hq] with r hr
  have hr_ne : Ω_chart H i (c r) ≠ 0 := (Ω_chart_pos H i (c.map_source hr)).ne'
  have hexp := Ω_mul_omegaSpin4_collar_expand H i hr
  dsimp only [c] at hexp
  dsimp [F_om, Function.comp]
  rw [← coord_chi_eq_coord_chi_chart H i hr 0 0, ← coord_chi_eq_coord_chi_chart H i hr 0 1,
      ← hexp, inv_mul_cancel_left₀ hr_ne]

/-- Pointwise collar bounds on `Ω_sq * |trChi4|`, `|Ω_sq * omegaSpin4|`, and `‖psiChi4‖` at
`q = H.Φ u v ((H.e_chart i).symm y)` in terms of `h_env v` and `∑_{A,B} |χ_c u v y A B|`. -/
lemma collar_damping_and_psiChi_bounds
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u v c_γ C_H h_val : ℝ} {y : Vec2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hy : y ∈ (H.e_chart i).target)
    (hc_γ : 0 < c_γ) (hC_H : 0 < C_H) (hh1 : 1 ≤ h_val)
    (hΩ_hi : H.Ω_sq u v ((H.e_chart i).symm y) ≤ C_H)
    (hγ_quad : ∀ w : Vec2,
      let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
      c_γ * ‖w‖ ^ 2 ≤
        ∑ A : Fin 2, ∑ B : Fin 2,
          H.γ_screen u v ((H.e_chart i).symm y)
            (dsymm (EuclideanSpace.single A (1 : ℝ)))
            (dsymm (EuclideanSpace.single B (1 : ℝ))) * w A * w B ∧
      (∑ A : Fin 2, ∑ B : Fin 2,
        H.γ_screen u v ((H.e_chart i).symm y)
          (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ))) * w A * w B) ≤ C_H * ‖w‖ ^ 2)
    (hbv_fderiv : ‖fderiv ℝ (fun y' : Vec2 =>
      (show Vec2 from mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y')
        (H.b_v u v ((H.e_chart i).symm y')))) y‖ ≤ C_H)
    (hχ_bound : ∀ A B : Fin 2,
      let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
      |H.χ_incoming u v ((H.e_chart i).symm y)
        (dsymm (EuclideanSpace.single A (1 : ℝ)))
        (dsymm (EuclideanSpace.single B (1 : ℝ)))| ≤ h_val) :
    let ϑ := (H.e_chart i).symm y
    let q := H.Φ u v ϑ
    let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
    let K_gs : ℝ := (Real.sqrt c_γ)⁻¹ * (1 + C_H / c_γ)
    |H.Ω_sq u v ϑ * trChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q| ≤
      5 * C_H * K_gs ^ 2 * h_val ∧
    |H.Ω_sq u v ϑ * omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q| ≤
      2 * K_gs ^ 2 * (C_H + 2 * C_H ^ 2) * h_val ∧
    ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q‖ ≤
      4 * K_gs ^ 2 * ∑ A : Fin 2, ∑ B : Fin 2,
        |H.χ_incoming u v ϑ
          (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ)))| := by
  intro ϑ q dsymm K_gs
  have hϑ_src : ϑ ∈ (H.e_chart i).source := (H.e_chart i).map_target hy
  have hy_eq : H.e_chart i ϑ = y := (H.e_chart i).right_inv hy
  let c := collarChart4 H i
  have hq : q ∈ c.source := collarChart4_mem_source_of_Φ H i hu hv hϑ_src
  let z : Vec4 := mkCollarVec4 u v y
  have hcq : c q = z := by
    dsimp [c, q, z]; rw [collarChart4_apply_Φ H i hu hv, hy_eq]
  have hΩ_pos : 0 < H.Ω_sq u v ϑ := H.hΩ_pos u hu v hv ϑ
  have hΩ_chart_eq : Ω_chart H i z = H.Ω_sq u v ϑ := by
    unfold Ω_chart; simp [z, ϑ]
  have hγ_chart_eq : ∀ A B : Fin 2,
      γ_chart H i z A B =
        H.γ_screen u v ϑ (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ))) := by
    intro A B
    unfold γ_chart
    rw [mkCollarVec4_zero, mkCollarVec4_one]
    exact congrArg
      (fun w : Vec2 =>
        H.γ_screen u v ((H.e_chart i).symm w)
          (mfderiv I₂ I₂ (H.e_chart i).symm w (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (H.e_chart i).symm w (EuclideanSpace.single B (1 : ℝ))))
      (angProj4_mkCollarVec4 u v y)
  have hquad_z : ∀ w : Vec2,
      c_γ * ‖w‖ ^ 2 ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * w A * w B ∧
      (∑ A : Fin 2, ∑ B : Fin 2, γ_chart H i z A B * w A * w B) ≤ C_H * ‖w‖ ^ 2 := by
    intro w
    simp_rw [hγ_chart_eq]
    exact hγ_quad w
  obtain ⟨_, h00_hi, _, h11_hi, h01_abs, _, hc10_b, hc21_b, hc20_b⟩ :=
    gsCoeff_bounds_of_quad_bounds hc_γ hC_H (γ_chart_symm H i z 1 0) hquad_z
  have hK_gs_pos : 0 < K_gs := by
    dsimp [K_gs]; positivity
  have hc10_K : |gsCoeff10 H i z| ≤ K_gs := by
    have h1 : (Real.sqrt c_γ)⁻¹ ≤ K_gs := by
      dsimp [K_gs]
      have : 0 ≤ (Real.sqrt c_γ)⁻¹ * (C_H / c_γ) := by positivity
      linarith
    exact le_trans hc10_b h1
  have hc21_K : |gsCoeff21 H i z| ≤ K_gs := by
    have h1 : (Real.sqrt c_γ)⁻¹ ≤ K_gs := by
      dsimp [K_gs]
      have : 0 ≤ (Real.sqrt c_γ)⁻¹ * (C_H / c_γ) := by positivity
      linarith
    exact le_trans hc21_b h1
  have hc20_K : |gsCoeff20 H i z| ≤ K_gs := by
    have h1 : (Real.sqrt c_γ)⁻¹ * (C_H / c_γ) ≤ K_gs := by
      dsimp [K_gs]
      have : 0 ≤ (Real.sqrt c_γ)⁻¹ := by positivity
      linarith
    exact le_trans hc20_b h1
  -- Coordinate `χ_coord` agrees with `H.χ_incoming`
  let χ_in : Fin 2 → Fin 2 → ℝ := fun A B =>
    H.χ_incoming u v ϑ (dsymm (EuclideanSpace.single A (1 : ℝ)))
      (dsymm (EuclideanSpace.single B (1 : ℝ)))
  have hχ_coord_eq : ∀ A B : Fin 2,
      g.form q (along H.C_LC (AtlasChart.field c (basisVec4 (angIdx4 A))) (E₄_field H i) q)
        (AtlasChart.field c (basisVec4 (angIdx4 B)) q) = χ_in A B :=
    fun A B => coord_chi_eq_χ_incoming H i hu hv hy A B
  obtain ⟨hcs00, hcs01, hcs10, hcs11⟩ := chiScreen4_collar_expand H i hq
  dsimp only [c] at hcs00 hcs01 hcs10 hcs11
  rw [hcq, hχ_coord_eq 0 0] at hcs00
  rw [hcq, hχ_coord_eq 0 0, hχ_coord_eq 0 1] at hcs01
  rw [hcq, hχ_coord_eq 0 0, hχ_coord_eq 1 0] at hcs10
  rw [hcq, hχ_coord_eq 0 0, hχ_coord_eq 0 1, hχ_coord_eq 1 0, hχ_coord_eq 1 1] at hcs11
  have hprod_K : ∀ a b : ℝ, |a| ≤ K_gs → |b| ≤ K_gs → |a * b| ≤ K_gs ^ 2 := by
    intro a b ha hb
    rw [abs_mul, sq]
    exact mul_le_mul ha hb (abs_nonneg _) hK_gs_pos.le
  have hsq_K : ∀ a : ℝ, |a| ≤ K_gs → a ^ 2 ≤ K_gs ^ 2 := by
    intro a ha
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg a]) ha
  have h00_abs : |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q| ≤
      K_gs ^ 2 * |χ_in 0 0| := by
    rw [hcs00, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hsq_K _ hc10_K) (abs_nonneg _)
  have h01_cs_abs : |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 1 q| ≤
      K_gs ^ 2 * (|χ_in 0 0| + |χ_in 0 1|) := by
    rw [hcs01]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul (gsCoeff10 H i z * gsCoeff20 H i z),
        abs_mul (gsCoeff10 H i z * gsCoeff21 H i z)]
    have m1 := mul_le_mul_of_nonneg_right (hprod_K _ _ hc10_K hc20_K) (abs_nonneg (χ_in 0 0))
    have m2 := mul_le_mul_of_nonneg_right (hprod_K _ _ hc10_K hc21_K) (abs_nonneg (χ_in 0 1))
    linarith
  have h10_cs_abs : |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 0 q| ≤
      K_gs ^ 2 * (|χ_in 0 0| + |χ_in 1 0|) := by
    rw [hcs10]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul (gsCoeff20 H i z * gsCoeff10 H i z),
        abs_mul (gsCoeff21 H i z * gsCoeff10 H i z)]
    have m1 := mul_le_mul_of_nonneg_right (hprod_K _ _ hc20_K hc10_K) (abs_nonneg (χ_in 0 0))
    have m2 := mul_le_mul_of_nonneg_right (hprod_K _ _ hc21_K hc10_K) (abs_nonneg (χ_in 1 0))
    linarith
  have h11_abs : |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q| ≤
      K_gs ^ 2 * (|χ_in 0 0| + |χ_in 0 1| + |χ_in 1 0| + |χ_in 1 1|) := by
    rw [hcs11]
    refine le_trans (abs_add_le _ _) ?_
    have hfirst : |gsCoeff20 H i z ^ 2 * χ_in 0 0 +
        gsCoeff20 H i z * gsCoeff21 H i z * (χ_in 0 1 + χ_in 1 0)| ≤
        K_gs ^ 2 * (|χ_in 0 0| + |χ_in 0 1| + |χ_in 1 0|) := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_mul (gsCoeff20 H i z * gsCoeff21 H i z)]
      have m1 := mul_le_mul_of_nonneg_right (hsq_K _ hc20_K) (abs_nonneg (χ_in 0 0))
      have m2 := mul_le_mul (hprod_K _ _ hc20_K hc21_K) (abs_add_le (χ_in 0 1) (χ_in 1 0))
        (abs_nonneg _) (sq_nonneg K_gs)
      linarith
    have hsecond : |gsCoeff21 H i z ^ 2 * χ_in 1 1| ≤ K_gs ^ 2 * |χ_in 1 1| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hsq_K _ hc21_K) (abs_nonneg _)
    linarith
  -- 1. Bound `|Ω_sq * trChi4|`
  have htr_bound : |H.Ω_sq u v ϑ *
      trChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q| ≤
      5 * C_H * K_gs ^ 2 * h_val := by
    unfold trChi4
    rw [abs_mul, abs_of_pos hΩ_pos]
    have htr_abs : |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q +
        chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q| ≤
        5 * K_gs ^ 2 * h_val := by
      refine le_trans (abs_add_le _ _) ?_
      have hsum_h : |χ_in 0 0| + (|χ_in 0 0| + |χ_in 0 1| + |χ_in 1 0| + |χ_in 1 1|) ≤ 5 * h_val := by
        have hb00 : |χ_in 0 0| ≤ h_val := hχ_bound 0 0
        have hb01 : |χ_in 0 1| ≤ h_val := hχ_bound 0 1
        have hb10 : |χ_in 1 0| ≤ h_val := hχ_bound 1 0
        have hb11 : |χ_in 1 1| ≤ h_val := hχ_bound 1 1
        linarith
      have hm := mul_le_mul_of_nonneg_left hsum_h (sq_nonneg K_gs)
      linarith
    calc H.Ω_sq u v ϑ * |chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q +
            chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q|
        ≤ C_H * (5 * K_gs ^ 2 * h_val) :=
          mul_le_mul hΩ_hi htr_abs (abs_nonneg _) hC_H.le
      _ = 5 * C_H * K_gs ^ 2 * h_val := by ring
  -- 2. Bound `|Ω_sq * omegaSpin4|`
  have homega_bound : |H.Ω_sq u v ϑ *
      omegaSpin4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q| ≤
      2 * K_gs ^ 2 * (C_H + 2 * C_H ^ 2) * h_val := by
    have hexp := Ω_mul_omegaSpin4_collar_expand H i hq
    dsimp only [c] at hexp
    rw [hcq, hΩ_chart_eq, hχ_coord_eq 0 0, hχ_coord_eq 0 1] at hexp
    rw [hexp]
    have hpd0 : |pderiv4 2 (fun w => bv_chart H i w 0) z| ≤ C_H :=
      le_trans (abs_pderiv4_ang_bv_chart_le H i hu hv hy 0 0) hbv_fderiv
    have hpd1 : |pderiv4 2 (fun w => bv_chart H i w 1) z| ≤ C_H :=
      le_trans (abs_pderiv4_ang_bv_chart_le H i hu hv hy 0 1) hbv_fderiv
    have hγ00_abs : |γ_chart H i z 0 0| ≤ C_H := by
      rw [abs_of_pos (γ_chart_zero_zero_pos H i (hcq ▸ c.map_source hq))]; exact h00_hi
    have hγ11_abs : |γ_chart H i z 1 1| ≤ C_H := by
      have hpos : 0 < γ_chart H i z 1 1 := lt_of_lt_of_le hc_γ
        (gsCoeff_bounds_of_quad_bounds hc_γ hC_H (γ_chart_symm H i z 1 0) hquad_z).2.2.1
      rw [abs_of_pos hpos]; exact h11_hi
    have hγ10_abs : |γ_chart H i z 1 0| ≤ C_H := by
      rw [γ_chart_symm H i z 1 0]; exact h01_abs
    have hb00 : |χ_in 0 0| ≤ h_val := hχ_bound 0 0
    have hb01 : |χ_in 0 1| ≤ h_val := hχ_bound 0 1
    have hCH2_le : C_H ^ 2 ≤ C_H ^ 2 * h_val := le_mul_of_one_le_right (sq_nonneg C_H) hh1
    have hbrack0 : |H.Ω_sq u v ϑ * χ_in 0 0 -
        pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 0 -
        pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 0| ≤
        (C_H + 2 * C_H ^ 2) * h_val := by
      have h1 : |H.Ω_sq u v ϑ * χ_in 0 0| ≤ C_H * h_val := by
        rw [abs_mul, abs_of_pos hΩ_pos]
        exact mul_le_mul hΩ_hi hb00 (abs_nonneg _) hC_H.le
      have h2 : |pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 0| ≤ C_H ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hpd0 hγ00_abs (abs_nonneg _) hC_H.le
      have h3 : |pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 0| ≤ C_H ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hpd1 hγ10_abs (abs_nonneg _) hC_H.le
      have htri1 := abs_sub (H.Ω_sq u v ϑ * χ_in 0 0 -
        pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 0)
        (pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 0)
      have htri2 := abs_sub (H.Ω_sq u v ϑ * χ_in 0 0)
        (pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 0)
      linarith
    have hbrack1 : |H.Ω_sq u v ϑ * χ_in 0 1 -
        pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 1 -
        pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 1| ≤
        (C_H + 2 * C_H ^ 2) * h_val := by
      have h1 : |H.Ω_sq u v ϑ * χ_in 0 1| ≤ C_H * h_val := by
        rw [abs_mul, abs_of_pos hΩ_pos]
        exact mul_le_mul hΩ_hi hb01 (abs_nonneg _) hC_H.le
      have h2 : |pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 1| ≤ C_H ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hpd0 h01_abs (abs_nonneg _) hC_H.le
      have h3 : |pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 1| ≤ C_H ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul hpd1 hγ11_abs (abs_nonneg _) hC_H.le
      have htri1 := abs_sub (H.Ω_sq u v ϑ * χ_in 0 1 -
        pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 1)
        (pderiv4 2 (fun w => bv_chart H i w 1) z * γ_chart H i z 1 1)
      have htri2 := abs_sub (H.Ω_sq u v ϑ * χ_in 0 1)
        (pderiv4 2 (fun w => bv_chart H i w 0) z * γ_chart H i z 0 1)
      linarith
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul (gsCoeff10 H i z * gsCoeff20 H i z),
        abs_mul (gsCoeff10 H i z * gsCoeff21 H i z)]
    have hp1 := mul_le_mul (hprod_K _ _ hc10_K hc20_K) hbrack0 (abs_nonneg _) (sq_nonneg K_gs)
    have hp2 := mul_le_mul (hprod_K _ _ hc10_K hc21_K) hbrack1 (abs_nonneg _) (sq_nonneg K_gs)
    linarith
  -- 3. Bound `‖psiChi4‖`
  have hpsi_bound : ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q‖ ≤
      4 * K_gs ^ 2 * ∑ A : Fin 2, ∑ B : Fin 2, |χ_in A B| := by
    have hce : psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q =
        (chiHat11_4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q : ℂ) +
        (chiHat12_4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) q : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [psiChi4]
    rw [hce]
    refine le_trans (norm_add_le _ _) ?_
    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    unfold chiHat11_4 chiHat12_4
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsub11 := abs_sub
      (chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 0 q)
      (chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 1 q)
    have hadd12 := abs_add_le
      (chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 0 1 q)
      (chiScreen4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) 1 0 q)
    simp only [Fin.sum_univ_two]
    have hK_nn : 0 ≤ K_gs ^ 2 := sq_nonneg K_gs
    have m00 := mul_nonneg hK_nn (abs_nonneg (χ_in 0 0))
    have m01 := mul_nonneg hK_nn (abs_nonneg (χ_in 0 1))
    have m10 := mul_nonneg hK_nn (abs_nonneg (χ_in 1 0))
    have m11 := mul_nonneg hK_nn (abs_nonneg (χ_in 1 1))
    linarith [h00_abs, h01_cs_abs, h10_cs_abs, h11_abs]
  exact ⟨htr_bound, homega_bound, hpsi_bound⟩

/-- Joint `C^∞` regularity of `(v, y) ↦ H.χ_incoming u v ((e_chart i).symm y) (dsymm e_A) (dsymm e_B)`
on `Set.Ioo (-H.δ₀) 0 ×ˢ (H.e_chart i).target`. -/
lemma contDiffAt_chi_incoming_chart
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u v : ℝ} {y : Vec2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f) (hv : v ∈ Set.Ioo (-H.δ₀) 0)
    (hy : y ∈ (H.e_chart i).target) (A B : Fin 2) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec2 =>
        let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm p.2
        H.χ_incoming u p.1 ((H.e_chart i).symm p.2)
          (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ))))
      (v, y) := by
  let c := collarChart4 H i
  let ι_vy : ℝ × Vec2 → Vec4 := fun p => mkCollarVec4 u p.1 p.2
  have hι_cd : ContDiff ℝ (⊤ : ℕ∞) ι_vy := by
    let L_vy : ℝ × Vec2 →L[ℝ] Vec4 :=
      (ContinuousLinearMap.fst ℝ ℝ Vec2).smulRight (basisVec4 1) +
      ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 2) +
      ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ Vec2)).smulRight (basisVec4 3)
    have heq : ι_vy = fun p => mkCollarVec4 u 0 0 + L_vy p := by
      funext p; ext μ; fin_cases μ <;> simp [ι_vy, L_vy, mkCollarVec4, mkVec4, basisVec4_apply]
    rw [heq]
    exact contDiff_const.add L_vy.contDiff
  have hz : ι_vy (v, y) ∈ c.target := ⟨hu, hv, by simpa [ι_vy, angProj4_mkCollarVec4] using hy⟩
  have hcomp_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec2 => coord_chi_chart H i A B (ι_vy p)) (v, y) :=
    (contDiffAt_coord_chi_chart H i A B hz).comp (v, y) hι_cd.contDiffAt
  refine hcomp_cd.congr_of_eventuallyEq ?_
  have hopen : IsOpen (Set.Ioo (-H.δ₀) 0 ×ˢ (H.e_chart i).target) :=
    isOpen_Ioo.prod (H.e_chart i).open_target
  filter_upwards [hopen.mem_nhds ⟨hv, hy⟩] with p ⟨hp_v, hp_y⟩
  have hϑ' : (H.e_chart i).symm p.2 ∈ (H.e_chart i).source := (H.e_chart i).map_target hp_y
  have hq' : H.Φ u p.1 ((H.e_chart i).symm p.2) ∈ c.source :=
    collarChart4_mem_source_of_Φ H i hu hp_v hϑ'
  have hcq' : c (H.Φ u p.1 ((H.e_chart i).symm p.2)) = ι_vy p := by
    dsimp [c, ι_vy]
    rw [collarChart4_apply_Φ H i hu hp_v, (H.e_chart i).right_inv hp_y]
  have h1 := coord_chi_eq_coord_chi_chart H i hq' A B
  dsimp only [c] at h1
  rw [hcq'] at h1
  rw [← h1]
  exact (coord_chi_eq_χ_incoming H i hu hp_v hp_y A B).symm

/-- Before freezing the angle, the trace-free optical scalar already diverges
along an actual incoming generator approaching the prescribed label. -/
theorem exists_divergent_generator_of_weyl_blowup
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q_tilde u : ℝ} {ϑ_lim : S2}
    (hq_pos : 0 < q_tilde)
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hϑ_lim : ϑ_lim ∈ (H.e_chart i).source)
    (hweyl_top : ∫⁻ u_bar in Set.Ici H.u_bar0,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) *
        (‖H.f_CH i u u_bar ϑ_lim‖₊ : ℝ≥0∞) ^ 2 = ⊤) :
    ∀ p₀ : ℝ, 1 < p₀ → p₀ ≤ 2 →
      ∃ (v₁ r₀ C : ℝ) (ϑ_init : S2),
        v₁ ∈ Set.Ioo (-H.δ₀) 0 ∧ 0 < r₀ ∧ 0 < C ∧
        Metric.closedBall (H.e_chart i ϑ_lim) r₀ ⊆ (H.e_chart i).target ∧
        (∀ v ∈ Set.Ico v₁ 0,
          let θ := H.flow_bv u v₁ v ϑ_init
          θ ∈ (H.e_chart i).source ∧
          H.e_chart i θ ∈ Metric.closedBall (H.e_chart i ϑ_lim) r₀ ∧
          ‖H.e_chart i θ - H.e_chart i ϑ_lim‖ ≤ C * |v|) ∧
        ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal (Real.rpow
          ‖psiChi4 g H.C_LC (E₄_field H.toSphericalOpticalCollar4 i) (E₁_field H.toSphericalOpticalCollar4 i) (E₂_field H.toSphericalOpticalCollar4 i)
            (H.Φ u v (H.flow_bv u v₁ v ϑ_init))‖ p₀) = ⊤ := by
    intro p₀ hp₀_gt1 hp₀_le2
    let G := H.toSphericalOpticalCollar4
    have hp₀_pos : 0 < p₀ := by linarith
    let y_lim : Vec2 := H.e_chart i ϑ_lim
    have hy_lim_tgt : y_lim ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ_lim
    have hsymm_ylim : (H.e_chart i).symm y_lim = ϑ_lim := (H.e_chart i).left_inv hϑ_lim
    obtain ⟨r₀, hr₀_pos, hK_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((H.e_chart i).open_target.mem_nhds hy_lim_tgt)
    let K_ang : Set Vec2 := Metric.closedBall y_lim r₀
    have hK_compact : IsCompact K_ang := isCompact_closedBall y_lim r₀
    let v₀ : ℝ := vOfUBar H.κ_minus H.u_bar0
    have hv₀_gt : -H.δ₀ < v₀ := by unfold v₀ vOfUBar; linarith [H.hv_in_collar]
    have hv₀_lt : v₀ < 0 := vOfUBar_neg H.hκ_pos H.u_bar0
    -- Extract chart regularity on `[v₀, 0) × [u, u] × K_ang`
    obtain ⟨c_0, c_γ, C_H, h_env, hc_0, hc_γ, hC_H, hhenv_cont, hhenv_int, hvh2_int,
      hhenv_ge1, hreg_pt⟩ :=
      H.hchart_regularity i v₀ u u K_ang hv₀_gt hv₀_lt hu.1 le_rfl hu.2 hK_compact hK_sub
    -- Extract `f_CH` regularity and Riemann tidal bridge on `K_ang`
    obtain ⟨hf_pt_all, hf_riem_K⟩ := H.hf_CH_regularity_and_riemann i u hu
    obtain ⟨hf_c1_lim, _, _⟩ := hf_pt_all ϑ_lim hϑ_lim
    obtain ⟨c_ab, C_ab, a_pos, g_grad, R_sub, hc_ab, hc_ab_le, hg_grad_meas, _,
      hg_grad_l2, hR_sub_l1, _, hriem_pt⟩ := hf_riem_K K_ang hK_compact hK_sub
    have hC_ab_pos : 0 < C_ab := lt_of_lt_of_le hc_ab hc_ab_le
    -- Frame damping constant `C_damp` and tail choice `u₁ ≥ u_bar0 + 1`
    let K_gs : ℝ := (Real.sqrt c_γ)⁻¹ * (1 + C_H / c_γ)
    have hK_gs_pos : 0 < K_gs := by dsimp [K_gs]; positivity
    let C_damp : ℝ := (5 * C_H + 4 * (C_H + 2 * C_H ^ 2)) * K_gs ^ 2 + 1
    have hC_damp_pos : 0 < C_damp := by dsimp [C_damp]; positivity
    have hhenv_nn : ∀ v ∈ Set.Ico v₀ 0, 0 ≤ h_env v :=
      fun v hv => le_trans zero_le_one (hhenv_ge1 v hv)
    obtain ⟨u₁_a, hu₁_a_ge, hu₁_a_tail⟩ :=
      exists_tail_lintegral_lt_of_integrableOn H.hκ_pos hhenv_nn hhenv_int
        (show 0 < (10 * C_damp)⁻¹ by positivity)
    let η_shoot : ℝ := min (r₀ / 4) (1 / 2) / C_H
    have hη_shoot_pos : 0 < η_shoot := div_pos (lt_min (by linarith) (by norm_num)) hC_H
    have hev_v_small : ∀ᶠ s : ℝ in atTop, |vOfUBar H.κ_minus s| < η_shoot := by
      have ht : Tendsto (fun s => |vOfUBar H.κ_minus s|) atTop (𝓝 0) := by
        simpa using (tendsto_vOfUBar_atTop H.hκ_pos).abs
      exact ht.eventually (gt_mem_nhds hη_shoot_pos)
    obtain ⟨u₁_b, hu₁_b_spec⟩ := Filter.eventually_atTop.mp hev_v_small
    let u₁ : ℝ := max u₁_a u₁_b
    have hu₁_ge_ub0_add1 : H.u_bar0 + 1 ≤ u₁ := le_trans hu₁_a_ge (le_max_left _ _)
    have hu₁_ge_ub0 : H.u_bar0 ≤ u₁ := by linarith
    have hu₁_ge1 : 1 ≤ u₁ := le_trans H.hu_bar0_ge1 hu₁_ge_ub0
    let v₁ : ℝ := vOfUBar H.κ_minus u₁
    have hv₀_le_v₁ : v₀ ≤ v₁ := (strictMono_vOfUBar H.hκ_pos).monotone hu₁_ge_ub0
    have hv₁_col : v₁ ∈ Set.Ioo (-H.δ₀) 0 :=
      ⟨lt_of_lt_of_le hv₀_gt hv₀_le_v₁, vOfUBar_neg H.hκ_pos u₁⟩
    have hv₁_small : |v₁| * C_H ≤ min (r₀ / 4) (1 / 2) := by
      have hlt : |v₁| < η_shoot := hu₁_b_spec u₁ (le_max_right _ _)
      exact (lt_div_iff₀ hC_H).mp hlt |>.le
    -- Apply backward horizon shooting on `[v₁, 0)`
    have hbv_norm : ∀ s ∈ Set.Ico v₁ 0, ∀ y ∈ Metric.closedBall y_lim r₀,
        ‖(show Vec2 from mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y)
          (H.b_v u s ((H.e_chart i).symm y)))‖ ≤ C_H :=
      fun s hs y hy =>
        (hreg_pt s ⟨le_trans hv₀_le_v₁ hs.1, hs.2⟩ u ⟨le_rfl, le_rfl⟩ y hy).2.2.2.1
    have hbv_fd : ∀ s ∈ Set.Ico v₁ 0, ∀ y ∈ Metric.closedBall y_lim r₀,
        ‖fderiv ℝ (fun y' : Vec2 =>
          (show Vec2 from mfderiv I₂ I₂ (H.e_chart i) ((H.e_chart i).symm y')
            (H.b_v u s ((H.e_chart i).symm y')))) y‖ ≤ C_H :=
      fun s hs y hy =>
        (hreg_pt s ⟨le_trans hv₀_le_v₁ hs.1, hs.2⟩ u ⟨le_rfl, le_rfl⟩ y hy).2.2.2.2.2.1
    obtain ⟨ϑ_init, _, hgen_spec⟩ := exists_incoming_generator_to_horizon G i
      hu hv₁_col hr₀_pos hC_H hϑ_lim hK_sub hbv_norm hbv_fd
      (le_trans hv₁_small (min_le_left _ _)) (le_trans hv₁_small (min_le_right _ _))
    let ϑ_gen : ℝ → S2 := fun v => H.flow_bv u v₁ v ϑ_init
    let y_gen : ℝ → Vec2 := fun v => H.e_chart i (ϑ_gen v)
    have hquarter_sub : Metric.closedBall y_lim (r₀ / 4) ⊆ K_ang :=
      Metric.closedBall_subset_closedBall (by linarith)
    have hgen_in : ∀ v ∈ Set.Ico v₁ 0,
        ϑ_gen v ∈ (H.e_chart i).source ∧
        y_gen v ∈ K_ang ∧
        ‖y_gen v - y_lim‖ ≤ C_H * |v| := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := hgen_spec v hv
      exact ⟨h1, hquarter_sub h2, h3⟩
    -- Set up the `u̲`-reparameterized incoming generator `σ_u` on `[u₁, ∞)`
    let σ_v : ℝ → M := fun v => H.Φ u v (ϑ_gen v)
    let σ_u : ℝ → M := fun s => σ_v (vOfUBar H.κ_minus s)
    have hvs_Ico : ∀ s ≥ u₁, vOfUBar H.κ_minus s ∈ Set.Ico v₁ 0 :=
      fun s hs => ⟨(strictMono_vOfUBar H.hκ_pos).monotone hs, vOfUBar_neg H.hκ_pos s⟩
    have hσ_u_src : ∀ s ≥ u₁, σ_u s ∈ (collarChart4 G i).source := by
      intro s hs
      have hv_s := hvs_Ico s hs
      exact collarChart4_mem_source_of_Φ G i hu
        ⟨lt_of_lt_of_le hv₁_col.1 hv_s.1, hv_s.2⟩ (hgen_in _ hv_s).1
    let ψ_chi : ℝ → ℂ := fun s =>
      psiChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)
    let g_damp : ℝ → ℂ := fun s =>
      let v_s := vOfUBar H.κ_minus s
      ((Real.exp (-2 * H.κ_minus * s) * H.Ω_sq u v_s (ϑ_gen v_s) : ℝ) : ℂ) *
        ((trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s) : ℂ) +
          2 * Complex.I *
            (omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s) : ℂ))
    let F_rhs : ℝ → ℂ := fun s =>
      let v_s := vOfUBar H.κ_minus s
      ((Real.exp (-2 * H.κ_minus * s) * H.Ω_sq u v_s (ϑ_gen v_s) : ℝ) : ℂ) *
        psiAlphaTf4 g H.C_LC H.hreg_LC H.htorsion_LC
          (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)
    -- Verify `HasDerivAt ψ_chi (F_rhs s - g_damp s * ψ_chi s) s` for all `s ≥ u₁`
    have hψ_ode_all : ∀ s ≥ u₁, HasDerivAt ψ_chi (F_rhs s - g_damp s * ψ_chi s) s := by
      intro s hs
      obtain ⟨hσ_cm, hσ_vel⟩ := contMDiffAt_and_velocity_incoming_generator_uBar H i
        hu hu₁_ge_ub0 hs (hgen_in _ (hvs_Ico s hs)).1
      let U_c := (collarChart4 G i).source
      have hU_c : IsOpen U_c := (collarChart4 G i).open_source
      have hq_s : σ_u s ∈ U_c := hσ_u_src s hs
      exact hasDerivAt_psiChi4_along_scaled_null g H.C_LC H.hreg_LC H.hcompat_LC H.htorsion_LC
        hU_c hσ_cm hq_s hσ_vel
        (smooth_E₄_field G i) (smooth_E₁_field G i) (smooth_E₂_field G i)
        (frame_orthonormal_and_null G i hq_s).1
        (fun q hq => (frame_orthonormal_and_null G i hq).2.1)
        (fun q hq => (frame_orthonormal_and_null G i hq).2.2.1)
        (fun q hq => (frame_orthonormal_and_null G i hq).2.2.2.1)
        (fun q hq => (frame_orthonormal_and_null G i hq).2.2.2.2.1)
        (fun q hq => (frame_orthonormal_and_null G i hq).2.2.2.2.2.1)
        (fun q hq => (frame_orthonormal_and_null G i hq).2.2.2.2.2.2)
        (fun q hq => along_E₄_field_self_zero G i hq)
        (form_E₄_mlieBracket_screen_zero G i hq_s)
    -- Smoothness/continuity of `ψ_chi`, `g_damp`, and `F_rhs = deriv ψ_chi + g_damp * ψ_chi` on `Set.Ici u₁`
    have hψ_c1_at : ∀ s ≥ u₁, ContDiffAt ℝ (⊤ : ℕ∞) ψ_chi s := by
      intro s hs
      obtain ⟨hσ_cm, _⟩ := contMDiffAt_and_velocity_incoming_generator_uBar H i
        hu hu₁_ge_ub0 hs (hgen_in _ (hvs_Ico s hs)).1
      have hq_s : σ_u s ∈ (collarChart4 G i).source := hσ_u_src s hs
      have hcs_cd : ∀ A B : Fin 2, ContDiffAt ℝ (⊤ : ℕ∞)
          (fun τ => chiScreen4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) A B (σ_u τ)) s :=
        fun A B => contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chiScreen4_collar G i A B).contMDiffAt
            ((collarChart4 G i).open_source.mem_nhds hq_s)).comp s hσ_cm)
      have h11_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun τ => chiHat11_4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u τ)) s :=
        contDiffAt_const.mul ((hcs_cd 0 0).sub (hcs_cd 1 1))
      have h12_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun τ => chiHat12_4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u τ)) s :=
        contDiffAt_const.mul ((hcs_cd 0 1).add (hcs_cd 1 0))
      have heq : ψ_chi = fun τ =>
          ((chiHat11_4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u τ) : ℝ) : ℂ) +
          ((chiHat12_4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u τ) : ℝ) : ℂ) *
            Complex.I := by
        funext τ; apply Complex.ext <;> simp [ψ_chi, psiChi4]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp s h11_cd).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp s h12_cd).mul contDiffAt_const)
    have hψ_cont : ContinuousOn ψ_chi (Set.Ici u₁) :=
      fun s hs => (hψ_c1_at s hs).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g_damp (Set.Ici u₁) := by
      intro s hs
      obtain ⟨hσ_cm, _⟩ := contMDiffAt_and_velocity_incoming_generator_uBar H i
        hu hu₁_ge_ub0 hs (hgen_in _ (hvs_Ico s hs)).1
      have hq_s : σ_u s ∈ (collarChart4 G i).source := hσ_u_src s hs
      have hnhds_src := (collarChart4 G i).open_source.mem_nhds hq_s
      have hcs00_c : ContinuousAt
          (fun τ => chiScreen4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) 0 0 (σ_u τ)) s :=
        (((contMDiffOn_chiScreen4_collar G i 0 0).contMDiffAt hnhds_src).comp s hσ_cm).continuousAt
      have hcs11_c : ContinuousAt
          (fun τ => chiScreen4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) 1 1 (σ_u τ)) s :=
        (((contMDiffOn_chiScreen4_collar G i 1 1).contMDiffAt hnhds_src).comp s hσ_cm).continuousAt
      have hom_c : ContinuousAt
          (fun τ => omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u τ)) s :=
        (((contMDiffOn_omegaSpin4_collar G i).contMDiffAt hnhds_src).comp s hσ_cm).continuousAt
      have hv_s := hvs_Ico s hs
      have hvs_col : vOfUBar H.κ_minus s ∈ Set.Ioo (-H.δ₀) 0 :=
        ⟨lt_of_lt_of_le hv₁_col.1 hv_s.1, hv_s.2⟩
      have hΩ_c : ContinuousAt (fun τ => H.Ω_sq u (vOfUBar H.κ_minus τ) (ϑ_gen (vOfUBar H.κ_minus τ))) s := by
        let c := collarChart4 G i
        have hc := collarChart4_mem_maximalAtlas G i
        have hz_s : c (σ_u s) ∈ c.target := c.map_source hq_s
        have hcσ_cont : ContinuousAt (fun τ => c (σ_u τ)) s :=
          ((contMDiffAt_of_mem_maximalAtlas hc hq_s).comp s hσ_cm).continuousAt
        have h1 : ContinuousAt (fun τ => Ω_chart G i (c (σ_u τ))) s :=
          ContinuousAt.comp (g := Ω_chart G i) (f := fun τ => c (σ_u τ))
            (contDiffAt_Ω_chart G i hz_s).continuousAt hcσ_cont
        refine h1.congr ?_
        have hfl_cont : ContinuousAt (fun τ => ϑ_gen (vOfUBar H.κ_minus τ)) s :=
          ((contMDiffAt_flow_bv_time G hu hv₁_col hvs_col ϑ_init).comp s
            (contDiff_vOfUBar H.κ_minus).contMDiff.contMDiffAt).continuousAt
        have hv_ev : ∀ᶠ τ in 𝓝 s, vOfUBar H.κ_minus τ ∈ Set.Ioo (-H.δ₀) 0 :=
          (contDiff_vOfUBar H.κ_minus).continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds hvs_col)
        have hsrc_ev : ∀ᶠ τ in 𝓝 s, ϑ_gen (vOfUBar H.κ_minus τ) ∈ (H.e_chart i).source :=
          hfl_cont.eventually ((H.e_chart i).open_source.mem_nhds (hgen_in _ hv_s).1)
        filter_upwards [hv_ev, hsrc_ev] with τ hτ_v hτ_src
        dsimp [c, σ_u, σ_v]
        rw [collarChart4_apply_Φ G i hu hτ_v]
        unfold Ω_chart
        rw [mkCollarVec4_zero, mkCollarVec4_one]
        refine congrArg (H.Ω_sq u (vOfUBar H.κ_minus τ)) ?_
        rw [angProj4_mkCollarVec4]
        exact (H.e_chart i).left_inv hτ_src
      have hexp_c : ContinuousAt (fun τ => Real.exp (-2 * H.κ_minus * τ)) s :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
      have htot : ContinuousAt g_damp s := by
        dsimp [g_damp, trChi4]
        exact (ContinuousAt.comp Complex.continuous_ofReal.continuousAt (hexp_c.mul hΩ_c)).mul
          ((ContinuousAt.comp Complex.continuous_ofReal.continuousAt (hcs00_c.add hcs11_c)).add
            (continuousAt_const.mul (ContinuousAt.comp Complex.continuous_ofReal.continuousAt hom_c)))
      exact htot.continuousWithinAt
    have hF_cont : ContinuousOn F_rhs (Set.Ici u₁) := by
      have hdψ_cont : ContinuousOn (deriv ψ_chi) (Set.Ici u₁) := by
        intro s hs
        have hd1 : ContDiffAt ℝ 1 ψ_chi s :=
          (hψ_c1_at s hs).of_le (WithTop.coe_le_coe.mpr le_top)
        have hfd_cont : ContinuousAt (fderiv ℝ ψ_chi) s :=
          (hd1.fderiv_right (m := 0) le_rfl).continuousAt
        have h_eval : ContinuousAt (fun τ => fderiv ℝ ψ_chi τ (1 : ℝ)) s :=
          ContinuousAt.comp (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).continuous.continuousAt hfd_cont
        have heq : (fun τ => fderiv ℝ ψ_chi τ (1 : ℝ)) = deriv ψ_chi := rfl
        rw [heq] at h_eval
        exact h_eval.continuousWithinAt
      have hF_eq : ∀ s ∈ Set.Ici u₁, F_rhs s = deriv ψ_chi s + g_damp s * ψ_chi s := by
        intro s hs
        rw [(hψ_ode_all s hs).deriv]
        ring
      exact (hdψ_cont.add (hg_cont.mul hψ_cont)).congr hF_eq
    -- Smallness `∫⁻ s in Set.Ici u₁, ENNReal.ofReal ‖g_damp s‖ ≤ ENNReal.ofReal (1 / 10)`
    have hg_small : (∫⁻ s in Set.Ici u₁, ENNReal.ofReal ‖g_damp s‖) ≤ ENNReal.ofReal (1 / 10) := by
      have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ici u₁)),
          ENNReal.ofReal ‖g_damp s‖ ≤
            ENNReal.ofReal C_damp *
              (ENNReal.ofReal (Real.exp (-2 * H.κ_minus * s)) *
                ENNReal.ofReal (h_env (vOfUBar H.κ_minus s))) := by
        rw [ae_restrict_iff' measurableSet_Ici]
        refine Filter.Eventually.of_forall fun s hs => ?_
        let v_s := vOfUBar H.κ_minus s
        have hv_s : v_s ∈ Set.Ico v₁ 0 := hvs_Ico s hs
        have hv_s0 : v_s ∈ Set.Ico v₀ 0 := ⟨le_trans hv₀_le_v₁ hv_s.1, hv_s.2⟩
        have hvs_col : v_s ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv_s.1, hv_s.2⟩
        obtain ⟨hsrc_s, hy_K_s, _⟩ := hgen_in v_s hv_s
        have hy_tgt_s : y_gen v_s ∈ (H.e_chart i).target := hK_sub hy_K_s
        have hsymm_ys : (H.e_chart i).symm (y_gen v_s) = ϑ_gen v_s :=
          (H.e_chart i).left_inv hsrc_s
        have hreg_s := hreg_pt v_s hv_s0 u ⟨le_rfl, le_rfl⟩ (y_gen v_s) hy_K_s
        obtain ⟨htr_b, hom_b, _⟩ := collar_damping_and_psiChi_bounds G i hu hvs_col hy_tgt_s
          hc_γ hC_H (hhenv_ge1 v_s hv_s0)
          hreg_s.2.1 hreg_s.2.2.1 hreg_s.2.2.2.2.2.1
          (fun A B => (hreg_s.2.2.2.2.2.2.2.2 A B).2.2.1)
        rw [hsymm_ys] at htr_b hom_b
        have hΩ_pos_s : 0 < H.Ω_sq u v_s (ϑ_gen v_s) := H.hΩ_pos u hu v_s hvs_col _
        have hgd_le : ‖g_damp s‖ ≤ C_damp * (Real.exp (-2 * H.κ_minus * s) * h_env v_s) := by
          dsimp [g_damp]
          rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hΩ_pos_s.le)]
          have hsum_le : ‖(trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s) : ℂ) +
              2 * Complex.I *
                (omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s) : ℂ)‖ ≤
              |trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| +
              2 * |omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| := by
            refine le_trans (norm_add_le _ _) ?_
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
                Complex.norm_ofNat, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          have hmul_Ω : H.Ω_sq u v_s (ϑ_gen v_s) *
              (|trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| +
               2 * |omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)|) ≤
              C_damp * h_env v_s := by
            rw [mul_add, ← abs_of_pos hΩ_pos_s, ← abs_mul,
                show |H.Ω_sq u v_s (ϑ_gen v_s)| * (2 * |omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)|) =
                  2 * |H.Ω_sq u v_s (ϑ_gen v_s) * omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| by
                  rw [abs_mul]; ring]
            dsimp [C_damp, σ_u, σ_v, v_s] at htr_b hom_b ⊢
            have hh_nn := hhenv_nn v_s hv_s0
            linarith [htr_b, hom_b, hh_nn]
          calc (Real.exp (-2 * H.κ_minus * s) * H.Ω_sq u v_s (ϑ_gen v_s)) * _
              ≤ (Real.exp (-2 * H.κ_minus * s) * H.Ω_sq u v_s (ϑ_gen v_s)) *
                  (|trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| +
                   2 * |omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)|) :=
                mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Real.exp_pos _).le hΩ_pos_s.le)
            _ = Real.exp (-2 * H.κ_minus * s) *
                  (H.Ω_sq u v_s (ϑ_gen v_s) *
                    (|trChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)| +
                     2 * |omegaSpin4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)|)) := by ring
            _ ≤ Real.exp (-2 * H.κ_minus * s) * (C_damp * h_env v_s) :=
                mul_le_mul_of_nonneg_left hmul_Ω (Real.exp_pos _).le
            _ = C_damp * (Real.exp (-2 * H.κ_minus * s) * h_env v_s) := by ring
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC_damp_pos.le]
        exact ENNReal.ofReal_le_ofReal hgd_le
      refine le_trans (lintegral_mono_ae hpt) ?_
      refine le_trans (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
      rw [← lintegral_Ico_vOfUBar_eq H.hκ_pos u₁ (fun v => ENNReal.ofReal (h_env v))]
      have hsub_v : Set.Ico v₁ 0 ⊆ Set.Ico (vOfUBar H.κ_minus u₁_a) 0 :=
        Set.Ico_subset_Ico_left ((strictMono_vOfUBar H.hκ_pos).monotone (le_max_left _ _))
      calc ENNReal.ofReal C_damp * ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal (h_env v)
          ≤ ENNReal.ofReal C_damp *
              ∫⁻ v in Set.Ico (vOfUBar H.κ_minus u₁_a) 0, ENNReal.ofReal (h_env v) :=
            mul_le_mul_of_nonneg_left (lintegral_mono_set hsub_v) zero_le
        _ ≤ ENNReal.ofReal C_damp * ENNReal.ofReal ((10 * C_damp)⁻¹) :=
            mul_le_mul_of_nonneg_left hu₁_a_tail.le zero_le
        _ = ENNReal.ofReal (1 / 10) := by
            rw [← ENNReal.ofReal_mul hC_damp_pos.le]
            congr 1
            field_simp [hC_damp_pos.ne']
    -- Set up the coercive error `E_err` on `Set.Ici u₁`
    obtain ⟨C_pow, hC_pow_pos, hC_pow_bound⟩ := rpow_mul_exp_neg_le_const
      (α := 2 * H.κ_minus) (β := q_tilde) (by linarith [H.hκ_pos])
    let C_ang_coef : ℝ := (6 / 5 : ℝ) * C_H ^ 2 * C_ab ^ 2 * (2 * H.κ_minus)⁻¹
    let C_ric_coef : ℝ := (6 / 5 : ℝ) * C_H * C_ab * C_pow
    let E_err : ℝ → ℝ := fun s =>
      C_ang_coef * ((1 / 2 : ℝ) * (Real.rpow s (2 * q_tilde) * Real.exp (-4 * H.κ_minus * s)) +
        (1 / 2 : ℝ) * (g_grad s) ^ 2) +
      C_ric_coef * (Real.exp (-2 * H.κ_minus * s) * R_sub (vOfUBar H.κ_minus s))
    have hE_nn : ∀ s ≥ u₁, 0 ≤ E_err s := by
      intro s hs
      have hs_ub0 : H.u_bar0 ≤ s := le_trans hu₁_ge_ub0 hs
      have hs1 : (1 : ℝ) ≤ s := le_trans hu₁_ge1 hs
      obtain ⟨_, hR_nn, _, _, _, _, _, _, _, _⟩ :=
        hriem_pt s hs_ub0 y_lim (Metric.mem_closedBall_self hr₀_pos.le)
      have hC_ang_nn : 0 ≤ C_ang_coef := by
        dsimp [C_ang_coef]; have := H.hκ_pos; positivity
      have hC_ric_nn : 0 ≤ C_ric_coef := by dsimp [C_ric_coef]; positivity
      dsimp [E_err]
      refine add_nonneg (mul_nonneg hC_ang_nn (add_nonneg ?_ (by positivity)))
        (mul_nonneg hC_ric_nn (mul_nonneg (Real.exp_pos _).le hR_nn))
      exact mul_nonneg (by norm_num)
        (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have hE_fin : ∫⁻ s in Set.Ici u₁, ENNReal.ofReal (E_err s) < ⊤ := by
      let e1 : ℝ → ℝ≥0∞ := fun s =>
        ENNReal.ofReal ((C_ang_coef * (1 / 2 : ℝ)) *
          (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s)))
      let e2 : ℝ → ℝ≥0∞ := fun s =>
        ENNReal.ofReal ((C_ang_coef * (1 / 2 : ℝ)) * (g_grad s) ^ 2)
      let e3 : ℝ → ℝ≥0∞ := fun s =>
        ENNReal.ofReal C_ric_coef *
          (ENNReal.ofReal (Real.exp (-2 * H.κ_minus * s)) *
            ENNReal.ofReal (R_sub (vOfUBar H.κ_minus s)))
      have hC_ang_nn : 0 ≤ C_ang_coef := by
        dsimp [C_ang_coef]; have := H.hκ_pos; positivity
      have hC_ric_nn : 0 ≤ C_ric_coef := by dsimp [C_ric_coef]; positivity
      have hpt : ∀ᵐ s ∂(volume.restrict (Set.Ici u₁)),
          ENNReal.ofReal (E_err s) ≤ (e1 s + e2 s) + e3 s := by
        rw [ae_restrict_iff' measurableSet_Ici]
        refine Filter.Eventually.of_forall fun s hs => ?_
        change u₁ ≤ s at hs
        have hs1 : (1 : ℝ) ≤ s := le_trans hu₁_ge1 hs
        obtain ⟨_, hR_nn, _, _, _, _, _, _, _, _⟩ :=
          hriem_pt s (le_trans hu₁_ge_ub0 hs) y_lim (Metric.mem_closedBall_self hr₀_pos.le)
        have hnn_a : 0 ≤ (C_ang_coef * (1 / 2 : ℝ)) *
            (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s)) :=
          mul_nonneg (by positivity)
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
        have hnn_b : 0 ≤ (C_ang_coef * (1 / 2 : ℝ)) * (g_grad s) ^ 2 := by positivity
        have hnn_c : 0 ≤ C_ric_coef * (Real.exp (-2 * H.κ_minus * s) * R_sub (vOfUBar H.κ_minus s)) :=
          mul_nonneg hC_ric_nn (mul_nonneg (Real.exp_pos _).le hR_nn)
        have heq_E : E_err s =
            ((C_ang_coef * (1 / 2 : ℝ)) *
              (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s)) +
             (C_ang_coef * (1 / 2 : ℝ)) * (g_grad s) ^ 2) +
            C_ric_coef * (Real.exp (-2 * H.κ_minus * s) * R_sub (vOfUBar H.κ_minus s)) := by
          dsimp [E_err]; ring_nf
        rw [heq_E, ENNReal.ofReal_add (add_nonneg hnn_a hnn_b) hnn_c,
            ENNReal.ofReal_add hnn_a hnn_b]
        dsimp [e1, e2, e3]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC_ric_nn]
      have hm1 : AEMeasurable e1 (volume.restrict (Set.Ici u₁)) := by
        have hc : ContinuousOn (fun s => (C_ang_coef * (1 / 2 : ℝ)) *
            (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s))) (Set.Ici u₁) :=
          continuousOn_const.mul
            ((ContinuousOn.rpow_const continuousOn_id fun s hs => by
              change u₁ ≤ s at hs; exact Or.inl (show s ≠ 0 by linarith)).mul
              (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        exact (ENNReal.continuous_ofReal.comp_continuousOn hc).aemeasurable measurableSet_Ici
      have hm2 : AEMeasurable e2 (volume.restrict (Set.Ici u₁)) := by
        have hg_u1 : AEStronglyMeasurable g_grad (volume.restrict (Set.Ici u₁)) :=
          hg_grad_meas.mono_measure (Measure.restrict_mono (Set.Ici_subset_Ici.mpr hu₁_ge_ub0) le_rfl)
        exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          ((hg_u1.aemeasurable.pow_const 2).const_mul _)
      refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
      rw [lintegral_add_left' (show AEMeasurable (fun s => e1 s + e2 s) _ from hm1.add hm2),
          lintegral_add_left' hm1]
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩
      · have h1 : ∫⁻ s in Set.Ici u₁, e1 s ≤
            ENNReal.ofReal (C_ang_coef * (1 / 2 : ℝ)) *
              ∫⁻ s in Set.Ici u₁,
                ENNReal.ofReal (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s)) := by
          have hmul : ∀ s, e1 s = ENNReal.ofReal (C_ang_coef * (1 / 2 : ℝ)) *
              ENNReal.ofReal (Real.rpow s (2 * q_tilde) * Real.exp (-(4 * H.κ_minus) * s)) :=
            fun s => ENNReal.ofReal_mul (by positivity)
          simp_rw [hmul]
          exact lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _
        exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_rpow_mul_exp_neg_lt_top (by linarith [H.hκ_pos]) hu₁_ge1))
      · have h2 : ∫⁻ s in Set.Ici u₁, e2 s ≤
            ENNReal.ofReal (C_ang_coef * (1 / 2 : ℝ)) *
              ∫⁻ s in Set.Ici H.u_bar0, ENNReal.ofReal ((g_grad s) ^ 2) := by
          have hmul : ∀ s, e2 s = ENNReal.ofReal (C_ang_coef * (1 / 2 : ℝ)) *
              ENNReal.ofReal ((g_grad s) ^ 2) :=
            fun s => ENNReal.ofReal_mul (by positivity)
          simp_rw [hmul]
          refine le_trans (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
          exact mul_le_mul_of_nonneg_left
            (lintegral_mono_set (Set.Ici_subset_Ici.mpr hu₁_ge_ub0)) zero_le
        exact lt_of_le_of_lt h2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_grad_l2)
      · have h3 : ∫⁻ s in Set.Ici u₁, e3 s ≤
            ENNReal.ofReal C_ric_coef *
              ∫⁻ v in Set.Ico v₀ 0, ENNReal.ofReal (R_sub v) := by
          dsimp [e3]
          refine le_trans (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
          rw [← lintegral_Ico_vOfUBar_eq H.hκ_pos u₁ (fun v => ENNReal.ofReal (R_sub v))]
          exact mul_le_mul_of_nonneg_left
            (lintegral_mono_set (Set.Ico_subset_Ico_left hv₀_le_v₁)) zero_le
        exact lt_of_le_of_lt h3 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR_sub_l1)
    -- Verify the coercive tidal pairing inequality for all `s > u₁`
    let c_main : ℝ := (4 / 5 : ℝ) * c_0 * c_ab
    have hc_main_pos : 0 < c_main := by dsimp [c_main]; positivity
    have hcoercive : ∀ s > u₁, ∀ M_val : ℂ,
        (4 / 5 : ℝ) ≤ M_val.re → ‖M_val‖ ≤ 6 / 5 →
        let W_s : ℂ := -((Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
          starRingEnd ℂ (H.f_CH i u s ϑ_lim)
        c_main * Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2 -
          ((M_val * F_rhs s) * W_s).re ≤ E_err s := by
      intro s hs_gt M_val hM_re hM_norm W_s
      have hs_ge : u₁ ≤ s := hs_gt.le
      have hs_ub0 : H.u_bar0 ≤ s := le_trans hu₁_ge_ub0 hs_ge
      have hs1 : (1 : ℝ) ≤ s := le_trans hu₁_ge1 hs_ge
      let v_s := vOfUBar H.κ_minus s
      have hv_s : v_s ∈ Set.Ico v₁ 0 := hvs_Ico s hs_ge
      have hv_s0 : v_s ∈ Set.Ico v₀ 0 := ⟨le_trans hv₀_le_v₁ hv_s.1, hv_s.2⟩
      have hvs_col : v_s ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv_s.1, hv_s.2⟩
      obtain ⟨hsrc_s, hy_K_s, hy_dist_s⟩ := hgen_in v_s hv_s
      have hsymm_ys : (H.e_chart i).symm (y_gen v_s) = ϑ_gen v_s :=
        (H.e_chart i).left_inv hsrc_s
      -- Riemann bridge at `(s, y_gen v_s)`
      obtain ⟨hg_nn, hR_nn, ha_lo, ha_hi, _, _, _, _, _, hpsi_diff⟩ :=
        hriem_pt s hs_ub0 (y_gen v_s) hy_K_s
      -- Sign bridge `psiAlphaTf4 = -psi_tf` at `σ_u s = H.Φ u v_s (ϑ_gen v_s)`
      have hsign := psiAlphaTf4_collar_eq_neg_psi_tf G i hu hvs_col hsrc_s
      -- Rewrite `hpsi_diff` from `(e_chart i).symm (y_gen v_s)` to `ϑ_gen v_s` via non-dependent `congrArg`
      let psi_tf_val : ℂ := -psiAlphaTf4 g H.C_LC H.hreg_LC H.htorsion_LC
        (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_u s)
      have hpsi_tf_eq : psi_tf_val =
          let ϑ' := (H.e_chart i).symm (y_gen v_s)
          let q := H.Φ u v_s ϑ'
          let dv_vec := curveVelocity (I := I₄) (fun τ => H.Φ u τ ϑ') v_s
          let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v_s z) ϑ'
          let L_vec := dv_vec + ι_tan (H.b_v u v_s ϑ')
          let E₄ := (H.Ω_sq u v_s ϑ')⁻¹ • L_vec
          let gs := gramSchmidtScreenBasis2 (H.γ_screen u v_s) (H.e_chart i) ϑ'
          let R_eval := (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric
            H.C_LC H.hreg_LC H.htorsion_LC q).eval
          ((-(1 / 2 : ℝ) * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.1) -
            R_eval E₄ (ι_tan gs.2) E₄ (ι_tan gs.2)) : ℝ) : ℂ) -
            Complex.I * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.2) : ℂ) := by
        have h1 : psi_tf_val =
            let ϑ' := ϑ_gen v_s
            let q := H.Φ u v_s ϑ'
            let dv_vec := curveVelocity (I := I₄) (fun τ => H.Φ u τ ϑ') v_s
            let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v_s z) ϑ'
            let L_vec := dv_vec + ι_tan (H.b_v u v_s ϑ')
            let E₄ := (H.Ω_sq u v_s ϑ')⁻¹ • L_vec
            let gs := gramSchmidtScreenBasis2 (H.γ_screen u v_s) (H.e_chart i) ϑ'
            let R_eval := (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric
              H.C_LC H.hreg_LC H.htorsion_LC q).eval
            ((-(1 / 2 : ℝ) * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.1) -
              R_eval E₄ (ι_tan gs.2) E₄ (ι_tan gs.2)) : ℝ) : ℂ) -
              Complex.I * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.2) : ℂ) := by
          dsimp only [psi_tf_val, σ_u, σ_v]
          rw [hsign, neg_neg]
        refine h1.trans (congrArg (fun ϑ' : S2 =>
          let q := H.Φ u v_s ϑ'
          let dv_vec := curveVelocity (I := I₄) (fun τ => H.Φ u τ ϑ') v_s
          let ι_tan := mfderiv I₂ I₄ (fun z => H.Φ u v_s z) ϑ'
          let L_vec := dv_vec + ι_tan (H.b_v u v_s ϑ')
          let E₄ := (H.Ω_sq u v_s ϑ')⁻¹ • L_vec
          let gs := gramSchmidtScreenBasis2 (H.γ_screen u v_s) (H.e_chart i) ϑ'
          let R_eval := (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric
            H.C_LC H.hreg_LC H.htorsion_LC q).eval
          ((-(1 / 2 : ℝ) * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.1) -
            R_eval E₄ (ι_tan gs.2) E₄ (ι_tan gs.2)) : ℝ) : ℂ) -
            Complex.I * (R_eval E₄ (ι_tan gs.1) E₄ (ι_tan gs.2) : ℂ)) hsymm_ys.symm)
      let a_s : ℝ := a_pos s (ϑ_gen v_s)
      have ha_s_lo : c_ab ≤ a_s := by dsimp [a_s]; rwa [← hsymm_ys]
      have ha_s_hi : a_s ≤ C_ab := by dsimp [a_s]; rwa [← hsymm_ys]
      let rem_R : ℂ := psi_tf_val -
        ((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * H.f_CH i u s (ϑ_gen v_s)
      have hrem_R_le : ‖rem_R‖ ≤ R_sub v_s := by
        dsimp [rem_R, a_s]
        rw [hpsi_tf_eq, ← hsymm_ys]
        exact hpsi_diff
      -- Angular MVT bound `‖f_CH i u s (ϑ_gen v_s) - f_CH i u s ϑ_lim‖ ≤ g_grad s * (C_H * |v_s|)`
      let f_ang : Vec2 → ℂ := fun y' => H.f_CH i u s ((H.e_chart i).symm y')
      have hf_ang_diff : ∀ y' ∈ Metric.closedBall y_lim r₀, DifferentiableAt ℝ f_ang y' := by
        intro y' hy'
        obtain ⟨_, _, _, _, _, _, hf_cd_y, _, _, _⟩ := hriem_pt s hs_ub0 y' hy'
        exact hf_cd_y.differentiableAt one_ne_zero
      have hf_ang_fd : ∀ y' ∈ Metric.closedBall y_lim r₀, ‖fderiv ℝ f_ang y'‖ ≤ g_grad s := by
        intro y' hy'
        obtain ⟨_, _, _, _, _, _, _, hf_fd_y, _, _⟩ := hriem_pt s hs_ub0 y' hy'
        exact hf_fd_y
      have hf_ang_lip : ‖f_ang (y_gen v_s) - f_ang y_lim‖ ≤ g_grad s * ‖y_gen v_s - y_lim‖ :=
        norm_sub_le_of_norm_fderiv_le_closedBall hf_ang_diff hf_ang_fd
          (Metric.mem_closedBall_self hr₀_pos.le) hy_K_s
      let Δ_f : ℂ := H.f_CH i u s (ϑ_gen v_s) - H.f_CH i u s ϑ_lim
      have hΔ_f_le : ‖Δ_f‖ ≤ g_grad s * (C_H * |v_s|) := by
        have heq : Δ_f = f_ang (y_gen v_s) - f_ang y_lim := by
          dsimp [Δ_f, f_ang]; rw [hsymm_ys, hsymm_ylim]
        rw [heq]
        exact le_trans hf_ang_lip (mul_le_mul_of_nonneg_left hy_dist_s hg_nn)
      -- Decompose `(M_val * F_rhs s) * W_s = T_main + T_ang + T_ric`
      let Ω_s : ℝ := H.Ω_sq u v_s (ϑ_gen v_s)
      have hreg_s := hreg_pt v_s hv_s0 u ⟨le_rfl, le_rfl⟩ (y_gen v_s) hy_K_s
      have hΩ_s_lo : c_0 ≤ Ω_s := by
        have := hreg_s.1; dsimp [Ω_s]; rwa [← hsymm_ys]
      have hΩ_s_hi : Ω_s ≤ C_H := by
        have := hreg_s.2.1; dsimp [Ω_s]; rwa [← hsymm_ys]
      have hF_eq_psi : F_rhs s = -((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) * psi_tf_val := by
        dsimp [F_rhs, psi_tf_val, Ω_s, v_s]; ring
      have hpsi_decomp : psi_tf_val =
          ((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * H.f_CH i u s ϑ_lim +
          ((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * Δ_f + rem_R := by
        dsimp [Δ_f, rem_R]; ring
      let T_main : ℂ :=
        M_val * ((Ω_s * a_s * Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2 : ℝ) : ℂ)
      let T_ang : ℂ :=
        M_val * ((Real.exp (2 * H.κ_minus * s) * Ω_s * a_s : ℝ) : ℂ) * Δ_f * (-W_s)
      let T_ric : ℂ :=
        M_val * ((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) * rem_R * (-W_s)
      have hprod_decomp : (M_val * F_rhs s) * W_s = T_main + T_ang + T_ric := by
        have hexp1 : Real.exp (-2 * H.κ_minus * s) * Real.exp (4 * H.κ_minus * s) *
            Real.exp (-2 * H.κ_minus * s) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          have : -2 * H.κ_minus * s + 4 * H.κ_minus * s + -2 * H.κ_minus * s = 0 := by ring
          rw [this, Real.exp_zero]
        have hexp2 : Real.exp (-2 * H.κ_minus * s) * Real.exp (4 * H.κ_minus * s) =
            Real.exp (2 * H.κ_minus * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hconj_mul : H.f_CH i u s ϑ_lim * starRingEnd ℂ (H.f_CH i u s ϑ_lim) =
            ((‖H.f_CH i u s ϑ_lim‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj']
          norm_cast
        rw [hF_eq_psi, hpsi_decomp]
        dsimp only [T_main, T_ang, T_ric, W_s]
        generalize Real.rpow s q_tilde = rp_s
        have hmain_eq :
            M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) *
              (((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * H.f_CH i u s ϑ_lim)) *
              (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                starRingEnd ℂ (H.f_CH i u s ϑ_lim)) =
            M_val * ((Ω_s * a_s * rp_s * ‖H.f_CH i u s ϑ_lim‖ ^ 2 : ℝ) : ℂ) := by
          calc _ = M_val * (((Real.exp (-2 * H.κ_minus * s) * Real.exp (4 * H.κ_minus * s) *
                Real.exp (-2 * H.κ_minus * s)) * Ω_s * a_s * rp_s : ℝ) : ℂ) *
                (H.f_CH i u s ϑ_lim * starRingEnd ℂ (H.f_CH i u s ϑ_lim)) := by
                push_cast; ring
            _ = M_val * ((Ω_s * a_s * rp_s * ‖H.f_CH i u s ϑ_lim‖ ^ 2 : ℝ) : ℂ) := by
                rw [hexp1, hconj_mul]; push_cast; ring
        have hang_eq :
            M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) *
              (((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * Δ_f)) *
              (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                starRingEnd ℂ (H.f_CH i u s ϑ_lim)) =
            M_val * ((Real.exp (2 * H.κ_minus * s) * Ω_s * a_s : ℝ) : ℂ) * Δ_f *
              (-(-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                starRingEnd ℂ (H.f_CH i u s ϑ_lim))) := by
          rw [← hexp2]; push_cast; ring
        calc M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) *
              (((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * H.f_CH i u s ϑ_lim +
               ((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * Δ_f + rem_R)) *
              (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                starRingEnd ℂ (H.f_CH i u s ϑ_lim))
            = (M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) *
                (((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * H.f_CH i u s ϑ_lim)) *
                (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                  starRingEnd ℂ (H.f_CH i u s ϑ_lim))) +
              (M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) *
                (((Real.exp (4 * H.κ_minus * s) * a_s : ℝ) : ℂ) * Δ_f)) *
                (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                  starRingEnd ℂ (H.f_CH i u s ϑ_lim))) +
              (M_val * (-((Real.exp (-2 * H.κ_minus * s) * Ω_s : ℝ) : ℂ) * rem_R) *
                (-((rp_s * Real.exp (-2 * H.κ_minus * s) : ℝ) : ℂ) *
                  starRingEnd ℂ (H.f_CH i u s ϑ_lim))) := by ring
          _ = _ := by
              rw [hmain_eq, hang_eq]
              ring
      -- Coercive lower bound on `T_main.re`
      have hT_main_re : c_main * Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2 ≤ T_main.re := by
        dsimp [T_main, c_main]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        have hΩa_ge : c_0 * c_ab ≤ Ω_s * a_s :=
          mul_le_mul hΩ_s_lo ha_s_lo hc_ab.le (lt_of_lt_of_le hc_0 hΩ_s_lo).le
        have hfac_nn : 0 ≤ Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2 :=
          mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
        have h1 : (4 / 5 : ℝ) * (c_0 * c_ab) ≤ M_val.re * (Ω_s * a_s) :=
          mul_le_mul hM_re hΩa_ge (mul_nonneg hc_0.le hc_ab.le)
            (le_trans (by norm_num) hM_re)
        calc (4 / 5 : ℝ) * c_0 * c_ab * Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2
            = ((4 / 5 : ℝ) * (c_0 * c_ab)) * (Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2) := by ring
          _ ≤ (M_val.re * (Ω_s * a_s)) * (Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1 hfac_nn
          _ = M_val.re * (Ω_s * a_s * Real.rpow s q_tilde * ‖H.f_CH i u s ϑ_lim‖ ^ 2) := by ring
      -- Bound `‖W_s‖`
      have hf_lim_le : ‖H.f_CH i u s ϑ_lim‖ ≤ C_ab := by
        obtain ⟨_, _, _, _, hfl_y, _, _, _, _, _⟩ :=
          hriem_pt s hs_ub0 y_lim (Metric.mem_closedBall_self hr₀_pos.le)
        rwa [hsymm_ylim] at hfl_y
      have hWs_le : ‖W_s‖ ≤ C_ab * (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s)) := by
        dsimp [W_s]
        rw [norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le),
            RingHomIsometric.norm_map, mul_comm]
        exact mul_le_mul_of_nonneg_right hf_lim_le
          (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
      -- Bound `‖T_ang‖`
      have hT_ang_le : ‖T_ang‖ ≤ C_ang_coef *
          ((1 / 2 : ℝ) * (Real.rpow s (2 * q_tilde) * Real.exp (-4 * H.κ_minus * s)) +
           (1 / 2 : ℝ) * (g_grad s) ^ 2) := by
        dsimp [T_ang]
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
              (lt_of_lt_of_le hc_0 hΩ_s_lo).le) (lt_of_lt_of_le hc_ab ha_s_lo).le)]
        have h1 : ‖M_val‖ * (Real.exp (2 * H.κ_minus * s) * Ω_s * a_s) ≤
            (6 / 5 : ℝ) * C_H * C_ab * Real.exp (2 * H.κ_minus * s) := by
          have hΩa : Ω_s * a_s ≤ C_H * C_ab :=
            mul_le_mul hΩ_s_hi ha_s_hi (lt_of_lt_of_le hc_ab ha_s_lo).le hC_H.le
          have hm1 : ‖M_val‖ * (Ω_s * a_s) ≤ (6 / 5 : ℝ) * (C_H * C_ab) :=
            mul_le_mul hM_norm hΩa
              (mul_nonneg (lt_of_lt_of_le hc_0 hΩ_s_lo).le (lt_of_lt_of_le hc_ab ha_s_lo).le)
              (by norm_num)
          calc ‖M_val‖ * (Real.exp (2 * H.κ_minus * s) * Ω_s * a_s)
              = (‖M_val‖ * (Ω_s * a_s)) * Real.exp (2 * H.κ_minus * s) := by ring
            _ ≤ ((6 / 5 : ℝ) * (C_H * C_ab)) * Real.exp (2 * H.κ_minus * s) :=
                mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
            _ = (6 / 5 : ℝ) * C_H * C_ab * Real.exp (2 * H.κ_minus * s) := by ring
        have h2 : ‖Δ_f‖ * ‖W_s‖ ≤
            (C_H * C_ab * (2 * H.κ_minus)⁻¹ * Real.exp (-2 * H.κ_minus * s)) *
              (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s) := by
          have hm2 := mul_le_mul hΔ_f_le hWs_le (norm_nonneg _)
            (mul_nonneg hg_nn (mul_nonneg hC_H.le (abs_nonneg _)))
          have hv_abs : |v_s| = (2 * H.κ_minus)⁻¹ * Real.exp (-2 * H.κ_minus * s) :=
            abs_vOfUBar H.hκ_pos s
          calc ‖Δ_f‖ * ‖W_s‖
              ≤ (g_grad s * (C_H * |v_s|)) *
                  (C_ab * (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s))) := hm2
            _ = (C_H * C_ab * (2 * H.κ_minus)⁻¹ * Real.exp (-2 * H.κ_minus * s)) *
                  (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s) := by
                rw [hv_abs]; ring
        have hprod12 : (‖M_val‖ * (Real.exp (2 * H.κ_minus * s) * Ω_s * a_s)) * (‖Δ_f‖ * ‖W_s‖) ≤
            ((6 / 5 : ℝ) * C_H * C_ab * Real.exp (2 * H.κ_minus * s)) *
              ((C_H * C_ab * (2 * H.κ_minus)⁻¹ * Real.exp (-2 * H.κ_minus * s)) *
                (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s)) :=
          mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (by have := H.hκ_pos; positivity)
        have hexp_canc : Real.exp (2 * H.κ_minus * s) * Real.exp (-2 * H.κ_minus * s) = 1 := by
          rw [← Real.exp_add, show 2 * H.κ_minus * s + -2 * H.κ_minus * s = 0 by ring, Real.exp_zero]
        have hcs : Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s ≤
            (1 / 2 : ℝ) * (Real.rpow s (2 * q_tilde) * Real.exp (-4 * H.κ_minus * s)) +
            (1 / 2 : ℝ) * (g_grad s) ^ 2 := by
          let A_cs := Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s)
          have hsq_A : A_cs ^ 2 = Real.rpow s (2 * q_tilde) * Real.exp (-4 * H.κ_minus * s) := by
            dsimp [A_cs]
            rw [mul_pow, ← Real.rpow_natCast (s ^ q_tilde),
                ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ s),
                ← Real.exp_nat_mul]
            push_cast
            ring_nf
          have h_amgm : A_cs * g_grad s ≤ (1 / 2 : ℝ) * A_cs ^ 2 + (1 / 2 : ℝ) * (g_grad s) ^ 2 := by
            have h0 : 0 ≤ (A_cs - g_grad s) ^ 2 := sq_nonneg _
            have hexp_sq : (A_cs - g_grad s) ^ 2 = A_cs ^ 2 - 2 * (A_cs * g_grad s) + (g_grad s) ^ 2 := by ring
            linarith
          rwa [hsq_A] at h_amgm
        have hC_ang_nn : 0 ≤ C_ang_coef := by
          dsimp [C_ang_coef]; have := H.hκ_pos; positivity
        calc ‖M_val‖ * (Real.exp (2 * H.κ_minus * s) * Ω_s * a_s) * ‖Δ_f‖ * ‖W_s‖
            = (‖M_val‖ * (Real.exp (2 * H.κ_minus * s) * Ω_s * a_s)) * (‖Δ_f‖ * ‖W_s‖) := by ring
          _ ≤ ((6 / 5 : ℝ) * C_H * C_ab * Real.exp (2 * H.κ_minus * s)) *
                ((C_H * C_ab * (2 * H.κ_minus)⁻¹ * Real.exp (-2 * H.κ_minus * s)) *
                  (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s)) := hprod12
          _ = C_ang_coef * (Real.exp (2 * H.κ_minus * s) * Real.exp (-2 * H.κ_minus * s)) *
                (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s) := by
                dsimp [C_ang_coef]; ring
          _ = C_ang_coef * (Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) * g_grad s) := by
                rw [hexp_canc, mul_one]
          _ ≤ C_ang_coef * ((1 / 2 : ℝ) * (Real.rpow s (2 * q_tilde) * Real.exp (-4 * H.κ_minus * s)) +
                (1 / 2 : ℝ) * (g_grad s) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs hC_ang_nn
      -- Bound `‖T_ric‖`
      have hT_ric_le : ‖T_ric‖ ≤
          C_ric_coef * (Real.exp (-2 * H.κ_minus * s) * R_sub v_s) := by
        dsimp [T_ric]
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (lt_of_lt_of_le hc_0 hΩ_s_lo).le)]
        have h1 : ‖M_val‖ * (Real.exp (-2 * H.κ_minus * s) * Ω_s) ≤
            (6 / 5 : ℝ) * C_H * Real.exp (-2 * H.κ_minus * s) := by
          have hm1 : ‖M_val‖ * Ω_s ≤ (6 / 5 : ℝ) * C_H :=
            mul_le_mul hM_norm hΩ_s_hi (lt_of_lt_of_le hc_0 hΩ_s_lo).le (by norm_num)
          calc ‖M_val‖ * (Real.exp (-2 * H.κ_minus * s) * Ω_s)
              = (‖M_val‖ * Ω_s) * Real.exp (-2 * H.κ_minus * s) := by ring
            _ ≤ ((6 / 5 : ℝ) * C_H) * Real.exp (-2 * H.κ_minus * s) :=
                mul_le_mul_of_nonneg_right hm1 (Real.exp_pos _).le
            _ = (6 / 5 : ℝ) * C_H * Real.exp (-2 * H.κ_minus * s) := by ring
        have h2 : ‖rem_R‖ * ‖W_s‖ ≤ R_sub v_s * (C_ab * C_pow) := by
          have hpow_le : Real.rpow s q_tilde * Real.exp (-2 * H.κ_minus * s) ≤ C_pow := by
            have := hC_pow_bound s hs1
            simpa [neg_mul] using this
          have hWs_pow : ‖W_s‖ ≤ C_ab * C_pow :=
            le_trans hWs_le (mul_le_mul_of_nonneg_left hpow_le hC_ab_pos.le)
          exact mul_le_mul hrem_R_le hWs_pow (norm_nonneg _) hR_nn
        have hprod12 := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        calc ‖M_val‖ * (Real.exp (-2 * H.κ_minus * s) * Ω_s) * ‖rem_R‖ * ‖W_s‖
            = (‖M_val‖ * (Real.exp (-2 * H.κ_minus * s) * Ω_s)) * (‖rem_R‖ * ‖W_s‖) := by ring
          _ ≤ ((6 / 5 : ℝ) * C_H * Real.exp (-2 * H.κ_minus * s)) *
                (R_sub v_s * (C_ab * C_pow)) := hprod12
          _ = C_ric_coef * (Real.exp (-2 * H.κ_minus * s) * R_sub v_s) := by
                dsimp [C_ric_coef]; ring
      -- Combine `T_main`, `T_ang`, and `T_ric`
      rw [hprod_decomp]
      simp only [Complex.add_re]
      have hang_re : -T_ang.re ≤ ‖T_ang‖ := by
        have := abs_le.mp (Complex.abs_re_le_norm T_ang); linarith
      have hric_re : -T_ric.re ≤ ‖T_ric‖ := by
        have := abs_le.mp (Complex.abs_re_le_norm T_ric); linarith
      dsimp [E_err, v_s] at hT_main_re hT_ang_le hT_ric_le ⊢
      linarith [hT_main_re, hang_re, hric_re, hT_ang_le, hT_ric_le]
    -- Check `hf_bound` and `hf_blowup` on `Set.Ici u₁`
    have hf_bound_u₁ : ∀ s ≥ u₁,
        ‖H.f_CH i u s ϑ_lim‖ ≤ C_ab ∧ ‖deriv (fun τ => H.f_CH i u τ ϑ_lim) s‖ ≤ C_ab := by
      intro s hs
      obtain ⟨_, _, _, _, hf_y, hdf_y, _, _, _, _⟩ :=
        hriem_pt s (le_trans hu₁_ge_ub0 hs) y_lim (Metric.mem_closedBall_self hr₀_pos.le)
      rw [hsymm_ylim] at hf_y hdf_y
      exact ⟨hf_y, hdf_y⟩
    have hf_blowup_u₁ : ∫⁻ s in Set.Ici u₁,
        ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
      have hsplit : Set.Ici H.u_bar0 = Set.Ico H.u_bar0 u₁ ∪ Set.Ici u₁ :=
        (Set.Ico_union_Ici_eq_Ici hu₁_ge_ub0).symm
      have hhead_lt : ∫⁻ s in Set.Ico H.u_bar0 u₁,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
        let B_head : ℝ := Real.rpow u₁ q_tilde * C_ab ^ 2
        have hle : ∀ᵐ s ∂(volume.restrict (Set.Ico H.u_bar0 u₁)),
            ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2 ≤
              ENNReal.ofReal B_head := by
          rw [ae_restrict_iff' measurableSet_Ico]
          refine Filter.Eventually.of_forall fun s hs => ?_
          have hs_nn : 0 ≤ s := by linarith [H.hu_bar0_ge1, hs.1]
          have hrp : Real.rpow s q_tilde ≤ Real.rpow u₁ q_tilde :=
            Real.rpow_le_rpow hs_nn hs.2.le hq_pos.le
          have hfl : ‖H.f_CH i u s ϑ_lim‖ ≤ C_ab := by
            obtain ⟨_, _, _, _, hf_y, _, _, _, _, _⟩ :=
              hriem_pt s hs.1 y_lim (Metric.mem_closedBall_self hr₀_pos.le)
            rwa [hsymm_ylim] at hf_y
          have hfn : ‖H.f_CH i u s ϑ_lim‖ ^ 2 ≤ C_ab ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (H.f_CH i u s ϑ_lim), hfl]) hfl
          have hrp_nn : 0 ≤ Real.rpow s q_tilde := Real.rpow_nonneg hs_nn _
          rw [ennnorm_sq_eq_ofReal (H.f_CH i u s ϑ_lim),
              ← ENNReal.ofReal_mul hrp_nn]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul hrp hfn (sq_nonneg _) (Real.rpow_nonneg (by linarith) _))
        refine lt_of_le_of_lt (lintegral_mono_ae hle) ?_
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      by_contra hne
      have hlt : ∫⁻ s in Set.Ici u₁,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2 < ⊤ :=
        lt_top_iff_ne_top.mpr hne
      have hunion_le : (∫⁻ s in Set.Ici H.u_bar0,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2) ≤
          (∫⁻ s in Set.Ico H.u_bar0 u₁,
            ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2) +
          (∫⁻ s in Set.Ici u₁,
            ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_CH i u s ϑ_lim‖₊ : ℝ≥0∞) ^ 2) := by
        rw [hsplit]; exact lintegral_union_le _ _ _
      exact (lt_of_le_of_lt hunion_le (ENNReal.add_lt_top.mpr ⟨hhead_lt, hlt⟩)).ne hweyl_top
    -- Apply `ode_blowup_contradiction_of_weyl_divergence`!
    have hψ_u_blowup : ∫⁻ s in Set.Ici u₁,
        ENNReal.ofReal (Real.exp (-2 * H.κ_minus * s) * Real.rpow ‖ψ_chi s‖ p₀) = ⊤ :=
      ode_blowup_contradiction_of_weyl_divergence H.hκ_pos hq_pos hu₁_ge1 hc_main_pos hC_ab_pos
        hp₀_gt1 hψ_cont hg_cont hF_cont
        (hf_c1_lim.mono (Set.Ici_subset_Ici.mpr hu₁_ge_ub0))
        hg_small hf_bound_u₁ hE_nn hE_fin
        (fun s hs => hψ_ode_all s hs.le) hcoercive hf_blowup_u₁
    -- Change variables back to `v ∈ Set.Ico v₁ 0`
    have hψ_v_blowup : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow
          ‖psiChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i) (σ_v v)‖ p₀) = ⊤ := by
      rw [lintegral_Ico_vOfUBar_eq H.hκ_pos u₁]
      have hcongr : ∫⁻ s in Set.Ici u₁,
          ENNReal.ofReal (Real.exp (-2 * H.κ_minus * s)) *
            ENNReal.ofReal (Real.rpow
              ‖psiChi4 g H.C_LC (E₄_field G i) (E₁_field G i) (E₂_field G i)
                (σ_v (vOfUBar H.κ_minus s))‖ p₀) =
          ∫⁻ s in Set.Ici u₁,
            ENNReal.ofReal (Real.exp (-2 * H.κ_minus * s) * Real.rpow ‖ψ_chi s‖ p₀) := by
        refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [hcongr]
      exact hψ_u_blowup
    exact ⟨v₁, r₀, C_H, ϑ_init, hv₁_col, hr₀_pos, hC_H, hK_sub, hgen_in, hψ_v_blowup⟩

/-- Transfer trace-free divergence from a drifting null generator to a fixed label. -/
lemma fixed_label_of_divergent_generator
    (H : SphericalOpticalCollar4 g T h_S2) (i : Fin H.k_charts)
    {u p₀ v₁ r₀ C : ℝ} {ϑ_lim ϑ_init : S2}
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hϑ_lim : ϑ_lim ∈ (H.e_chart i).source)
    (hp₀_gt1 : 1 < p₀) (hp₀_le2 : p₀ ≤ 2)
    (hv₁_col : v₁ ∈ Set.Ioo (-H.δ₀) 0) (hr₀_pos : 0 < r₀) (hC : 0 < C)
    (hK_sub : Metric.closedBall (H.e_chart i ϑ_lim) r₀ ⊆ (H.e_chart i).target)
    (hgen_in : ∀ v ∈ Set.Ico v₁ 0,
      let θ := H.flow_bv u v₁ v ϑ_init
      θ ∈ (H.e_chart i).source ∧
      H.e_chart i θ ∈ Metric.closedBall (H.e_chart i ϑ_lim) r₀ ∧
      ‖H.e_chart i θ - H.e_chart i ϑ_lim‖ ≤ C * |v|)
    (hψ_v_blowup : ∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal (Real.rpow
      ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i)
        (H.Φ u v (H.flow_bv u v₁ v ϑ_init))‖ p₀) = ⊤) :
      ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ_lim),
        -H.δ₀ < v₁ ∧ v₁ < 0 ∧
        ∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p₀) = ⊤ := by
    have hp₀_pos : 0 < p₀ := by linarith
    let y_lim : Vec2 := H.e_chart i ϑ_lim
    have hy_lim_tgt : y_lim ∈ (H.e_chart i).target := (H.e_chart i).map_source hϑ_lim
    have hsymm_ylim : (H.e_chart i).symm y_lim = ϑ_lim := (H.e_chart i).left_inv hϑ_lim
    let K_ang : Set Vec2 := Metric.closedBall y_lim r₀
    have hK_compact : IsCompact K_ang := isCompact_closedBall y_lim r₀
    let v₀ := v₁
    have hv₀_le_v₁ : v₀ ≤ v₁ := le_rfl
    obtain ⟨c_0, c_γ, C_H, h_env, hc_0, hc_γ, hC_H, hhenv_cont, hhenv_int, hvh2_int,
      hhenv_ge1, hreg_pt⟩ :=
      H.hchart_regularity i v₀ u u K_ang hv₁_col.1 hv₁_col.2 hu.1 le_rfl hu.2 hK_compact hK_sub
    let K_gs : ℝ := (Real.sqrt c_γ)⁻¹ * (1 + C_H / c_γ)
    have hhenv_nn : ∀ v ∈ Set.Ico v₀ 0, 0 ≤ h_env v :=
      fun v hv => le_trans zero_le_one (hhenv_ge1 v hv)
    let ϑ_gen : ℝ → S2 := fun v => H.flow_bv u v₁ v ϑ_init
    let y_gen : ℝ → Vec2 := fun v => H.e_chart i (ϑ_gen v)
    let σ_v : ℝ → M := fun v => H.Φ u v (ϑ_gen v)
    -- Extract coordinate pair `(A, B) : Fin 2 × Fin 2` with `L^{p₀}([v₁, 0))` blow-up along `y_gen(v)`
    let χ_c_fn : ℝ → Vec2 → Fin 2 → Fin 2 → ℝ := fun v y A B =>
      let dsymm := mfderiv I₂ I₂ (H.e_chart i).symm y
      H.χ_incoming u v ((H.e_chart i).symm y)
        (dsymm (EuclideanSpace.single A (1 : ℝ)))
        (dsymm (EuclideanSpace.single B (1 : ℝ)))
    have hχ_gen_cont : ∀ A B : Fin 2, ContinuousOn (fun v => χ_c_fn v (y_gen v) A B) (Set.Ico v₁ 0) := by
      intro A B v hv
      have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv.1, hv.2⟩
      have hy_tgt : y_gen v ∈ (H.e_chart i).target := hK_sub (hgen_in v hv).2.1
      have hy_cont : ContinuousAt y_gen v :=
        (hasDerivAt_e_chart_flow_bv H i hu hv₁_col hv_col (hgen_in v hv).1).continuousAt
      have hcd := contDiffAt_chi_incoming_chart H i hu hv_col hy_tgt A B
      exact (hcd.continuousAt.comp (f := fun τ : ℝ => (τ, y_gen τ))
        (continuousAt_id.prodMk hy_cont)).continuousWithinAt
    have hexists_AB : ∃ A B : Fin 2,
        ∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B| p₀) = ⊤ := by
      by_contra hall_fin
      push Not at hall_fin
      have hfin_AB : ∀ A B : Fin 2,
          ∫⁻ v in Set.Ico v₁ 0,
            ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B| p₀) < ⊤ :=
        fun A B => lt_top_iff_ne_top.mpr (hall_fin A B)
      let C_dom : ℝ := Real.rpow (4 * K_gs ^ 2) p₀ * Real.rpow 4 p₀
      have hC_dom_nn : 0 ≤ C_dom :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
      let g_ab : Fin 2 → Fin 2 → ℝ → ℝ≥0∞ := fun A B v =>
        ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B| p₀)
      have hgm : ∀ A B : Fin 2, AEMeasurable (g_ab A B) (volume.restrict (Set.Ico v₁ 0)) :=
        fun A B =>
          (ENNReal.continuous_ofReal.comp_continuousOn
            (ContinuousOn.rpow_const (hχ_gen_cont A B).abs fun _ _ => Or.inr hp₀_pos.le)).aemeasurable
            measurableSet_Ico
      have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ico v₁ 0)),
          ENNReal.ofReal (Real.rpow
            ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ_v v)‖ p₀) ≤
            ENNReal.ofReal C_dom *
              ((g_ab 0 0 v + g_ab 0 1 v) + (g_ab 1 0 v + g_ab 1 1 v)) := by
        rw [ae_restrict_iff' measurableSet_Ico]
        refine Filter.Eventually.of_forall fun v hv => ?_
        have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv.1, hv.2⟩
        have hv0 : v ∈ Set.Ico v₀ 0 := ⟨le_trans hv₀_le_v₁ hv.1, hv.2⟩
        obtain ⟨hsrc_v, hy_K_v, _⟩ := hgen_in v hv
        have hy_tgt_v : y_gen v ∈ (H.e_chart i).target := hK_sub hy_K_v
        have hreg_v := hreg_pt v hv0 u ⟨le_rfl, le_rfl⟩ (y_gen v) hy_K_v
        obtain ⟨_, _, hpsi_b⟩ := collar_damping_and_psiChi_bounds H i hu hv_col hy_tgt_v
          hc_γ hC_H (hhenv_ge1 v hv0) hreg_v.2.1 hreg_v.2.2.1 hreg_v.2.2.2.2.2.1
          (fun A B => (hreg_v.2.2.2.2.2.2.2.2 A B).2.2.1)
        have hσ_eq : H.Φ u v ((H.e_chart i).symm (y_gen v)) = σ_v v := by
          dsimp [σ_v]; rw [(H.e_chart i).left_inv hsrc_v]
        rw [hσ_eq] at hpsi_b
        have hsum_nn : 0 ≤ ∑ A : Fin 2, ∑ B : Fin 2, |χ_c_fn v (y_gen v) A B| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hrp1 : Real.rpow
            ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ_v v)‖ p₀ ≤
            Real.rpow (4 * K_gs ^ 2) p₀ *
              Real.rpow (∑ A : Fin 2, ∑ B : Fin 2, |χ_c_fn v (y_gen v) A B|) p₀ := by
          have hm := Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * K_gs ^ 2) hsum_nn (z := p₀)
          simp only [← Real.rpow_eq_pow] at hm
          rw [← hm]
          exact Real.rpow_le_rpow (norm_nonneg _) hpsi_b hp₀_pos.le
        have h4 := rpow_four_sum_le
          (abs_nonneg (χ_c_fn v (y_gen v) 0 0)) (abs_nonneg (χ_c_fn v (y_gen v) 0 1))
          (abs_nonneg (χ_c_fn v (y_gen v) 1 0)) (abs_nonneg (χ_c_fn v (y_gen v) 1 1)) hp₀_pos
        have hsum_expand : (∑ A : Fin 2, ∑ B : Fin 2, |χ_c_fn v (y_gen v) A B|) =
            |χ_c_fn v (y_gen v) 0 0| + |χ_c_fn v (y_gen v) 0 1| +
            |χ_c_fn v (y_gen v) 1 0| + |χ_c_fn v (y_gen v) 1 1| := by
          simp [Fin.sum_univ_two]; ring
        rw [hsum_expand] at hrp1
        have htot : Real.rpow
            ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ_v v)‖ p₀ ≤
            C_dom * ((Real.rpow |χ_c_fn v (y_gen v) 0 0| p₀ +
              Real.rpow |χ_c_fn v (y_gen v) 0 1| p₀) +
              (Real.rpow |χ_c_fn v (y_gen v) 1 0| p₀ +
              Real.rpow |χ_c_fn v (y_gen v) 1 1| p₀)) := by
          calc _ ≤ Real.rpow (4 * K_gs ^ 2) p₀ *
                (Real.rpow 4 p₀ * (Real.rpow |χ_c_fn v (y_gen v) 0 0| p₀ +
                  Real.rpow |χ_c_fn v (y_gen v) 0 1| p₀ +
                  Real.rpow |χ_c_fn v (y_gen v) 1 0| p₀ +
                  Real.rpow |χ_c_fn v (y_gen v) 1 1| p₀)) :=
                le_trans hrp1 (mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by positivity) _))
            _ = _ := by dsimp [C_dom]; ring
        have hr00 : 0 ≤ Real.rpow |χ_c_fn v (y_gen v) 0 0| p₀ := Real.rpow_nonneg (abs_nonneg _) _
        have hr01 : 0 ≤ Real.rpow |χ_c_fn v (y_gen v) 0 1| p₀ := Real.rpow_nonneg (abs_nonneg _) _
        have hr10 : 0 ≤ Real.rpow |χ_c_fn v (y_gen v) 1 0| p₀ := Real.rpow_nonneg (abs_nonneg _) _
        have hr11 : 0 ≤ Real.rpow |χ_c_fn v (y_gen v) 1 1| p₀ := Real.rpow_nonneg (abs_nonneg _) _
        refine le_trans (ENNReal.ofReal_le_ofReal htot) ?_
        rw [ENNReal.ofReal_mul hC_dom_nn,
            ENNReal.ofReal_add (add_nonneg hr00 hr01) (add_nonneg hr10 hr11),
            ENNReal.ofReal_add hr00 hr01,
            ENNReal.ofReal_add hr10 hr11]
      have htot_lt : ∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow
            ‖psiChi4 g H.C_LC (E₄_field H i) (E₁_field H i) (E₂_field H i) (σ_v v)‖ p₀) < ⊤ := by
        refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
        refine lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        rw [lintegral_add_left'
              (show AEMeasurable (fun v => g_ab 0 0 v + g_ab 0 1 v) _ from (hgm 0 0).add (hgm 0 1)),
            lintegral_add_left' (hgm 0 0), lintegral_add_left' (hgm 1 0)]
        exact ENNReal.add_lt_top.mpr
          ⟨ENNReal.add_lt_top.mpr ⟨hfin_AB 0 0, hfin_AB 0 1⟩,
           ENNReal.add_lt_top.mpr ⟨hfin_AB 1 0, hfin_AB 1 1⟩⟩
      exact htot_lt.ne hψ_v_blowup
    obtain ⟨A, B, hAB_top⟩ := hexists_AB
    -- Transfer `L^{p₀}([v₁, 0))` blow-up from `y_gen v` to fixed `y_lim` using `|v| h_env(v)^2 ∈ L¹`
    let dsymm_lim := mfderiv I₂ I₂ (H.e_chart i).symm y_lim
    let w₁ : TangentSpace I₂ ϑ_lim := dsymm_lim (EuclideanSpace.single A (1 : ℝ))
    let w₂ : TangentSpace I₂ ϑ_lim := dsymm_lim (EuclideanSpace.single B (1 : ℝ))
    refine ⟨v₁, w₁, w₂, hv₁_col.1, hv₁_col.2, ?_⟩
    have hχ_lim_eq : ∀ v, χ_c_fn v y_lim A B = H.χ_incoming u v ϑ_lim w₁ w₂ := by
      intro v
      dsimp [χ_c_fn, w₁, w₂, dsymm_lim]
      exact congrArg (fun z' : S2 => H.χ_incoming u v z' w₁ w₂) hsymm_ylim
    have hχ_lim_cont : ContinuousOn (fun v => χ_c_fn v y_lim A B) (Set.Ico v₁ 0) := by
      intro v hv
      have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv.1, hv.2⟩
      have hcd := contDiffAt_chi_incoming_chart H i hu hv_col hy_lim_tgt A B
      exact (hcd.continuousAt.comp (f := fun τ : ℝ => (τ, y_lim))
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    -- Difference `|χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| ≤ C * |v| * h_env v` is in `L^{p₀}([v₁, 0))`
    have hdiff_Lp_fin : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀) < ⊤ := by
      let c_diff : ℝ := C ^ 2 * |v₁|
      have hc_diff_nn : 0 ≤ c_diff := by dsimp [c_diff]; positivity
      have hpt_diff : ∀ᵐ v ∂(volume.restrict (Set.Ico v₁ 0)),
          ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀) ≤
            (1 : ℝ≥0∞) + ENNReal.ofReal c_diff * ENNReal.ofReal (|v| * (h_env v) ^ 2) := by
        rw [ae_restrict_iff' measurableSet_Ico]
        refine Filter.Eventually.of_forall fun v hv => ?_
        have hv_col : v ∈ Set.Ioo (-H.δ₀) 0 := ⟨lt_of_lt_of_le hv₁_col.1 hv.1, hv.2⟩
        have hv0 : v ∈ Set.Ico v₀ 0 := ⟨le_trans hv₀_le_v₁ hv.1, hv.2⟩
        obtain ⟨_, hy_K_v, hy_dist_v⟩ := hgen_in v hv
        have hdiff_y : ∀ y' ∈ Metric.closedBall y_lim r₀, DifferentiableAt ℝ (fun y'' => χ_c_fn v y'' A B) y' :=
          fun y' hy' =>
            ((contDiffAt_chi_incoming_chart H i hu hv_col (hK_sub hy') A B).comp y'
              (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
        have hfd_y : ∀ y' ∈ Metric.closedBall y_lim r₀,
            ‖fderiv ℝ (fun y'' => χ_c_fn v y'' A B) y'‖ ≤ h_env v :=
          fun y' hy' => ((hreg_pt v hv0 u ⟨le_rfl, le_rfl⟩ y' hy').2.2.2.2.2.2.2.2 A B).2.2.2.1
        have hmvt := norm_sub_le_of_norm_fderiv_le_closedBall hdiff_y hfd_y
          (Metric.mem_closedBall_self hr₀_pos.le) hy_K_v
        rw [Real.norm_eq_abs] at hmvt
        have h1 : |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| ≤ C * |v| * h_env v := by
          calc |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B|
              ≤ h_env v * ‖y_gen v - y_lim‖ := hmvt
            _ ≤ h_env v * (C * |v|) := mul_le_mul_of_nonneg_left hy_dist_v (hhenv_nn v hv0)
            _ = C * |v| * h_env v := by ring
        have hrp_le : Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀ ≤
            1 + c_diff * (|v| * (h_env v) ^ 2) := by
          have h2 := rpow_le_one_add_sq_of_le_two
            (mul_nonneg (mul_nonneg hC.le (abs_nonneg v)) (hhenv_nn v hv0)) hp₀_pos hp₀_le2
          have h3 : Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀ ≤
              Real.rpow (C * |v| * h_env v) p₀ :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hp₀_pos.le
          have hv_le_v1 : |v| ≤ |v₁| := by
            rw [abs_of_neg hv.2, abs_of_neg hv₁_col.2]; linarith [hv.1]
          have hsq : (C * |v| * h_env v) ^ 2 ≤ c_diff * (|v| * (h_env v) ^ 2) := by
            dsimp [c_diff]
            calc (C * |v| * h_env v) ^ 2
                = |v| * (C ^ 2 * (|v| * (h_env v) ^ 2)) := by ring
              _ ≤ |v₁| * (C ^ 2 * (|v| * (h_env v) ^ 2)) :=
                  mul_le_mul_of_nonneg_right hv_le_v1 (by positivity)
              _ = C ^ 2 * |v₁| * (|v| * (h_env v) ^ 2) := by ring
          linarith
        refine le_trans (ENNReal.ofReal_le_ofReal hrp_le) ?_
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hc_diff_nn (by positivity)),
            ENNReal.ofReal_one, ENNReal.ofReal_mul hc_diff_nn]
      refine lt_of_le_of_lt (lintegral_mono_ae hpt_diff) ?_
      rw [lintegral_add_left' aemeasurable_const]
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, one_mul]
        exact ENNReal.ofReal_lt_top
      · refine lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        refine lt_of_le_of_lt (lintegral_mono_set (Set.Ico_subset_Ico_left hv₀_le_v₁)) ?_
        refine lt_of_le_of_lt ?_ hvh2_int.2
        refine lintegral_mono fun v => ?_
        exact le_trans (ENNReal.ofReal_le_ofReal (Real.le_norm_self _)) (ofReal_norm_le_enorm _)
    by_contra hlim_ne
    have hlim_lt : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p₀) < ⊤ :=
      lt_top_iff_ne_top.mpr hlim_ne
    have hpt_sum : ∀ᵐ v ∂(volume.restrict (Set.Ico v₁ 0)),
        ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B| p₀) ≤
          ENNReal.ofReal (Real.rpow 2 p₀) *
            (ENNReal.ofReal (Real.rpow |χ_c_fn v y_lim A B| p₀) +
             ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀)) := by
      rw [ae_restrict_iff' measurableSet_Ico]
      refine Filter.Eventually.of_forall fun v _ => ?_
      have htri : |χ_c_fn v (y_gen v) A B| ≤
          |χ_c_fn v y_lim A B| + |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| := by
        have := abs_add_le (χ_c_fn v y_lim A B) (χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B)
        simpa using this
      have h1 : Real.rpow |χ_c_fn v (y_gen v) A B| p₀ ≤
          Real.rpow 2 p₀ * (Real.rpow |χ_c_fn v y_lim A B| p₀ +
            Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀) :=
        le_trans (Real.rpow_le_rpow (abs_nonneg _) htri hp₀_pos.le)
          (rpow_add_le_mul_rpow_add_rpow (abs_nonneg _) (abs_nonneg _) hp₀_pos)
      have h2p_nn : 0 ≤ Real.rpow 2 p₀ := Real.rpow_nonneg zero_le_two _
      have ha_rp_nn : 0 ≤ Real.rpow |χ_c_fn v y_lim A B| p₀ :=
        Real.rpow_nonneg (abs_nonneg _) _
      have hb_rp_nn : 0 ≤ Real.rpow |χ_c_fn v (y_gen v) A B - χ_c_fn v y_lim A B| p₀ :=
        Real.rpow_nonneg (abs_nonneg _) _
      refine le_trans (ENNReal.ofReal_le_ofReal h1) ?_
      rw [ENNReal.ofReal_mul h2p_nn, ENNReal.ofReal_add ha_rp_nn hb_rp_nn]
    have hm_lim : AEMeasurable
        (fun v => ENNReal.ofReal (Real.rpow |χ_c_fn v y_lim A B| p₀))
        (volume.restrict (Set.Ico v₁ 0)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const hχ_lim_cont.abs fun _ _ => Or.inr hp₀_pos.le)).aemeasurable
        measurableSet_Ico
    have hgen_lt : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |χ_c_fn v (y_gen v) A B| p₀) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae hpt_sum) ?_
      refine lt_of_le_of_lt (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _) ?_
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hlim_eq_int : (∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow |χ_c_fn v y_lim A B| p₀)) =
          ∫⁻ v in Set.Ico v₁ 0,
            ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p₀) := by
        simp_rw [hχ_lim_eq]
      rw [lintegral_add_left' hm_lim, hlim_eq_int]
      exact ENNReal.add_lt_top.mpr ⟨hlim_lt, hdiff_Lp_fin⟩
    exact hgen_lt.ne hAB_top
/-- Deterministic pointwise transfer at `(u, ϑ_lim)`: if `ϑ_lim ∈ (H.e_chart i).source` has
divergent `u̲^{q_tilde}`-weighted Weyl `L²(du̲)` energy (`0 < q_tilde`), then for every `p > 1` there
exist `v₁ ∈ (-H.δ₀, 0)` and `w₁, w₂ ∈ T_{ϑ_lim} S2` such that
`∫⁻ v in Set.Ico v₁ 0, ENNReal.ofReal (|H.χ_incoming u v ϑ_lim w₁ w₂|^p) = ⊤`. -/
theorem pointwise_chi_Lp_blowup_of_weyl_blowup
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (i : Fin H.k_charts)
    {q_tilde u : ℝ} {ϑ_lim : S2}
    (hq_pos : 0 < q_tilde)
    (hu : u ∈ Set.Ioo H.u_min H.u_f)
    (hϑ_lim : ϑ_lim ∈ (H.e_chart i).source)
    (hweyl_top : ∫⁻ u_bar in Set.Ici H.u_bar0,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) *
        (‖H.f_CH i u u_bar ϑ_lim‖₊ : ℝ≥0∞) ^ 2 = ⊤) :
    ∀ p : ℝ, 1 < p →
      ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ_lim),
        -H.δ₀ < v₁ ∧ v₁ < 0 ∧
        ∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p) = ⊤ := by
  -- First establish the blow-up for all `p₀ ∈ Set.Ioc (1 : ℝ) 2`, then promote `p > 2` from `p₀ = 2`
  have hcase_le_two : ∀ p₀ : ℝ, 1 < p₀ → p₀ ≤ 2 →
      ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ_lim),
        -H.δ₀ < v₁ ∧ v₁ < 0 ∧
        ∫⁻ v in Set.Ico v₁ 0,
          ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p₀) = ⊤ := by
    intro p₀ hp₀_gt1 hp₀_le2
    obtain ⟨v₁, r₀, C, ϑ_init, hv, hr, hc, hK, hg, hψ⟩ :=
      exists_divergent_generator_of_weyl_blowup H i hq_pos hu hϑ_lim hweyl_top p₀ hp₀_gt1 hp₀_le2
    exact fixed_label_of_divergent_generator H.toSphericalOpticalCollar4 i
      (ϑ_init := ϑ_init) hu hϑ_lim hp₀_gt1 hp₀_le2 hv hr hc hK hg hψ
  -- Promote from `p₀ ∈ (1, 2]` to arbitrary `p > 1`
  intro p hp
  by_cases hp_le2 : p ≤ 2
  · exact hcase_le_two p hp hp_le2
  · push Not at hp_le2
    obtain ⟨v₁, w₁, w₂, hv₁_gt, hv₁_lt, h2_top⟩ := hcase_le_two 2 one_lt_two le_rfl
    refine ⟨v₁, w₁, w₂, hv₁_gt, hv₁_lt, ?_⟩
    by_contra hp_ne
    have hp_lt : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p) < ⊤ :=
      lt_top_iff_ne_top.mpr hp_ne
    have hpt : ∀ᵐ v ∂(volume.restrict (Set.Ico v₁ 0)),
        ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| 2) ≤
          (1 : ℝ≥0∞) + ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p) := by
      refine Filter.Eventually.of_forall fun v => ?_
      have h1 : Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| 2 ≤
          1 + Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p := by
        have hsq := sq_le_one_add_rpow_of_two_le (abs_nonneg (H.χ_incoming u v ϑ_lim w₁ w₂)) hp_le2.le
        simpa only [Real.rpow_eq_pow, Real.rpow_two] using hsq
      have hrp_nn : 0 ≤ Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| p :=
        Real.rpow_nonneg (abs_nonneg _) _
      refine le_trans (ENNReal.ofReal_le_ofReal h1) ?_
      rw [ENNReal.ofReal_add zero_le_one hrp_nn, ENNReal.ofReal_one]
    have h2_lt : ∫⁻ v in Set.Ico v₁ 0,
        ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ_lim w₁ w₂| 2) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
      rw [lintegral_add_left' aemeasurable_const]
      refine ENNReal.add_lt_top.mpr ⟨?_, hp_lt⟩
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, one_mul]
      exact ENNReal.ofReal_lt_top
    exact h2_lt.ne h2_top

/-- **Part 1 (`ae_pointwise_weyl_and_chi_Lp_blowup`)**: For any 4D time-oriented Lorentzian manifold
`(M, g, T)` and any spherical `S²` Cauchy-horizon collar `H : SphericalSpin2CauchyHorizon4 g T h_S2`,
there exists `q_tilde ∈ (0, H.q_exp]` such that for every `u ∈ (H.u_min, H.u_f)` and
`metricVolumeMeasure h_S2`-a.e. `ϑ ∈ S2`, the `u̲^{q_tilde}`-weighted Weyl `L²(du̲)` energy diverges
on every chart containing `ϑ`, and for every `p > 1` there exist `v₁ ∈ (-H.δ₀, 0)` and
`w₁, w₂ ∈ T_ϑ S2` with `∫⁻_{v ∈ [v₁, 0)} |H.χ_incoming u v ϑ w₁ w₂|^p dv = ⊤`. -/
public theorem ae_pointwise_weyl_and_chi_Lp_blowup
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) :
    ∃ q_tilde ∈ Set.Ioc (0 : ℝ) H.q_exp,
      ∀ u ∈ Set.Ioo H.u_min H.u_f,
        ∀ᵐ ϑ ∂(ManifoldDivergence.metricVolumeMeasure h_S2),
          (∀ i : Fin H.k_charts, ϑ ∈ (H.e_chart i).source →
            ∫⁻ u_bar in Set.Ici H.u_bar0,
              ENNReal.ofReal (Real.rpow u_bar q_tilde) *
                (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2 = ⊤) ∧
          (∀ p : ℝ, 1 < p →
            ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace I₂ ϑ),
              -H.δ₀ < v₁ ∧ v₁ < 0 ∧
              ∫⁻ v in Set.Ico v₁ 0,
                ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ w₁ w₂| p) = ⊤) := by
  obtain ⟨q_tilde, hq_mem, hae_weyl⟩ := ae_pointwise_weyl_blowup H
  refine ⟨q_tilde, hq_mem, fun u hu => ?_⟩
  filter_upwards [hae_weyl u hu] with ϑ hϑ_weyl
  refine ⟨hϑ_weyl, ?_⟩
  have hmem_univ : ϑ ∈ (⋃ i : Fin H.k_charts, (H.e_chart i).source) := by
    rw [H.he_chart_cover]; trivial
  obtain ⟨i, hϑ_src⟩ := Set.mem_iUnion.mp hmem_univ
  exact pointwise_chi_Lp_blowup_of_weyl_blowup H i hq_mem.1 hu hϑ_src (hϑ_weyl i hϑ_src)

end MainShearBlowup

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
