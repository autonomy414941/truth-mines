/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory intervalIntegral
open scoped Topology RealInnerProductSpace
noncomputable section
namespace TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! # A weighted flux proof of horizontal disk continuation

We keep the variable angular coefficients. After a logarithmic change of radius
the leading part is a real transport operator plus a skew angular operator.
The extra real field obeys the radial curvature equation. All estimates are on
circles, so no boundary regularity at the missing central point is postulated.
-/

/-- Skewness is sufficient. We do not use that the complex structure squares to minus one. -/
def IsSkew (J : E →L[ℝ] E) : Prop := ∀ x y, ⟪x, J y⟫ = -⟪y, J x⟫

private lemma cross_bound (J : E →L[ℝ] E) (hJ : IsSkew J)
    (u ut uθ : E) (a b m : ℝ) :
    a * (2 * ⟪ut, J uθ⟫ + 2 * m * (a * ⟪u, ut⟫ + b * ⟪u, uθ⟫) -
        2 * m * (⟪u, J uθ⟫ + m * a * ‖u‖ ^ 2)) ≤
      ‖a • ut + b • uθ + J uθ‖ ^ 2 := by
  let v := a • ut + b • uθ - (a * m) • u
  let w := J uθ + (a * m) • u
  have hvw : v + w = a • ut + b • uθ + J uθ := by
    dsimp [v, w]
    rw [sub_add_eq_add_sub, ← add_assoc, add_sub_cancel_right]
  have hz : ⟪uθ, J uθ⟫ = 0 := by linarith only [hJ uθ uθ]
  have hc : 2 * ⟪v, w⟫ ≤ ‖v + w‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith only [sq_nonneg ‖v‖, sq_nonneg ‖w‖]
  rw [hvw] at hc
  refine le_trans (le_of_eq ?_) hc
  simp only [v, w, inner_add_left, inner_sub_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hz, real_inner_self_eq_norm_sq,
    real_inner_comm u ut, real_inner_comm u uθ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma lift_bound (z zt : F) (m : ℝ) :
    2 * ⟪z, zt⟫ - 2 * m * ‖z‖ ^ 2 ≤ ‖zt + z‖ ^ 2 - (1 + 2 * m) * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_comm z zt]
  linarith only [sq_nonneg ‖zt‖]

/-- The two residual estimates for a horizontal equation and a radial lift. -/
def Residual (J : E →L[ℝ] E) (u ut uθ : E) (z zt : F) (a b C r : ℝ) : Prop :=
  ‖a • ut + b • uθ + J uθ‖ ^ 2 ≤ a * (C * r ^ 2 * (‖u‖ ^ 2 + ‖z‖ ^ 2)) ∧
  ‖zt + z‖ ^ 2 ≤ C * r ^ 2 * (‖u‖ ^ 2 + ‖z‖ ^ 2)

private lemma coefficient_bounds {C r τ B a D : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hτ : 2 * C ≤ τ) (hB : 2 * (C + 1) ≤ B)
    (hBr : B * r ≤ 1 / 2) (ha : 1 / 2 ≤ a) (hD : D ≤ C * r) :
    -τ * B * r * a + τ * (1 - B * r) * D + 2 * C * r ^ 2 ≤ 0 ∧
    2 * C * r ^ 2 ≤ 1 + 2 * (τ * (1 - B * r)) := by
  have hτ0 : 0 ≤ τ := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hm : 0 ≤ τ * (1 - B * r) := mul_nonneg hτ0 (by linarith)
  have hm' : τ * (1 - B * r) ≤ τ := by
    nlinarith only [mul_nonneg hτ0 (mul_nonneg hB0 hr)]
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : C * r ^ 2 ≤ C := by nlinarith [mul_nonneg hC (sub_nonneg.mpr (hr2.trans hr1))]
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hD hm
    have h₂ := mul_le_mul_of_nonneg_right hm' (mul_nonneg hC hr)
    have h₃ := mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg hτ0 hB0) hr)
    have h₄ := mul_le_mul_of_nonneg_left hB (mul_nonneg hτ0 hr)
    have h₅ := mul_le_mul_of_nonneg_right hτ hr
    have h₆ := mul_le_mul_of_nonneg_left hr2 hC
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  · nlinarith only [hτ, hr3, hC, mul_le_mul_of_nonneg_left hBr hτ0]


/-- The data are functions of log radius and angle, in this order. -/
structure Cylinder (E F : Type*) where
  u : ℝ → ℝ → E
  ut : ℝ → ℝ → E
  uθ : ℝ → ℝ → E
  utθ : ℝ → ℝ → E
  z : ℝ → ℝ → F
  zt : ℝ → ℝ → F
  a : ℝ → ℝ → ℝ
  ar : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  bθ : ℝ → ℝ → ℝ

namespace Cylinder

variable (w : Cylinder E F) (J : E →L[ℝ] E)

/-- Only the partial derivatives used by the flux computation are required. -/
structure Regular (P : ℝ) : Prop where
  cu : Continuous (Function.uncurry w.u)
  cut : Continuous (Function.uncurry w.ut)
  cuθ : Continuous (Function.uncurry w.uθ)
  cutθ : Continuous (Function.uncurry w.utθ)
  cz : Continuous (Function.uncurry w.z)
  czt : Continuous (Function.uncurry w.zt)
  ca : Continuous (Function.uncurry w.a)
  car : Continuous (Function.uncurry w.ar)
  cb : Continuous (Function.uncurry w.b)
  cbθ : Continuous (Function.uncurry w.bθ)
  u_t : ∀ t θ, HasDerivAt (fun x => w.u x θ) (w.ut t θ) t
  u_a : ∀ t θ, HasDerivAt (w.u t) (w.uθ t θ) θ
  ut_a : ∀ t θ, HasDerivAt (w.ut t) (w.utθ t θ) θ
  ua_t : ∀ t θ, HasDerivAt (fun x => w.uθ x θ) (w.utθ t θ) t
  z_t : ∀ t θ, HasDerivAt (fun x => w.z x θ) (w.zt t θ) t
  a_t : ∀ t θ, HasDerivAt (fun x => w.a x θ) (w.ar t θ) t
  b_a : ∀ t θ, HasDerivAt (w.b t) (w.bθ t θ) θ
  pu : ∀ t, w.u t P = w.u t 0
  put : ∀ t, w.ut t P = w.ut t 0
  pb : ∀ t, w.b t P = w.b t 0

/-- Bounds on the two equations in a sufficiently small disk. -/
structure Controls (P T C B : ℝ) : Prop where
  coeff : ∀ t ≤ T, ∀ θ ∈ Icc 0 P, 1/2 ≤ w.a t θ ∧ w.a t θ ≤ C
  drift : ∀ t ≤ T, ∀ θ ∈ Icc 0 P, w.ar t θ + w.bθ t θ ≤ C * Real.exp t
  eqns : ∀ t ≤ T, ∀ θ ∈ Icc 0 P, Residual J (w.u t θ) (w.ut t θ)
    (w.uθ t θ) (w.z t θ) (w.zt t θ) (w.a t θ) (w.b t θ) C (Real.exp t)
  const : 0 ≤ C
  convexity : 2 * (C + 1) ≤ B
  small : B * Real.exp T ≤ 1/2
  radius : Real.exp T ≤ 1

def slope (τ B t : ℝ) := τ * (1 - B * Real.exp t)

def flux (τ B t θ : ℝ) : ℝ :=
  ⟪w.u t θ, J (w.uθ t θ)⟫ +
  slope τ B t * w.a t θ * ‖w.u t θ‖ ^ 2 + ‖w.z t θ‖ ^ 2

def side (τ B t θ : ℝ) : ℝ :=
  -⟪w.u t θ, J (w.ut t θ)⟫ + slope τ B t * w.b t θ * ‖w.u t θ‖ ^ 2

def fluxT (τ B t θ : ℝ) : ℝ :=
  (⟪w.u t θ, J (w.utθ t θ)⟫ + ⟪w.ut t θ, J (w.uθ t θ)⟫) +
    ((-τ * B * Real.exp t * w.a t θ + slope τ B t * w.ar t θ) * ‖w.u t θ‖ ^ 2 +
       slope τ B t * w.a t θ * (2 * ⟪w.u t θ, w.ut t θ⟫)) +
    2 * ⟪w.z t θ, w.zt t θ⟫

def sideA (τ B t θ : ℝ) : ℝ :=
  -(⟪w.u t θ, J (w.utθ t θ)⟫ + ⟪w.uθ t θ, J (w.ut t θ)⟫) +
    (slope τ B t * w.bθ t θ * ‖w.u t θ‖ ^ 2 +
      slope τ B t * w.b t θ * (2 * ⟪w.u t θ, w.uθ t θ⟫))

variable {w J} {P T C B τ t θ : ℝ}

private lemma slope_hasDeriv (τ B t : ℝ) :
    HasDerivAt (slope τ B) (-τ * B * Real.exp t) t := by
  unfold slope
  convert (((Real.hasDerivAt_exp t).const_mul B).const_sub 1).const_mul τ using 1
  ring

private lemma diff_flux (hw : w.Regular P) (J : E →L[ℝ] E) (τ B t θ : ℝ) :
    HasDerivAt (fun x => w.flux J τ B x θ) (w.fluxT J τ B t θ) t := by
  have hi := (hw.u_t t θ).inner ℝ (J.hasFDerivAt.comp_hasDerivAt t (hw.ua_t t θ))
  exact (hi.add (((slope_hasDeriv τ B t).mul (hw.a_t t θ)).mul
    (hw.u_t t θ).norm_sq)).add (hw.z_t t θ).norm_sq

private lemma diff_side (hw : w.Regular P) (J : E →L[ℝ] E) (τ B t θ : ℝ) :
    HasDerivAt (w.side J τ B t) (w.sideA J τ B t θ) θ := by
  have hi := (hw.u_a t θ).inner ℝ (J.hasFDerivAt.comp_hasDerivAt θ (hw.ut_a t θ))
  exact hi.neg.add (((hw.b_a t θ).const_mul (slope τ B t)).mul (hw.u_a t θ).norm_sq)

omit [InnerProductSpace ℝ F] in
private lemma slope_range (H : w.Controls J P T C B) (hτ : 2 * C ≤ τ) (ht : t ≤ T) :
    τ/2 ≤ slope τ B t ∧ slope τ B t ≤ τ ∧ B * Real.exp t ≤ 1/2 := by
  have hc := H.const
  have hp : 0 ≤ τ := by linarith
  have hb : 0 ≤ B := by linarith [H.convexity]
  have h := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hb).trans H.small
  exact ⟨by unfold slope; nlinarith [mul_le_mul_of_nonneg_left h hp],
    mul_le_of_le_one_right hp (by linarith [mul_nonneg hb (Real.exp_pos t).le]), h⟩

/-- Pointwise divergence inequality. The mixed partials cancel before integrating. -/
theorem divergence_le (hJ : IsSkew J) (H : w.Controls J P T C B)
    (hτ : 2 * C ≤ τ) (ht : t ≤ T) (hθ : θ ∈ Icc 0 P) :
    w.fluxT J τ B t θ + w.sideA J τ B t θ ≤ 2 * slope τ B t * w.flux J τ B t θ := by
  have ha := (H.coeff t ht θ hθ).1
  have h := H.eqns t ht θ hθ
  have h0 := (slope_range H hτ ht).2.2
  have h1 := coefficient_bounds H.const (Real.exp_pos t).le
    ((Real.exp_le_exp.mpr ht).trans H.radius) hτ H.convexity h0 ha (H.drift t ht θ hθ)
  have h2 := le_of_mul_le_mul_left
    ((cross_bound J hJ (w.u t θ) (w.ut t θ) (w.uθ t θ)
      (w.a t θ) (w.b t θ) (slope τ B t)).trans h.1) (by linarith : 0 < w.a t θ)
  have h3 := lift_bound (w.z t θ) (w.zt t θ) (slope τ B t)
  have h4 := mul_le_mul_of_nonneg_right h1.1 (sq_nonneg ‖w.u t θ‖)
  have h5 := mul_le_mul_of_nonneg_right h1.2 (sq_nonneg ‖w.z t θ‖)
  unfold fluxT sideA flux
  rw [hJ (w.uθ t θ) (w.ut t θ)]
  unfold slope at *
  linarith only [h2, h3, h4, h5, h.2]


private lemma continuous_flux (hw : w.Regular P) (J : E →L[ℝ] E) (τ B : ℝ) :
    Continuous (Function.uncurry (w.flux J τ B)) := by
  have hu := hw.cu
  have huθ := hw.cuθ
  have ha := hw.ca
  have hz := hw.cz
  unfold Function.uncurry at *
  unfold flux slope
  fun_prop

private lemma continuous_fluxT (hw : w.Regular P) (J : E →L[ℝ] E) (τ B : ℝ) :
    Continuous (Function.uncurry (w.fluxT J τ B)) := by
  have hu := hw.cu
  have hut := hw.cut
  have huθ := hw.cuθ
  have hutθ := hw.cutθ
  have ha := hw.ca
  have har := hw.car
  have hz := hw.cz
  have hzt := hw.czt
  unfold Function.uncurry at *
  unfold fluxT slope
  fun_prop

private lemma continuous_sideA (hw : w.Regular P) (J : E →L[ℝ] E) (τ B : ℝ) :
    Continuous (Function.uncurry (w.sideA J τ B)) := by
  have hu := hw.cu
  have hut := hw.cut
  have huθ := hw.cuθ
  have hutθ := hw.cutθ
  have hb := hw.cb
  have hbθ := hw.cbθ
  unfold Function.uncurry at *
  unfold sideA slope
  fun_prop

private lemma circle_continuous {G : Type*} [TopologicalSpace G] {f : ℝ → ℝ → G}
    (hf : Continuous (Function.uncurry f)) (t : ℝ) : Continuous (f t) :=
  hf.comp (continuous_const.prodMk continuous_id)

def meanFlux (w : Cylinder E F) (J : E →L[ℝ] E) (P τ B t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..P, w.flux J τ B t θ

private lemma diff_meanFlux (hw : w.Regular P) (J : E →L[ℝ] E) (τ B t : ℝ) :
    HasDerivAt (w.meanFlux J P τ B) (∫ θ in (0 : ℝ)..P, w.fluxT J τ B t θ) t := by
  have hc := continuous_flux hw J τ B
  have hc' := continuous_fluxT hw J τ B
  have hk := (isCompact_closedBall t 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := P))
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hc'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.closedBall t 1) (bound := fun _ => M)
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (circle_continuous hc s).aestronglyMeasurable)
    ((circle_continuous hc t).intervalIntegrable 0 P)
    ((circle_continuous hc' t).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ s hs => hM (s, θ) ⟨hs, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ s _ => diff_flux hw J τ B s θ)).2

private lemma meanFlux_bound (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hτ : 2 * C ≤ τ) (ht : t ≤ T) :
    (∫ θ in (0 : ℝ)..P, w.fluxT J τ B t θ) ≤ 2 * slope τ B t * w.meanFlux J P τ B t := by
  have hc := (circle_continuous (continuous_flux hw J τ B) t).intervalIntegrable (μ := volume) 0 P
  have hc' := (circle_continuous (continuous_fluxT hw J τ B) t).intervalIntegrable (μ := volume) 0 P
  have hd := (circle_continuous (continuous_sideA hw J τ B) t).intervalIntegrable (μ := volume) 0 P
  have hs : (∫ θ in (0 : ℝ)..P, w.sideA J τ B t θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => diff_side hw J τ B t θ) hd]
    simp only [side, hw.pu, hw.put, hw.pb, sub_self]
  have hi := intervalIntegral.integral_mono_on hP.le (hc'.add hd)
    (hc.const_mul (2 * slope τ B t))
    (fun θ hθ => divergence_le hJ H hτ ht hθ)
  rw [intervalIntegral.integral_add hc' hd, hs, add_zero, intervalIntegral.integral_const_mul] at hi
  exact hi

/-- Weight as a function of log radius. -/
def weight (τ B t : ℝ) := Real.exp (2 * τ * (-t + B * Real.exp t))

private lemma diff_weight (τ B t : ℝ) :
    HasDerivAt (weight τ B) (-2 * slope τ B t * weight τ B t) t := by
  unfold weight slope
  convert ((((hasDerivAt_id' t).neg.add ((Real.hasDerivAt_exp t).const_mul B)).const_mul
    (2 * τ)).exp) using 1
  simp only [Pi.add_apply, Pi.neg_apply]
  ring

/-- The weighted circle flux is nonincreasing. This sign does not require
a bound on a missing inner boundary. -/
theorem weighted_flux_antitone (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hτ : 2 * C ≤ τ) :
    AntitoneOn (fun t => weight τ B t * w.meanFlux J P τ B t) (Iic T) := by
  have hd := fun t => (diff_weight τ B t).mul (diff_meanFlux hw J τ B t)
  apply antitoneOn_of_deriv_nonpos (convex_Iic T)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  have h := meanFlux_bound hw hJ H hP hτ (show x ≤ T from mem_Iic.mp (interior_subset hx))
  have hw0 : 0 ≤ weight τ B x := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_left h hw0]


/-- Taylor flatness on the disk implies this uniform exponential decay on
circles for every nonnegative exponent. Only the angular derivative is used. -/
def Flat (w : Cylinder E F) (J : E →L[ℝ] E) (P T : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≤ T, ∀ θ ∈ Icc 0 P,
    ‖w.u t θ‖ ^ 2 + ‖J (w.uθ t θ)‖ ^ 2 + ‖w.z t θ‖ ^ 2 ≤ M * Real.exp (s * t)

omit [InnerProductSpace ℝ F] in
private lemma flux_upper (H : w.Controls J P T C B)
    (hτ : 2 * C ≤ τ) (ht : t ≤ T) (hθ : θ ∈ Icc 0 P) :
    w.flux J τ B t θ ≤ (1 + τ * C) *
      (‖w.u t θ‖ ^ 2 + ‖J (w.uθ t θ)‖ ^ 2 + ‖w.z t θ‖ ^ 2) := by
  have hs := slope_range H hτ ht
  have hτ0 : 0 ≤ τ := by linarith [H.const]
  have ha := H.coeff t ht θ hθ
  have hma := mul_le_mul hs.2.1 ha.2 (by linarith : 0 ≤ w.a t θ) hτ0
  have hi := sq_nonneg ‖w.u t θ - J (w.uθ t θ)‖
  rw [norm_sub_sq_real] at hi
  have hc := mul_nonneg hτ0 H.const
  have hu := sq_nonneg ‖w.u t θ‖
  have hv := sq_nonneg ‖J (w.uθ t θ)‖
  unfold flux
  linarith only [hu, hv, hi, mul_le_mul_of_nonneg_right hma hu, mul_nonneg hc hv,
    mul_nonneg hc (sq_nonneg ‖w.z t θ‖)]

/-- No sign condition on the finite outer radius is used. -/
theorem meanFlux_nonpos (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hτ : 2 * C ≤ τ)
    (hflat : w.Flat J P T) (ht : t ≤ T) :
    w.meanFlux J P τ B t ≤ 0 := by
  have hτ0 : 0 ≤ τ := by linarith [H.const]
  obtain ⟨M, hM0, hM⟩ := hflat (2 * τ + 1) (by linarith)
  have hC := H.const
  let K := P * ((1 + τ * C) * M)
  have hK : 0 ≤ K := by unfold K; positivity
  have hW : 0 < weight τ B t := Real.exp_pos _
  apply nonpos_of_mul_nonpos_right _ hW
  have hlim : Tendsto (fun x : ℝ => K * Real.exp τ * Real.exp x) atBot (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := K * Real.exp τ)).mul Real.tendsto_exp_atBot
  apply ge_of_tendsto hlim
  filter_upwards [eventually_le_atBot t] with x hx
  have hxT := hx.trans ht
  have hmono := weighted_flux_antitone hw hJ H hP hτ hxT ht hx
  apply hmono.trans
  have hmf : w.meanFlux J P τ B x ≤ K * Real.exp ((2*τ+1)*x) := by
    have hc := (circle_continuous (continuous_flux hw J τ B) x).intervalIntegrable
      (μ := volume) 0 P
    have hi : (∫ θ in (0:ℝ)..P, w.flux J τ B x θ) ≤
        ∫ _ in (0:ℝ)..P, (1 + τ*C) * (M * Real.exp ((2*τ+1)*x)) := by
      apply intervalIntegral.integral_mono_on hP.le hc intervalIntegrable_const
      intro θ hθ
      exact (flux_upper H hτ hxT hθ).trans
        (mul_le_mul_of_nonneg_left (hM x hxT θ hθ) (by positivity))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact hi.trans (le_of_eq (by unfold K; ring))
  refine (mul_le_mul_of_nonneg_left hmf (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hK
  apply Real.exp_le_exp.mpr
  have hsm := (slope_range H hτ hxT).2.2
  linarith only [mul_le_mul_of_nonneg_left hsm hτ0]


/-- A flat solution of the coupled first order inequalities vanishes on the disk.
The statement uses cylinder coordinates t = log r and any full angular period P.
The endpoint data are matching values of the functions and their required derivatives. -/
theorem flat_solution_zero (hw : w.Regular P) (hJ : IsSkew J)
    (H : w.Controls J P T C B) (hP : 0 < P) (hflat : w.Flat J P T) :
    ∀ t ≤ T, ∀ θ ∈ Icc 0 P, w.u t θ = 0 ∧ w.z t θ = 0 := by
  intro t ht
  have hC := H.const
  have hu0 : ∀ θ ∈ Icc 0 P, w.u t θ = 0 := by
    intro θ hθ
    by_contra hn
    let I : ℝ := ∫ y in (0 : ℝ)..P, ‖w.u t y‖ ^ 2
    have hc : Continuous (fun y => ‖w.u t y‖ ^ 2) := (circle_continuous hw.cu t).norm.pow 2
    have hi : 0 < I :=
      intervalIntegral.integral_pos hP hc.continuousOn (fun x _ => sq_nonneg _)
        ⟨θ, hθ, pow_pos (norm_pos_iff.mpr hn) 2⟩
    let A := w.meanFlux J P 0 B t
    obtain ⟨τ, hτ⟩ := exists_gt (max (2*C) (-4 * A / I))
    have hτ1 := (le_max_left _ _).trans hτ.le
    have hτ2 := (div_lt_iff₀ hi).mp ((le_max_right _ _).trans_lt hτ)
    have hnon := meanFlux_nonpos hw hJ H hP hτ1 hflat ht
    have ha := (circle_continuous (continuous_flux hw J 0 B) t).intervalIntegrable
      (μ := volume) 0 P
    have hb := hc.intervalIntegrable (μ := volume) 0 P
    have hu := (circle_continuous (continuous_flux hw J τ B) t).intervalIntegrable
      (μ := volume) 0 P
    have hle : A + τ/4 * I ≤ w.meanFlux J P τ B t := by
      unfold A I meanFlux
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ha (hb.const_mul (τ/4))]
      apply intervalIntegral.integral_mono_on hP.le (ha.add (hb.const_mul (τ/4))) hu
      intro y hy
      have hsl := (slope_range H hτ1 ht).1
      have hp : τ/4 ≤ slope τ B t * w.a t y := by
        have h := mul_le_mul hsl (H.coeff t ht y hy).1
          (by norm_num : (0:ℝ) ≤ 1/2) (by linarith)
        linarith
      simp only [flux, show slope 0 B t = 0 by simp [slope], zero_mul, add_zero]
      linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ‖w.u t y‖)]
    linarith only [hle, hnon, hτ2]
  intro θ hθ
  refine ⟨hu0 θ hθ, ?_⟩
  by_contra hn
  have hnon := meanFlux_nonpos hw hJ H hP (le_refl (2*C)) hflat ht
  have hp : 0 < w.meanFlux J P (2*C) B t := by
    apply intervalIntegral.integral_pos hP
      (circle_continuous (continuous_flux hw J (2*C) B) t).continuousOn
    · intro y hy
      simp [flux, hu0 y (Ioc_subset_Icc_self hy)]
    · refine ⟨θ, hθ, ?_⟩
      simpa [flux, hu0 θ hθ] using pow_pos (norm_pos_iff.mpr hn) 2
  exact hp.not_ge hnon

end Cylinder
end TruthMines.Results.StationaryKillingPrehorizonExclusion.HorizontalDisk
