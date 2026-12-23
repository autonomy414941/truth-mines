module

public import TruthMines.NoSlipInviscidLimit.Tangency
public import TruthMines.NoSlipInviscidLimit.Unsteady

/-!
# The momentum equation in a moving frame

Let `f` be a stream function that vanishes on the boundary, so that the frame velocity `rotGrad f` is
tangent to it. At a fixed time the momentum equation of a no-slip flow `rotGrad φ` is rewritten for
the relative velocity `rotGrad (φ - f)` and tested with a truncated relative stream function,
corrected so that the test field vanishes at the wall. The result relates three quantities: the
dissipation in the layer, the flux of momentum through the layer tested against the frame velocity,
and the rate of change of the velocity seen from the frame.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

theorem trunc_eq_self {a s : ℝ} (ha : 0 < a) (hs : |s| ≤ a) : trunc a s = s := by
  have h1 : ∫ r in (0 : ℝ)..s, plateau (r / a) = ∫ _ in (0 : ℝ)..s, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have h2 := abs_sub_left_of_mem_uIcc hr
    rw [sub_zero, sub_zero] at h2
    refine plateau_eq_one ?_
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact h2.trans hs
  rw [trunc, h1]
  simp

variable (Ω : SmoothDomain)

/-- The stream function of the test field in the frame with stream function `f`. Near the wall it is
`φ` itself. -/
def frameTest (h a : ℝ) (φ f : Plane → ℝ) (x : Plane) : ℝ :=
  testStream Ω h a (fun y => φ y - f y) x + wallCut Ω h x * f x

/-- The weight of the dissipation in the tested equation. It lies between `0` and `1`. -/
def layerWeight (h a : ℝ) (g : Plane → ℝ) (x : Plane) : ℝ := wallCut Ω h x * deriv (trunc a) (g x)

/-- The rate of change of the velocity `rotGrad φ` for an observer who moves with the velocity
`rotGrad f`, as prescribed by the momentum equation. -/
def frameResidual (ν : ℝ) (φ q f : Plane → ℝ) (x : Plane) : Plane :=
  acceleration ν φ q x + fderiv ℝ (rotGrad φ) x (rotGrad f x)

variable {Ω} {φ q f : Plane → ℝ}

theorem layerWeight_nonneg (h a : ℝ) (g : Plane → ℝ) (x : Plane) : 0 ≤ layerWeight Ω h a g x :=
  mul_nonneg (wallCut_nonneg Ω h x) (deriv_trunc_nonneg _ _)

theorem layerWeight_le_one (h a : ℝ) (g : Plane → ℝ) (x : Plane) : layerWeight Ω h a g x ≤ 1 :=
  (mul_le_of_le_one_right (wallCut_nonneg Ω h x) (deriv_trunc_le_one _ _)).trans
    (wallCut_le_one Ω h x)

theorem continuous_layerWeight (h a : ℝ) {g : Plane → ℝ} (hg : Continuous g) :
    Continuous (layerWeight Ω h a g) :=
  (contDiff_wallCut Ω h).continuous.mul
    (((contDiff_infty_iff_deriv.mp (contDiff_trunc a)).2.continuous).comp hg)

theorem rotGrad_frameTest (h a : ℝ) (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    rotGrad (frameTest Ω h a φ f) x =
      rotGrad (testStream Ω h a fun y => φ y - f y) x + wallLayer Ω h f x := by
  have h1 : ContDiff ℝ ∞ (testStream Ω h a fun y => φ y - f y) :=
    (contDiff_wallCut Ω h).mul ((contDiff_trunc a).comp (hφ.sub hf))
  have h2 : ContDiff ℝ ∞ fun y => wallCut Ω h y * f y := (contDiff_wallCut Ω h).mul hf
  exact rotGrad_add ((h1.differentiable (by simp)) x) ((h2.differentiable (by simp)) x)

theorem lap_frameTest (h a : ℝ) (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    lap (frameTest Ω h a φ f) x =
      lap (testStream Ω h a fun y => φ y - f y) x + lap (fun y => wallCut Ω h y * f y) x :=
  lap_add ((contDiff_wallCut Ω h).mul ((contDiff_trunc a).comp (hφ.sub hf)))
    ((contDiff_wallCut Ω h).mul hf) x

/-- The test field satisfies the no-slip condition. -/
theorem isNoSlipStream_frameTest (h : ℝ) {a : ℝ} (ha : 0 < a) (hφ : IsNoSlipStream Ω φ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0) :
    IsNoSlipStream Ω (frameTest Ω h a φ f) where
  smooth := ((contDiff_wallCut Ω h).mul ((contDiff_trunc a).comp (hφ.smooth.sub hf))).add
    ((contDiff_wallCut Ω h).mul hf)
  zero z hz := by
    rw [frameTest, testStream, hφ.zero z hz, hf0 z hz, sub_zero, trunc_zero]
    ring
  grad_zero z hz := by
    have hg : ContDiff ℝ ∞ fun y => φ y - f y := hφ.smooth.sub hf
    have h1 : ∀ i, pd i (frameTest Ω h a φ f) z = 0 := by
      intro i
      have h2 := pd_mul_comp i (contDiff_wallCut Ω h) (contDiff_trunc a) hg z
      have h3 := pd_mul i (contDiff_wallCut Ω h) hf z
      have h4 : pd i φ z = 0 := by
        rw [pd, hφ.grad_zero z hz, zero_apply]
      have h5 : deriv (trunc a) 0 = 1 := deriv_trunc_eq_one ha (by simpa using ha.le)
      have h6 : pd i (frameTest Ω h a φ f) z =
          pd i (fun y => wallCut Ω h y * trunc a (φ y - f y)) z +
            pd i (fun y => wallCut Ω h y * f y) z :=
        pd_add i ((contDiff_wallCut Ω h).mul ((contDiff_trunc a).comp hg))
          ((contDiff_wallCut Ω h).mul hf) z
      rw [h6, h2, h3, pd_sub i hφ.smooth hf, h4, hφ.zero z hz, hf0 z hz, sub_zero, trunc_zero, h5]
      ring
    ext v
    rw [fderiv_apply_eq, h1 0, h1 1]
    simp

/-- Near the wall the test field is the velocity itself. -/
theorem rotGrad_frameTest_eq {h a r : ℝ} (hh : 0 < h) (ha : 0 < a) (hr : 2 * r < h)
    (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) {x : Plane} (hx : x ∈ Ω.strip r)
    (hxa : |φ x - f x| < a) : rotGrad (frameTest Ω h a φ f) x = rotGrad φ x := by
  have h1 : {y | |φ y - f y| < a} ∈ 𝓝 x :=
    (isOpen_lt (hφ.continuous.sub hf.continuous).abs continuous_const).mem_nhds hxa
  have h2 : frameTest Ω h a φ f =ᶠ[𝓝 x] φ := by
    filter_upwards [h1, wallCut_eventuallyEq_one Ω hh (hx.2.trans_lt hr)] with y hy hw
    rw [frameTest, testStream, hw, trunc_eq_self ha (le_of_lt hy)]
    ring
  rw [rotGrad_eq, rotGrad_eq, h2.fderiv_eq]

/-- The momentum equation for the relative velocity. -/
theorem acceleration_frame (ν : ℝ) (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (q : Plane → ℝ)
    (x : Plane) :
    acceleration ν (fun y => φ y - f y) q x = frameResidual ν φ q f x +
      (fderiv ℝ (rotGrad f) x (rotGrad (fun y => φ y - f y) x) - ν • rotGrad (lap f) x) := by
  have h1 : lap (fun y => φ y - f y) = fun y => lap φ y - lap f y := funext fun y => lap_sub hφ hf y
  have h2 : rotGrad (fun y => φ y - f y) = fun y => rotGrad φ y - rotGrad f y :=
    funext fun y => rotGrad_sub hφ hf y
  have h3 : fderiv ℝ (rotGrad fun y => φ y - f y) x =
      fderiv ℝ (rotGrad φ) x - fderiv ℝ (rotGrad f) x := by
    rw [h2]
    exact fderiv_sub (((contDiff_rotGrad hφ).differentiable (by simp)) x)
      (((contDiff_rotGrad hf).differentiable (by simp)) x)
  rw [acceleration_eq ν (hφ.sub hf), frameResidual, acceleration_eq ν hφ, h1,
    rotGrad_sub (contDiff_lap hφ) (contDiff_lap hf), h3, rotGrad_sub hφ hf]
  simp only [sub_apply, map_sub, smul_sub]
  abel

theorem continuous_frameResidual (ν : ℝ) (hφ : ContDiff ℝ ∞ φ) (hq : ContDiff ℝ ∞ q)
    (hf : ContDiff ℝ ∞ f) : Continuous (frameResidual ν φ q f) :=
  (continuous_acceleration ν hφ hq).add
    (((contDiff_rotGrad hφ).continuous_fderiv (by simp)).clm_apply (contDiff_rotGrad hf).continuous)

variable (Ω) in
theorem integral_carrier_add₄ {f₁ f₂ f₃ f₄ : Plane → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    ∫ x in Ω.carrier, (f₁ x + f₂ x + f₃ x + f₄ x) = (∫ x in Ω.carrier, f₁ x) +
      (∫ x in Ω.carrier, f₂ x) + (∫ x in Ω.carrier, f₃ x) + ∫ x in Ω.carrier, f₄ x := by
  rw [integral_carrier_add Ω (f := fun x => f₁ x + f₂ x + f₃ x) ((h₁.add h₂).add h₃) h₄,
    integral_carrier_add Ω (f := fun x => f₁ x + f₂ x) (h₁.add h₂) h₃,
    integral_carrier_add Ω h₁ h₂]

variable (Ω) in
theorem integral_carrier_six {f₁ f₂ f₃ f₄ f₅ f₆ : Plane → ℝ} (ν : ℝ) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅)
    (h₆ : Continuous f₆) :
    ∫ x in Ω.carrier, (f₁ x - ν * f₂ x + f₃ x - f₄ x - f₅ x - f₆ x) =
      (∫ x in Ω.carrier, f₁ x) - ν * (∫ x in Ω.carrier, f₂ x) + (∫ x in Ω.carrier, f₃ x) -
        (∫ x in Ω.carrier, f₄ x) - (∫ x in Ω.carrier, f₅ x) - ∫ x in Ω.carrier, f₆ x := by
  have k₁ : Continuous fun x => f₁ x - ν * f₂ x := h₁.sub (continuous_const.mul h₂)
  have k₂ : Continuous fun x => f₁ x - ν * f₂ x + f₃ x := k₁.add h₃
  have k₃ : Continuous fun x => f₁ x - ν * f₂ x + f₃ x - f₄ x := k₂.sub h₄
  have k₄ : Continuous fun x => f₁ x - ν * f₂ x + f₃ x - f₄ x - f₅ x := k₃.sub h₅
  rw [integral_carrier_sub Ω k₄ h₆, integral_carrier_sub Ω k₃ h₅, integral_carrier_sub Ω k₂ h₄,
    integral_carrier_add Ω k₁ h₃,
    integral_carrier_sub Ω (g := fun x => ν * f₂ x) h₁ (continuous_const.mul h₂),
    integral_const_mul]

/-- **The tested momentum equation in a moving frame.** -/
theorem frame_identity (hφ : IsNoSlipStream Ω φ) (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0) (ν r : ℝ) {h a : ℝ} (ha : 0 < a)
    (hnear : ∀ x ∈ Ω.carrier, wallCut Ω r x ≠ 0 →
      rotGrad (frameTest Ω h a φ f) x = rotGrad φ x) :
    ν * (∫ x in Ω.carrier, layerWeight Ω h a (fun y => φ y - f y) x *
        lap (fun y => φ y - f y) x ^ 2) - wallFlux Ω h f (rotGrad φ) +
        ∫ x in Ω.carrier, wallCut Ω r x * ⟪acceleration ν φ q x, rotGrad φ x⟫ =
      -(∫ x in Ω.carrier, (1 - wallCut Ω r x) *
          ⟪frameResidual ν φ q f x, rotGrad (frameTest Ω h a φ f) x⟫) -
        (∫ x in Ω.carrier, wallCut Ω r x *
          ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫) -
        (∫ x in Ω.carrier, ⟪fderiv ℝ (rotGrad f) x (rotGrad (fun y => φ y - f y) x) -
          ν • rotGrad (lap f) x, rotGrad (frameTest Ω h a φ f) x⟫) +
        (∫ x in Ω.carrier, lap (fun y => φ y - f y) x *
          layerError Ω ν h a (fun y => φ y - f y) x) -
        (∫ x in Ω.carrier, lap φ x * fderiv ℝ f x (wallLayer Ω h f x)) -
        (∫ x in Ω.carrier, lap f x * fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω h f x)) -
        ∫ x in Ω.carrier, lap (fun y => φ y - f y) x *
          (ν * lap (fun y => wallCut Ω h y * f y) x) := by
  have hφs := hφ.smooth
  have hg : ContDiff ℝ ∞ fun y => φ y - f y := hφs.sub hf
  have hΘ := isNoSlipStream_frameTest h ha hφ hf hf0
  have hid := integral_inner_acceleration Ω ν hg hq hΘ
  -- continuity of all integrands
  have ku : Continuous (rotGrad φ) := (contDiff_rotGrad hφs).continuous
  have kb : Continuous (rotGrad f) := (contDiff_rotGrad hf).continuous
  have kg : Continuous (rotGrad fun y => φ y - f y) := (contDiff_rotGrad hg).continuous
  have kΘ : Continuous (rotGrad (frameTest Ω h a φ f)) := (contDiff_rotGrad hΘ.smooth).continuous
  have kv : Continuous (wallLayer Ω h f) := (contDiff_wallLayer Ω h hf).continuous
  have kκ : Continuous (wallCut Ω r) := (contDiff_wallCut Ω r).continuous
  have kDu : Continuous fun x => fderiv ℝ (rotGrad φ) x :=
    (contDiff_rotGrad hφs).continuous_fderiv (by simp)
  have kDb : Continuous fun x => fderiv ℝ (rotGrad f) x :=
    (contDiff_rotGrad hf).continuous_fderiv (by simp)
  have kω : Continuous (lap φ) := (contDiff_lap hφs).continuous
  have kωg : Continuous (lap fun y => φ y - f y) := (contDiff_lap hg).continuous
  have kωf : Continuous (lap f) := (contDiff_lap hf).continuous
  have kχf : Continuous (lap fun y => wallCut Ω h y * f y) :=
    (contDiff_lap ((contDiff_wallCut Ω h).mul hf)).continuous
  have c1 : Continuous fun x => (1 - wallCut Ω r x) *
      ⟪frameResidual ν φ q f x, rotGrad (frameTest Ω h a φ f) x⟫ :=
    (continuous_const.sub kκ).mul ((continuous_frameResidual ν hφs hq hf).inner kΘ)
  have c2 : Continuous fun x => wallCut Ω r x * ⟪acceleration ν φ q x, rotGrad φ x⟫ :=
    kκ.mul ((continuous_acceleration ν hφs hq).inner ku)
  have c3 : Continuous fun x => wallCut Ω r x *
      ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫ :=
    kκ.mul ((kDu.clm_apply kb).inner ku)
  have c4 : Continuous fun x => ⟪fderiv ℝ (rotGrad f) x (rotGrad (fun y => φ y - f y) x) -
      ν • rotGrad (lap f) x, rotGrad (frameTest Ω h a φ f) x⟫ :=
    ((kDb.clm_apply kg).sub
      ((contDiff_rotGrad (contDiff_lap hf)).continuous.const_smul ν)).inner kΘ
  have d1 : Continuous fun x => lap (fun y => φ y - f y) x *
      layerError Ω ν h a (fun y => φ y - f y) x :=
    kωg.mul (continuous_layerError ν h a hg)
  have d2 : Continuous fun x => layerWeight Ω h a (fun y => φ y - f y) x *
      lap (fun y => φ y - f y) x ^ 2 := (continuous_layerWeight h a hg.continuous).mul (kωg.pow 2)
  have d3 : Continuous fun x => lap φ x * fderiv ℝ φ x (wallLayer Ω h f x) :=
    kω.mul ((hφs.continuous_fderiv (by simp)).clm_apply kv)
  have d4 : Continuous fun x => lap φ x * fderiv ℝ f x (wallLayer Ω h f x) :=
    kω.mul ((hf.continuous_fderiv (by simp)).clm_apply kv)
  have d5 : Continuous fun x => lap f x * fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω h f x) :=
    kωf.mul ((hg.continuous_fderiv (by simp)).clm_apply kv)
  have d6 : Continuous fun x => lap (fun y => φ y - f y) x *
      (ν * lap (fun y => wallCut Ω h y * f y) x) := kωg.mul (continuous_const.mul kχf)
  -- the left side
  have hL : ∫ x in Ω.carrier, ⟪acceleration ν (fun y => φ y - f y) q x,
      rotGrad (frameTest Ω h a φ f) x⟫ =
      ∫ x in Ω.carrier, ((1 - wallCut Ω r x) *
          ⟪frameResidual ν φ q f x, rotGrad (frameTest Ω h a φ f) x⟫ +
        wallCut Ω r x * ⟪acceleration ν φ q x, rotGrad φ x⟫ +
        wallCut Ω r x * ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫ +
        ⟪fderiv ℝ (rotGrad f) x (rotGrad (fun y => φ y - f y) x) -
          ν • rotGrad (lap f) x, rotGrad (frameTest Ω h a φ f) x⟫) := by
    refine setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => ?_
    have e1 : wallCut Ω r x * ⟪frameResidual ν φ q f x, rotGrad (frameTest Ω h a φ f) x⟫ =
        wallCut Ω r x * ⟪acceleration ν φ q x, rotGrad φ x⟫ +
          wallCut Ω r x * ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫ := by
      by_cases hw : wallCut Ω r x = 0
      · rw [hw]
        ring
      · rw [hnear x hx hw, frameResidual, inner_add_left]
        ring
    rw [acceleration_frame ν hφs hf, inner_add_left]
    linear_combination e1
  rw [integral_carrier_add₄ Ω c1 c2 c3 c4] at hL
  -- the right side
  have hR : ∫ x in Ω.carrier, (lap (fun y => φ y - f y) x *
        fderiv ℝ (fun y => φ y - f y) x (rotGrad (frameTest Ω h a φ f) x) -
        ν * (lap (fun y => φ y - f y) x * lap (frameTest Ω h a φ f) x)) =
      ∫ x in Ω.carrier, (lap (fun y => φ y - f y) x * layerError Ω ν h a (fun y => φ y - f y) x -
        ν * (layerWeight Ω h a (fun y => φ y - f y) x * lap (fun y => φ y - f y) x ^ 2) +
        lap φ x * fderiv ℝ φ x (wallLayer Ω h f x) -
        lap φ x * fderiv ℝ f x (wallLayer Ω h f x) -
        lap f x * fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω h f x) -
        lap (fun y => φ y - f y) x * (ν * lap (fun y => wallCut Ω h y * f y) x)) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    have e1 := pairing_eq (Ω := Ω) ν h a hg x
    have e2 : fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω h f x) =
        fderiv ℝ φ x (wallLayer Ω h f x) - fderiv ℝ f x (wallLayer Ω h f x) := by
      have h1 := fderiv_sub ((hφs.differentiable (by simp)) x) ((hf.differentiable (by simp)) x)
      rw [show (fun y => φ y - f y) = φ - f from rfl, h1, sub_apply]
    rw [rotGrad_frameTest h a hφs hf, lap_frameTest h a hφs hf, map_add, layerWeight]
    have e3 := lap_sub hφs hf x
    rw [mul_add, mul_add, mul_add]
    linear_combination e1 + (lap φ x) * e2 +
      (fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω h f x)) * e3
  rw [integral_carrier_six Ω ν d1 d2 d3 d4 d5 d6] at hR
  rw [hL, hR] at hid
  rw [wallFlux_eq_vorticity hf hf0 hφ h]
  linarith

section Bounds

variable {C δ L P M h r : ℝ}

variable (Ω) in
/-- An integral over the domain of a bounded function that vanishes away from the layer. -/
theorem abs_integral_carrier_le {F : Plane → ℝ} {D : ℝ}
    (hF0 : ∀ x ∈ Ω.carrier, x ∉ Ω.strip h → F x = 0) (hF : ∀ x ∈ Ω.strip h, |F x| ≤ D) :
    |∫ x in Ω.carrier, F x| ≤ D * volume.real (Ω.strip h) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
    (fun x (hx : x ∈ Ω.strip h) => hx.1) fun x hx => hF0 x hx.1 hx.2, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (volume_strip_ne_top Ω h).lt_top hF

variable (Ω) in
/-- Young's inequality for a bounded weight supported in a part of the domain. -/
theorem abs_integral_mul_le {S : Set Plane} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω.carrier)
    {w E : Plane → ℝ} (hw : Continuous w) {A κ : ℝ} (hκ : 0 < κ)
    (hE0 : ∀ x ∈ Ω.carrier, x ∉ S → E x = 0) (hE : ∀ x ∈ S, |E x| ≤ A) :
    |∫ x in Ω.carrier, w x * E x| ≤
      A * (κ * (∫ x in S, w x ^ 2) + volume.real S / (4 * κ)) := by
  have hSt : volume S ≠ ⊤ := (Ω.isBounded_carrier.subset hSΩ).measure_lt_top.ne
  have hi1 : IntegrableOn (fun x => A * κ * w x ^ 2) S volume :=
    (IntegrableOn.mono_set (integrable_carrier_of_continuous Ω (hw.pow 2)) hSΩ).const_mul _
  have hi2 : IntegrableOn (fun _ : Plane => A * (1 / (4 * κ))) S volume := integrableOn_const hSt
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier hSΩ
    fun x hx => by rw [hE0 x hx.1 hx.2, mul_zero], ← Real.norm_eq_abs]
  calc ‖∫ x in S, w x * E x‖ ≤ ∫ x in S, (A * κ * w x ^ 2 + A * (1 / (4 * κ))) := by
        refine norm_integral_le_of_norm_le (hi1.fun_add hi2) ?_
        refine ae_restrict_of_forall_mem hS fun x hx => ?_
        have h3 : |w x| ≤ κ * w x ^ 2 + 1 / (4 * κ) := by
          have h4 : κ * |w x| ^ 2 + 1 / (4 * κ) - |w x| = (2 * κ * |w x| - 1) ^ 2 / (4 * κ) := by
            field_simp
            ring
          have h5 : 0 ≤ (2 * κ * |w x| - 1) ^ 2 / (4 * κ) := by positivity
          rw [← sq_abs (w x)]
          linarith
        rw [Real.norm_eq_abs]
        calc |w x * E x| ≤ (κ * w x ^ 2 + 1 / (4 * κ)) * A := abs_mul_le_of_le h3 (hE x hx)
          _ = _ := by ring
    _ = A * κ * (∫ x in S, w x ^ 2) + A * (1 / (4 * κ)) * volume.real S := by
        rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul]
        ring
    _ = _ := by ring

theorem strip_dist {x : Plane} (hx : x ∈ Ω.strip h) : 0 ≤ -(Ω.ρ x) ∧ -(Ω.ρ x) ≤ 2 * h := by
  have h1 : Ω.ρ x < 0 := hx.1
  exact ⟨by linarith, hx.2⟩

theorem lt_of_notMem_strip {x : Plane} (hx : x ∈ Ω.carrier) (hxS : x ∉ Ω.strip h) :
    2 * h < -(Ω.ρ x) := by
  by_contra hcon
  exact hxS ⟨hx, not_lt.mp hcon⟩

theorem wallLayer_eq_zero (hh : 0 < h) {x : Plane} (hx : x ∈ Ω.carrier) (hxS : x ∉ Ω.strip h) :
    wallLayer Ω h f x = 0 := by
  have h2 : (fun y => (1 - cutoff Ω h y) * f y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [wallCut_eventuallyEq_zero Ω hh (lt_of_notMem_strip hx hxS)] with y hy
    rw [wallCut] at hy
    rw [hy, zero_mul]
  rw [wallLayer, rotGrad_eq, h2.fderiv_eq]
  simp

theorem lap_wallCut_mul_eq_zero (hh : 0 < h) {x : Plane} (hx : x ∈ Ω.carrier)
    (hxS : x ∉ Ω.strip h) : lap (fun y => wallCut Ω h y * f y) x = 0 := by
  refine lap_eq_zero_of_eventuallyEq (c := 0) ?_
  filter_upwards [wallCut_eventuallyEq_zero Ω hh (lt_of_notMem_strip hx hxS)] with y hy
  rw [hy, zero_mul]

theorem abs_wallCut_le_one (h : ℝ) (x : Plane) : |wallCut Ω h x| ≤ 1 := by
  rw [abs_of_nonneg (wallCut_nonneg Ω h x)]
  exact wallCut_le_one Ω h x

/-- The layer part of the frame velocity is bounded. -/
theorem norm_wallLayer_le (hf : ContDiff ℝ ∞ f) (hF : FrameBound Ω C δ f) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hh : 0 < h) (hhδ : 2 * h ≤ δ) {x : Plane} (hx : x ∈ Ω.strip h)
    (hcut : ∀ i, |pd i (wallCut Ω h) x| ≤ L / h) : ‖wallLayer Ω h f x‖ ≤ 5 * C * L := by
  obtain ⟨hx0, hx1⟩ := strip_dist hx
  have h1 : wallLayer Ω h f x = wallCut Ω h x • rotGrad f x + f x • rotGrad (wallCut Ω h) x :=
    rotGrad_mul (((contDiff_wallCut Ω h).differentiable (by simp)) x)
      ((hf.differentiable (by simp)) x)
  have h2 : |f x| ≤ C * (2 * h) := (hF.stream x hx.1 (hx1.trans hhδ)).trans (by gcongr)
  have h3 : ‖rotGrad (wallCut Ω h) x‖ ≤ L / h + L / h :=
    (norm_rotGrad_le _ x).trans (add_le_add (hcut 0) (hcut 1))
  rw [h1]
  calc ‖wallCut Ω h x • rotGrad f x + f x • rotGrad (wallCut Ω h) x‖
      ≤ |wallCut Ω h x| * ‖rotGrad f x‖ + |f x| * ‖rotGrad (wallCut Ω h) x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * C + C * (2 * h) * (L / h + L / h) := by
        gcongr
        · exact abs_wallCut_le_one h x
        · exact hF.velocity x hx.1
    _ = C * 1 + 4 * C * L := by
        field_simp
        ring
    _ ≤ C * L + 4 * C * L := by gcongr
    _ = 5 * C * L := by ring

theorem abs_lap_wallCut_mul_le (hf : ContDiff ℝ ∞ f) (hF : FrameBound Ω C δ f) (hC : 1 ≤ C)
    (hL : 1 ≤ L) (hh : 0 < h) (hh1 : h ≤ 1) (hhδ : 2 * h ≤ δ) {x : Plane} (hx : x ∈ Ω.strip h)
    (hcut : (∀ i, |pd i (wallCut Ω h) x| ≤ L / h) ∧ |lap (wallCut Ω h) x| ≤ L / h ^ 2) :
    |lap (fun y => wallCut Ω h y * f y) x| ≤ 7 * C * L / h := by
  obtain ⟨hx0, hx1⟩ := strip_dist hx
  have hχ := contDiff_wallCut Ω h
  have h1 : ∀ i, pd i (pd i fun y => wallCut Ω h y * f y) x =
      wallCut Ω h x * pd i (pd i f) x + 2 * (pd i (wallCut Ω h) x * pd i f x) +
        f x * pd i (pd i (wallCut Ω h)) x := by
    intro i
    have e1 : (pd i fun y => wallCut Ω h y * f y) =
        fun y => wallCut Ω h y * pd i f y + f y * pd i (wallCut Ω h) y :=
      funext fun y => pd_mul i hχ hf y
    rw [e1, pd_add i (hχ.mul (contDiff_pd i hf)) (hf.mul (contDiff_pd i hχ)),
      pd_mul i hχ (contDiff_pd i hf), pd_mul i hf (contDiff_pd i hχ)]
    ring
  have h2 : lap (fun y => wallCut Ω h y * f y) x = wallCut Ω h x * lap f x +
      2 * (pd 0 (wallCut Ω h) x * pd 0 f x + pd 1 (wallCut Ω h) x * pd 1 f x) +
        f x * lap (wallCut Ω h) x := by
    rw [lap, h1 0, h1 1, lap, lap]
    ring
  have h3 : |f x| ≤ C * (2 * h) := (hF.stream x hx.1 (hx1.trans hhδ)).trans (by gcongr)
  have hp : ∀ i, |pd i f x| ≤ C := fun i => (abs_pd_le_norm i f x).trans (hF.velocity x hx.1)
  have e1 := abs_mul_le_of_le (abs_wallCut_le_one (Ω := Ω) h x) (hF.vorticity x hx.1)
  have e2 := abs_mul_le_of_le (abs_of_pos (two_pos : (0 : ℝ) < 2)).le ((abs_add_le _ _).trans
    (add_le_add (abs_mul_le_of_le (hcut.1 0) (hp 0)) (abs_mul_le_of_le (hcut.1 1) (hp 1))))
  have e3 := abs_mul_le_of_le h3 hcut.2
  rw [h2]
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)).trans ?_
  have hCL : C ≤ C * L / h := by
    rw [le_div_iff₀ hh]
    calc C * h ≤ C * 1 := by gcongr
      _ ≤ C * L := by gcongr
  calc 1 * C + 2 * (L / h * C + L / h * C) + C * (2 * h) * (L / h ^ 2) = C + 6 * (C * L / h) := by
        field_simp
        ring
    _ ≤ C * L / h + 6 * (C * L / h) := by gcongr
    _ = 7 * C * L / h := by ring

/-- The derivative of the cutoff along the frame velocity is bounded, uniformly in the thickness. -/
theorem abs_cutSlope_mul_normal_le (hF : FrameBound Ω C δ f) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hslope : ∀ s, |deriv (cutProfile r) s| ≤ P / r) (hr : 0 < r) (hrδ : 2 * r ≤ δ) {x : Plane}
    (hx : x ∈ Ω.strip r) :
    |cutSlope Ω r x * fderiv ℝ Ω.ρ x (rotGrad f x)| ≤ 2 * C * P := by
  obtain ⟨hx0, hx1⟩ := strip_dist hx
  have h1 : |fderiv ℝ Ω.ρ x (rotGrad f x)| ≤ C * (2 * r) :=
    (hF.normal x hx.1 (hx1.trans hrδ)).trans (by gcongr)
  refine (abs_mul_le_of_le (hslope _) h1).trans (le_of_eq ?_)
  field_simp

/-- The transport of the kinetic energy near the wall by the frame velocity is of the size of the
layer. -/
theorem abs_integral_transport_le (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ z, Ω.ρ z = 0 → f z = 0) (hF : FrameBound Ω C δ f) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hslope : ∀ s, |deriv (cutProfile r) s| ≤ P / r) (hr : 0 < r) (hrδ : 2 * r ≤ δ)
    (hM : ∀ x ∈ Ω.strip r, ‖rotGrad φ x‖ ≤ M) :
    |∫ x in Ω.carrier, wallCut Ω r x * ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫| ≤
      M ^ 2 * C * P * volume.real (Ω.strip r) := by
  have hu := contDiff_rotGrad hφ
  have hκ := contDiff_wallCut Ω r
  have hB : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2 :=
    contDiff_const.mul (hu.norm_sq ℝ)
  have hkb := (contDiff_rotGrad hf).continuous
  have k1 : Continuous fun x => wallCut Ω r x *
      ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫ :=
    hκ.continuous.mul (((hu.continuous_fderiv (by simp)).clm_apply hkb).inner hu.continuous)
  have k2 : Continuous fun x => (1 / 2 : ℝ) * ‖rotGrad φ x‖ ^ 2 *
      (cutSlope Ω r x * fderiv ℝ Ω.ρ x (rotGrad f x)) :=
    hB.continuous.mul ((contDiff_cutSlope Ω r).continuous.mul
      ((Ω.smooth.continuous_fderiv (by simp)).clm_apply hkb))
  have h1 : ∀ x, fderiv ℝ (fun z => wallCut Ω r z * ((1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2)) x
      (rotGrad f x) = wallCut Ω r x * ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫ +
        (1 / 2 : ℝ) * ‖rotGrad φ x‖ ^ 2 *
          (cutSlope Ω r x * fderiv ℝ Ω.ρ x (rotGrad f x)) := by
    intro x
    have e1 := fderiv_mul ((hκ.differentiable (by simp)) x) ((hB.differentiable (by simp)) x)
    rw [show (fun z => wallCut Ω r z * ((1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2)) =
      wallCut Ω r * fun z => (1 / 2 : ℝ) * ‖rotGrad φ z‖ ^ 2 from rfl, e1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_half_norm_sq hu, fderiv_wallCut_apply, real_inner_comm]
  have h2 := integral_fderiv_rotGrad_carrier Ω hf hf0 (hκ.mul hB)
  simp_rw [h1] at h2
  rw [integral_carrier_add Ω k1 k2] at h2
  have h3 : |∫ x in Ω.carrier, (1 / 2 : ℝ) * ‖rotGrad φ x‖ ^ 2 *
      (cutSlope Ω r x * fderiv ℝ Ω.ρ x (rotGrad f x))| ≤
        M ^ 2 * C * P * volume.real (Ω.strip r) := by
    refine abs_integral_carrier_le Ω (fun x hx hxS => ?_) fun x hx => ?_
    · rw [(cutSlope_eventuallyEq_zero hr (lt_of_notMem_strip hx hxS)).eq_of_nhds]
      ring
    · have e1 : |(1 / 2 : ℝ) * ‖rotGrad φ x‖ ^ 2| ≤ 1 / 2 * M ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        gcongr
        exact hM x hx
      refine (abs_mul_le_of_le e1 (abs_cutSlope_mul_normal_le hF hC hP hslope hr hrδ hx)).trans
        (le_of_eq ?_)
      ring
  rwa [eq_neg_of_add_eq_zero_left h2, abs_neg]

/-- The pairing of the vorticity with the frame velocity in the layer is of the size of the layer.
This uses the tangency of the frame velocity and one integration by parts. -/
theorem abs_integral_vorticity_frame_le (hφ : IsNoSlipStream Ω φ) (hf : ContDiff ℝ ∞ f)
    (hF : FrameBound Ω C δ f) (hC : 1 ≤ C) (hP : 1 ≤ P)
    (hslope : ∀ s, |deriv (cutProfile h) s| ≤ P / h ∧
      |deriv (deriv (cutProfile h)) s| ≤ P / h ^ 2) (hh : 0 < h) (hhδ : 2 * h ≤ δ)
    (hM : ∀ x ∈ Ω.strip h, ‖rotGrad φ x‖ ≤ M) :
    |∫ x in Ω.carrier, lap φ x * fderiv ℝ f x (wallLayer Ω h f x)| ≤
      16 * C ^ 3 * P * M * volume.real (Ω.strip h) := by
  let k : Plane → ℝ := fun x => fderiv ℝ Ω.ρ x (rotGrad f x)
  let g : Plane → ℝ := fun x => f x * k x * cutSlope Ω h x
  have hk : ContDiff ℝ ∞ k :=
    (Ω.smooth.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_rotGrad hf)
  have hfk : ContDiff ℝ ∞ fun x => f x * k x := hf.mul hk
  have hτ := contDiff_cutSlope Ω h
  have hg : ContDiff ℝ ∞ g := hfk.mul hτ
  have h1 : ∀ x, lap φ x * fderiv ℝ f x (wallLayer Ω h f x) = -(g x * lap φ x) := by
    intro x
    have e1 : wallLayer Ω h f x = wallCut Ω h x • rotGrad f x + f x • rotGrad (wallCut Ω h) x :=
      rotGrad_mul (((contDiff_wallCut Ω h).differentiable (by simp)) x)
        ((hf.differentiable (by simp)) x)
    have e2 : k x = -pd 1 f x * pd 0 Ω.ρ x + pd 0 f x * pd 1 Ω.ρ x := by
      simp only [k]
      rw [fderiv_apply_eq, rotGrad_apply_zero, rotGrad_apply_one]
    rw [e1, map_add, map_smul, map_smul, fderiv_apply_eq, fderiv_apply_eq f x (rotGrad _ x)]
    simp only [rotGrad_apply_zero, rotGrad_apply_one, pd_wallCut, smul_eq_mul, g, e2]
    ring
  have h2 := integral_grad_mul_grad Ω hg hφ
  simp_rw [h1]
  rw [integral_neg, ← h2]
  refine abs_integral_carrier_le Ω (fun x hx hxS => ?_) fun x hx => ?_
  · have e1 : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [cutSlope_eventuallyEq_zero hh (lt_of_notMem_strip hx hxS)] with y hy
      simp only [g, hy, mul_zero]
    rw [pd_eq_zero_of_eventuallyEq 0 e1, pd_eq_zero_of_eventuallyEq 1 e1]
    ring
  · obtain ⟨hx0, hx1⟩ := strip_dist hx
    have hC0 : 0 < C := by linarith
    have b1 : |f x| ≤ C * (2 * h) := (hF.stream x hx.1 (hx1.trans hhδ)).trans (by gcongr)
    have b2 : |k x| ≤ C * (2 * h) := (hF.normal x hx.1 (hx1.trans hhδ)).trans (by gcongr)
    have b3 : ∀ i, |pd i f x| ≤ C := fun i => (abs_pd_le_norm i f x).trans (hF.velocity x hx.1)
    have b4 : ∀ i, |pd i k x| ≤ C := fun i => hF.normal_deriv x hx.1 i
    have b5 : ∀ i, |pd i (cutSlope Ω h) x| ≤ P / h ^ 2 * C := by
      intro i
      have e1 : pd i (cutSlope Ω h) x = deriv (deriv (cutProfile h)) (Ω.ρ x) * pd i Ω.ρ x :=
        pd_comp i (contDiff_deriv_cutProfile h) Ω.smooth x
      rw [e1]
      exact abs_mul_le_of_le (hslope _).2 (hF.rho x hx.1 i)
    have b6 : ∀ i, |pd i g x| ≤ 8 * C ^ 3 * P := by
      intro i
      have e1 : pd i g x = f x * k x * pd i (cutSlope Ω h) x +
          cutSlope Ω h x * (f x * pd i k x + k x * pd i f x) := by
        simp only [g]
        rw [pd_mul i hfk hτ, pd_mul i hf hk]
      rw [e1]
      refine ((abs_add_le _ _).trans (add_le_add
        (abs_mul_le_of_le (abs_mul_le_of_le b1 b2) (b5 i))
        (abs_mul_le_of_le (hslope (Ω.ρ x)).1 ((abs_add_le _ _).trans (add_le_add
          (abs_mul_le_of_le b1 (b4 i)) (abs_mul_le_of_le b2 (b3 i))))))).trans ?_
      have hC2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
      calc C * (2 * h) * (C * (2 * h)) * (P / h ^ 2 * C) +
            P / h * (C * (2 * h) * C + C * (2 * h) * C) = 4 * C ^ 3 * P + 4 * C ^ 2 * P := by
            field_simp
            ring
        _ ≤ 4 * C ^ 3 * P + 4 * C ^ 3 * P := by gcongr
        _ = 8 * C ^ 3 * P := by ring
    have b7 : ∀ i, |pd i φ x| ≤ M := fun i => (abs_pd_le_norm i φ x).trans (hM x hx)
    refine ((abs_add_le _ _).trans (add_le_add (abs_mul_le_of_le (b6 0) (b7 0))
      (abs_mul_le_of_le (b6 1) (b7 1)))).trans (le_of_eq ?_)
    ring

end Bounds

theorem layerWeight_eq_zero {h : ℝ} (hh : 0 < h) (a : ℝ) (g : Plane → ℝ) {x : Plane}
    (hx : x ∈ Ω.carrier) (hxS : x ∉ Ω.strip h) : layerWeight Ω h a g x = 0 := by
  rw [layerWeight, (wallCut_eventuallyEq_zero Ω hh (lt_of_notMem_strip hx hxS)).eq_of_nhds,
    zero_mul]

theorem abs_sum_seven_le (a b c d e f g : ℝ) :
    |-a - b - c + d - e - f - g| ≤ |a| + |b| + |c| + |d| + |e| + |f| + |g| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b, le_abs_self b, neg_abs_le c,
    le_abs_self c, neg_abs_le d, le_abs_self d, neg_abs_le e, le_abs_self e, neg_abs_le f,
    le_abs_self f, neg_abs_le g, le_abs_self g]

/-- **One scale, in a moving frame.** With `h = (A s)² ν`, the dissipation in the layer equals the
flux of momentum through it, tested against the frame velocity, up to the rate of change of the
kinetic energy near the wall and errors that are small when `h` is small, `s` is large, `lam` is
large, the vorticity between `s ν` and `h` carries little dissipation, and the velocity seen from the
frame changes little there. -/
theorem exists_frame_step (Ω : SmoothDomain) {C δ M : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hM0 : 0 ≤ M) :
    ∃ A D h₀ : ℝ, 9 ≤ A ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ s, 1 ≤ s → ∀ ν, 0 < ν →
      (A * s) ^ 2 * ν ≤ h₀ → ∀ φ q f, IsNoSlipStream Ω φ → ContDiff ℝ ∞ q → ContDiff ℝ ∞ f →
        (∀ z, Ω.ρ z = 0 → f z = 0) → FrameBound Ω C δ f →
          (∀ x ∈ Ω.strip ((A * s) ^ 2 * ν), ‖rotGrad φ x‖ ≤ M) →
            (∀ x ∈ Ω.strip (s * ν), layerWeight Ω ((A * s) ^ 2 * ν) (A * s * ν)
              (fun y => φ y - f y) x = 1) ∧
            ∀ lam, 0 < lam →
              |ν * (∫ x in Ω.carrier, layerWeight Ω ((A * s) ^ 2 * ν) (A * s * ν)
                  (fun y => φ y - f y) x * lap (fun y => φ y - f y) x ^ 2) -
                wallFlux Ω ((A * s) ^ 2 * ν) f (rotGrad φ) +
                ∫ x in Ω.carrier, wallCut Ω (s * ν) x * ⟪acceleration ν φ q x, rotGrad φ x⟫| ≤
              D * ((A * s) ^ 2 * ν) + D / lam +
                D * lam * (ν * ∫ x in Ω.strip ((A * s) ^ 2 * ν) \ Ω.strip (s * ν),
                  lap (fun y => φ y - f y) x ^ 2) +
                D / s * (1 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) +
                D * ∫ x in Ω.strip ((A * s) ^ 2 * ν) \ Ω.strip (s * ν / 2),
                  ‖frameResidual ν φ q f x‖ := by
  obtain ⟨C₁, δ₁, hC₁, hδ₁, hstream⟩ := exists_stream_bound Ω
  obtain ⟨L, hL, hcut⟩ := exists_bound_wallCut Ω
  obtain ⟨B, hB, htr⟩ := exists_trunc_bounds
  obtain ⟨V, h₁, hV, hh₁, hvol⟩ := Ω.exists_strip_volume
  obtain ⟨P, hP, hslope⟩ := exists_bound_cutProfile
  have hC0 : 0 < C := by linarith
  have hL0 : 0 < L := by linarith
  have hB0 : 0 < B := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = M + C := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = 9 + 3 * (C₁ * M + C) := ⟨_, rfl⟩
  have hCM : 0 < C₁ * M + C := by positivity
  have hA9 : 9 ≤ A := by linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 9 * B * L * N + 5 * C * L := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZ]
    positivity
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 9 * B * L * N ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by
    rw [hQ]
    positivity
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
    have h2 : 1 ≤ B * L * N ^ 2 := one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hN1)
    calc (1 : ℝ) ≤ 9 * 1 := by norm_num
      _ ≤ 9 * (B * L * N ^ 2) := by gcongr
      _ = Q := by
          rw [hQ]
          ring
  obtain ⟨W, hW⟩ : ∃ W, W = M ^ 2 * C * P + (C * N + C) * Z + 16 * C ^ 3 * P * M +
    C * (2 * N * (5 * C * L)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by
    rw [hW]
    positivity
  obtain ⟨D, hD⟩ : ∃ D, D = Z + W * V + Q * (1 + V) + 7 * C * L * (1 + V) := ⟨_, rfl⟩
  have pWV : 0 ≤ W * V := by positivity
  have pQV : 0 ≤ Q * V := by positivity
  have pCL : 0 ≤ 7 * C * L * (1 + V) := by positivity
  have hD1 : Q * (1 + V) ≤ D := by linarith
  have hD2 : W * V ≤ D := by linarith [mul_nonneg hQ0.le (by linarith : 0 ≤ 1 + V)]
  have hD3 : 7 * C * L * (1 + V) ≤ D := by linarith [mul_nonneg hQ0.le (by linarith : 0 ≤ 1 + V)]
  have hD4 : Z ≤ D := by linarith [mul_nonneg hQ0.le (by linarith : 0 ≤ 1 + V)]
  have hD0 : 1 ≤ D := by linarith
  refine ⟨A, D, min 1 (min (δ₁ / 2) (min (δ / 2) h₁)), hA9, hD0,
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) hh₁)), min_le_left _ _,
    fun s hs ν hν hle φ q f hφ hq hf hf0 hF hbd => ?_⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = A * s := ⟨_, rfl⟩
  rw [← hσ] at hle hbd ⊢
  have hσ9 : 9 * s ≤ σ := by
    rw [hσ]
    gcongr
  have hσs : s ≤ σ := by linarith
  have hσ1 : 1 ≤ σ := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσσ : σ ≤ σ ^ 2 := le_self_pow₀ hσ1 (by norm_num)
  have hh : 0 < σ ^ 2 * ν := by positivity
  have ha : 0 < σ * ν := by positivity
  have hr : 0 < s * ν := by positivity
  have hh1 : σ ^ 2 * ν ≤ 1 := hle.trans (min_le_left _ _)
  have hh2 : 2 * (σ ^ 2 * ν) ≤ δ₁ := by
    have := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hh3 : 2 * (σ ^ 2 * ν) ≤ δ := by
    have := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hh4 : σ ^ 2 * ν ≤ h₁ :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsh : s * ν ≤ σ ^ 2 * ν := by
    have : s ≤ σ ^ 2 := hσs.trans hσσ
    gcongr
  have hsσ : 2 * (s * ν) < σ ^ 2 * ν := by
    have : 2 * s < σ ^ 2 := by linarith
    calc 2 * (s * ν) = 2 * s * ν := by ring
      _ < σ ^ 2 * ν := by gcongr
  have hν1 : ν ≤ 1 := by
    have h1 : 1 ≤ σ ^ 2 := one_le_pow₀ hσ1
    calc ν = 1 * ν := (one_mul _).symm
      _ ≤ σ ^ 2 * ν := by gcongr
      _ ≤ 1 := hh1
  have hsub : Ω.strip (s * ν) ⊆ Ω.strip (σ ^ 2 * ν) := strip_mono Ω hsh
  have hvolh : volume.real (Ω.strip (σ ^ 2 * ν)) ≤ V * (σ ^ 2 * ν) := hvol _ hh hh4
  have hvolr : volume.real (Ω.strip (s * ν)) ≤ V * (σ ^ 2 * ν) :=
    (measureReal_mono hsub (volume_strip_ne_top Ω _)).trans hvolh
  have hcuth := fun x (hx : x ∈ Ω.strip (σ ^ 2 * ν)) => hcut _ hh hh1 x hx.1
  -- the relative velocity
  have hg : ContDiff ℝ ∞ fun y => φ y - f y := hφ.smooth.sub hf
  have hgN : ∀ x ∈ Ω.strip (σ ^ 2 * ν), ‖rotGrad (fun y => φ y - f y) x‖ ≤ N := fun x hx => by
    rw [rotGrad_sub hφ.smooth hf, hN]
    exact (norm_sub_le _ _).trans (add_le_add (hbd x hx) (hF.velocity x hx.1))
  have hga : ∀ x ∈ Ω.strip (s * ν), |φ x - f x| < σ * ν := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := strip_dist hx
    have hx2 := (strip_dist (hsub hx)).2
    have h1 := hstream φ hφ M hM0 (2 * (σ ^ 2 * ν)) hh2 (fun y hy hy' => hbd y ⟨hy, hy'⟩) x hx.1 hx2
    have h2 := hF.stream x hx.1 (hx2.trans hh3)
    calc |φ x - f x| ≤ |φ x| + |f x| := abs_sub_le_add _ _
      _ ≤ C₁ * M * (-(Ω.ρ x)) + C * (-(Ω.ρ x)) := add_le_add h1 h2
      _ = (C₁ * M + C) * (-(Ω.ρ x)) := by ring
      _ ≤ (C₁ * M + C) * (2 * (s * ν)) := by gcongr
      _ = 2 * (C₁ * M + C) * (s * ν) := by ring
      _ < A * (s * ν) := by
          gcongr
          linarith
      _ = σ * ν := by
          rw [hσ]
          ring
  refine ⟨fun x hx => ?_, fun lam hlam => ?_⟩
  · rw [layerWeight, (wallCut_eventuallyEq_one Ω hh (hx.2.trans_lt hsσ)).eq_of_nhds,
      deriv_trunc_eq_one ha (hga x hx).le, one_mul]
  -- the test field
  have hnear : ∀ x ∈ Ω.carrier, wallCut Ω (s * ν) x ≠ 0 →
      rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x = rotGrad φ x := by
    intro x hx hw
    have hxr : x ∈ Ω.strip (s * ν) := by
      by_contra hcon
      exact hw (wallCut_eventuallyEq_zero Ω hr (lt_of_notMem_strip hx hcon)).eq_of_nhds
    exact rotGrad_frameTest_eq hh ha hsσ hφ.smooth hf hxr (hga x hxr)
  have hΘ0 : ∀ x ∈ Ω.carrier, x ∉ Ω.strip (σ ^ 2 * ν) →
      rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x = 0 := by
    intro x hx hxS
    rw [rotGrad_frameTest _ _ hφ.smooth hf, rotGrad_testStream_eq_zero hh hx hxS,
      wallLayer_eq_zero hh hx hxS, add_zero]
  have hvb : ∀ x ∈ Ω.strip (σ ^ 2 * ν), ‖wallLayer Ω (σ ^ 2 * ν) f x‖ ≤ 5 * C * L := fun x hx =>
    norm_wallLayer_le hf hF hC hL hh hh3 hx (hcuth x hx).1
  have hΘb : ∀ x ∈ Ω.strip (σ ^ 2 * ν),
      ‖rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x‖ ≤ Z := by
    intro x hx
    rw [rotGrad_frameTest _ _ hφ.smooth hf, hZ]
    exact (norm_add_le _ _).trans (add_le_add (norm_rotGrad_testStream_le hB hL hN1 hν hσ1 hg
      (fun r => (htr _ ha r).1) (hgN x hx) (hcuth x hx).1) (hvb x hx))
  have hwg : Continuous (lap fun y => φ y - f y) := (contDiff_lap hg).continuous
  rw [frame_identity hφ hq hf hf0 ν (s * ν) ha hnear]
  -- the seven error terms
  have t1 : |∫ x in Ω.carrier, (1 - wallCut Ω (s * ν) x) *
      ⟪frameResidual ν φ q f x, rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x⟫| ≤
        Z * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν / 2), ‖frameResidual ν φ q f x‖ := by
    have hm : MeasurableSet (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν / 2)) :=
      (Ω.measurableSet_strip _).diff (Ω.measurableSet_strip _)
    have hi : IntegrableOn (fun x => Z * ‖frameResidual ν φ q f x‖)
        (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν / 2)) volume :=
      ((integrableOn_strip Ω (continuous_frameResidual ν hφ.smooth hq hf).norm _).mono_set
        sdiff_subset).const_mul _
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.measurableSet_carrier
      (fun x (hx : x ∈ Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν / 2)) => hx.1.1) fun x hx => ?_,
      ← Real.norm_eq_abs, ← integral_const_mul]
    · refine norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem hm fun x hx => ?_)
      have h1 : |1 - wallCut Ω (s * ν) x| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (wallCut_le_one Ω _ x))]
        linarith [wallCut_nonneg Ω (s * ν) x]
      have h2 : |⟪frameResidual ν φ q f x,
          rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x⟫| ≤ ‖frameResidual ν φ q f x‖ * Z :=
        (abs_real_inner_le_norm _ _).trans (by gcongr; exact hΘb x hx.1)
      rw [Real.norm_eq_abs]
      refine (abs_mul_le_of_le h1 h2).trans (le_of_eq ?_)
      ring
    · by_cases hxS : x ∈ Ω.strip (σ ^ 2 * ν)
      · have hxr : x ∈ Ω.strip (s * ν / 2) := by
          by_contra hcon
          exact hx.2 ⟨hxS, hcon⟩
        have h1 : cutoff Ω (s * ν) x = 0 := cutoff_eq_zero Ω hr (by linarith [hxr.2])
        rw [wallCut, h1]
        ring
      · rw [hΘ0 x hx.1 hxS, inner_zero_right, mul_zero]
  have t2 : |∫ x in Ω.carrier, wallCut Ω (s * ν) x *
      ⟪fderiv ℝ (rotGrad φ) x (rotGrad f x), rotGrad φ x⟫| ≤
        M ^ 2 * C * P * (V * (σ ^ 2 * ν)) := by
    refine (abs_integral_transport_le hφ.smooth hf hf0 hF hC hP (fun r => (hslope _ hr r).1) hr
      (by linarith) fun x hx => hbd x (hsub hx)).trans ?_
    gcongr
  have t3 : |∫ x in Ω.carrier, ⟪fderiv ℝ (rotGrad f) x (rotGrad (fun y => φ y - f y) x) -
      ν • rotGrad (lap f) x, rotGrad (frameTest Ω (σ ^ 2 * ν) (σ * ν) φ f) x⟫| ≤
        (C * N + C) * Z * (V * (σ ^ 2 * ν)) := by
    refine (abs_integral_carrier_le Ω (h := σ ^ 2 * ν) (D := (C * N + C) * Z)
      (fun x hx hxS => by rw [hΘ0 x hx hxS, inner_zero_right]) fun x hx => ?_).trans (by gcongr)
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact ((fderiv ℝ (rotGrad f) x).le_opNorm _).trans (by
          gcongr
          · exact hF.gradient x hx.1
          · exact hgN x hx)
      · rw [norm_smul, Real.norm_of_nonneg hν.le]
        calc ν * ‖rotGrad (lap f) x‖ ≤ 1 * C := by
              gcongr
              exact hF.viscous x hx.1
          _ = C := one_mul _
    · exact hΘb x hx
  have t4 : |∫ x in Ω.carrier, lap (fun y => φ y - f y) x *
      layerError Ω ν (σ ^ 2 * ν) (σ * ν) (fun y => φ y - f y) x| ≤
        Q * lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
          lap (fun y => φ y - f y) x ^ 2) + Q * V / lam := by
    have hm : MeasurableSet (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) :=
      (Ω.measurableSet_strip _).diff (Ω.measurableSet_strip _)
    have hv2 : volume.real (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) ≤ V * (σ ^ 2 * ν) :=
      (measureReal_mono sdiff_subset (volume_strip_ne_top Ω _)).trans hvolh
    refine (abs_integral_mul_le Ω hm (fun x hx => hx.1.1) hwg (A := Q / σ) (κ := lam * ν * σ)
      (by positivity)
      (fun x hx hxS => layerError_eq_zero hh ha hsσ hx (hga x) hxS) fun x hx => ?_).trans ?_
    · rw [hQ]
      exact abs_layerError_le hB hL hN1 hν hσ1 (htr _ ha) (hgN x hx.1) (hcuth x hx.1)
    · calc Q / σ * (lam * ν * σ * (∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
              lap (fun y => φ y - f y) x ^ 2) +
              volume.real (Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν)) / (4 * (lam * ν * σ)))
          ≤ Q / σ * (lam * ν * σ * (∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
              lap (fun y => φ y - f y) x ^ 2) + V * (σ ^ 2 * ν) / (4 * (lam * ν * σ))) := by gcongr
        _ = Q * lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
              lap (fun y => φ y - f y) x ^ 2) + Q * V / lam / 4 := by
            field_simp
        _ ≤ _ := add_le_add le_rfl (div_le_self (by positivity) (by norm_num))
  have t5 : |∫ x in Ω.carrier, lap φ x * fderiv ℝ f x (wallLayer Ω (σ ^ 2 * ν) f x)| ≤
      16 * C ^ 3 * P * M * (V * (σ ^ 2 * ν)) := by
    refine (abs_integral_vorticity_frame_le hφ hf hF hC hP (hslope _ hh) hh hh3 hbd).trans ?_
    gcongr
  have t6 : |∫ x in Ω.carrier, lap f x *
      fderiv ℝ (fun y => φ y - f y) x (wallLayer Ω (σ ^ 2 * ν) f x)| ≤
        C * (2 * N * (5 * C * L)) * (V * (σ ^ 2 * ν)) := by
    refine (abs_integral_carrier_le Ω (h := σ ^ 2 * ν) (D := C * (2 * N * (5 * C * L)))
      (fun x hx hxS => by rw [wallLayer_eq_zero hh hx hxS, map_zero, mul_zero])
      fun x hx => ?_).trans (by gcongr)
    refine abs_mul_le_of_le (hF.vorticity x hx.1) ((abs_fderiv_apply_le _ _ _).trans ?_)
    gcongr
    · exact hgN x hx
    · exact hvb x hx
  have t7 : |∫ x in Ω.carrier, lap (fun y => φ y - f y) x *
      (ν * lap (fun y => wallCut Ω (σ ^ 2 * ν) y * f y) x)| ≤
        7 * C * L * (1 + V) / s * (1 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) := by
    have hI : ∫ x in Ω.strip (σ ^ 2 * ν), lap (fun y => φ y - f y) x ^ 2 ≤
        ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2 :=
      setIntegral_mono_set (integrable_carrier_of_continuous Ω (hwg.pow 2))
        (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x hx => hx.1)
    have hI0 : 0 ≤ ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    refine (abs_integral_mul_le Ω (Ω.measurableSet_strip (σ ^ 2 * ν)) (fun x hx => hx.1) hwg
      (A := 7 * C * L / σ ^ 2) (κ := ν * σ) (by positivity)
      (fun x hx hxS => by rw [lap_wallCut_mul_eq_zero hh hx hxS, mul_zero]) fun x hx => ?_).trans ?_
    · refine (abs_mul_le_of_le (abs_of_pos hν).le
        (abs_lap_wallCut_mul_le hf hF hC hL hh hh1 hh3 hx (hcuth x hx))).trans (le_of_eq ?_)
      field_simp
    · calc 7 * C * L / σ ^ 2 * (ν * σ * (∫ x in Ω.strip (σ ^ 2 * ν),
              lap (fun y => φ y - f y) x ^ 2) + volume.real (Ω.strip (σ ^ 2 * ν)) / (4 * (ν * σ)))
          ≤ 7 * C * L / σ ^ 2 * (ν * σ * (∫ x in Ω.carrier,
              lap (fun y => φ y - f y) x ^ 2) + V * (σ ^ 2 * ν) / (4 * (ν * σ))) := by gcongr
        _ = 7 * C * L / σ * (V / 4 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) := by
            field_simp
            ring
        _ ≤ 7 * C * L / s * ((1 + V) * (1 + ν * ∫ x in Ω.carrier,
              lap (fun y => φ y - f y) x ^ 2)) := by
            have h1 : 0 ≤ V * (ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) := by positivity
            gcongr
            linarith
        _ = _ := by ring
  -- conclusion
  refine (abs_sum_seven_le _ _ _ _ _ _ _).trans ?_
  have hR0 : 0 ≤ ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν / 2), ‖frameResidual ν φ q f x‖ :=
    integral_nonneg fun x => norm_nonneg _
  have hS0 : 0 ≤ ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
      lap (fun y => φ y - f y) x ^ 2 := mul_nonneg hν.le (integral_nonneg fun x => sq_nonneg _)
  have hE0 : 0 ≤ 1 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2 := by
    have : 0 ≤ ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    positivity
  have f1 := mul_le_mul_of_nonneg_right hD4 hR0
  have f2 := mul_le_mul_of_nonneg_right hD2 hh.le
  have f3 : Q * lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
      lap (fun y => φ y - f y) x ^ 2) ≤ D * lam * (ν * ∫ x in Ω.strip (σ ^ 2 * ν) \ Ω.strip (s * ν),
        lap (fun y => φ y - f y) x ^ 2) := by
    gcongr
    linarith
  have f4 : Q * V / lam ≤ D / lam := by
    gcongr
    linarith
  have f5 : 7 * C * L * (1 + V) / s *
      (1 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) ≤
        D / s * (1 + ν * ∫ x in Ω.carrier, lap (fun y => φ y - f y) x ^ 2) := by gcongr
  have f6 : M ^ 2 * C * P * (V * (σ ^ 2 * ν)) + (C * N + C) * Z * (V * (σ ^ 2 * ν)) +
      16 * C ^ 3 * P * M * (V * (σ ^ 2 * ν)) + C * (2 * N * (5 * C * L)) * (V * (σ ^ 2 * ν)) =
        W * V * (σ ^ 2 * ν) := by
    rw [hW]
    ring
  linarith

end TruthMines.NoSlipInviscidLimit
