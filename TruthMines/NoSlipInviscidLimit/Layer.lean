module

public import TruthMines.NoSlipInviscidLimit.Cutoff
public import TruthMines.NoSlipInviscidLimit.Domain
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounds for the wall layer velocity

For stream functions that vanish on the boundary, the wall layer velocity at scale `h` is bounded,
lives on a set of area `O(h)`, and the remaining interior field has squared gradient norm `O(1/h)`.
The interior field is an admissible test field.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable (Ω : SmoothDomain)

/-- The part of the velocity with stream function `f` outside the wall layer. -/
def innerField (h : ℝ) (f : Plane → ℝ) : Plane → Plane := rotGrad (fun x => cutoff Ω h x * f x)

theorem contDiff_innerField (h : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (innerField Ω h f) :=
  contDiff_rotGrad ((contDiff_cutoff Ω h).mul hf)

theorem contDiff_wallLayer (h : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (wallLayer Ω h f) :=
  contDiff_rotGrad ((contDiff_const.sub (contDiff_cutoff Ω h)).mul hf)

theorem innerField_add_wallLayer (h : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    innerField Ω h f x + wallLayer Ω h f x = rotGrad f x := by
  have hd1 : Differentiable ℝ fun y => cutoff Ω h y * f y :=
    ((contDiff_cutoff Ω h).mul hf).differentiable (by simp)
  have hd2 : Differentiable ℝ fun y => (1 - cutoff Ω h y) * f y :=
    ((contDiff_const.sub (contDiff_cutoff Ω h)).mul hf).differentiable (by simp)
  rw [innerField, wallLayer, ← rotGrad_add (hd1 x) (hd2 x)]
  congr 1
  funext y
  ring

theorem innerField_eq (h : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    innerField Ω h f x = rotGrad f x - wallLayer Ω h f x :=
  eq_sub_of_add_eq (innerField_add_wallLayer Ω h hf x)

theorem fderiv_innerField_eq (h : ℝ) {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    fderiv ℝ (innerField Ω h f) x = fderiv ℝ (rotGrad f) x - fderiv ℝ (wallLayer Ω h f) x := by
  rw [show innerField Ω h f = rotGrad f - wallLayer Ω h f from
    funext fun y => innerField_eq Ω h hf y]
  exact fderiv_sub ((contDiff_rotGrad hf).differentiable (by simp) x)
    ((contDiff_wallLayer Ω h hf).differentiable (by simp) x)

/-- The region that supports the inner field. -/
def core (h : ℝ) : Set Plane := {x | h ≤ -(Ω.ρ x)}

theorem core_subset {h : ℝ} (hh : 0 < h) : core Ω h ⊆ Ω.carrier := by
  intro x hx
  have hx' : h ≤ -(Ω.ρ x) := hx
  have : Ω.ρ x < 0 := by linarith
  exact this

theorem isCompact_core {h : ℝ} (hh : 0 < h) : IsCompact (core Ω h) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const Ω.smooth.continuous.neg)
    (Ω.isBounded_carrier.subset (core_subset Ω hh))

theorem cutoff_mul_eq_zero {h : ℝ} (hh : 0 < h) (f : Plane → ℝ) {x : Plane} (hx : x ∉ core Ω h) :
    cutoff Ω h x * f x = 0 := by
  have hx' : -(Ω.ρ x) < h := not_le.mp hx
  rw [cutoff_eq_zero Ω hh hx'.le, zero_mul]

theorem hasCompactSupport_cutoff_mul {h : ℝ} (hh : 0 < h) (f : Plane → ℝ) :
    HasCompactSupport fun x => cutoff Ω h x * f x :=
  HasCompactSupport.intro (isCompact_core Ω hh) fun _ hx => cutoff_mul_eq_zero Ω hh f hx

theorem innerField_eq_zero {h : ℝ} (hh : 0 < h) (f : Plane → ℝ) {x : Plane} (hx : x ∉ core Ω h) :
    innerField Ω h f x = 0 := by
  have hev : (fun y => cutoff Ω h y * f y) =ᶠ[𝓝 x] fun _ => 0 := by
    have : (core Ω h)ᶜ ∈ 𝓝 x := (isCompact_core Ω hh).isClosed.isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy using cutoff_mul_eq_zero Ω hh f hy
  rw [innerField, rotGrad_eq, hev.fderiv_eq]
  simp

/-- The inner field is an admissible test field. -/
theorem isTestField_innerField {h : ℝ} (hh : 0 < h) {ψ : ℝ → Plane → ℝ}
    (hψ : ContDiff ℝ ∞ fun z : ℝ × Plane => ψ z.1 z.2) :
    IsTestField Ω fun t => innerField Ω h (ψ t) where
  smooth := contDiff_rotGrad_param (ψ := fun t x => cutoff Ω h x * ψ t x)
    (((contDiff_cutoff Ω h).comp contDiff_snd).mul hψ)
  support := ⟨core Ω h, isCompact_core Ω hh, core_subset Ω hh,
    fun t _ hx => innerField_eq_zero Ω hh (ψ t) hx⟩
  solenoidal := fun t x =>
    divergence_rotGrad ((contDiff_cutoff Ω h).mul (contDiff_slice hψ t)) x

/-- The time derivative of the wall layer velocity is the wall layer velocity of the time
derivative of the stream function. -/
theorem hasDerivAt_wallLayer (h : ℝ) {ψ : ℝ → Plane → ℝ}
    (hψ : ContDiff ℝ ∞ fun z : ℝ × Plane => ψ z.1 z.2) (t : ℝ) (x : Plane) :
    HasDerivAt (fun s => wallLayer Ω h (ψ s) x)
      (wallLayer Ω h (fun y => deriv (fun s => ψ s y) t) x) t := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × Plane => (1 - cutoff Ω h z.2) * ψ z.1 z.2 :=
    (contDiff_const.sub ((contDiff_cutoff Ω h).comp contDiff_snd)).mul hψ
  have h2 := hasDerivAt_rotGrad_param (f := fun s y => (1 - cutoff Ω h y) * ψ s y) h1 t x
  have h3 : (fun y => deriv (fun s => (1 - cutoff Ω h y) * ψ s y) t) =
      fun y => (1 - cutoff Ω h y) * deriv (fun s => ψ s y) t := by
    funext y
    exact deriv_const_mul _ (((contDiff_time hψ y).differentiable (by simp)) t)
  rw [h3] at h2
  exact h2

/-- Uniform bounds, on a compact set and for `t ∈ [0, T]`, for the derivatives of order at most two
of a smooth time-dependent function. -/
theorem exists_bound_param {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (T : ℝ) {K : Set Plane} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ K, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C := by
  have h1 := contDiff_fderiv_param hf
  have h2 := contDiff_fderiv_param (f := fun t x => fderiv ℝ (f t) x) h1
  have hc : IsCompact (Icc 0 T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C₀, hC₀⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hc.exists_bound_of_continuousOn h1.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := hc.exists_bound_of_continuousOn h2.continuous.continuousOn
  refine ⟨max 1 (max C₀ (max C₁ C₂)), le_max_left _ _, fun t ht x hx i hi => ?_⟩
  have hmem : (t, x) ∈ Icc 0 T ×ˢ K := ⟨ht, hx⟩
  interval_cases i
  · rw [norm_iteratedFDeriv_zero]
    exact (hC₀ _ hmem).trans (by simp)
  · rw [norm_iteratedFDeriv_one]
    exact (hC₁ _ hmem).trans (by simp)
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact (hC₂ _ hmem).trans (by simp)

/-- A smooth family that vanishes on the boundary is bounded by a multiple of `-ρ` near it. -/
theorem exists_bound_of_vanishing {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) (T : ℝ) :
    ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ ∀ t ∈ Icc 0 T, (∀ z, Ω.ρ z = 0 → f t z = 0) →
      ∀ x ∈ Ω.carrier, -(Ω.ρ x) ≤ δ → |f t x| ≤ C * (-(Ω.ρ x)) := by
  obtain ⟨C₁, δ, hC₁, hδ, hnear⟩ := Ω.exists_near_zero
  obtain ⟨R, hR, hball⟩ := Ω.exists_radius
  obtain ⟨L, hL1, hL⟩ := exists_bound_param hf T
    (isCompact_closedBall (0 : Plane) (R + C₁ * δ))
  refine ⟨max 1 (L * C₁), δ, le_max_left _ _, hδ, fun t ht hzero x hx hxδ => ?_⟩
  obtain ⟨z, hz, hxz⟩ := hnear x hx hxδ
  have hρx : Ω.ρ x < 0 := hx
  have hxR : ‖x‖ < R := by simpa using hball hx
  have hxz' : ‖x - z‖ ≤ C₁ * δ := hxz.trans (by gcongr)
  have hx0 : x ∈ Metric.closedBall (0 : Plane) (R + C₁ * δ) := by
    rw [mem_closedBall_zero_iff]
    nlinarith
  have hz0 : z ∈ Metric.closedBall (0 : Plane) (R + C₁ * δ) := by
    rw [mem_closedBall_zero_iff]
    have : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hmvt := (convex_closedBall (0 : Plane) (R + C₁ * δ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f t) (C := L)
    (fun y _ => ((contDiff_slice hf t).differentiable (by simp)) y)
    (fun y hy => by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hL t ht y hy 1 (by norm_num)) hz0 hx0
  rw [hzero z hz, sub_zero, Real.norm_eq_abs] at hmvt
  calc |f t x| ≤ L * ‖x - z‖ := hmvt
    _ ≤ L * (C₁ * (-(Ω.ρ x))) := by gcongr
    _ = L * C₁ * (-(Ω.ρ x)) := by ring
    _ ≤ max 1 (L * C₁) * (-(Ω.ρ x)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end TruthMines.NoSlipInviscidLimit
