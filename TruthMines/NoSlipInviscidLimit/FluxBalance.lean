module

public import TruthMines.NoSlipInviscidLimit.Euler
public import TruthMines.NoSlipInviscidLimit.Integrability

/-!
# The flux balance

Testing the Navier-Stokes equations with the interior part of the Euler velocity gives an exact
identity between the kinetic energy of the difference of the two velocities and the momentum flux
through the wall layer.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

/-- Work done on the velocity difference by the strain of the Euler flow. -/
def strainWork (Ω : SmoothDomain) (f : Plane → ℝ) (U : Plane → Plane) : ℝ :=
  ∫ x in Ω.carrier, ⟪U x - rotGrad f x, fderiv ℝ (rotGrad f) x (U x - rotGrad f x)⟫

/-- Pairing of a velocity with the time derivative of the wall layer velocity. -/
def layerDrift (Ω : SmoothDomain) (h : ℝ) (ψ : ℝ → Plane → ℝ) (s : ℝ) (U : Plane → Plane) : ℝ :=
  ∫ x in Ω.carrier, ⟪U x, wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x⟫

/-- Pairing of a velocity gradient with the gradient of the interior field. -/
def viscousPairing (Ω : SmoothDomain) (h : ℝ) (f : Plane → ℝ) (A : Plane → Plane →L[ℝ] Plane) :
    ℝ :=
  ∫ x in Ω.carrier, frob (A x) (fderiv ℝ (innerField Ω h f) x)

variable {Ω : SmoothDomain} {T ν : ℝ} {u₀ : Plane → Plane} {ψ p : ℝ → Plane → ℝ}
  {u : ℝ → Plane → Plane} {G : ℝ → Plane → Plane →L[ℝ] Plane}

theorem contDiff_wallLayer_param (Ω : SmoothDomain) (h : ℝ) {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => wallLayer Ω h (f z.1) z.2 :=
  contDiff_rotGrad_param (ψ := fun t x => (1 - cutoff Ω h x) * f t x)
    ((contDiff_const.sub ((contDiff_cutoff Ω h).comp contDiff_snd)).mul hf)

theorem contDiff_innerField_param (Ω : SmoothDomain) (h : ℝ) {f : ℝ → Plane → ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × Plane => f z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × Plane => innerField Ω h (f z.1) z.2 :=
  contDiff_rotGrad_param (ψ := fun t x => cutoff Ω h x * f t x)
    (((contDiff_cutoff Ω h).comp contDiff_snd).mul hf)

theorem integrable_fderiv_apply {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) {U : Plane → Plane}
    (hU : MemLp U 2 (volume.restrict Ω.carrier)) :
    Integrable (fun x => fderiv ℝ q x (U x)) (volume.restrict Ω.carrier) := by
  have hc : Continuous fun x => gradient q x :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp (hq.continuous_fderiv (by simp))
  have h := integrable_inner (memLp_carrier_of_continuous Ω hc) hU
  refine h.congr (Eventually.of_forall fun x => ?_)
  exact inner_gradient_left

/-- The weak formulation at a fixed time, tested with the interior part of the Euler velocity. -/
theorem slice_identity (hE : IsEulerFlow Ω T u₀ ψ p) (h : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T)
    {U : Plane → Plane} {A : Plane → Plane →L[ℝ] Plane}
    (hU : MemLp U 2 (volume.restrict Ω.carrier)) (hA : MemLp A 2 (volume.restrict Ω.carrier))
    (hdiv : ∀ q : Plane → ℝ, ContDiff ℝ ∞ q → ∫ x in Ω.carrier, fderiv ℝ q x (U x) = 0) :
    ∫ x in Ω.carrier, (⟪U x, deriv (fun r => innerField Ω h (ψ r) x) s⟫ +
        ⟪U x, fderiv ℝ (innerField Ω h (ψ s)) x (U x)⟫ -
          ν * frob (A x) (fderiv ℝ (innerField Ω h (ψ s)) x)) =
      strainWork Ω (ψ s) U - layerDrift Ω h ψ s U - wallFlux Ω h (ψ s) U -
        ν * viscousPairing Ω h (ψ s) A := by
  have hψs : ContDiff ℝ ∞ (ψ s) := contDiff_slice hE.smooth_stream s
  have hps : ContDiff ℝ ∞ (p s) := contDiff_slice hE.smooth_pressure s
  have hψ' : ContDiff ℝ ∞ fun z : ℝ × Plane => deriv (fun r => ψ r z.2) z.1 :=
    contDiff_deriv_param hE.smooth_stream
  have hψs' : ContDiff ℝ ∞ fun y => deriv (fun r => ψ r y) s :=
    contDiff_slice (f := fun s y => deriv (fun r => ψ r y) s) hψ' s
  have he : ContDiff ℝ ∞ (rotGrad (ψ s)) := contDiff_rotGrad hψs
  have hv : ContDiff ℝ ∞ (wallLayer Ω h (ψ s)) := contDiff_wallLayer Ω h hψs
  have hw : ContDiff ℝ ∞ (innerField Ω h (ψ s)) := contDiff_innerField Ω h hψs
  have hq1 : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 :=
    contDiff_const.mul (he.norm_sq ℝ)
  have hq : ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 - p s z := hq1.sub hps
  have hpoint : ∀ x ∈ Ω.carrier, ⟪U x, deriv (fun r => innerField Ω h (ψ r) x) s⟫ +
        ⟪U x, fderiv ℝ (innerField Ω h (ψ s)) x (U x)⟫ -
          ν * frob (A x) (fderiv ℝ (innerField Ω h (ψ s)) x) =
      ⟪U x - rotGrad (ψ s) x, fderiv ℝ (rotGrad (ψ s)) x (U x - rotGrad (ψ s) x)⟫ -
        ⟪U x, wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x⟫ -
        ⟪U x, fderiv ℝ (wallLayer Ω h (ψ s)) x (U x)⟫ -
        ν * frob (A x) (fderiv ℝ (innerField Ω h (ψ s)) x) +
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 - p s z) x (U x) -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x (rotGrad (ψ s) x) := by
    intro x hx
    have h1 : HasDerivAt (fun r => rotGrad (ψ r) x) (deriv (fun r => rotGrad (ψ r) x) s) s :=
      (((contDiff_time (contDiff_rotGrad_param hE.smooth_stream) x).differentiable (by simp))
        s).hasDerivAt
    have h2 : deriv (fun r => innerField Ω h (ψ r) x) s =
        deriv (fun r => rotGrad (ψ r) x) s -
          wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x := by
      have h3 : (fun r => innerField Ω h (ψ r) x) =
          fun r => rotGrad (ψ r) x - wallLayer Ω h (ψ r) x :=
        funext fun r => innerField_eq Ω h (contDiff_slice hE.smooth_stream r) x
      rw [h3]
      exact (h1.sub (hasDerivAt_wallLayer Ω h hE.smooth_stream s x)).deriv
    have h4 : deriv (fun r => rotGrad (ψ r) x) s =
        -(fderiv ℝ (rotGrad (ψ s)) x (rotGrad (ψ s) x)) - gradient (p s) x := by
      rw [← sub_eq_zero, ← hE.momentum s hs x hx]
      abel
    have h5 : fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 - p s z) x =
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x - fderiv ℝ (p s) x :=
      fderiv_sub ((hq1.differentiable (by simp)) x) ((hps.differentiable (by simp)) x)
    have h6 : ⟪U x, gradient (p s) x⟫ = fderiv ℝ (p s) x (U x) := by
      rw [real_inner_comm]
      exact inner_gradient_left
    have h7 : fderiv ℝ (innerField Ω h (ψ s)) x (U x) =
        fderiv ℝ (rotGrad (ψ s)) x (U x) - fderiv ℝ (wallLayer Ω h (ψ s)) x (U x) := by
      rw [fderiv_innerField_eq Ω h hψs, sub_apply]
    rw [h2, h4, h5, h7, sub_apply, fderiv_half_norm_sq he, fderiv_half_norm_sq he]
    simp only [inner_sub_right, inner_sub_left, inner_neg_right, map_sub, h6]
    ring
  have hUe : MemLp (fun x => U x - rotGrad (ψ s) x) 2 (volume.restrict Ω.carrier) :=
    hU.sub (memLp_carrier_of_continuous Ω he.continuous)
  have i1 : Integrable (fun x => ⟪U x - rotGrad (ψ s) x,
      fderiv ℝ (rotGrad (ψ s)) x (U x - rotGrad (ψ s) x)⟫) (volume.restrict Ω.carrier) :=
    integrable_inner hUe (memLp_two_of_continuous_apply Ω.isCompact_closure (ae_mem_carrier Ω)
      (he.continuous_fderiv (by simp)) hUe)
  have i2 : Integrable (fun x => ⟪U x, wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x⟫)
      (volume.restrict Ω.carrier) :=
    integrable_inner hU (memLp_carrier_of_continuous Ω (contDiff_wallLayer Ω h hψs').continuous)
  have i3 : Integrable (fun x => ⟪U x, fderiv ℝ (wallLayer Ω h (ψ s)) x (U x)⟫)
      (volume.restrict Ω.carrier) :=
    integrable_inner hU (memLp_two_of_continuous_apply Ω.isCompact_closure (ae_mem_carrier Ω)
      (hv.continuous_fderiv (by simp)) hU)
  have i4 : Integrable (fun x => ν * frob (A x) (fderiv ℝ (innerField Ω h (ψ s)) x))
      (volume.restrict Ω.carrier) :=
    (integrable_frob hA (memLp_carrier_of_continuous Ω
      (hw.continuous_fderiv (by simp)))).const_mul ν
  have i5 := integrable_fderiv_apply hq hU
  have i6 : Integrable (fun x => fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x
      (rotGrad (ψ s) x)) (volume.restrict Ω.carrier) :=
    integrable_fderiv_apply hq1 (memLp_carrier_of_continuous Ω he.continuous)
  have i12 := i1.sub i2
  have i123 := i12.sub i3
  have i1234 := i123.sub i4
  have i12345 := i1234.add i5
  rw [setIntegral_congr_fun Ω.measurableSet_carrier hpoint]
  have hsum : ∫ x in Ω.carrier,
      (⟪U x - rotGrad (ψ s) x, fderiv ℝ (rotGrad (ψ s)) x (U x - rotGrad (ψ s) x)⟫ -
        ⟪U x, wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x⟫ -
        ⟪U x, fderiv ℝ (wallLayer Ω h (ψ s)) x (U x)⟫ -
        ν * frob (A x) (fderiv ℝ (innerField Ω h (ψ s)) x) +
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 - p s z) x (U x) -
        fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x (rotGrad (ψ s) x)) =
      strainWork Ω (ψ s) U - layerDrift Ω h ψ s U - wallFlux Ω h (ψ s) U -
        ν * viscousPairing Ω h (ψ s) A +
        (∫ x in Ω.carrier,
          fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2 - p s z) x (U x)) -
        ∫ x in Ω.carrier,
          fderiv ℝ (fun z => (1 / 2 : ℝ) * ‖rotGrad (ψ s) z‖ ^ 2) x (rotGrad (ψ s) x) := by
    refine (integral_sub i12345 i6).trans ?_
    congr 1
    refine (integral_add i1234 i5).trans ?_
    congr 1
    refine (integral_sub i123 i4).trans ?_
    rw [integral_const_mul]
    congr 1
    refine (integral_sub i12 i3).trans ?_
    congr 1
    exact integral_sub i1 i2
  rw [hsum, hdiv _ hq, integral_fderiv_rotGrad_carrier Ω hψs (hE.boundary s hs) hq1]
  ring

/-- Almost every time slice of the velocity gradient is square-integrable. -/
theorem IsNoSlipNavierStokes.memLp_gradient_slice (hN : IsNoSlipNavierStokes Ω T ν u₀ u G) :
    ∀ᵐ s ∂(volume.restrict (Icc 0 T)), MemLp (G s) 2 (volume.restrict Ω.carrier) := by
  have h0 : AEStronglyMeasurable (fun z : ℝ × Plane => G z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω.carrier)) :=
    hN.memLp_gradient.aestronglyMeasurable
  have h1 := h0.prodMk_left
  have h2 : Integrable (fun z : ℝ × Plane => ‖G z.1 z.2‖ ^ 2)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict Ω.carrier)) :=
    integrable_norm_sq hN.memLp_gradient
  filter_upwards [h1, h2.prod_right_ae] with s h1 h2
  exact (memLp_two_iff_integrable_sq_norm h1).mpr h2

section TimeIntegrability

variable (hE : IsEulerFlow Ω T u₀ ψ p) (hN : IsNoSlipNavierStokes Ω T ν u₀ u G)

include hE hN

theorem memLp_difference :
    MemLp (fun z : ℝ × Plane => u z.1 z.2 - rotGrad (ψ z.1) z.2) 2 (spaceTime Ω T) :=
  hN.memLp_velocity.sub
    (memLp_spaceTime_of_continuous Ω T (contDiff_rotGrad_param hE.smooth_stream).continuous)

theorem intervalIntegrable_gap {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ∫ x in Ω.carrier, ‖u s x - rotGrad (ψ s) x‖ ^ 2) volume 0 t :=
  intervalIntegrable_of_spaceTime (g := fun s x => ‖u s x - rotGrad (ψ s) x‖ ^ 2)
    (integrable_norm_sq (memLp_difference hE hN)) ht

theorem intervalIntegrable_strainWork {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => strainWork Ω (ψ s) (u s)) volume 0 t :=
  intervalIntegrable_of_spaceTime
    (g := fun s x => ⟪u s x - rotGrad (ψ s) x,
      fderiv ℝ (rotGrad (ψ s)) x (u s x - rotGrad (ψ s) x)⟫)
    (integrable_inner (memLp_difference hE hN)
      (memLp_two_of_continuous_apply (isCompact_Icc.prod Ω.isCompact_closure)
        (ae_mem_spaceTime Ω T)
        (contDiff_fderiv_param (f := fun s x => rotGrad (ψ s) x)
          (contDiff_rotGrad_param hE.smooth_stream)).continuous
        (memLp_difference hE hN))) ht

theorem intervalIntegrable_layerDrift (h : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => layerDrift Ω h ψ s (u s)) volume 0 t :=
  intervalIntegrable_of_spaceTime
    (g := fun s x => ⟪u s x, wallLayer Ω h (fun y => deriv (fun r => ψ r y) s) x⟫)
    (integrable_inner hN.memLp_velocity
      (memLp_spaceTime_of_continuous Ω T (contDiff_wallLayer_param Ω h
        (f := fun s y => deriv (fun r => ψ r y) s)
        (contDiff_deriv_param hE.smooth_stream)).continuous)) ht

theorem intervalIntegrable_wallFlux (h : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => wallFlux Ω h (ψ s) (u s)) volume 0 t :=
  intervalIntegrable_of_spaceTime
    (g := fun s x => ⟪u s x, fderiv ℝ (wallLayer Ω h (ψ s)) x (u s x)⟫)
    (integrable_inner hN.memLp_velocity
      (memLp_two_of_continuous_apply (isCompact_Icc.prod Ω.isCompact_closure)
        (ae_mem_spaceTime Ω T)
        (contDiff_fderiv_param (f := fun s x => wallLayer Ω h (ψ s) x)
          (contDiff_wallLayer_param Ω h hE.smooth_stream)).continuous hN.memLp_velocity)) ht

theorem intervalIntegrable_viscousPairing (h : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => viscousPairing Ω h (ψ s) (G s)) volume 0 t :=
  intervalIntegrable_of_spaceTime
    (g := fun s x => frob (G s x) (fderiv ℝ (innerField Ω h (ψ s)) x))
    (integrable_frob hN.memLp_gradient (memLp_spaceTime_of_continuous Ω T
      (contDiff_fderiv_param (f := fun s x => innerField Ω h (ψ s) x)
        (contDiff_innerField_param Ω h hE.smooth_stream)).continuous)) ht

/-- **Flux identity.** The momentum equation tested with the interior part of the Euler flow. -/
theorem flux_identity {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in Ω.carrier, ⟪u t x, innerField Ω h (ψ t) x⟫) -
        (∫ x in Ω.carrier, ⟪u₀ x, innerField Ω h (ψ 0) x⟫) =
      (∫ s in 0..t, strainWork Ω (ψ s) (u s)) - (∫ s in 0..t, layerDrift Ω h ψ s (u s)) -
        (∫ s in 0..t, wallFlux Ω h (ψ s) (u s)) -
          ν * ∫ s in 0..t, viscousPairing Ω h (ψ s) (G s) := by
  have j1 := intervalIntegrable_strainWork hE hN ht
  have j2 := intervalIntegrable_layerDrift hE hN h ht
  have j3 := intervalIntegrable_wallFlux hE hN h ht
  have j4 := (intervalIntegrable_viscousPairing hE hN h ht).const_mul ν
  rw [hN.momentum _ (isTestField_innerField Ω hh hE.smooth_stream) t ht,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j1 j2,
    ← intervalIntegral.integral_sub (j1.sub j2) j3,
    ← intervalIntegral.integral_sub ((j1.sub j2).sub j3) j4]
  refine intervalIntegral.integral_congr_ae ?_
  have hG := (ae_restrict_iff' measurableSet_Icc).mp hN.memLp_gradient_slice
  filter_upwards [hG] with s hGs hs
  rw [uIoc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  exact slice_identity hE h hsT (hN.memLp_slice s hsT) (hGs hsT) (hN.solenoidal s hsT)

end TimeIntegrability

end TruthMines.NoSlipInviscidLimit
