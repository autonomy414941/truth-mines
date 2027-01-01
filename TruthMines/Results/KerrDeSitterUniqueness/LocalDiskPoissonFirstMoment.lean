/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPotentialAbsorption
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientKernel
import Mathlib.Tactic

/-! # First moments of the actual planar Poisson equation

The derivative of the normalized first circular moment is obtained
by applying the ball flux identity to the coordinate times the
function. This is the first angular mode of the classical Green
formula, with no positivity hypothesis on the forcing.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem diskVolume_real (c : Plane) {r : ℝ} (hr : 0≤r) :
    volume.real (ball c r)=(surfaceMass/2)*r^2 := by
  rw [surfaceMass_eq_two_pi,measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=1)
    (show Module.finrank ℝ Plane=2*1 by simp)]
  simp [ENNReal.toReal_ofReal,hr,Real.pi_nonneg]
  ring

private theorem laplacian_eq_coordinate_sum {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u) (x : Plane) :
    Laplacian.laplacian u x=∑ i : Fin 2, partialDeriv i (partialDeriv i u) x := by
  rw [← divergence_planarGradient hu x,
    coordDiv_eq_sum_partial ((planarGradient_smooth hu).differentiable (by simp) x)]
  rfl

theorem laplacian_coord_mul {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin 2) (x : Plane) :
    Laplacian.laplacian (fun y : Plane=>y j*u y) x=
      x j*Laplacian.laplacian u x+2*partialDeriv j u x := by
  let c : Plane→ℝ := EuclideanSpace.proj (𝕜:=ℝ) j
  have hc : ContDiff ℝ ∞ c := (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff
  have H (i : Fin 2) : partialDeriv i (fun y : Plane=>y j*u y)=
      fun y => (if i=j then 1 else 0)*u y+c y*partialDeriv i u y := by
    funext y
    change partialDeriv i (fun y=>c y*u y) y=_
    rw [partialDeriv_mul (hc.differentiable (by simp) y) (hu.differentiable (by simp) y)]
    change partialDeriv i c y*u y+c y*partialDeriv i u y=_
    rw [partialDeriv_proj]
  have H2 (i : Fin 2) : partialDeriv i (partialDeriv i (fun y : Plane=>y j*u y)) x=
      c x*partialDeriv i (partialDeriv i u) x+2*((if i=j then 1 else 0)*partialDeriv i u x) := by
    rw [H,partialDeriv_add ((contDiff_const.mul hu).differentiable (by simp) x)
      ((hc.mul (partialDeriv_smooth hu i)).differentiable (by simp) x),
      partialDeriv_mul (differentiableAt_const _) (hu.differentiable (by simp) x),
      partialDeriv_mul (hc.differentiable (by simp) x)
        ((partialDeriv_smooth hu i).differentiable (by simp) x),
      partialDeriv_const,partialDeriv_proj]
    ring
  change Laplacian.laplacian (fun y=>c y*u y) x=c x*Laplacian.laplacian u x+2*partialDeriv j u x
  rw [laplacian_eq_coordinate_sum (hc.mul hu) x,laplacian_eq_coordinate_sum hu x]
  change (∑ i : Fin 2, partialDeriv i (partialDeriv i (fun y : Plane=>y j*u y)) x)=_
  simp_rw [H2]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  simp

/-- The integral of the first partial derivative over a disk equals
the genuine first moment on the boundary sphere. -/
theorem sphere_coord_mul_eq_integral_partial {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) :
    sphereIntegral (fun y : Plane=>y j*u y) r =
      ∫ y in ball (0:Plane) r, partialDeriv j u y := by
  let F : Plane→Plane := fun y=>u y•stdBasis j
  have hF : ContDiff ℝ ∞ F := hu.smul contDiff_const
  have hcomp (i : Fin 2) : (fun y : Plane=>F y i)=
      fun y=>if i=j then u y else 0 := by
    funext y
    by_cases h:i=j <;> simp [F,stdBasis,PiLp.smul_apply,h]
  have hdiv : (TruthMines.Core.Topology.BrouwerDegree.divergence F : Plane→ℝ)=partialDeriv j u := by
    funext y
    change coordDiv F y=_
    rw [coordDiv_eq_sum_partial (hF.differentiable (by simp) y)]
    simp_rw [hcomp]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij,partialDeriv_const]
    · simp
  have hf := integral_ball_div_eq_flux (n:=2) (by decide) hF hr
  rw [hdiv] at hf
  rw [hf]
  unfold sphereFlux sphereIntegral
  simp only [Nat.reduceSubDiff,pow_one]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have hh : ∑ i : Fin 2, F (r•(w:Plane)) i*(w:Plane) i=
      u (r•(w:Plane))*(w:Plane) j := by
    simp only [show ∀ i, F (r•(w:Plane)) i=if i=j then u (r•(w:Plane)) else 0 from
      fun i=>congrFun (hcomp i) _]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [hh]
  simp only [PiLp.smul_apply,smul_eq_mul]
  ring

/-- The normalized first moment has the exact radial Poisson derivative.
The cancellation of the derivative's own volume moment is crucial. -/
theorem normalized_firstMoment_hasDerivAt {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun t : ℝ=>sphereIntegral (fun y : Plane=>y j*u y) t/t^2)
      ((∫ y in ball (0:Plane) r, y j*Laplacian.laplacian u y)/r^3) r := by
  let v : Plane→ℝ := fun y=>y j*u y
  have hc : ContDiff ℝ ∞ (fun y : Plane=>y j) := (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff
  have hv : ContDiff ℝ ∞ v := hc.mul hu
  have h := (sphereIntegral_hasDerivAt_of_pos hv hr).div
    ((hasDerivAt_id r).pow 2) (pow_ne_zero _ hr.ne')
  have E : (∫ y in ball (0:Plane) r,Laplacian.laplacian v y)=
      (∫ y in ball (0:Plane) r, y j*Laplacian.laplacian u y)+2*sphereIntegral v r := by
    simp_rw [show Laplacian.laplacian v = fun y=>y j*Laplacian.laplacian u y+
      2*partialDeriv j u y from funext (laplacian_coord_mul hu j)]
    have h1 : IntegrableOn (fun y:Plane=>y j*Laplacian.laplacian u y) (ball 0 r) :=
      continuous_integrableOn_ball (hc.continuous.mul (laplacian_continuous hu)) _ _
    have h2 : IntegrableOn (fun y:Plane=>2*partialDeriv j u y) (ball 0 r) :=
      continuous_integrableOn_ball (continuous_const.mul (partialDeriv_smooth hu j).continuous) _ _
    rw [integral_add h1 h2,integral_const_mul,← sphere_coord_mul_eq_integral_partial hu j hr]
  change HasDerivAt (fun t=>sphereIntegral v t/t^2) _ r at h
  have H : ((∫ y in ball (0:Plane) r,Laplacian.laplacian v y)/r*r^2-
      sphereIntegral v r*(2*r))/(r^2)^2 =
      (∫ y in ball (0:Plane) r,y j*Laplacian.laplacian u y)/r^3 := by
    rw [E]
    field_simp [hr.ne']
    ring
  simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at h
  change HasDerivAt (fun t=>sphereIntegral v t/t^2)
    (((∫ y in ball (0:Plane) r,Laplacian.laplacian v y)/r*r^2-
      sphereIntegral v r*(2*r))/(r^2)^2) r at h
  rw [H] at h
  exact h

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
