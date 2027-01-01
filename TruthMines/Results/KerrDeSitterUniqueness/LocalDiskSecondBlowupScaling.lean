/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupEnergyIntegrable
import Mathlib.Tactic

/-! # The second physical blow-up, with genuine normalized half-plane fields

The source equations are those in section 5.1, with a bounded scalar
potential and drift. Translation, physical dilation and the half-plane
target normalization give the exact transformed equations and energy.
No limiting regularity is assumed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def halfPlaneP (p : Plane→ℝ) (c : Plane) (r : ℝ) : Plane→ℝ :=
  blowupScalar p c r 1 (-p c)

def halfPlaneY (p Y : Plane→ℝ) (c : Plane) (r : ℝ) : Plane→ℝ :=
  blowupScalar Y c r (Real.exp (-2*p c)) (-(Real.exp (-2*p c))*Y c)

def halfPlaneDrift (d : Plane→Fin 2→ℝ) (c : Plane) (r : ℝ) (z : Plane) (i : Fin 2) : ℝ :=
  r*d (blowupAffine c r z) i

def halfPlaneForce (V : Plane→ℝ) (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  r^2*V (blowupAffine c r z)

def halfPlaneDriftDot (d : Plane→Fin 2→ℝ) (u : Plane→ℝ) (z : Plane) : ℝ :=
  ∑ i : Fin 2,d z i*partialDeriv i u z

def halfPlanePSource (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) (z : Plane) : ℝ :=
  -halfPlaneDriftDot d p z-2*(∑ i : Fin 2,(hyperbolicZ p Y i z)^2)-V z

def halfPlaneYSource (p Y : Plane→ℝ) (d : Plane→Fin 2→ℝ) (z : Plane) : ℝ :=
  -halfPlaneDriftDot d Y z+4*physicalGradientDot p Y z

theorem halfPlaneP_center (p : Plane→ℝ) (c : Plane) (r : ℝ) : halfPlaneP p c r 0=0 := by
  simp [halfPlaneP,blowupScalar,blowupAffine_zero]

theorem halfPlaneY_center (p Y : Plane→ℝ) (c : Plane) (r : ℝ) : halfPlaneY p Y c r 0=0 := by
  simp [halfPlaneY,blowupScalar,blowupAffine_zero]

theorem halfPlaneP_smoothOn {p : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (c : Plane) (r : ℝ) :
    ContDiffOn ℝ ∞ (halfPlaneP p c r) (blowupAffine c r ⁻¹' U) := by
  intro z hz
  exact (blowupScalar_smoothAt ((hp.contDiffAt (ho.mem_nhds hz)))).contDiffWithinAt

theorem halfPlaneY_smoothOn {p Y : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hY : ContDiffOn ℝ ∞ Y U) (c : Plane) (r : ℝ) :
    ContDiffOn ℝ ∞ (halfPlaneY p Y c r) (blowupAffine c r ⁻¹' U) := by
  intro z hz
  exact (blowupScalar_smoothAt ((hY.contDiffAt (ho.mem_nhds hz)))).contDiffWithinAt

/-- Local continuity of the actual energy for a smooth pair on an open set. -/
theorem hyperbolicEnergy_continuousOn {p Y : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (hY : ContDiffOn ℝ ∞ Y U) :
    ContinuousOn (hyperbolicEnergy p Y) U := by
  intro z hz
  have hp₀ := hp.contDiffAt (ho.mem_nhds hz)
  have hY₀ := hY.contDiffAt (ho.mem_nhds hz)
  have hDP (i : Fin 2) : ContinuousAt (partialDeriv i p) z :=
    ((hp₀.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hDY (i : Fin 2) : ContinuousAt (partialDeriv i Y) z :=
    ((hY₀.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have hZ (i : Fin 2) : ContinuousAt (hyperbolicZ p Y i) z := by
    unfold hyperbolicZ
    exact (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul hp₀.continuousAt))).mul (hDY i)
  apply ContinuousAt.continuousWithinAt
  unfold hyperbolicEnergy gradSq
  simp only [Fin.sum_univ_two]
  exact (((hDP 0).pow 2).add ((hDP 1).pow 2)).add (((hZ 0).pow 2).add ((hZ 1).pow 2))

theorem hyperbolicZ_halfPlane {p Y : Plane→ℝ} {c z : Plane} {r : ℝ}
    (hY : DifferentiableAt ℝ Y (blowupAffine c r z)) (i : Fin 2) :
    hyperbolicZ (halfPlaneP p c r) (halfPlaneY p Y c r) i z=
      r*hyperbolicZ p Y i (blowupAffine c r z) := by
  unfold hyperbolicZ halfPlaneP halfPlaneY
  rw [blowupScalar_partial hY i]
  simp only [blowupScalar,one_mul]
  have h : Real.exp (-2*(p (blowupAffine c r z)+ -p c))*Real.exp (-2*p c)=
      Real.exp (-2*p (blowupAffine c r z)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination ((1/2:ℝ)*r*partialDeriv i Y (blowupAffine c r z))*h

theorem hyperbolicEnergy_halfPlane {p Y : Plane→ℝ} {c z : Plane} {r : ℝ}
    (hp : DifferentiableAt ℝ p (blowupAffine c r z))
    (hY : DifferentiableAt ℝ Y (blowupAffine c r z)) :
    hyperbolicEnergy (halfPlaneP p c r) (halfPlaneY p Y c r) z=
      r^2*hyperbolicEnergy p Y (blowupAffine c r z) := by
  simp only [hyperbolicEnergy,gradSq,Fin.sum_univ_two,hyperbolicZ_halfPlane hY]
  unfold halfPlaneP
  rw [blowupScalar_partial hp 0,blowupScalar_partial hp 1]
  ring

theorem halfPlaneDriftDot_blowupScalar {u : Plane→ℝ} (d : Plane→Fin 2→ℝ)
    {c z : Plane} {r a b : ℝ} (hu : DifferentiableAt ℝ u (blowupAffine c r z)) :
    halfPlaneDriftDot (halfPlaneDrift d c r) (blowupScalar u c r a b) z=
      a*r^2*halfPlaneDriftDot d u (blowupAffine c r z) := by
  simp only [halfPlaneDriftDot,halfPlaneDrift,Fin.sum_univ_two,blowupScalar_partial hu]
  ring

/-- Exact scaled drift and force for the real target normalization. -/
theorem halfPlaneRescale_equations {p Y : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (hY : ContDiffOn ℝ ∞ Y U)
    (d : Plane→Fin 2→ℝ) (V : Plane→ℝ) {c z : Plane} {r : ℝ}
    (hz : blowupAffine c r z∈U)
    (hpeq : Δ p (blowupAffine c r z)=halfPlanePSource p Y d V (blowupAffine c r z))
    (hYeq : Δ Y (blowupAffine c r z)=halfPlaneYSource p Y d (blowupAffine c r z)) :
    Δ (halfPlaneP p c r) z=
      halfPlanePSource (halfPlaneP p c r) (halfPlaneY p Y c r)
        (halfPlaneDrift d c r) (halfPlaneForce V c r) z ∧
    Δ (halfPlaneY p Y c r) z=
      halfPlaneYSource (halfPlaneP p c r) (halfPlaneY p Y c r) (halfPlaneDrift d c r) z := by
  have hp' := (hp.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hY' := (hY.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hZ : (∑ i : Fin 2,(hyperbolicZ (halfPlaneP p c r) (halfPlaneY p Y c r) i z)^2)=
      r^2*(∑ i : Fin 2,(hyperbolicZ p Y i (blowupAffine c r z))^2) := by
    simp only [Fin.sum_univ_two,hyperbolicZ_halfPlane hY']
    ring
  constructor
  · unfold halfPlanePSource at hpeq ⊢
    rw [hZ]
    unfold halfPlaneP
    rw [halfPlaneDriftDot_blowupScalar d hp',blowupScalar_laplacian ho hp hz,hpeq]
    unfold halfPlaneForce
    ring
  · unfold halfPlaneYSource at hYeq ⊢
    unfold halfPlaneP halfPlaneY
    rw [halfPlaneDriftDot_blowupScalar d hY',physicalGradientDot_blowup hp' hY',
      blowupScalar_laplacian ho hY hz,hYeq]
    ring

theorem hyperbolicEnergy_halfPlane_integral {p Y : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (hY : ContDiffOn ℝ ∞ Y U)
    (c : Plane) {r R : ℝ} (hr : 0<r) (hsub : ball c (r*R)⊆U) :
    (∫ z in ball (0:Plane) R,hyperbolicEnergy (halfPlaneP p c r) (halfPlaneY p Y c r) z)=
      ∫ z in ball c (r*R),hyperbolicEnergy p Y z := by
  rw [← blowupAffine_integral_ball _ c hr R]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  have hw := hsub (blowupAffine_mem_ball hr hz)
  exact hyperbolicEnergy_halfPlane ((hp.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))
    ((hY.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))

theorem hyperbolicEnergy_halfPlane_integrableOn {p Y : Plane→ℝ} {U : Set Plane} (ho : IsOpen U)
    (hp : ContDiffOn ℝ ∞ p U) (hY : ContDiffOn ℝ ∞ Y U)
    (c : Plane) {r R : ℝ} (hr : 0<r) (hsub : ball c (r*R)⊆U)
    (hI : IntegrableOn (hyperbolicEnergy p Y) (ball c (r*R)) volume) :
    IntegrableOn (hyperbolicEnergy (halfPlaneP p c r) (halfPlaneY p Y c r))
      (ball (0:Plane) R) volume := by
  have h : IntegrableOn (fun z=>r^2*hyperbolicEnergy p Y (blowupAffine c r z))
      (ball (0:Plane) R) volume := (integrableOn_blowupAffine_ball hr hI).const_mul (r^2)
  refine IntegrableOn.congr_fun h ?_ measurableSet_ball
  intro z hz
  have hw := hsub (blowupAffine_mem_ball hr hz)
  exact (hyperbolicEnergy_halfPlane ((hp.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))
    ((hY.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))).symm

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
