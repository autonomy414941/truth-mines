/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupAffine
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetSemilinear
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicLiouville
import Mathlib.Tactic

/-! # Native physical blow-up fields

These are the literal affine-domain and half-plane target normalizations
of the physical fields in (5.2)–(5.4). The reference point and dilation
are fixed real data; no existence of a blow-up subsequence is imposed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

abbrev physicalCoord (S : Space) (T : GlobalTwist S) (j : Fin 4) : E₂→ℝ :=
  physicalTargetScalar S (targetComponent (actualTargetBackground S T) j)

theorem physicalCoord_smoothOn (S : Space) (T : GlobalTwist S) (j : Fin 4) :
    ContDiffOn ℝ ∞ (physicalCoord S T j) (interiorDomain2 S) :=
  physicalTargetScalar_smoothOn S _ (actualTargetComponent_smoothOn S T j)

theorem physicalCoord_rho_pos (S : Space) (T : GlobalTwist S) {z : E₂}
    (hz : z∈interiorDomain2 S) : 0<physicalCoord S T 0 z :=
  actualPhysicalTarget_rho_pos S T hz

def physicalGradientDot (f g : E₂→ℝ) (z : E₂) : ℝ :=
  ∑ i : Fin 2,partialDeriv i f z*partialDeriv i g z

theorem physicalGradientDot_eq (S : Space) (T : GlobalTwist S) {z : E₂}
    (hz : z∈interiorDomain2 S) (j k : Fin 4) :
    physicalGradientDot (physicalCoord S T j) (physicalCoord S T k) z=
      targetGradientDot S.μ (targetComponent (actualTargetBackground S T) j)
        (targetComponent (actualTargetBackground S T) k) (physicalTargetPoint S z) := by
  unfold physicalGradientDot targetGradientDot
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have hE := physicalTargetPoint_mem_exterior S hz
  apply Finset.sum_congr rfl
  intro i _
  rw [physicalTargetScalar_partial S
    (((actualTargetComponent_smoothOn S T j).contDiffAt (hO.mem_nhds hE)).differentiableAt (by simp)) i,
    physicalTargetScalar_partial S
    (((actualTargetComponent_smoothOn S T k).contDiffAt (hO.mem_nhds hE)).differentiableAt (by simp)) i]

/-- Actual source-free half-plane gradient components, before dilation. -/
theorem physicalHyperbolicZ_eq (S : Space) (T : GlobalTwist S) {z : E₂}
    (hz : z∈interiorDomain2 S) (i : Fin 2) :
    hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i z=
      targetB S.μ (actualTargetBackground S T) i (physicalTargetPoint S z) := by
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have hE := physicalTargetPoint_mem_exterior S hz
  have hY := ((actualTargetComponent_smoothOn S T 3).contDiffAt (hO.mem_nhds hE)).differentiableAt
    (by simp)
  unfold hyperbolicZ
  rw [physicalTargetScalar_partial S hY i,targetB_eq]
  rfl

/-- The actual rho, p, q_area and Y scalar equations in physical coordinates. -/
theorem physicalCoord_equations (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z∈interiorDomain2 S) :
    let ρ := physicalCoord S T 0
    let p := physicalCoord S T 1
    let q := physicalCoord S T 2
    let Y := physicalCoord S T 3
    let V := S.Λ*Real.exp (2*(q z-p z))
    let E := ∑ i : Fin 2,(hyperbolicZ p Y i z)^2
    Δ ρ z= -2*V*ρ z ∧
    Δ p z= -physicalGradientDot ρ p z/ρ z-2*E-V ∧
    Δ q z= -physicalGradientDot p p z-E-V ∧
    Δ Y z= -physicalGradientDot ρ Y z/ρ z+4*physicalGradientDot p Y z := by
  let A := actualTargetBackground S T
  let w := physicalTargetPoint S z
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have hw := physicalTargetPoint_mem_exterior S hz
  have hρ := (actualTargetComponent_smoothOn S T 0).contDiffAt (hO.mem_nhds hw)
  have hp := (actualTargetComponent_smoothOn S T 1).contDiffAt (hO.mem_nhds hw)
  have hY := (actualTargetComponent_smoothOn S T 3).contDiffAt (hO.mem_nhds hw)
  have h := targetEquations_semilinear S.μ A hρ hp hY (physicalCoord_rho_pos S T hz)
    (actualTargetBackground_equations S T hw)
  have hL (j : Fin 4) := physicalTargetScalar_laplacian S _ (actualTargetComponent_smoothOn S T j) hz
  have hG (j k : Fin 4) := physicalGradientDot_eq S T hz j k
  have hE : (∑ i : Fin 2,(hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i z)^2)=
      targetTwistEnergy S.μ A w := by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_congr rfl fun i _=>congrArg (fun a : ℝ=>a^2) (physicalHyperbolicZ_eq S T hz i)
  dsimp only
  rw [hL 0,hL 1,hL 2,hL 3,hG 0 1,hG 1 1,hG 0 3,hG 1 3,hE]
  exact h

/-- The true conformal factor is q_area−p, including its unscaled value. -/
theorem physicalCoord_sigma (S : Space) (T : GlobalTwist S) (z : E₂) :
    physicalCoord S T 2 z-physicalCoord S T 1 z=
      physicalTargetScalar S S.a z := by
  change ((actualTargetBackground S T).p (physicalTargetPoint S z)+
      S.a (physicalTargetPoint S z))-(actualTargetBackground S T).p (physicalTargetPoint S z)=
        S.a (physicalTargetPoint S z)
  ring

def blowupRho (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) : E₂→ℝ :=
  blowupScalar (physicalCoord S T 0) z₀ r (physicalCoord S T 0 z₀)⁻¹ 0

def blowupP (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) : E₂→ℝ :=
  blowupScalar (physicalCoord S T 1) z₀ r 1 (-physicalCoord S T 1 z₀)

def blowupQ (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) : E₂→ℝ :=
  blowupScalar (physicalCoord S T 2) z₀ r 1 (Real.log r-physicalCoord S T 1 z₀)

def blowupY (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) : E₂→ℝ :=
  blowupScalar (physicalCoord S T 3) z₀ r (Real.exp (-2*physicalCoord S T 1 z₀))
    (-(Real.exp (-2*physicalCoord S T 1 z₀))*physicalCoord S T 3 z₀)

def blowupSigma (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) (z : E₂) : ℝ :=
  blowupQ S T z₀ r z-blowupP S T z₀ r z

theorem blowupSigma_eq (S : Space) (T : GlobalTwist S) (z₀ : E₂) (r : ℝ) (z : E₂) :
    blowupSigma S T z₀ r z=
      physicalTargetScalar S S.a (blowupAffine z₀ r z)+Real.log r := by
  unfold blowupSigma blowupQ blowupP blowupScalar
  rw [one_mul,one_mul,← physicalCoord_sigma S T]
  ring

theorem blowupFields_center (S : Space) (T : GlobalTwist S) {z₀ : E₂}
    (hz₀ : z₀∈interiorDomain2 S) {r : ℝ} :
    blowupRho S T z₀ r 0=1 ∧ blowupP S T z₀ r 0=0 ∧ blowupY S T z₀ r 0=0 ∧
      (r=Real.exp (-physicalTargetScalar S S.a z₀)→blowupSigma S T z₀ r 0=0) := by
  have hρ := (physicalCoord_rho_pos S T hz₀).ne'
  refine ⟨?_,?_,?_,?_⟩
  · simp [blowupRho,blowupScalar,blowupAffine_zero,hρ]
  · simp [blowupP,blowupScalar,blowupAffine_zero]
  · simp [blowupY,blowupScalar,blowupAffine_zero]
  · intro h
    rw [blowupSigma_eq,blowupAffine_zero,h,Real.log_exp]
    ring

theorem blowupRho_pos (S : Space) (T : GlobalTwist S) {z₀ z : E₂}
    (hz₀ : z₀∈interiorDomain2 S) {r : ℝ}
    (hz : blowupAffine z₀ r z∈interiorDomain2 S) : 0<blowupRho S T z₀ r z := by
  unfold blowupRho blowupScalar
  rw [add_zero]
  exact mul_pos (inv_pos.mpr (physicalCoord_rho_pos S T hz₀)) (physicalCoord_rho_pos S T hz)

theorem blowupPotential_eq (S : Space) (T : GlobalTwist S) (z₀ z : E₂) {r : ℝ} (hr : 0<r) :
    S.Λ*Real.exp (2*blowupSigma S T z₀ r z)=
      r^2*(S.Λ*Real.exp (2*(physicalCoord S T 2 (blowupAffine z₀ r z)-
        physicalCoord S T 1 (blowupAffine z₀ r z)))) := by
  rw [blowupSigma_eq,← physicalCoord_sigma S T]
  rw [mul_add,Real.exp_add,show 2*Real.log r=Real.log r+Real.log r by ring,
    Real.exp_add,Real.exp_log hr]
  ring

theorem physicalGradientDot_blowup {f g : E₂→ℝ} {z₀ z : E₂} {r c d e h : ℝ}
    (hf : DifferentiableAt ℝ f (blowupAffine z₀ r z))
    (hg : DifferentiableAt ℝ g (blowupAffine z₀ r z)) :
    physicalGradientDot (blowupScalar f z₀ r c d) (blowupScalar g z₀ r e h) z=
      c*e*r^2*physicalGradientDot f g (blowupAffine z₀ r z) := by
  simp only [physicalGradientDot,Fin.sum_univ_two,blowupScalar_partial hf,blowupScalar_partial hg]
  ring

theorem hyperbolicZ_blowup (S : Space) (T : GlobalTwist S) {z₀ z : E₂} {r : ℝ}
    (hz : blowupAffine z₀ r z∈interiorDomain2 S) (i : Fin 2) :
    hyperbolicZ (blowupP S T z₀ r) (blowupY S T z₀ r) i z=
      r*hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i (blowupAffine z₀ r z) := by
  have hY := ((physicalCoord_smoothOn S T 3).contDiffAt
    ((interiorDomain2_open S).mem_nhds hz)).differentiableAt (by simp)
  unfold hyperbolicZ blowupP blowupY
  rw [blowupScalar_partial hY i]
  simp only [blowupScalar,one_mul]
  have h : Real.exp (-2*(physicalCoord S T 1 (blowupAffine z₀ r z)+
      -physicalCoord S T 1 z₀))*Real.exp (-2*physicalCoord S T 1 z₀)=
      Real.exp (-2*physicalCoord S T 1 (blowupAffine z₀ r z)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination ((1/2:ℝ)*r*partialDeriv i (physicalCoord S T 3) (blowupAffine z₀ r z))*h

theorem hyperbolicEnergy_blowup (S : Space) (T : GlobalTwist S) {z₀ z : E₂} {r : ℝ}
    (hz : blowupAffine z₀ r z∈interiorDomain2 S) :
    hyperbolicEnergy (blowupP S T z₀ r) (blowupY S T z₀ r) z=
      r^2*hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3) (blowupAffine z₀ r z) := by
  have hp := ((physicalCoord_smoothOn S T 1).contDiffAt
    ((interiorDomain2_open S).mem_nhds hz)).differentiableAt (by simp)
  simp only [hyperbolicEnergy,gradSq,Fin.sum_univ_two,hyperbolicZ_blowup S T hz]
  unfold blowupP
  rw [blowupScalar_partial hp 0,blowupScalar_partial hp 1]
  ring

/-- Exact invariance of the real hyperbolic Dirichlet integral on a
rescaled disk. The disk is required to lie in the genuine interior. -/
theorem hyperbolicEnergy_blowup_integral (S : Space) (T : GlobalTwist S)
    (z₀ : E₂) {r R : ℝ} (hr : 0<r)
    (hsub : ball z₀ (r*R)⊆interiorDomain2 S) :
    (∫ z in ball (0:E₂) R,hyperbolicEnergy (blowupP S T z₀ r) (blowupY S T z₀ r) z)=
      ∫ z in ball z₀ (r*R),hyperbolicEnergy (physicalCoord S T 1) (physicalCoord S T 3) z := by
  rw [← blowupAffine_integral_ball _ z₀ hr R]
  apply setIntegral_congr_fun measurableSet_ball
  intro z hz
  exact hyperbolicEnergy_blowup S T (hsub (blowupAffine_mem_ball hr hz))

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
