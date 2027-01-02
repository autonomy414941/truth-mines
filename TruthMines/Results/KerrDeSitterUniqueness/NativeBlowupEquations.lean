/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupFields
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDoublingSelection
import Mathlib.Tactic

/-! # The genuine rescaled equations and their doubling normalization

Exact rescaling of (5.2)–(5.4), with the normalized density and
hyperbolic target point. These statements do not contain a uniform
elliptic estimate or an extraction hypothesis.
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
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem nativeBlowupEquations (S : Space) (T : GlobalTwist S) {z₀ z : E₂}
    {r : ℝ} (hr : 0<r) (hz₀ : z₀∈interiorDomain2 S)
    (hz : blowupAffine z₀ r z∈interiorDomain2 S) :
    let ρ := blowupRho S T z₀ r
    let p := blowupP S T z₀ r
    let q := blowupQ S T z₀ r
    let Y := blowupY S T z₀ r
    let V := S.Λ*Real.exp (2*blowupSigma S T z₀ r z)
    let E := ∑ i : Fin 2,(hyperbolicZ p Y i z)^2
    Δ ρ z= -2*V*ρ z ∧
    Δ p z= -physicalGradientDot ρ p z/ρ z-2*E-V ∧
    Δ q z= -physicalGradientDot p p z-E-V ∧
    Δ Y z= -physicalGradientDot ρ Y z/ρ z+4*physicalGradientDot p Y z := by
  let w := blowupAffine z₀ r z
  let a := (physicalCoord S T 0 z₀)⁻¹
  let b := Real.exp (-2*physicalCoord S T 1 z₀)
  have hpos := physicalCoord_rho_pos S T hz₀
  have ham : a≠0 := inv_ne_zero hpos.ne'
  have hwpos := physicalCoord_rho_pos S T hz
  have h := physicalCoord_equations S T hz
  dsimp only at h ⊢
  rcases h with ⟨hR,hP,hQ,hY⟩
  have hL (j : Fin 4) (c d : ℝ) :=
    blowupScalar_laplacian (interiorDomain2_open S) (physicalCoord_smoothOn S T j) (c:=c) (d:=d) hz
  have hs (j : Fin 4) : DifferentiableAt ℝ (physicalCoord S T j) w :=
    ((physicalCoord_smoothOn S T j).contDiffAt ((interiorDomain2_open S).mem_nhds hz)).differentiableAt (by simp)
  have hDot (j k : Fin 4) (c d e h : ℝ) :=
    physicalGradientDot_blowup (z₀:=z₀) (r:=r) (z:=z) (c:=c) (d:=d) (e:=e) (h:=h) (hs j) (hs k)
  have hRL : Δ (blowupRho S T z₀ r) z=a*r^2*Δ (physicalCoord S T 0) w := hL 0 a 0
  have hPL : Δ (blowupP S T z₀ r) z=1*r^2*Δ (physicalCoord S T 1) w :=
    hL 1 1 (-physicalCoord S T 1 z₀)
  have hQL : Δ (blowupQ S T z₀ r) z=1*r^2*Δ (physicalCoord S T 2) w :=
    hL 2 1 (Real.log r-physicalCoord S T 1 z₀)
  have hYL : Δ (blowupY S T z₀ r) z=b*r^2*Δ (physicalCoord S T 3) w :=
    hL 3 b (-b*physicalCoord S T 3 z₀)
  have hRP : physicalGradientDot (blowupRho S T z₀ r) (blowupP S T z₀ r) z=
      a*1*r^2*physicalGradientDot (physicalCoord S T 0) (physicalCoord S T 1) w :=
    hDot 0 1 a 0 1 (-physicalCoord S T 1 z₀)
  have hPP : physicalGradientDot (blowupP S T z₀ r) (blowupP S T z₀ r) z=
      1*1*r^2*physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1) w :=
    hDot 1 1 1 (-physicalCoord S T 1 z₀) 1 (-physicalCoord S T 1 z₀)
  have hRY : physicalGradientDot (blowupRho S T z₀ r) (blowupY S T z₀ r) z=
      a*b*r^2*physicalGradientDot (physicalCoord S T 0) (physicalCoord S T 3) w :=
    hDot 0 3 a 0 b (-b*physicalCoord S T 3 z₀)
  have hPY : physicalGradientDot (blowupP S T z₀ r) (blowupY S T z₀ r) z=
      1*b*r^2*physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 3) w :=
    hDot 1 3 1 (-physicalCoord S T 1 z₀) b (-b*physicalCoord S T 3 z₀)
  have hρ : blowupRho S T z₀ r z=a*physicalCoord S T 0 w := by
    simp [blowupRho,blowupScalar,a,w]
  have hV := blowupPotential_eq S T z₀ z hr
  have hE : (∑ i : Fin 2,(hyperbolicZ (blowupP S T z₀ r) (blowupY S T z₀ r) i z)^2)=
      r^2*(∑ i : Fin 2,(hyperbolicZ (physicalCoord S T 1) (physicalCoord S T 3) i w)^2) := by
    simp only [hyperbolicZ_blowup S T hz,Fin.sum_univ_two]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hRL,hR,hV,hρ]
    ring
  · rw [hPL,hP,hRP,hρ,hV,hE]
    dsimp only [w]
    field_simp [ham,hwpos.ne']
  · rw [hQL,hQ,hPP,hE,hV]
    ring
  · rw [hYL,hY,hRY,hPY,hρ]
    dsimp only [w]
    field_simp [ham,hwpos.ne']

/-- The actual first-scale doubling center for exp sigma on an interior
physical ball. On the full new ball of radius k, sigma_hat is bounded
above by log 2, and is normalized to zero at the origin. -/
theorem nativeSigma_doubling (S : Space) (T : GlobalTwist S)
    {x : E₂} {R k : ℝ} (hR : 0<R) (hk : 0<k)
    (hsub : ball x R⊆interiorDomain2 S)
    (hlarge : 2*k<Real.exp (physicalTargetScalar S S.a x)*R) :
    ∃ y∈ball x R,∃ r>0,
      r=Real.exp (-physicalTargetScalar S S.a y) ∧
      r≤Real.exp (-physicalTargetScalar S S.a x) ∧
      blowupSigma S T y r 0=0 ∧ blowupRho S T y r 0=1 ∧
      ∀ z∈ball (0:E₂) k,blowupAffine y r z∈interiorDomain2 S ∧
        blowupSigma S T y r z≤Real.log 2 := by
  let M (z : E₂) := Real.exp (physicalTargetScalar S S.a z)
  have hM : ContinuousOn M (ball x R) :=
    (Real.continuous_exp.comp_continuousOn
      (physicalTargetScalar_smoothOn S S.a S.a_smooth.contDiffOn).continuousOn).mono hsub
  obtain ⟨y,hy,hyM,hypos,hB,hbound⟩ := doubling_selection hk hR hM
    (fun y _=> (Real.exp_pos _).le) hlarge
  let r := Real.exp (-physicalTargetScalar S S.a y)
  have hr : 0<r := Real.exp_pos _
  have hrM : r=(M y)⁻¹ := Real.exp_neg _
  have hrx : r≤Real.exp (-physicalTargetScalar S S.a x) := by
    rw [Real.exp_neg]
    change r≤(M x)⁻¹
    rw [hrM]
    exact (inv_le_inv₀ hypos (Real.exp_pos _)).2 hyM
  have hcenter := blowupFields_center (S:=S) (T:=T) (r:=r) (hsub hy)
  refine ⟨y,hy,r,hr,rfl,hrx,hcenter.2.2.2 rfl,hcenter.1,?_⟩
  intro z hz
  have hz' := blowupAffine_mem_ball (z₀:=y) hr hz
  have hb : blowupAffine y r z∈closedBall y (k/M y) := by
    apply mem_closedBall.mpr
    have H := mem_ball.mp hz'
    have hrad : r*k=k/M y := by rw [hrM,div_eq_mul_inv,mul_comm]
    rw [hrad] at H
    exact H.le
  refine ⟨hsub (hB hb),?_⟩
  have he := hbound (blowupAffine y r z) hb
  have he' : M (blowupAffine y r z)*r≤2 := by
    calc
      _=M (blowupAffine y r z)/M y := by rw [div_eq_mul_inv,←hrM]
      _≤2 := (div_le_iff₀ hypos).2 he
  apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).2
  rw [blowupSigma_eq,Real.exp_add,Real.exp_log hr]
  exact he'

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
