/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalTargetCoordinates
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! # The actual analytic semilinear Euclidean target system

The right-hand side is an explicit real analytic jet function on the
open set of positive radius. The genuine four-component physical
field satisfies the actual Mathlib Laplacian equation, with no
elliptic analytic regularity assumption or unadopted external
regularity module. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The genuine value-and-first-Fréchet-derivative jet space. -/
abbrev TargetJet := E₄ × (E₂ →L[ℝ] E₄)

/-- The positive-radius open jet domain. -/
def targetJetDomain : Set TargetJet := {X | 0 < X.1 0}

theorem targetJetDomain_open : IsOpen targetJetDomain :=
  isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 4)).continuous.comp continuous_fst)

/-- The true coordinate gradient pairing for two target coordinates. -/
def targetJetGradientDot (X : TargetJet) (j k : Fin 4) : ℝ :=
  ∑ i : Fin 2, (X.2 (stdBasis i)) j * (X.2 (stdBasis i)) k

def targetJetPotential (Λ : ℝ) (X : TargetJet) : ℝ :=
  Λ * Real.exp (2*(X.1 2-X.1 1))

def targetJetTwistEnergy (X : TargetJet) : ℝ :=
  (1/4:ℝ)*Real.exp (-4*X.1 1)*targetJetGradientDot X 3 3

/-- The four explicit source components in the order ρ,p,q,Y. -/
def targetSemilinearComponents (Λ : ℝ) (X : TargetJet) : Fin 4 → ℝ :=
  ![-2*targetJetPotential Λ X*X.1 0,
    -targetJetGradientDot X 0 1/X.1 0-2*targetJetTwistEnergy X-targetJetPotential Λ X,
    -targetJetGradientDot X 1 1-targetJetTwistEnergy X-targetJetPotential Λ X,
    -targetJetGradientDot X 0 3/X.1 0+4*targetJetGradientDot X 1 3]

/-- Analytic right-hand side in the genuine Euclidean four-space. -/
def targetSemilinearRHS (Λ : ℝ) (X : TargetJet) : E₄ :=
  packTarget (targetSemilinearComponents Λ X)

private theorem analyticAt_targetJet_val (j : Fin 4) (X : TargetJet) :
    AnalyticAt ℝ (fun Z : TargetJet ↦ Z.1 j) X :=
  ((EuclideanSpace.proj (𝕜:=ℝ) j).comp
    (ContinuousLinearMap.fst ℝ E₄ (E₂ →L[ℝ] E₄))).analyticAt X

private theorem analyticAt_targetJet_deriv (i : Fin 2) (j : Fin 4) (X : TargetJet) :
    AnalyticAt ℝ (fun Z : TargetJet ↦ (Z.2 (stdBasis i)) j) X :=
  (((EuclideanSpace.proj (𝕜:=ℝ) j).comp
    (ContinuousLinearMap.apply ℝ E₄ (stdBasis i))).comp
      (ContinuousLinearMap.snd ℝ E₄ (E₂ →L[ℝ] E₄))).analyticAt X

theorem targetJetGradientDot_analyticAt (j k : Fin 4) (X : TargetJet) :
    AnalyticAt ℝ (fun Z ↦ targetJetGradientDot Z j k) X := by
  simp only [targetJetGradientDot,Fin.sum_univ_two]
  exact ((analyticAt_targetJet_deriv 0 j X).mul (analyticAt_targetJet_deriv 0 k X)).add
    ((analyticAt_targetJet_deriv 1 j X).mul (analyticAt_targetJet_deriv 1 k X))

theorem targetJetPotential_analyticAt (Λ : ℝ) (X : TargetJet) :
    AnalyticAt ℝ (targetJetPotential Λ) X := by
  unfold targetJetPotential
  exact analyticAt_const.mul ((analyticAt_const.mul
    ((analyticAt_targetJet_val 2 X).sub (analyticAt_targetJet_val 1 X))).rexp')

theorem targetJetTwistEnergy_analyticAt (X : TargetJet) :
    AnalyticAt ℝ targetJetTwistEnergy X := by
  unfold targetJetTwistEnergy
  exact (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_targetJet_val 1 X)).rexp')).mul
    (targetJetGradientDot_analyticAt 3 3 X)

/-- The actual analytic nonlinearity is analytic in both the value
and full first derivative, at every jet with positive radius. -/
theorem targetSemilinearRHS_analyticOnNhd (Λ : ℝ) :
    AnalyticOnNhd ℝ (targetSemilinearRHS Λ) targetJetDomain := by
  intro X hX
  have hr : X.1 0 ≠ 0 := ne_of_gt hX
  have hval (j : Fin 4) := analyticAt_targetJet_val j X
  have hd (j k : Fin 4) := targetJetGradientDot_analyticAt j k X
  have hp := targetJetPotential_analyticAt Λ X
  have hN := targetJetTwistEnergy_analyticAt X
  have hc (j : Fin 4) : AnalyticAt ℝ (fun Z ↦ targetSemilinearComponents Λ Z j) X := by
    fin_cases j
    · exact (analyticAt_const.mul hp).mul (hval 0)
    · exact (((hd 0 1).neg.div (hval 0) hr).sub (analyticAt_const.mul hN)).sub hp
    · exact ((hd 1 1).neg.sub hN).sub hp
    · exact ((hd 0 3).neg.div (hval 0) hr).add (analyticAt_const.mul (hd 1 3))
  have hvec : AnalyticAt ℝ (targetSemilinearComponents Λ) X := AnalyticAt.pi hc
  exact (packTarget.analyticAt _).comp hvec

/-- The value and actual Fréchet derivative of the genuine
four-component target. -/
def actualPhysicalTargetJet (S : Space) (T : GlobalTwist S) (z : E₂) : TargetJet :=
  (actualPhysicalTarget S T z,fderiv ℝ (actualPhysicalTarget S T) z)

theorem actualPhysicalTargetJet_mem_domain (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) :
    actualPhysicalTargetJet S T z ∈ targetJetDomain :=
  actualPhysicalTarget_rho_pos S T hz

theorem actualPhysicalTargetJet_dot (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) (j k : Fin 4) :
    targetJetGradientDot (actualPhysicalTargetJet S T z) j k =
      targetGradientDot S.μ (targetComponent (actualTargetBackground S T) j)
        (targetComponent (actualTargetBackground S T) k) (physicalTargetPoint S z) := by
  unfold targetJetGradientDot actualPhysicalTargetJet targetGradientDot
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPhysicalTarget_fderiv_coord S T hz i j,actualPhysicalTarget_fderiv_coord S T hz i k]

theorem actualPhysicalTargetJet_potential (S : Space) (T : GlobalTwist S) (z : E₂) :
    targetJetPotential S.Λ (actualPhysicalTargetJet S T z) =
      targetPotential (actualTargetBackground S T) (physicalTargetPoint S z) := rfl

theorem actualPhysicalTargetJet_twistEnergy (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) :
    targetJetTwistEnergy (actualPhysicalTargetJet S T z) =
      targetTwistEnergy S.μ (actualTargetBackground S T) (physicalTargetPoint S z) := by
  unfold targetJetTwistEnergy targetTwistEnergy
  rw [actualPhysicalTargetJet_dot S T hz 3 3]
  rfl

/-- The actual four-dimensional physical target field satisfies the
genuine constant-principal Euclidean semilinear Laplacian system.
Every local equation is derived from the existing actual vacuum
Routhian equations. -/
theorem actualPhysicalTarget_semilinear (S : Space) (T : GlobalTwist S)
    {z : E₂} (hz : z ∈ interiorDomain2 S) :
    Δ (actualPhysicalTarget S T) z =
      targetSemilinearRHS S.Λ (actualPhysicalTargetJet S T z) := by
  let p := physicalTargetPoint S z
  let A := actualTargetBackground S T
  have hp : p ∈ Exterior := physicalTargetPoint_mem_exterior S hz
  have hO : IsOpen Exterior := isOpen_Ioo.prod isOpen_Ioo
  have ρs : ContDiffAt ℝ ∞ A.ρ p := (nativeRegularFields S T).rho_smooth.contDiffAt
  have ps : ContDiffAt ℝ ∞ A.p p :=
    (nativeRegularFields S T).logAxial_smoothOn.contDiffAt (hO.mem_nhds hp)
  have Ys : ContDiffAt ℝ ∞ A.Y p := T.smooth.contDiffAt
  have hρ : 0 < A.ρ p := actualPhysicalTarget_rho_pos S T hz
  obtain ⟨hR,hP,hQ,hY⟩ := targetEquations_semilinear S.μ A ρs ps Ys hρ
    (actualTargetBackground_equations S T hp)
  ext j
  rw [actualPhysicalTarget_laplacian_coord S T hz j]
  change _ = targetSemilinearComponents S.Λ (actualPhysicalTargetJet S T z) j
  fin_cases j
  · change laplacian S.μ A.ρ p =
      -2*targetJetPotential S.Λ (actualPhysicalTargetJet S T z)*A.ρ p
    rw [actualPhysicalTargetJet_potential]
    exact hR
  · change laplacian S.μ A.p p =
      -targetJetGradientDot (actualPhysicalTargetJet S T z) 0 1/A.ρ p -
        2*targetJetTwistEnergy (actualPhysicalTargetJet S T z) -
        targetJetPotential S.Λ (actualPhysicalTargetJet S T z)
    rw [actualPhysicalTargetJet_dot S T hz,actualPhysicalTargetJet_twistEnergy S T hz,
      actualPhysicalTargetJet_potential]
    exact hP
  · change laplacian S.μ A.q p =
      -targetJetGradientDot (actualPhysicalTargetJet S T z) 1 1 -
        targetJetTwistEnergy (actualPhysicalTargetJet S T z) -
        targetJetPotential S.Λ (actualPhysicalTargetJet S T z)
    rw [actualPhysicalTargetJet_dot S T hz,actualPhysicalTargetJet_twistEnergy S T hz,
      actualPhysicalTargetJet_potential]
    exact hQ
  · change laplacian S.μ A.Y p =
      -targetJetGradientDot (actualPhysicalTargetJet S T z) 0 3/A.ρ p +
        4*targetJetGradientDot (actualPhysicalTargetJet S T z) 1 3
    rw [actualPhysicalTargetJet_dot S T hz,actualPhysicalTargetJet_dot S T hz]
    exact hY

/-- The precise smooth-field and analytic-source input for classical
analytic regularity, with an actual open domain and positive-radius
jet range. Analyticity of the solution is not assumed or claimed
here; it is the separate analytic regularity theorem. -/
theorem actualPhysicalTarget_analytic_system (S : Space) (T : GlobalTwist S) :
    IsOpen (interiorDomain2 S) ∧
    ContDiffOn ℝ ∞ (actualPhysicalTarget S T) (interiorDomain2 S) ∧
    AnalyticOnNhd ℝ (targetSemilinearRHS S.Λ) targetJetDomain ∧
    (∀ z ∈ interiorDomain2 S, actualPhysicalTargetJet S T z ∈ targetJetDomain ∧
      Δ (actualPhysicalTarget S T) z = targetSemilinearRHS S.Λ (actualPhysicalTargetJet S T z)) :=
  ⟨interiorDomain2_open S,actualPhysicalTarget_smoothOn S T,
    targetSemilinearRHS_analyticOnNhd S.Λ,
    fun _ hz ↦ ⟨actualPhysicalTargetJet_mem_domain S T hz,actualPhysicalTarget_semilinear S T hz⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
