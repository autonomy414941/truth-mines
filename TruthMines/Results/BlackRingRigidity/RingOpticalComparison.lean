/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingHorizonInput
public import TruthMines.Results.BlackRingRigidity.RingOpticalFlux

/-! Identify the optical scalars with the actual compared Cartesian jets. -/

@[expose] public noncomputable section
open Set Matrix
open scoped ContDiff
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.MyersPerryRigidity (coords)
open TruthMines.Results.MyersPerryRigidity.Multiplier
open TruthMines.Results.MyersPerryRigidity.Optics (cov)
namespace TruthMines.Results.BlackRingRigidity.RingOptics
open TruthMines.Results.BlackRingRigidity.RingModel
open TruthMines.Results.BlackRingRigidity.RingComparison (jetNorm jetTime jetNorm_state jetTime_state HorizonInput)
open TruthMines.Results.MyersPerryRigidity.Comparison (state full)

variable {ν : ℝ} {g : MetricField} {U : Set E} {x : Vec5}

theorem normSq_coord (ν : ℝ) (g : MetricField) (x : Vec5) :
    normSq ν (g ∘ coords) x=jetNorm ν (state g (coords x) 0) := by
  rw [jetNorm_state,form_dot]
  unfold normSq pair grad
  change ((g (coords x))⁻¹ *ᵥ cov (level ν) x) ⬝ᵥ cov (level ν) x=_
  rw [dotProduct_comm,cov_level]

theorem time_coord (ν : ℝ) (g : MetricField) (x : Vec5) :
    grad (g ∘ coords) (level ν) x 0=jetTime ν (state g (coords x) 0) := by
  rw [jetTime_state,form_dot]
  change ((g (coords x))⁻¹ *ᵥ cov (level ν) x) 0=_
  rw [cov_level]
  simp [e,dotProduct,Pi.single_apply]

theorem speed_coord (hν : 0<ν) (h : StationaryVacuum ν g U)
    (hx : 1≤level ν x) :
    speed ν (g ∘ coords) x=RingComparison.rate ν (jetNorm ν) (coords x) 0 (full g (coords x)) := by
  have he : normSq ν (g ∘ coords)=(fun y=>jetNorm ν (state g y 0)) ∘ coords :=
    funext (normSq_coord ν g)
  rw [speed,rate,he,coords.comp_right_fderiv,ContinuousLinearMap.comp_apply,ray]
  simp only [ContinuousLinearEquiv.coe_coe,coords.apply_symm_apply]
  exact (RingComparison.rate_eq hν h (RingComparison.cd_jetNorm hν) hx 0).symm

theorem speed_pos (hν : 0<ν) (h : StationaryVacuum ν g U) (hi : HorizonInput ν g)
    (hx : level ν x=1) : 0<speed ν (g ∘ coords) x := by
  rw [speed_coord hν h (by rw [hx])]
  exact hi.slope_pos _ hx

theorem time_pos (hi : HorizonInput ν g) (hx : level ν x=1) :
    0<grad (g ∘ coords) (level ν) x 0 := by
  rw [time_coord]
  exact hi.time_pos _ hx

end TruthMines.Results.BlackRingRigidity.RingOptics
