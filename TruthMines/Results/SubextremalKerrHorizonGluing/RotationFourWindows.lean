module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RotationPulseTime

/-!
# Exact four physical rotation windows

The starting points have exponential weights 1, 2, 3 and 4.
A short positive common duration makes their compact supports
disjoint. The sum of physical time memories has no symmetric part.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation

open TruthMines.BlackHoleUniqueness

def oneWindowMemory (A : Pt2→ℝ) (o τ σ δ : ℝ) (p : Pt2) (i j : Fin 2) :=
  memory o (o+τ) (velocity (localRho A o τ) (localPhase o τ σ δ) i j) p

def fourWindowMemory (A : Pt2→ℝ) (o τ σ : ℝ) (p : Pt2) (i j : Fin 2) :=
  oneWindowMemory A o τ σ 0 p i j+
    oneWindowMemory A (o+Real.log 2) τ σ Real.pi p i j+
    oneWindowMemory A (o+Real.log 3) τ σ Real.pi p i j+
    oneWindowMemory A (o+Real.log 4) τ σ 0 p i j

lemma oneWindowMemory_value {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : 0<τ) (o σ δ : ℝ) (p : Pt2) (i j : Fin 2) :
    oneWindowMemory A o τ σ δ p i j =
      Real.exp o*expReading τ (fun t=>logarithmicVelocity (pulseRho (A p) t)
        (σ*turnPhase t+δ) (deriv (pulseRho (A p)) t) (deriv (fun u=>σ*turnPhase u) t) i j) := by
  unfold oneWindowMemory
  rw [localMemory_rescale hA hτ.ne']
  have h (t : ℝ) : deriv (fun u=>σ*turnPhase u+δ) t=deriv (fun u=>σ*turnPhase u) t :=
    (((turnPhase_smooth.differentiable (by simp) t).hasDerivAt.const_mul σ).add_const δ).deriv.trans
      (((turnPhase_smooth.differentiable (by simp) t).hasDerivAt.const_mul σ).deriv.symm)
  simp_rw [h]

theorem fourWindowMemory_value {A : Pt2→ℝ} (hA : ContDiff ℝ smoothOrder A)
    {τ : ℝ} (hτ : 0<τ) (o σ : ℝ) (p : Pt2) (i j : Fin 2) :
    fourWindowMemory A o τ σ p i j=
      Real.exp o*(σ*expTurnFactor τ*(A p)^2)*(!![0,-1;1,0]:Matrix (Fin 2) (Fin 2) ℝ) i j := by
  unfold fourWindowMemory
  simp_rw [oneWindowMemory_value hA hτ,add_zero,Real.exp_add,
    Real.exp_log (by norm_num : 0<(2:ℝ)),Real.exp_log (by norm_num : 0<(3:ℝ)),
    Real.exp_log (by norm_num : 0<(4:ℝ))]
  have h := expPole_memory τ (A p) σ i j
  unfold expFour at h
  linear_combination Real.exp o*h

lemma fourWindow_times_separated {τ : ℝ} (hτ : τ<Real.log (4/3)) (o : ℝ) :
    o+τ<o+Real.log 2 ∧
    o+Real.log 2+τ<o+Real.log 3 ∧
    o+Real.log 3+τ<o+Real.log 4 := by
  have h₁ : Real.log (4/3)<Real.log 2 := Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  have h₂ : Real.log (4/3)<Real.log (3/2) := Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  rw [Real.log_div (by norm_num : (3:ℝ)≠0) (by norm_num : (2:ℝ)≠0)] at h₂
  rw [Real.log_div (by norm_num : (4:ℝ)≠0) (by norm_num : (3:ℝ)≠0)] at hτ
  constructor
  · linarith [Real.log_div (by norm_num : (4:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
  constructor
  · linarith [Real.log_div (by norm_num : (4:ℝ)≠0) (by norm_num : (3:ℝ)≠0)]
  · linarith

end TruthMines.SubextremalKerrHorizonGluing.Optics.Rotation
