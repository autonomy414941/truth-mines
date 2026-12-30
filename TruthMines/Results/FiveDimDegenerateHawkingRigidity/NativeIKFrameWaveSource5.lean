/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.TorusCurvaturePullback5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

/-- Regard the literal coordinate curvature field as a mixed tensor with
three covariant slots, in the existing connection's slot order. -/
def ikTensorField13_5 (T : Tensor13Field5) : Vec5 → IKTensor5 3 :=
  fun x k i => T x k (i 0) (i 1) (i 2)

def ikTensorField14_5
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) :
    Vec5 → IKTensor5 4 :=
  fun x k i => T x (i 0) k (i 1) (i 2) (i 3)

lemma nativeIKDerivative13_eq5 (g : Sym2Field5) (T : Tensor13Field5)
    (x : Vec5) (k : Fin 5) (i : Fin 4 → Fin 5) :
    nativeTensorDerivative5 g (ikTensorField13_5 T) x k i =
      covDeriv13_5 g T x (i 0) k (i 1) (i 2) (i 3) := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot ikTensorField13_5 covDeriv13_5
  rw [Fin.sum_univ_three]
  simp [Fin.tail,Function.update,pderiv5,christoffel5]
  rw [show pderiv5=Coordinate.partialAlong basisVec5 from rfl]
  ring

private lemma nativeIKDerivative14_eq5 (g : Sym2Field5)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (k : Fin 5) (i : Fin 5 → Fin 5) :
    nativeTensorDerivative5 g (ikTensorField14_5 T) x k i =
      covDeriv14_5 g T x (i 0) (i 1) k (i 2) (i 3) (i 4) := by
  unfold nativeTensorDerivative5 coordinateCovariant covariantSlot ikTensorField14_5 covDeriv14_5
  rw [Fin.sum_univ_four]
  simp [Fin.tail,Function.update,pderiv5,christoffel5]
  rw [show pderiv5=Coordinate.partialAlong basisVec5 from rfl]
  ring

/-- The actual coordinate wave operator on a type (1,3) field agrees
with the already-proved twice-covariant IK formula. -/
theorem nativeIKTensorWave_eq_cov14_5 (g : Sym2Field5) (T : Tensor13Field5)
    (x : Vec5) (k : Fin 5) (i : Fin 3 → Fin 5) :
    nativeTensorWave5 g (ikTensorField13_5 T) x k i =
      ∑ a : Fin 5, ∑ b : Fin 5, (g x)⁻¹ b a *
        covDeriv14_5 g (covDeriv13_5 g T) x b a k (i 0) (i 1) (i 2) := by
  have he : nativeTensorDerivative5 g (ikTensorField13_5 T) =
      ikTensorField14_5 (covDeriv13_5 g T) := by
    funext z r j
    exact nativeIKDerivative13_eq5 g T z r j
  unfold nativeTensorWave5
  rw [he,Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [nativeIKDerivative14_eq5]
    rfl

/-- The proved, actual derivative-loss-free coordinate IK wave equation
has exactly the pointwise algebraic RHS used by the frame contraction
and energy estimates. No equation or tensor model is added as a premise. -/
theorem nativeIKTensorWave_eq_frameRHS5
    {g : Sym2Field5} {Z : VecField5} {A : Sym2Field5} {Ω U : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 5, A z p q + A z q p = 0)
    {x : Vec5} (hx : x ∈ U) (k : Fin 5) (i : Fin 3 → Fin 5) :
    nativeTensorWave5 g (ikTensorField13_5 (ikModifiedCurvature5 g Z A)) x k i =
      ikFrameWaveRHS5 (nativeIKFrameWaveData5 g Z A x) k i := by
  rw [nativeIKTensorWave_eq_cov14_5]
  have h := ionescu_klainerman_modified_curvature_wave_equation hVac hOpenU hU_Ω
    hZ hA hA_skew hx k (i 0) (i 1) (i 2)
  dsimp only at h
  rw [h]
  simp only [ikFrameWaveRHS5, ikFrameTrace5, ikFrameMetricCorrection5,
    ikFrameBMatrix5, ikFrameWaveLeading5, ikFrameWaveTrailing5,
    ikFrameGammaEffective5, ikFrameCurvatureEffective5,
    ikFrameEndo3_5_apply, ikFrameDBDR5_apply, ikFrameBDDR5_apply,
    ikFrameGammaDR5_apply, ikFrameDPR5_apply, ikFramePDR5_apply, ikFramePenrose5_apply,
    nativeIKFrameWaveData5, nativeRiemannTensor5, nativeRiemannDerivTensor5,
    nativeRiemannDeriv2Tensor5, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.cons_zero, Matrix.cons_val_zero,
    endomorphAct13_5, christoffelAct14_5, penroseQuadForm5]
  rfl

/-- The wave equation in any actual invertible moving basis, expressed
entirely through the transformed geometric IK coefficients. -/
theorem nativeIKFrameWave_eq5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    {g : Sym2Field5} {Z : VecField5} {A : Sym2Field5} {Ω U : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 5, A z p q + A z q p = 0)
    {x : Vec5} (hx : x ∈ U) :
    frameTensor F (nativeTensorWave5 g (ikTensorField13_5 (ikModifiedCurvature5 g Z A)) x) =
      ikFrameWaveRHS5 (transformIKFrameWaveData5 F (nativeIKFrameWaveData5 g Z A x)) := by
  have h : nativeTensorWave5 g (ikTensorField13_5 (ikModifiedCurvature5 g Z A)) x =
      ikFrameWaveRHS5 (nativeIKFrameWaveData5 g Z A x) := by
    funext k i
    exact nativeIKTensorWave_eq_frameRHS5 hVac hOpenU hU_Ω hZ hA hA_skew hx k i
  rw [h, ikFrameWaveRHS_transform5 F hF]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
