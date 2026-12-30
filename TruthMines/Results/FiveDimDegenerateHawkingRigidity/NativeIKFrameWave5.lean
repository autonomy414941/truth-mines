/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameContractions5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKModifiedCurvatureWave5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped BigOperators ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

/-- All pointwise tensors entering the derivative-loss-free IK curvature wave RHS.
The inverse metric is type (2,0); every remaining field has one upper index
and the indicated ordered covariant slots. -/
structure IKFrameWaveData5 where
  invMetric : Matrix (Fin 5) (Fin 5) ℝ
  R : IKTensor5 3
  dR : IKTensor5 4
  ddR : IKTensor5 5
  B : IKTensor5 1
  dB : IKTensor5 2
  P : IKTensor5 2
  dP : IKTensor5 3
  W : IKTensor5 3

/-- Coordinate coefficients of the actual geometric IK fields. -/
def nativeIKFrameWaveData5 (g : Sym2Field5) (Z : VecField5) (A : Sym2Field5)
    (x : Vec5) : IKFrameWaveData5 where
  invMetric := (g x)⁻¹
  R := nativeRiemannTensor5 g x
  dR := nativeRiemannDerivTensor5 g x
  ddR := nativeRiemannDeriv2Tensor5 g x
  B := fun k i => ikDeformB5 g Z A x k (i 0)
  dB := fun k i => covDeriv11_5 g (ikDeformB5 g Z A) x (i 0) k (i 1)
  P := fun k i => ikCurlP5 g Z A x k (i 0) (i 1)
  dP := fun k i => covDeriv12_5 g (ikCurlP5 g Z A) x (i 0) k (i 1) (i 2)
  W := fun k i => ikModifiedCurvature5 g Z A x k (i 0) (i 1) (i 2)

/-- Change to a frame whose columns are B: coordinate vector = B·frame vector.
The contravariant metric uses B⁻¹ on *both* upper slots. -/
def transformIKFrameWaveData5 (F : Matrix (Fin 5) (Fin 5) ℝ)
    (d : IKFrameWaveData5) : IKFrameWaveData5 where
  invMetric := F⁻¹ * d.invMetric * (F⁻¹).transpose
  R := frameTensor F d.R
  dR := frameTensor F d.dR
  ddR := frameTensor F d.ddR
  B := frameTensor F d.B
  dB := frameTensor F d.dB
  P := frameTensor F d.P
  dP := frameTensor F d.dP
  W := frameTensor F d.W

def ikFrameBMatrix5 (B : IKTensor5 1) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun k l => B k ![l]

def ikFrameMetricCorrection5 (d : IKFrameWaveData5) : Matrix (Fin 5) (Fin 5) ℝ :=
  ikFrameBMatrix5 d.B * d.invMetric + d.invMetric * (ikFrameBMatrix5 d.B).transpose

def ikFrameGammaEffective5 (d : IKFrameWaveData5) : IKTensor5 2 :=
  fun k i => d.dB k i + (1/2:ℝ)*d.P k ![i 1,i 0]

def ikFrameCurvatureEffective5 (d : IKFrameWaveData5) : IKTensor5 3 :=
  fun k i => d.W k i - ikFrameEndo3_5 d.B d.R k i

/-- Contract exactly the two covariant derivative slots (β,α). -/
def ikFrameTrace5 (G : Matrix (Fin 5) (Fin 5) ℝ) (T : IKTensor5 5) :
    IKTensor5 3 :=
  fun k i => ∑ a : Fin 5, ∑ b : Fin 5, G b a * T k (Fin.cons b (Fin.cons a i))

def ikFrameWaveLeading5 (d : IKFrameWaveData5) : IKTensor5 5 :=
  fun k i => d.ddR k i + ikFramePenrose5 d.R d.R k i

def ikFrameWaveTrailing5 (d : IKFrameWaveData5) : IKTensor5 5 :=
  fun k i =>
    ikFrameDBDR5 d.dB d.dR k i +
    ikFrameBDDR5 d.B d.ddR k i -
    ikFrameGammaDR5 (ikFrameGammaEffective5 d) d.dR k i -
    ikFrameDPR5 (fun r j => (1/2:ℝ)*d.dP r j) d.R k i -
    ikFramePDR5 (fun r j => (1/2:ℝ)*d.P r j) d.dR k i -
    ikFramePenrose5 (ikFrameCurvatureEffective5 d) d.R k i -
    ikFramePenrose5 d.R (ikFrameCurvatureEffective5 d) k i

/-- All differentiated and algebraic terms in the exact IK wave RHS. -/
def ikFrameWaveRHS5 (d : IKFrameWaveData5) : IKTensor5 3 :=
  fun k i => ikFrameTrace5 (ikFrameMetricCorrection5 d) (ikFrameWaveLeading5 d) k i +
    ikFrameTrace5 d.invMetric (ikFrameWaveTrailing5 d) k i

private lemma frameTensor_add_fun5 {n : ℕ} (F : Matrix (Fin 5) (Fin 5) ℝ)
    (T U : IKTensor5 n) :
    frameTensor F (fun r j => T r j+U r j) =
      fun r j => frameTensor F T r j+frameTensor F U r j :=
  funext fun k => funext fun i => frameTensor_add5 F T U k i

private lemma frameTensor_sub_fun5 {n : ℕ} (F : Matrix (Fin 5) (Fin 5) ℝ)
    (T U : IKTensor5 n) :
    frameTensor F (fun r j => T r j-U r j) =
      fun r j => frameTensor F T r j-frameTensor F U r j :=
  funext fun k => funext fun i => frameTensor_sub5 F T U k i

private lemma frameTensor_const_mul_fun5 {n : ℕ} (F : Matrix (Fin 5) (Fin 5) ℝ)
    (c : ℝ) (T : IKTensor5 n) :
    frameTensor F (fun r j => c*T r j) =
      fun r j => c*frameTensor F T r j :=
  funext fun k => funext fun i => frameTensor_const_mul5 F c T k i

/-- The single covariant slot of B is the usual mixed endomorphism matrix. -/
theorem ikFrameBMatrix_transform5 (F : Matrix (Fin 5) (Fin 5) ℝ)
    (B : IKTensor5 1) :
    ikFrameBMatrix5 (frameTensor F B) = F⁻¹ * ikFrameBMatrix5 B * F := by
  ext k l
  unfold ikFrameBMatrix5 frameTensor mixedPull vectorPush lowerPull
  simp_rw [sum_fin_cons]
  have h0 (f : (Fin 0 → Fin 5) → ℝ) : (∑ j, f j) = f (fun i => Fin.elim0 i) :=
    Fintype.sum_unique _
  simp_rw [h0]
  unfold lowerWeight
  simp only [Fin.prod_univ_one, Fin.cons_zero, Matrix.cons_val_zero, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (∑ r : Fin 5, F⁻¹ k r*(F s l*B r (Fin.cons s (fun i : Fin 0 => Fin.elim0 i)))) =
    (∑ r : Fin 5, F⁻¹ k r*B r ![s])*F s l
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have he : (Fin.cons s (fun i : Fin 0 => Fin.elim0 i)) = ![s] := by
    funext z; fin_cases z; rfl
  rw [he]
  ring

private lemma frameInverse_cancel5 (F G : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) :
    F * (F⁻¹ * G * (F⁻¹).transpose) * F.transpose = G := by
  have h := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)
  have ht : (F⁻¹).transpose * F.transpose = 1 := by
    rw [←Matrix.transpose_mul,h,Matrix.transpose_one]
  calc
    _ = (F*F⁻¹)*G*((F⁻¹).transpose*F.transpose) := by noncomm_ring
    _ = _ := by rw [h,ht,Matrix.one_mul,Matrix.mul_one]

theorem ikFrameMetricCorrection_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) (d : IKFrameWaveData5) :
    ikFrameMetricCorrection5 (transformIKFrameWaveData5 F d) =
      F⁻¹ * ikFrameMetricCorrection5 d * (F⁻¹).transpose := by
  unfold ikFrameMetricCorrection5
  change ikFrameBMatrix5 (frameTensor F d.B)*(F⁻¹*d.invMetric*(F⁻¹).transpose)+
    (F⁻¹*d.invMetric*(F⁻¹).transpose)*(ikFrameBMatrix5 (frameTensor F d.B)).transpose = _
  rw [ikFrameBMatrix_transform5, Matrix.transpose_mul, Matrix.transpose_mul]
  have h := Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF)
  have ht : (F⁻¹).transpose * F.transpose = 1 := by
    rw [←Matrix.transpose_mul,h,Matrix.transpose_one]
  calc
    _ = F⁻¹*ikFrameBMatrix5 d.B*(F*F⁻¹)*d.invMetric*(F⁻¹).transpose +
      F⁻¹*d.invMetric*((F⁻¹).transpose*F.transpose)*(ikFrameBMatrix5 d.B).transpose*(F⁻¹).transpose := by
        noncomm_ring
    _ = _ := by
      rw [h,ht,Matrix.mul_one,Matrix.mul_one]
      noncomm_ring

theorem ikFrameTrace_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0)
    (G : Matrix (Fin 5) (Fin 5) ℝ) (T : IKTensor5 5) :
    frameTensor F (ikFrameTrace5 G T) =
      ikFrameTrace5 (F⁻¹*G*(F⁻¹).transpose) (frameTensor F T) := by
  funext k i
  have h := frameTensor_trace_slot5 (n := 3) (F⁻¹*G*(F⁻¹).transpose) F T k i
  rw [frameInverse_cancel5 F G hF] at h
  have he (M : Matrix (Fin 5) (Fin 5) ℝ) (U : IKTensor5 5) :
      ikFrameTrace5 M U = fun r j =>
        ∑ b : Fin 5, ∑ a : Fin 5, M b a * U r (Fin.cons b (Fin.cons a j)) := by
    funext r j
    exact Finset.sum_comm
  rw [he G T, he _ _]
  exact h.symm

private lemma ikSwapSlots5 (i : Fin 2 → Fin 5) :
    ![i 1,i 0] = i ∘ Equiv.swap (0 : Fin 2) 1 := by
  funext j; fin_cases j <;> rfl

theorem ikFrameGammaEffective_transform5 (F : Matrix (Fin 5) (Fin 5) ℝ)
    (d : IKFrameWaveData5) :
    frameTensor F (ikFrameGammaEffective5 d) =
      ikFrameGammaEffective5 (transformIKFrameWaveData5 F d) := by
  funext k i
  unfold ikFrameGammaEffective5
  simp only [ikSwapSlots5,frameTensor_add5,frameTensor_const_mul5,frameTensor_reindex5]
  rfl

theorem ikFrameCurvatureEffective_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) (d : IKFrameWaveData5) :
    frameTensor F (ikFrameCurvatureEffective5 d) =
      ikFrameCurvatureEffective5 (transformIKFrameWaveData5 F d) := by
  unfold ikFrameCurvatureEffective5
  rw [frameTensor_sub_fun5,frameTensor_ikFrameEndo3_5 F hF]
  rfl

theorem ikFrameWaveLeading_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) (d : IKFrameWaveData5) :
    frameTensor F (ikFrameWaveLeading5 d) =
      ikFrameWaveLeading5 (transformIKFrameWaveData5 F d) := by
  unfold ikFrameWaveLeading5
  rw [frameTensor_add_fun5,frameTensor_ikFramePenrose5 F hF]
  rfl

theorem ikFrameWaveTrailing_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) (d : IKFrameWaveData5) :
    frameTensor F (ikFrameWaveTrailing5 d) =
      ikFrameWaveTrailing5 (transformIKFrameWaveData5 F d) := by
  unfold ikFrameWaveTrailing5
  simp only [frameTensor_sub_fun5,frameTensor_add_fun5,
    frameTensor_ikFrameDBDR5 F hF, frameTensor_ikFrameBDDR5 F hF,
    frameTensor_ikFrameGammaDR5 F hF, frameTensor_ikFrameDPR5 F hF,
    frameTensor_ikFramePDR5 F hF, frameTensor_ikFramePenrose5 F hF,
    ikFrameGammaEffective_transform5, ikFrameCurvatureEffective_transform5 F hF,
    frameTensor_const_mul_fun5]
  rfl

/-- Every tensor contraction of the actual algebraic wave RHS transforms
with the true frame metric and the genuine mixed tensor components. -/
theorem ikFrameWaveRHS_transform5
    (F : Matrix (Fin 5) (Fin 5) ℝ) (hF : F.det ≠ 0) (d : IKFrameWaveData5) :
    frameTensor F (ikFrameWaveRHS5 d) = ikFrameWaveRHS5 (transformIKFrameWaveData5 F d) := by
  unfold ikFrameWaveRHS5
  rw [frameTensor_add_fun5, ikFrameTrace_transform5 F hF, ikFrameTrace_transform5 F hF,
    ikFrameWaveLeading_transform5 F hF, ikFrameWaveTrailing_transform5 F hF,
    ←ikFrameMetricCorrection_transform5 F hF]
  rfl

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
