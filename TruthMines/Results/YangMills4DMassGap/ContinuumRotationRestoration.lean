/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.PlaneRotations.Density
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! # Restoration of actual scalar Euclidean rotations

The 3-4-5 rational plane rotation has infinite order by the
existing integral-trace argument. Actual coordinate permutation
matrices conjugate it to every coordinate plane. Density of the
resulting plane generators is the existing Givens-circle theorem.
On the Schwinger family, cutoff defect convergence and continuity
of the limiting orbit on the native group are explicit hypotheses. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
open TruthMines.Core.LinearAlgebra.PlaneRotations
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

def soFourToOrth : SO 4 →* Orth 4 where
  toFun A := ⟨A.val,(Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_soFourToOrth : Continuous soFourToOrth :=
  continuous_subtype_val.subtype_mk _

def coordinatePermutation (σ : Equiv.Perm (Fin 4)) : Orth 4 :=
  ⟨σ.permMatrix ℝ,by
    rw [Matrix.mem_orthogonalGroup_iff,Matrix.transpose_permMatrix,←Matrix.permMatrix_mul,
      inv_mul_cancel,Matrix.permMatrix_one]⟩

def singlePythagoreanRotation : SO 4 :=
  circlePlaneHom 0 1 (by decide) pythagoreanCircle

private theorem exists_coordinate_permutation (i j : Fin 4) (h : i≠j) :
    ∃ σ : Equiv.Perm (Fin 4),σ 0=i ∧ σ 1=j := by
  let a := Equiv.swap (0:Fin 4) i
  have h0 : a 0=i := Equiv.swap_apply_left _ _
  have h1 : a 1≠i := by
    intro H
    exact (by decide : (1:Fin 4)≠0) (a.injective (H.trans h0.symm))
  let b := Equiv.swap (a 1) j
  refine ⟨a.trans b,?_ ,?_⟩
  · change b (a 0)=i
    rw [h0]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm h
  · change b (a 1)=j
    exact Equiv.swap_apply_left _ _

/-- Conjugation by the actual permutation matrices takes the
original ordered plane to the desired ordered plane. -/
theorem single_rotation_conjugate (i j : Fin 4) (h : i≠j) :
    ∃ σ : Equiv.Perm (Fin 4),
      coordinatePermutation σ⁻¹ * soFourToOrth singlePythagoreanRotation * coordinatePermutation σ =
        soFourToOrth (circlePlaneHom i j h pythagoreanCircle) := by
  obtain ⟨σ,h0,h1⟩ := exists_coordinate_permutation i j h
  refine ⟨σ,?_⟩
  apply Subtype.ext
  change (σ⁻¹).permMatrix ℝ * planeRotation (0:Fin 4) 1
    (pythagoreanCircle:ℂ).re (pythagoreanCircle:ℂ).im * σ.permMatrix ℝ=
      planeRotation i j (pythagoreanCircle:ℂ).re (pythagoreanCircle:ℂ).im
  rw [PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  ext r k
  simp only [Matrix.submatrix_apply,id_eq,Equiv.Perm.inv_def,planeRotation]
  have e0 (x : Fin 4) : σ.symm x=0 ↔ x=i := by
    rw [←h0,Equiv.symm_apply_eq]
  have e1 (x : Fin 4) : σ.symm x=1 ↔ x=j := by
    rw [←h1,Equiv.symm_apply_eq]
  simp only [e0,e1,Equiv.apply_eq_iff_eq]

/-- Single-angle restoration at the level of the actual matrix
groups. Only closedness on SO(4) is required; the invariance under
coordinate permutations is in O(4), including odd ones. -/
theorem single_rotation_restores_SO4 (K : Subgroup (Orth 4))
    (hclosed : IsClosed ((K.comap soFourToOrth : Subgroup (SO 4)):Set (SO 4)))
    (hperm : ∀ σ : Equiv.Perm (Fin 4),coordinatePermutation σ∈K)
    (hbase : soFourToOrth singlePythagoreanRotation∈K) :
    ∀ R:SO 4,soFourToOrth R∈K := by
  let H := K.comap soFourToOrth
  have hgen : generatedPlaneGroup (n:=4) pythagoreanCircle≤H := by
    unfold generatedPlaneGroup
    apply (Subgroup.closure_le H).mpr
    rintro A ⟨i,j,hij,rfl⟩
    obtain ⟨σ,E⟩ := single_rotation_conjugate i j hij.ne
    change soFourToOrth (circlePlaneHom i j hij.ne pythagoreanCircle)∈K
    rw [←E]
    exact K.mul_mem (K.mul_mem (hperm σ⁻¹) hbase) (hperm σ)
  have hd := dense_generatedPlaneGroup (n:=4) pythagoreanCircle pythagoreanCircle_pow_ne_one
  intro R
  exact (hclosed.closure_subset_iff.mpr hgen) (hd R)

private abbrev B4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- Every determinant-one Euclidean linear isometry is represented
by a native SO(4) matrix, using the real orthonormal basis. -/
theorem soFour_represents (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (hR : LinearMap.det R.toLinearEquiv.toLinearMap=1) :
    ∃ A:SO 4,orthToLinearIsometryEquiv (soFourToOrth A)=R := by
  let M := LinearMap.toMatrix B4 B4 R.toLinearEquiv.toLinearMap
  have hO : M∈Orth 4 :=
    R.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 4) ℝ)
  have hd : M.det=1 := by
    unfold M
    rw [LinearMap.det_toMatrix,hR]
  let A : SO 4 := ⟨M,Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO,hd⟩⟩
  refine ⟨A,?_⟩
  ext v i
  rw [orthToLinearIsometryEquiv_apply,orthApply_coord]
  change (∑ j:Fin 4,M i j*v.ofLp j)=(R v).ofLp i
  have H := congrFun (LinearMap.toMatrix_mulVec_repr B4 B4 R.toLinearEquiv.toLinearMap v) i
  exact H

private theorem rotateTest_orth_one (n : ℕ) (f : Test n) :
    rotateTest n (orthToLinearIsometryEquiv (1:Orth 4)) f=f := by
  ext p
  simp only [rotateTest_apply,orthToLinearIsometryEquiv_apply,orthApply_one]

private theorem rotateTest_orth_mul (n : ℕ) (A B : Orth 4) (f : Test n) :
    rotateTest n (orthToLinearIsometryEquiv (A*B)) f=
      rotateTest n (orthToLinearIsometryEquiv B) (rotateTest n (orthToLinearIsometryEquiv A) f) := by
  ext p
  simp only [rotateTest_apply,orthToLinearIsometryEquiv_apply,orthApply_mul]

private def actualRotationStabilizer {L : Type*} (F : Family L) : Subgroup (Orth 4) where
  carrier := {A | ∀ n (w : Fin n→L) (f : Test n),F n w f=F n w (rotateTest n (orthToLinearIsometryEquiv A) f)}
  one_mem' := by
    intro n w f
    rw [rotateTest_orth_one]
  mul_mem' := by
    intro A B hA hB n w f
    rw [rotateTest_orth_mul]
    exact (hA n w f).trans (hB n w (rotateTest n (orthToLinearIsometryEquiv A) f))
  inv_mem' := by
    intro A hA n w f
    have H := hA n w (rotateTest n (orthToLinearIsometryEquiv A⁻¹) f)
    rw [←rotateTest_orth_mul,inv_mul_cancel,rotateTest_orth_one] at H
    exact H.symm

/-- The genuine Schwinger rotation axiom follows from asymptotic
cutoff covariance under the single rational Pythagorean rotation
and coordinate permutations. Continuity of the limiting orbit
is explicitly retained: this theorem is not a construction of
the pointwise Schwinger limit or its growth bound. -/
theorem schwinger_rotations_of_pythagorean_defects {L : Type*} {S : ℕ→Family L} {F : Family L}
    (hlim : PointwiseScaleConvergence S atTop F)
    (hCont : ∀ n (w : Fin n→L) (f : Test n),
      Continuous (fun A:SO 4=>F n w (rotateTest n (orthToLinearIsometryEquiv (soFourToOrth A)) f)))
    (hperm : ∀ σ : Equiv.Perm (Fin 4),∀ n (w : Fin n→L) (f : Test n),
      Tendsto (fun k=>S k n w f-S k n w (rotateTest n (orthToLinearIsometryEquiv
        (coordinatePermutation σ)) f)) atTop (𝓝 0))
    (hbase : ∀ n (w : Fin n→L) (f : Test n),
      Tendsto (fun k=>S k n w f-S k n w (rotateTest n (orthToLinearIsometryEquiv
        (soFourToOrth singlePythagoreanRotation)) f)) atTop (𝓝 0)) :
    ∀ n (w : Fin n→L) (f : Test n) (R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4),
      LinearMap.det R.toLinearEquiv.toLinearMap=1 → F n w f=F n w (rotateTest n R f) := by
  let K := actualRotationStabilizer F
  have hclosed : IsClosed ((K.comap soFourToOrth : Subgroup (SO 4)):Set (SO 4)) := by
    have E : ((K.comap soFourToOrth : Subgroup (SO 4)):Set (SO 4))=
        ⋂ n:ℕ,⋂ w:Fin n→L,⋂ f:Test n,{A:SO 4 | F n w f=
          F n w (rotateTest n (orthToLinearIsometryEquiv (soFourToOrth A)) f)} := by
      ext A
      simp only [Set.mem_iInter,Set.mem_ofPred_eq]
      rfl
    rw [E]
    exact isClosed_iInter fun n=>isClosed_iInter fun w=>isClosed_iInter fun f=>
      isClosed_eq continuous_const (hCont n w f)
  have Hperm (σ : Equiv.Perm (Fin 4)) : coordinatePermutation σ∈K := by
    intro n w f
    exact symmetry_defect_passes hlim w w f _ (hperm σ n w f)
  have Hbase : soFourToOrth singlePythagoreanRotation∈K := by
    intro n w f
    exact symmetry_defect_passes hlim w w f _ (hbase n w f)
  intro n w f R hR
  obtain ⟨A,rfl⟩ := soFour_represents R hR
  exact single_rotation_restores_SO4 K hclosed Hperm Hbase A n w f

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
