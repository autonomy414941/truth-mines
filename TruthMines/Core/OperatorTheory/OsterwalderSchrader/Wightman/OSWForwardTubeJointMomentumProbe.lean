module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeTotalSpectrumProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeSupportCovarianceProbe

@[expose] public section

noncomputable section
open Set Complex Filter MeasureTheory
open scoped SchwartzMap FourierTransform BigOperators Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWForwardTubeBoundarySupport OSWForwardTubeSuffixDirection
open OSWForwardTubeSuffixSpectrum OSWForwardTubeTotalSpectrum OSWForwardTubeSupportCovariance
open WightmanLightConeProbe BorchersSchwartzProbe

namespace OSWForwardTubeJointMomentum

def totalMomentum (n : ℕ) (p : Flat n) : Euclidean4 :=
  ∑ i : Fin n,(flat n).symm p i

def suffixMomentum {k : ℕ} (j : Fin k) (p : Flat (k+1)) : Euclidean4 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (k+1)=>j.val < i.val), (flat (k+1)).symm p i

/-- Fourier momenta of the genuine translationally invariant absolute
distribution: zero total and a forward-cone sum at each suffix. -/
def absoluteSpectrum (k : ℕ) : Set (Flat (k+1)) :=
  {p | totalMomentum (k+1) p=0 ∧ ∀ j : Fin k, suffixMomentum j p∈WightmanLightConeProbe.forwardCone}

private theorem finset_eval_sum {ι : Type*} (s : Finset ι) (f : ι→Euclidean4) (i : Fin 4) :
    (∑ j∈s,f j) i=∑ j∈s,f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj,PiLp.add_apply,ih]

theorem suffix_axis_inner_eq {k : ℕ} (j : Fin k) (p : Flat (k+1)) :
    inner ℝ (suffixAxis j) p = ‖flat (k+1) (suffixTime j)‖⁻¹ * (suffixMomentum j p) 0 := by
  rw [suffixAxis,real_inner_smul_left,flat_inner_sum]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  unfold suffixMomentum
  rw [finset_eval_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : j.val < i.val
  · simp [suffixTime,hi,EuclideanSpace.inner_single_left]
  · simp [suffixTime,hi]

theorem diagonal_axis_inner_eq (k : ℕ) (j : Fin 4) (p : Flat (k+1)) :
    inner ℝ (diagonalAxis k j) p = ‖diagonalRaw k j‖⁻¹ * (totalMomentum (k+1) p) j := by
  rw [diagonalAxis,real_inner_smul_left,flat_inner_sum]
  congr 1
  unfold totalMomentum
  rw [finset_eval_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (flat (k+1)).symm (diagonalRaw k j) i=EuclideanSpace.single j 1 by rfl]
  simp [EuclideanSpace.inner_single_left]

@[simp] theorem suffixMomentum_blockLift {k : ℕ} (j : Fin k) (p : Flat (k+1))
    (A : Euclidean4≃L[ℝ]Euclidean4) :
    suffixMomentum j (blockLift (k+1) A p)=A (suffixMomentum j p) := by
  simp only [suffixMomentum,blockLift_slot,map_sum]

/-- The same full Wightman distribution has the forward-cone condition
in every relative momentum variable, not only in matrix coefficients of
the one common translation representation. -/
theorem joint_suffix_forward_spectrum {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (k : ℕ) :
    Distribution.dsupport (fun q : 𝓢(Flat (k+1),ℂ)=>flatBoundary W k (𝓕 q)) ⊆
      absoluteSpectrum k := by
  intro p hp
  refine ⟨?_,?_⟩
  · ext j
    have hP := diagonal_zero_frequency_support hW k j hp
    change inner ℝ (diagonalAxis k j) p=0 at hP
    rw [diagonal_axis_inner_eq] at hP
    have hn : ‖diagonalRaw k j‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (diagonalRaw_nonzero k j))
    exact (mul_eq_zero.mp hP).resolve_left hn
  · intro j
    have hDen : 0 < ‖flat (k+1) (suffixTime j)‖⁻¹ := by
      apply inv_pos.mpr
      apply norm_pos_iff.mpr
      intro hzero
      exact suffixTime_nonzero j ((flat (k+1)).injective (hzero.trans (map_zero _).symm))
    have hE := suffix_temporal_halfspace_support hW j hp
    change 0 ≤ inner ℝ (suffixAxis j) p at hE
    rw [suffix_axis_inner_eq] at hE
    have hP : 0 ≤ (suffixMomentum j p) 0 := by
      by_contra h
      exact (not_lt_of_ge hE) (mul_neg_of_pos_of_neg hDen (not_le.mp h))
    by_contra h
    obtain ⟨u,hu,r,hr,hneg⟩ := boost_separator hP h
    have hBp := flat_fourier_support_boost hInv k u hu r hr hp
    have hEb := suffix_temporal_halfspace_support hW j hBp
    change 0 ≤ inner ℝ (suffixAxis j)
      (blockLift (k+1) (boost u hu r hr.ne').toContinuousLinearEquiv p) at hEb
    rw [suffix_axis_inner_eq, suffixMomentum_blockLift] at hEb
    exact (not_lt_of_ge hEb) (mul_neg_of_pos_of_neg hDen hneg)

end OSWForwardTubeJointMomentum
