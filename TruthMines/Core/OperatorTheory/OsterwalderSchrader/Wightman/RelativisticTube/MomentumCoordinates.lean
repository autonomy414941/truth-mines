module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.MomentumSupport
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

/-! Exact all-suffix physical momentum coordinates, their summation by
parts, and norm control from the genuine total and relative momenta. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex
open scoped Topology BigOperators InnerProductSpace SchwartzMap FourierTransform
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

theorem flat_inner_sum {n : ℕ} (x y : AbsoluteTuple n) :
    inner ℝ (flat n x) (flat n y)=∑ i,inner ℝ (x i) (y i) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [flat,PiLp.inner_apply]

/-- The physical sum of all blocks numbered at least m in the same
fixed absolute coordinate space. -/
def suffixMomentumAfter (n m : ℕ) (p : Flat n) : Euclidean4 :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n=>m≤ i.val), (flat n).symm p i

theorem suffixMomentum_eq_sum (m n : ℕ) (p : Flat (m+n)) :
    suffixMomentum m n p=suffixMomentumAfter (m+n) m p := by
  apply ext_inner_right ℝ
  intro a
  calc
    _ = inner ℝ p (suffixLift m n a) := (suffixLift m n).adjoint_inner_left a p
    _ = inner ℝ (flat (m+n) ((flat (m+n)).symm p)) (flat (m+n) (absoluteSuffixLift m n a)) := by
      simp [suffixLift]
    _ = ∑ i,inner ℝ ((flat (m+n)).symm p i) (absoluteSuffixLift m n a i) := flat_inner_sum _ _
    _ = _ := by
      rw [suffixMomentumAfter,sum_inner,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · have hj : ¬m≤(Fin.castAdd n j).val := by simpa using not_le.mpr j.isLt
        simp [absoluteSuffixLift,hj]
      · have hj : m≤(Fin.natAdd m j).val := by simp
        simp [absoluteSuffixLift,hj]

theorem totalMomentum_eq_sum (n : ℕ) (p : Flat n) :
    totalMomentum n p=suffixMomentumAfter n 0 p := by
  apply ext_inner_right ℝ
  intro a
  calc
    _ = inner ℝ p (totalLift n a) := (totalLift n).adjoint_inner_left a p
    _ = inner ℝ (flat n ((flat n).symm p)) (flat n (fun _=>a)) := by simp [totalLift]
    _ = ∑ i,inner ℝ ((flat n).symm p i) a := flat_inner_sum _ _
    _ = _ := by rw [suffixMomentumAfter,sum_inner]; simp

theorem flat_fourier_suffix_after_vanishing {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (n m : ℕ) (hn : 0<n) (hm : m≤n) :
    Distribution.IsVanishingOn (flatMomentumDistribution U n)
      (suffixMomentumAfter n m ⁻¹' forwardConeᶜ) := by
  have h (m n N : ℕ) (e : m+n=N) (hN : 0<N) :
      Distribution.IsVanishingOn (flatMomentumDistribution U N)
        (suffixMomentumAfter N m ⁻¹' forwardConeᶜ) := by
    subst N
    have he : suffixMomentumAfter (m+n) m = (suffixMomentum m n : Flat (m+n)→Euclidean4) :=
      funext fun p=>(suffixMomentum_eq_sum m n p).symm
    rw [he]
    exact flat_fourier_suffix_vanishing hU hSpec m n hN
  exact h m (n-m) n (Nat.add_sub_of_le hm) hn

theorem suffixMomentumAfter_last (n : ℕ) (p : Flat n) :
    suffixMomentumAfter n n p=0 := by
  unfold suffixMomentumAfter
  rw [show Finset.univ.filter (fun i : Fin n=>n≤ i.val)=∅ from by
    ext i; simp [not_le.mpr i.isLt]]
  simp

private theorem blockMomentum_eq_sub {n : ℕ} (p : Flat n) (j : Fin n) :
    (flat n).symm p j = suffixMomentumAfter n j.val p-suffixMomentumAfter n (j.val+1) p := by
  have he : Finset.univ.filter (fun i : Fin n=>j.val≤ i.val)=
      insert j (Finset.univ.filter (fun i : Fin n=>j.val+1≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      by_cases h' : i=j
      · exact Or.inl h'
      · exact Or.inr (by have hn : i.val≠j.val := fun e=>h' (Fin.ext e); omega)
    · intro h
      rcases h with rfl | h
      · exact le_rfl
      · omega
  have hv : j∉Finset.univ.filter (fun i : Fin n=>j.val+1≤ i.val) := by simp
  unfold suffixMomentumAfter
  rw [he,Finset.sum_insert hv,add_sub_cancel_right]

/-- Total and genuine internal suffix momenta control every absolute
momentum block. The proof is the exact telescoping inverse, with no
auxiliary Euclidean proxy. -/
def momentumSize (k : ℕ) (p : Flat (k+1)) : ℝ :=
  ‖totalMomentum (k+1) p‖+∑ i : Fin k,‖suffixMomentumAfter (k+1) (i.val+1) p‖

theorem momentumSize_nonneg (k : ℕ) (p : Flat (k+1)) : 0≤momentumSize k p := by
  unfold momentumSize
  positivity

private theorem suffixMomentumAfter_le_size (k : ℕ) (p : Flat (k+1)) (j : Fin (k+2)) :
    ‖suffixMomentumAfter (k+1) j.val p‖≤momentumSize k p := by
  refine Fin.cases ?_ (fun i=>?_) j
  · rw [Fin.val_zero,←totalMomentum_eq_sum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>norm_nonneg (suffixMomentumAfter (k+1) (i.val+1) p))
  · refine Fin.lastCases ?_ (fun i=>?_) i
    · rw [Fin.val_succ,Fin.val_last,suffixMomentumAfter_last,norm_zero]
      exact momentumSize_nonneg _ _
    · unfold momentumSize
      exact (Finset.single_le_sum (fun i _=>norm_nonneg (suffixMomentumAfter (k+1) (i.val+1) p))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg (totalMomentum (k+1) p)))

theorem absolute_momentum_norm_bound (k : ℕ) (p : Flat (k+1)) :
    ‖p‖≤(1+2*‖(flat (k+1)).toContinuousLinearMap‖)*momentumSize k p := by
  let x := (flat (k+1)).symm p
  have hx : ‖x‖≤2*momentumSize k p := by
    apply (pi_norm_le_iff_of_nonneg (by positivity [momentumSize_nonneg k p])).2
    intro j
    change ‖(flat (k+1)).symm p j‖≤_
    rw [blockMomentum_eq_sub]
    have h₁ : ‖suffixMomentumAfter (k+1) j.val p‖≤momentumSize k p := by
      simpa only [Fin.val_castSucc] using suffixMomentumAfter_le_size k p j.castSucc
    have h₂ : ‖suffixMomentumAfter (k+1) (j.val+1) p‖≤momentumSize k p := by
      simpa only [Fin.val_succ] using suffixMomentumAfter_le_size k p j.succ
    exact (norm_sub_le _ _).trans (by linarith)
  have hb := (flat (k+1)).toContinuousLinearMap.le_opNorm x
  have hb' : ‖p‖≤‖(flat (k+1)).toContinuousLinearMap‖*‖x‖ := by
    simpa only [x,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using hb
  refine hb'.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (flat (k+1)).toContinuousLinearMap),
    momentumSize_nonneg k p]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
