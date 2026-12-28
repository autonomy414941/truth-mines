module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalFrameEncoder

/-! The nine child channels can carry independent arbitrary discarded
environment labels. On fixing these labels, their root amplitudes
are 2-by-2 matrices; all good children have scalar ideal matrices.
The one erroneous child correction is valid for the entire tensor
product, including cross-child witness entanglement after linearity. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameChildTensor (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  Matrix.of fun x y => ∏ k, A k (x k) (y k)

/-- All good child matrices may have arbitrary scalar environmental
amplitudes; the exceptional one need not be unitary. -/
theorem frameChildTensor_eq_single (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ)
    (c : Fin 9 → ℂ) (i : Fin 9) (h : ∀ k≠i, A k=c k • 1) :
    frameChildTensor A = (∏ k∈Finset.univ.erase i,c k) • frameActOnChild i (A i) := by
  classical
  ext x y
  unfold frameChildTensor frameActOnChild
  rw [Matrix.of_apply,Matrix.smul_apply,Matrix.of_apply]
  by_cases hs : ∀ k : Fin 9, k≠i → x k=y k
  · rw [ite_eq_left hs,smul_eq_mul,
      ←Finset.mul_prod_erase Finset.univ (fun k => A k (x k) (y k)) (Finset.mem_univ i)]
    have hp : (∏ k∈Finset.univ.erase i,A k (x k) (y k)) =
        ∏ k∈Finset.univ.erase i,c k := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [h k (Finset.ne_of_mem_erase hk),Matrix.smul_apply,smul_eq_mul,
        hs k (Finset.ne_of_mem_erase hk),Matrix.one_apply_eq,mul_one]
    rw [hp,mul_comm]
  · rw [ite_eq_right hs,smul_zero]
    push Not at hs
    obtain ⟨k,hki,hne⟩ := hs
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by
      rw [h k hki,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne hne,mul_zero])

/-- A full tensor of child operators with at most one non-scalar
identity action has exact coherent recovery on the parent root. -/
theorem frameDecoder_childTensor (b : Fin 2) (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ)
    (c : Fin 9 → ℂ) (i : Fin 9) (h : ∀ k≠i, A k=c k • 1) (x : ABNOut 9) :
    (frameDecoder *ᵥ (frameChildTensor A *ᵥ shor9CodeKet b)) x =
      if x 0=b then (∏ k∈Finset.univ.erase i,c k)*frameChildSyndromeAmplitude i (A i) x else 0 := by
  rw [frameChildTensor_eq_single A c i h,Matrix.smul_mulVec,Matrix.mulVec_smul,Pi.smul_apply,
    smul_eq_mul,frameDecoder_oneChild]
  split_ifs <;> simp

/-- General tensor matrix multiplication: the actual tensor of
componentwise products is the product of the two tensor matrices. -/
theorem frameChildTensor_mul (A B : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ) :
    frameChildTensor (fun k => A k*B k)=frameChildTensor A*frameChildTensor B := by
  classical
  ext x y
  unfold frameChildTensor
  rw [Matrix.of_apply,Matrix.mul_apply]
  simp only [Matrix.of_apply,Matrix.mul_apply]
  let f : Fin 9 → Fin 2 → ℂ := fun k v => A k (x k) v*B k v (y k)
  change (∏ k, ∑ v, f k v) = ∑ z : ABNOut 9, (∏ k,A k (x k) (z k)) * (∏ k,B k (z k) (y k))
  rw [Fintype.prod_sum]
  simp_rw [←Finset.prod_mul_distrib]
  rfl

/-- A uniform transversal Pauli phase on the nine children acts as the
actual logical phase on the code. -/
def frameIdealZ (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b=0 then 1 else ABNBellLabel.bZ.pauliMat

def framePhaseOnBit (z b : Fin 2) : ℂ := if z*b=0 then 1 else -1

theorem frameIdealZ_sq (z : Fin 2) : frameIdealZ z*frameIdealZ z=1 := by
  fin_cases z
  · simp [frameIdealZ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [frameIdealZ,ABNBellLabel.pauliMat,Matrix.mul_apply,Fin.sum_univ_two]

private theorem frameIdealZ_apply (z x y : Fin 2) :
    frameIdealZ z x y=if x=y then framePhaseOnBit z y else 0 := by
  fin_cases z <;> fin_cases x <;> fin_cases y <;> simp [frameIdealZ,framePhaseOnBit,ABNBellLabel.pauliMat]

private theorem framePhaseOnRep (z : Fin 2) (s : Qubits (Fin 3)) :
    (∏ k : Fin 9, framePhaseOnBit z (shor9InnerRep s k)) =
      framePhaseOnBit z (s 0+s 1+s 2) := by
  fin_cases z
  · simp [framePhaseOnBit]
  · simp only [framePhaseOnBit,shor9InnerRep,Fin.prod_univ_succ]
    rcases fin2_eq_zero_or_one (s 0) with h0|h0 <;>
      rcases fin2_eq_zero_or_one (s 1) with h1|h1 <;>
      rcases fin2_eq_zero_or_one (s 2) with h2|h2 <;>
      norm_num [h0,h1,h2]

theorem frameChildTensor_idealZ (z b : Fin 2) :
    frameChildTensor (fun _ => frameIdealZ z) *ᵥ shor9CodeKet b =
      framePhaseOnBit z b • shor9CodeKet b := by
  classical
  have henc : shor9CodeKet b=∑ s : Qubits (Fin 3), frameEncodedAmplitude b s •
      abnBasisKet (shor9InnerRep s) := by
    funext x; rw [shor9CodeKet_eq_sum_innerRep,Finset.sum_apply]; rfl
  have hket (s : Qubits (Fin 3)) :
      frameChildTensor (fun _ => frameIdealZ z) *ᵥ abnBasisKet (shor9InnerRep s)=
        framePhaseOnBit z (s 0+s 1+s 2) • abnBasisKet (shor9InnerRep s) := by
    change frameChildTensor (fun _ => frameIdealZ z) *ᵥ outKet _ = _
    rw [mulVec_outKet]
    funext x
    unfold frameChildTensor
    rw [Matrix.of_apply]
    by_cases hx : x=shor9InnerRep s
    · subst x
      simp only [frameIdealZ_apply,↓reduceIte]
      rw [framePhaseOnRep]
      simp [abnBasisKet]
    · have he : ∃ k, x k≠shor9InnerRep s k := by
        by_contra hn
        push Not at hn
        exact hx (funext hn)
      obtain ⟨k,hk⟩ := he
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by
        change frameIdealZ z (x k) (shor9InnerRep s k)=0
        rw [frameIdealZ_apply,ite_eq_right hk])]
      simp [abnBasisKet,hx]
  rw [henc,Matrix.mulVec_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mulVec_smul,hket,smul_smul,smul_smul]
  by_cases hs : s 0+s 1+s 2=b
  · rw [hs,mul_comm]
  · simp [frameEncodedAmplitude,hs]

/-- Single erroneous child among ideal phase actions. The valid
children can all implement the logical Z, as needed for the populated
accepting witness and the phase-cut state. -/
theorem frameDecoder_childTensor_phase (z b : Fin 2)
    (A : Fin 9 → Matrix (Fin 2) (Fin 2) ℂ)
    (c : Fin 9 → ℂ) (i : Fin 9) (h : ∀ k≠i, A k=c k • frameIdealZ z)
    (x : ABNOut 9) :
    (frameDecoder *ᵥ (frameChildTensor A *ᵥ shor9CodeKet b)) x =
      if x 0=b then framePhaseOnBit z b*(∏ k∈Finset.univ.erase i,c k)*
        frameChildSyndromeAmplitude i (A i*frameIdealZ z) x else 0 := by
  let A' := fun k => A k*frameIdealZ z
  have hA' (k : Fin 9) (hk : k≠i) : A' k=c k • 1 := by
    unfold A'
    rw [h k hk,Matrix.smul_mul,frameIdealZ_sq]
  have he : frameChildTensor A=frameChildTensor A'*frameChildTensor (fun _ => frameIdealZ z) := by
    rw [←frameChildTensor_mul]
    congr 1
    funext k
    unfold A'
    rw [mul_assoc,frameIdealZ_sq,mul_one]
  rw [he,←Matrix.mulVec_mulVec,frameChildTensor_idealZ,Matrix.mulVec_smul,Matrix.mulVec_smul,
    Pi.smul_apply,smul_eq_mul,frameDecoder_childTensor b A' c i hA']
  split_ifs <;> simp [A',mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
