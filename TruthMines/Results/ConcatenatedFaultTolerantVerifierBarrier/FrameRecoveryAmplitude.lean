module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FrameErrorCorrection

/-! Exact coherent recovery amplitudes in a real Shor frame. A single
Pauli's residual syndrome separates from the retained logical qubit.
This identity is linear in the input and in the arbitrary one-child
operator, so the child can have an entangled discarded environment. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameEncodedAmplitude (b : Fin 2) (s : Qubits (Fin 3)) : ℂ :=
  if s 0+s 1+s 2=b then (2:ℂ)⁻¹ else 0

/-- Exact amplitude expression after the inner majority, middle
Hadamards and outer majority, prior to the last root Hadamard. -/
def frameRecoveredBeforeH (b : Fin 2) (i : Fin 9) (u v : Fin 2) : ABNOut 9 → ℂ :=
  ∑ c : Qubits (Fin 3),
    (∑ s : Qubits (Fin 3), frameEncodedAmplitude b s *
      ((if mod2Dot (frameUnitMask i v) (shor9InnerRep s)=0 then (1:ℂ) else -1) *
        (pmQubit (s 0) (c 0)*pmQubit (s 1) (c 1)*pmQubit (s 2) (c 2)))) •
      abnBasisKet (applyMaj3Triples outerFrameTriples
        (frameRootWord c+innerFrameSyndrome (frameUnitMask i u)))

private theorem rowPhase_eq (c : Qubits (Fin 3)) (z : Qubits (Fin 3)) (γ : Fin 2) :
    (∀ a, c a+z a=γ) ↔ c=(fun _ => γ)+z := by
  constructor
  · intro h
    funext a
    have hh := h a
    change c a=γ+z a
    rcases fin2_eq_zero_or_one (z a) with hz|hz
    · simpa [hz] using hh
    · rw [hz] at hh ⊢
      rw [← hh,add_assoc,show (1:Fin 2)+1=0 by decide,add_zero]
  · intro h a
    rw [h]
    change (γ+z a)+z a=γ
    rcases fin2_eq_zero_or_one (z a) with hz|hz <;> simp [hz,add_assoc]

/-- Coherent phase correction separates the logical amplitudes from the
syndrome for every basis input, not only a fixed accepted/rejected bit. -/
theorem frameRecoveredBeforeH_eq (b : Fin 2) (i : Fin 9) (u v : Fin 2) :
    frameRecoveredBeforeH b i u v =
      ∑ γ : Fin 2, pmQubit b γ • abnBasisKet
        (frameRecoveredWord γ+frameFaultSyndrome i u v) := by
  classical
  unfold frameRecoveredBeforeH frameEncodedAmplitude
  simp only [frameMiddleHadamard_singleZ,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  rw [Finset.sum_eq_single ((fun _ => γ)+framePhaseMask i v)]
  · have hg : ∀ a : Fin 3, (((fun _ => γ : Qubits (Fin 3))+framePhaseMask i v) a)+framePhaseMask i v a=γ :=
      (rowPhase_eq _ _ _).2 rfl
    rw [ite_eq_left hg,mul_one,outerFrame_singleZ]
    congr 2
    unfold frameFaultSyndrome
    exact add_assoc _ _ _
  · intro c _ hc
    have hn : ¬∀ a : Fin 3, c a+framePhaseMask i v a=γ :=
      fun h => hc ((rowPhase_eq _ _ _).1 h)
    simp [hn]
  · simp

/-- Matrix of the actual root Hadamard, tensor the identity on its
eight spectator coordinates. -/
def frameRootHadamard : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  Matrix.of fun x y => if ∀ k : Fin 9, k≠0 → x k=y k
    then pmQubit (y 0) (x 0) else 0

private theorem frameRootHadamard_ket (γ : Fin 2) (s : Qubits (Fin 9)) (hs : s 0=0) :
    frameRootHadamard *ᵥ abnBasisKet (frameRecoveredWord γ+s) =
      ∑ a : Fin 2, pmQubit γ a • abnBasisKet (frameRecoveredWord a+s) := by
  classical
  funext x
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single (frameRecoveredWord γ+s)]
  · let y := frameRecoveredWord γ+s
    change frameRootHadamard x y * (abnBasisKet y y) = _
    rw [show abnBasisKet y y=1 by simp [abnBasisKet],mul_one]
    unfold frameRootHadamard
    rw [Matrix.of_apply]
    by_cases h : ∀ k : Fin 9, k≠0 → x k=y k
    · rw [ite_eq_left h]
      have h0 : y 0=γ := by simp [y,frameRecoveredWord,hs]
      rw [h0]
      rw [Finset.sum_apply,Finset.sum_eq_single (x 0)]
      · have he : frameRecoveredWord (x 0)+s=x := by
          funext k
          by_cases hk : k=0
          · subst k; simp [frameRecoveredWord,hs]
          · simpa [y,frameRecoveredWord,hk] using (h k hk).symm
        simp [he,abnBasisKet]
      · intro a _ ha
        have he : x≠frameRecoveredWord a+s := by
          intro hh
          have hh0 := congrFun hh 0
          change x 0=(frameRecoveredWord a) 0+s 0 at hh0
          simp [frameRecoveredWord,hs] at hh0
          exact ha hh0.symm
        simp [Pi.smul_apply,abnBasisKet,he]
      · simp
    · rw [ite_eq_right h,Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro a _
      have hn : x≠frameRecoveredWord a+s := by
        intro hh
        apply h
        intro k hk
        rw [hh]
        simp [y,frameRecoveredWord,hk]
      simp [Pi.smul_apply,abnBasisKet,hn]
  · intro y _ hy
    simp [abnBasisKet,hy]
  · simp

/-- Full coherent recovery: last Hadamard restores precisely the original
root basis bit, and the syndrome is independent of that bit. -/
theorem frameCoherentRecovery_singlePauli (b : Fin 2) (i : Fin 9) (u v : Fin 2) :
    frameRootHadamard *ᵥ frameRecoveredBeforeH b i u v =
      abnBasisKet (frameRecoveredWord b+frameFaultSyndrome i u v) := by
  classical
  rw [frameRecoveredBeforeH_eq,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,frameRootHadamard_ket _ _ (frameFaultSyndrome_root i u v),
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single b] -- the orthogonality sum collapses the last Hadamard
  · rw [←Finset.sum_smul,sum_pmQubit_mul_pmQubit b b,ite_eq_left rfl,one_smul]
  · intro a _ ha
    rw [←Finset.sum_smul,sum_pmQubit_mul_pmQubit b a,ite_eq_right ha,zero_smul]
  · simp

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
