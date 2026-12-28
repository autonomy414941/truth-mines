module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.FrameRecoveryAmplitude

/-! The full nine-qubit decoder operator uses the same reversible
majority permutations and Hadamard entries as the scheduled 16 layers.
Its single-child Pauli recovery formula is an operator identity on the
actual Shor code space, with the correct Bell phase convention. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameMajorityOperator (ts : List (Fin 9 × Fin 9 × Fin 9)) :
    Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  Matrix.of fun x y => if x=applyMaj3Triples ts y then 1 else 0

theorem frameMajorityOperator_ket (ts : List (Fin 9 × Fin 9 × Fin 9)) (y : ABNOut 9) :
    frameMajorityOperator ts *ᵥ abnBasisKet y = abnBasisKet (applyMaj3Triples ts y) := by
  change frameMajorityOperator ts *ᵥ outKet y = _
  rw [mulVec_outKet]
  rfl

def frameRowsHadamard : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  Matrix.of fun x y => if ∀ k : Fin 9, k.1%3≠0 → x k=y k then
    pmQubit (y 0) (x 0)*pmQubit (y 3) (x 3)*pmQubit (y 6) (x 6) else 0

private theorem frameRootWord_row (s : Qubits (Fin 3)) (a : Fin 3) :
    frameRootWord s (frameRowRoot a)=s a := by fin_cases a <;> rfl

private theorem frameRootWord_off (s : Qubits (Fin 3)) {k : Fin 9} (hk : k.1%3≠0) :
    frameRootWord s k=0 := by simp [frameRootWord,hk]

private theorem innerSyndrome_row (e : Qubits (Fin 9)) (a : Fin 3) :
    innerFrameSyndrome e (frameRowRoot a)=0 := by fin_cases a <;> rfl

/-- The simultaneous physical row Hadamards preserve the six syndrome
coordinates and have the exact tensor-product amplitudes on the roots. -/
theorem frameRowsHadamard_ket (s : Qubits (Fin 3)) (e : Qubits (Fin 9)) :
    frameRowsHadamard *ᵥ abnBasisKet (frameRootWord s+innerFrameSyndrome e) =
      ∑ c : Qubits (Fin 3),
        (pmQubit (s 0) (c 0)*pmQubit (s 1) (c 1)*pmQubit (s 2) (c 2)) •
          abnBasisKet (frameRootWord c+innerFrameSyndrome e) := by
  classical
  change frameRowsHadamard *ᵥ outKet _ = _
  rw [mulVec_outKet]
  funext x
  let y := frameRootWord s+innerFrameSyndrome e
  change frameRowsHadamard x y = _
  unfold frameRowsHadamard
  rw [Matrix.of_apply,Finset.sum_apply]
  by_cases h : ∀ k : Fin 9, k.1%3≠0 → x k=y k
  · rw [ite_eq_left h]
    let c : Qubits (Fin 3) := fun a => x (frameRowRoot a)
    have he : frameRootWord c+innerFrameSyndrome e=x := by
      funext k
      change frameRootWord c k+innerFrameSyndrome e k=x k
      by_cases hk : k.1%3=0
      · have hroot : frameRowRoot (frameRow k)=k := by
          apply Fin.ext
          change 3*(k.1/3)=k.1
          omega
        rw [←hroot,frameRootWord_row,innerSyndrome_row,add_zero]
      · rw [frameRootWord_off _ hk,zero_add,h k hk]
        change innerFrameSyndrome e k=frameRootWord s k+innerFrameSyndrome e k
        rw [frameRootWord_off _ hk,zero_add]
    rw [Finset.sum_eq_single c]
    · have hy (a : Fin 3) : y (frameRowRoot a)=s a := by
        change frameRootWord s (frameRowRoot a)+innerFrameSyndrome e (frameRowRoot a)=_
        rw [frameRootWord_row,innerSyndrome_row,add_zero]
      have h0 : y 0=s 0 := hy 0
      have h3 : y 3=s 1 := hy 1
      have h6 : y 6=s 2 := hy 2
      rw [h0,h3,h6]
      simp only [Pi.smul_apply,he,abnBasisKet,↓reduceIte,mul_one,smul_eq_mul]
      rfl
    · intro c' _ hn
      have hne : x≠frameRootWord c'+innerFrameSyndrome e := by
        intro hh
        apply hn
        funext a
        have hv := congrFun hh (frameRowRoot a)
        change c a=frameRootWord c' (frameRowRoot a)+innerFrameSyndrome e (frameRowRoot a) at hv
        rw [frameRootWord_row,innerSyndrome_row,add_zero] at hv
        exact hv.symm
      simp [Pi.smul_apply,abnBasisKet,hne]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro c _
    have hne : x≠frameRootWord c+innerFrameSyndrome e := by
      intro hh
      apply h
      intro k hk
      rw [hh]
      change frameRootWord c k+innerFrameSyndrome e k=frameRootWord s k+innerFrameSyndrome e k
      rw [frameRootWord_off _ hk,frameRootWord_off _ hk]
    simp [Pi.smul_apply,abnBasisKet,hne]

def frameDecoder : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  frameRootHadamard * frameMajorityOperator outerFrameTriples *
    frameRowsHadamard * frameMajorityOperator innerFrameTriples

def frameBellAt (i : Fin 9) (q : ABNBellLabel) : Fin 9 → ABNBellLabel :=
  fun k => if k=i then q else .bI

def frameBellScalar (q : ABNBellLabel) : ℂ := q.zSign 0

private theorem frameBellAt_xBit (i : Fin 9) (q : ABNBellLabel) :
    (fun k => (frameBellAt i q k).xBit)=frameUnitMask i q.xBit := by
  funext k; by_cases hk : k=i <;> simp [frameBellAt,frameUnitMask,hk]
  rfl

private theorem frameBellAt_zSign (i : Fin 9) (q : ABNBellLabel) (s : Qubits (Fin 3)) :
    (∏ k, (frameBellAt i q k).zSign (shor9InnerRep s k)) =
      frameBellScalar q * (if mod2Dot (frameUnitMask i (bellZBit q)) (shor9InnerRep s)=0 then 1 else -1) := by
  classical
  have he (k : Fin 9) (hk : k≠i) :
      (frameBellAt i q k).zSign (shor9InnerRep s k)=1 := by
    rw [frameBellAt,ite_eq_right hk]
    rcases fin2_eq_zero_or_one (shor9InnerRep s k) with h|h <;> rw [h] <;> rfl
  rw [Finset.prod_eq_single i]
  · unfold frameBellAt
    rw [ite_eq_left rfl]
    unfold mod2Dot frameUnitMask
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    unfold frameBellScalar
    rcases fin2_eq_zero_or_one (shor9InnerRep s i) with h|h <;>
      rw [h] <;> cases q <;> norm_num [bellZBit,ABNBellLabel.zSign,
        ABNBellLabel.pauliMat,ABNBellLabel.xBit]
  · intro k _ hk; exact he k hk
  · simp

/-- Real Dec16 correction on the Shor code, with the syndrome and the
Bell phase independent of the encoded logical input bit. -/
theorem frameDecoder_singleBell (b : Fin 2) (i : Fin 9) (q : ABNBellLabel) :
    frameDecoder *ᵥ (bellPauliStringOp (frameBellAt i q) *ᵥ shor9CodeKet b) =
      frameBellScalar q • abnBasisKet
        (frameRecoveredWord b+frameFaultSyndrome i q.xBit (bellZBit q)) := by
  classical
  have henc : shor9CodeKet b = ∑ s : Qubits (Fin 3), frameEncodedAmplitude b s •
      abnBasisKet (shor9InnerRep s) := by
    funext x
    rw [shor9CodeKet_eq_sum_innerRep,Finset.sum_apply]
    rfl
  have hbell (s : Qubits (Fin 3)) :
      bellPauliStringOp (frameBellAt i q) *ᵥ abnBasisKet (shor9InnerRep s) =
        (frameBellScalar q * (if mod2Dot (frameUnitMask i (bellZBit q)) (shor9InnerRep s)=0
          then 1 else -1)) • abnBasisKet (shor9InnerRep s+frameUnitMask i q.xBit) := by
    change bellPauliStringOp (frameBellAt i q) *ᵥ outKet _ = _
    rw [bellPauliStringOp_mulVec_outKet,frameBellAt_xBit,frameBellAt_zSign]
    rfl
  have hpre :
      frameMajorityOperator outerFrameTriples *ᵥ
        (frameRowsHadamard *ᵥ
          (frameMajorityOperator innerFrameTriples *ᵥ
            (bellPauliStringOp (frameBellAt i q) *ᵥ shor9CodeKet b))) =
        frameBellScalar q • frameRecoveredBeforeH b i q.xBit (bellZBit q) := by
    rw [henc]
    simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,hbell,smul_smul,
      frameMajorityOperator_ket,innerFrame_singleX,frameRowsHadamard_ket]
    unfold frameRecoveredBeforeH
    simp only [Finset.smul_sum,smul_smul,Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ring
  unfold frameDecoder
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hpre,
    Matrix.mulVec_smul,frameCoherentRecovery_singlePauli]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
