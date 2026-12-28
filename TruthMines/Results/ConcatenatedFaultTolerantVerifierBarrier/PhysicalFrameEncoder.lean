module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalFrameDecoder

/-! The actual six-layer encoder is the standard nine-qubit Shor
encoding isometry on each physical frame with eight fresh zero
ancillas. This connects the correcting operator to the implemented
forward gate schedule. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def frameEncodeStep (s : Fin 6) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  match s.1 with
  | 0 => frameHadamardProduct [0]
  | 1 => pairCtrlProduct pauliXMat [(0,3)]
  | 2 => pairCtrlProduct pauliXMat [(0,6)]
  | 3 => frameHadamardProduct [0,3,6]
  | 4 => pairCtrlProduct pauliXMat [(0,1),(3,4),(6,7)]
  | _ => pairCtrlProduct pauliXMat [(0,2),(3,5),(6,8)]

def frameEncoder : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  frameEncodeStep 5 * frameEncodeStep 4 * frameEncodeStep 3 *
    frameEncodeStep 2 * frameEncodeStep 1 * frameEncodeStep 0

theorem shorEncLevelLayer_wireLift {L lv r : ℕ} (hlv : lv+1+r=L) (s : Fin 6) :
    abnLayerUnitary (shorEncLevelLayer hlv s)=allFrameLift hlv (frameEncodeStep s) := by
  fin_cases s
  · exact shorFrameHadamardLayer_wireLift hlv [0]
  · exact shorFrameCnotLayer_wireLift hlv [(0,3)] (by decide)
  · exact shorFrameCnotLayer_wireLift hlv [(0,6)] (by decide)
  · exact shorFrameHadamardLayer_wireLift hlv [0,3,6]
  · exact shorFrameCnotLayer_wireLift hlv [(0,1),(3,4),(6,7)] (by decide)
  · exact shorFrameCnotLayer_wireLift hlv [(0,2),(3,5),(6,8)] (by decide)

theorem shorEncLevel_operator_eq {L lv r : ℕ} (hlv : lv+1+r=L) :
    abnLayerUnitary (shorEncLevelLayer hlv 5) * abnLayerUnitary (shorEncLevelLayer hlv 4) *
    abnLayerUnitary (shorEncLevelLayer hlv 3) * abnLayerUnitary (shorEncLevelLayer hlv 2) *
    abnLayerUnitary (shorEncLevelLayer hlv 1) * abnLayerUnitary (shorEncLevelLayer hlv 0) =
      allFrameLift hlv frameEncoder := by
  simp only [shorEncLevelLayer_wireLift,←allFrameLift_mul]
  rfl

/-- The deterministic bit update of a native controlled-X operator on a
basis vector. -/
def frameCnotUpdate (p : Fin 9 × Fin 9) (x : ABNOut 9) : ABNOut 9 :=
  Function.update x p.2 (x p.1+x p.2)

def frameCnotUpdates : List (Fin 9 × Fin 9) → ABNOut 9 → ABNOut 9
  | [],x => x
  | p::ps,x => frameCnotUpdate p (frameCnotUpdates ps x)

theorem frameCnot_ket (p : Fin 9 × Fin 9) (hp : p.1≠p.2) (x : ABNOut 9) :
    pairCtrlOperator pauliXMat p *ᵥ abnBasisKet x = abnBasisKet (frameCnotUpdate p x) := by
  unfold pairCtrlOperator
  rw [dite_eq_left hp,←prodQubitVec_qubitKet,
    abnGateUnitary_gateCtrl1_mulVec_prodQubitVec hp pauliXMat _ (x p.1) rfl,
    ←prodQubitVec_qubitKet]
  congr 1
  funext j
  by_cases hj : j=p.2
  · subst j
    rw [Function.update_self]
    unfold frameCnotUpdate
    rw [Function.update_self,condMat_pauliXMat_mulVec_qubitKet]
  · simp [frameCnotUpdate,Function.update_of_ne hj]

theorem frameCnotProduct_ket (ps : List (Fin 9 × Fin 9)) (hp : ∀ p∈ps,p.1≠p.2)
    (x : ABNOut 9) :
    pairCtrlProduct pauliXMat ps *ᵥ abnBasisKet x = abnBasisKet (frameCnotUpdates ps x) := by
  induction ps with
  | nil => exact Matrix.one_mulVec _
  | cons p ps ih =>
    change (pairCtrlOperator pauliXMat p*pairCtrlProduct pauliXMat ps) *ᵥ abnBasisKet x = _
    rw [←Matrix.mulVec_mulVec,ih (fun q hq => hp q (List.mem_cons_of_mem p hq)),
      frameCnot_ket p (hp p List.mem_cons_self)]
    rfl

private theorem frameEncoder_outerRep (γ : Fin 2) :
    frameCnotUpdates [(0,6)] (frameCnotUpdates [(0,3)] (frameRecoveredWord γ)) =
      frameRootWord (fun _ => γ) := by
  funext k
  fin_cases k <;> fin_cases γ <;> decide

private theorem frameEncoder_innerRep (s : Qubits (Fin 3)) :
    frameCnotUpdates [(0,2),(3,5),(6,8)] (frameCnotUpdates [(0,1),(3,4),(6,7)] (frameRootWord s)) =
      shor9InnerRep s := by
  funext k
  revert s
  fin_cases k <;> decide

private theorem innerFrameSyndrome_zero : innerFrameSyndrome (0 : Qubits (Fin 9))=0 := by
  funext k; simp [innerFrameSyndrome]

/-- The actual code isometry on a frame's retained logical bit and
eight freshly initialized ancillas. -/
theorem frameEncoder_ket (b : Fin 2) :
    frameEncoder *ᵥ abnBasisKet (frameRecoveredWord b)=shor9CodeKet b := by
  classical
  unfold frameEncoder
  change (pairCtrlProduct pauliXMat [(0,2),(3,5),(6,8)] *
    pairCtrlProduct pauliXMat [(0,1),(3,4),(6,7)] * frameHadamardProduct [0,3,6] *
    pairCtrlProduct pauliXMat [(0,6)] * pairCtrlProduct pauliXMat [(0,3)] *
    frameHadamardProduct [0]) *ᵥ _ = _
  rw [←frameRootHadamard_eq_product,←frameRowsHadamard_eq_product]
  have hroot : frameRootHadamard *ᵥ abnBasisKet (frameRecoveredWord b)=
      ∑ γ : Fin 2, pmQubit b γ • abnBasisKet (frameRecoveredWord γ) := by
    simpa only [add_zero] using frameRootHadamard_ket b (0 : Qubits (Fin 9)) rfl
  simp only [←Matrix.mulVec_mulVec,hroot,Matrix.mulVec_sum,Matrix.mulVec_smul]
  simp only [frameCnotProduct_ket [(0,3)] (by decide),frameCnotProduct_ket [(0,6)] (by decide),frameEncoder_outerRep]
  have hrows (γ : Fin 2) :
      frameRowsHadamard *ᵥ abnBasisKet (frameRootWord (fun _ => γ)) =
        ∑ s : Qubits (Fin 3),
          (pmQubit γ (s 0)*pmQubit γ (s 1)*pmQubit γ (s 2)) • abnBasisKet (frameRootWord s) := by
    simpa only [innerFrameSyndrome_zero,add_zero] using
      frameRowsHadamard_ket (fun _ => γ) (0 : Qubits (Fin 9))
  simp only [hrows,Matrix.mulVec_sum,Matrix.mulVec_smul,frameCnotProduct_ket [(0,1),(3,4),(6,7)] (by decide),
    frameCnotProduct_ket [(0,2),(3,5),(6,8)] (by decide),
    frameEncoder_innerRep,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  funext x
  rw [shor9CodeKet_eq_sum_innerRep,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [←Finset.sum_smul,Pi.smul_apply,smul_eq_mul]
  rw [←pmQubit_three_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  rw [pmQubit_apply b γ]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
