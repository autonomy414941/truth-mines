module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.EncoderFrameActions
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RectangleTree
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PivotalProbability

/-! Exact six-step Pauli update of one active Shor frame. On a clean
frame, arbitrary propagated root errors produce the corresponding
repetition-sibling syndrome with no condition on the inherited Pauli. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def encoderLabelStep (s : Fin 6) (Q : Fin 9 → ABNBellLabel) (k : Fin 9) : ABNBellLabel :=
  match s.1 with
  | 0 => if k=0 then bellHadamardLabel (Q 0) else Q k
  | 1 => if k=0 then bellCnotControl (Q 0) (Q 3)
      else if k=3 then bellCnotTarget (Q 0) (Q 3) else Q k
  | 2 => if k=0 then bellCnotControl (Q 0) (Q 6)
      else if k=6 then bellCnotTarget (Q 0) (Q 6) else Q k
  | 3 => if k=0 ∨ k=3 ∨ k=6 then bellHadamardLabel (Q k) else Q k
  | 4 => if k=0 then bellCnotControl (Q 0) (Q 1)
      else if k=1 then bellCnotTarget (Q 0) (Q 1)
      else if k=3 then bellCnotControl (Q 3) (Q 4)
      else if k=4 then bellCnotTarget (Q 3) (Q 4)
      else if k=6 then bellCnotControl (Q 6) (Q 7)
      else if k=7 then bellCnotTarget (Q 6) (Q 7) else Q k
  | _ => if k=0 then bellCnotControl (Q 0) (Q 2)
      else if k=2 then bellCnotTarget (Q 0) (Q 2)
      else if k=3 then bellCnotControl (Q 3) (Q 5)
      else if k=5 then bellCnotTarget (Q 3) (Q 5)
      else if k=6 then bellCnotControl (Q 6) (Q 8)
      else if k=8 then bellCnotTarget (Q 6) (Q 8) else Q k

theorem frameLabelSlice_encStep {L lv r : ℕ} (hlv : lv+1+r=L)
    (br : Fin (3^L)) (p : Fin (9^lv)) (s : Fin 6)
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    frameLabelSlice hlv br p (layerBellConj (shorEncLevelLayer hlv s) Q) =
      encoderLabelStep s (frameLabelSlice hlv br p Q) := by
  funext k
  fin_cases s
  · by_cases hk : k=0
    · subst k
      simpa [shorEncLevelLayer,encoderLabelStep] using
        frameLabelSlice_hadamard hlv [0] (by decide) br p Q 0
    · simpa [shorEncLevelLayer,encoderLabelStep,hk] using
        frameLabelSlice_hadamard hlv [0] (by decide) br p Q k
  · have h := frameLabelSlice_cnot_pair hlv [(0,3)] (by decide) (by decide)
        br p Q (kp:=(0,3)) (by decide)
    fin_cases k <;> simp only [encoderLabelStep, shorEncLevelLayer] <;>
      first
      | exact h.1
      | exact h.2
      | exact frameLabelSlice_cnot_outside hlv [(0,3)] (by decide) br p Q _ (by decide)
  · have h := frameLabelSlice_cnot_pair hlv [(0,6)] (by decide) (by decide)
        br p Q (kp:=(0,6)) (by decide)
    fin_cases k <;> simp only [encoderLabelStep, shorEncLevelLayer] <;>
      first
      | exact h.1
      | exact h.2
      | exact frameLabelSlice_cnot_outside hlv [(0,6)] (by decide) br p Q _ (by decide)
  · simpa [shorEncLevelLayer,encoderLabelStep] using
      frameLabelSlice_hadamard hlv [0,3,6] (by decide) br p Q k
  · let ps : List (Fin 9 × Fin 9) := [(0,1),(3,4),(6,7)]
    have h1 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(0,1)) (by decide)
    have h2 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(3,4)) (by decide)
    have h3 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(6,7)) (by decide)
    fin_cases k <;> simp only [encoderLabelStep, shorEncLevelLayer] <;>
      first
      | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2
      | exact frameLabelSlice_cnot_outside hlv ps (by decide) br p Q _ (by decide)
  · let ps : List (Fin 9 × Fin 9) := [(0,2),(3,5),(6,8)]
    have h1 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(0,2)) (by decide)
    have h2 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(3,5)) (by decide)
    have h3 := frameLabelSlice_cnot_pair hlv ps (by decide) (by decide) br p Q (kp:=(6,8)) (by decide)
    fin_cases k <;> simp only [encoderLabelStep, shorEncLevelLayer] <;>
      first
      | exact h1.1 | exact h1.2 | exact h2.1 | exact h2.2 | exact h3.1 | exact h3.2
      | exact frameLabelSlice_cnot_outside hlv ps (by decide) br p Q _ (by decide)

/-- Pure six-step encoder transport on its nine representative labels. -/
def encoderFrameLabels (Q : Fin 9 → ABNBellLabel) : Fin 9 → ABNBellLabel :=
  encoderLabelStep 5 (encoderLabelStep 4 (encoderLabelStep 3
    (encoderLabelStep 2 (encoderLabelStep 1 (encoderLabelStep 0 Q)))))

/-- The inherited X bit is replicated in one entire row, independently
of the inherited Z bit. This is an exact finite gate identity. -/
theorem encoderFrameLabels_root_xBit (q : ABNBellLabel) (k : Fin 9) :
    (encoderFrameLabels (fun i => if i=0 then q else .bI) k).xBit =
      if k.1<3 then q.xBit else 0 := by
  cases q <;> fin_cases k <;> decide

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
