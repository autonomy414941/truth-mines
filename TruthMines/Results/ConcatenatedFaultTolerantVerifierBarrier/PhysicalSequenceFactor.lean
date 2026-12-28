module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalForest

/-! Exact regrouping of the physical temporal encoder/decoder schedule.
Since the active data-wire sets are nested, the inactive-wire noise
products can be moved to the start of encoding and end of decoding.
The remaining active operators use precisely the original matrix at
each tree node. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def editorActiveEnc {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | j+1 => if hj : j<L then frameBatch (frameDepth_eq (⟨j,hj⟩ : Fin L))
      (encoderFrameMatrix ⟨j,hj⟩ P)*editorActiveEnc P j else editorActiveEnc P j

def editorIdleEnc {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | j+1 => if hj : j<L then inactiveBatch (frameDepth_eq (⟨j,hj⟩ : Fin L))
      (encoderInactiveMatrix ⟨j,hj⟩ P)*editorIdleEnc P j else editorIdleEnc P j

def editorActiveDec {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | j+1 => if hj : j<L then editorActiveDec P j*frameBatch (frameDepth_eq (⟨j,hj⟩ : Fin L))
      (decoderFrameMatrix ⟨j,hj⟩ P) else editorActiveDec P j

def editorIdleDec {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | j+1 => if hj : j<L then editorIdleDec P j*inactiveBatch (frameDepth_eq (⟨j,hj⟩ : Fin L))
      (decoderInactiveMatrix ⟨j,hj⟩ P) else editorIdleDec P j

theorem editorActiveEnc_comm_inactive {L : ℕ} (j : Fin L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (B : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ s≤j.1+1, editorActiveEnc P s*inactiveBatch (frameDepth_eq j) B =
      inactiveBatch (frameDepth_eq j) B*editorActiveEnc P s := by
  intro s
  induction s with
  | zero => intro _; simp [editorActiveEnc]
  | succ s ih =>
    intro hs
    have hsl : s<L := by have := j.2; omega
    simp only [editorActiveEnc,dite_eq_left hsl]
    rw [mul_assoc,ih (by omega),←mul_assoc,
      frameBatch_inactive_comm_nested (⟨s,hsl⟩ : Fin L) j (by change s≤j.1; omega),mul_assoc]

theorem editorActiveDec_comm_inactive {L : ℕ} (j : Fin L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (B : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ s≤j.1+1, editorActiveDec P s*inactiveBatch (frameDepth_eq j) B =
      inactiveBatch (frameDepth_eq j) B*editorActiveDec P s := by
  intro s
  induction s with
  | zero => intro _; simp [editorActiveDec]
  | succ s ih =>
    intro hs
    have hsl : s<L := by have := j.2; omega
    simp only [editorActiveDec,dite_eq_left hsl]
    rw [mul_assoc,frameBatch_inactive_comm_nested (⟨s,hsl⟩ : Fin L) j (by change s≤j.1; omega),
      ←mul_assoc,ih (by omega),mul_assoc]

/-- Physical prefix of the forward encoding schedule. -/
theorem localBellRange_encoder_factor {L : ℕ} (inst : Bool)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ∀ s≤L, localBellRange inst P 1 (6*s)=editorActiveEnc P s*editorIdleEnc P s := by
  intro s
  induction s with
  | zero => intro _; simp [localBellRange,editorActiveEnc,editorIdleEnc]
  | succ s ih =>
    intro hs
    have hsl : s<L := by omega
    let j : Fin L := ⟨s,hsl⟩
    rw [Nat.mul_succ,localBellRange_add,ih (by omega)]
    change localBellRange inst P (encoderStart j) 6 * _ = _
    rw [localBellRange_encoder_stage inst P j]
    simp only [editorActiveEnc,editorIdleEnc,dite_eq_left hsl]
    rw [mul_assoc,←mul_assoc (inactiveBatch _ _) (editorActiveEnc P s),
      ←editorActiveEnc_comm_inactive j P _ s (by dsimp [j]; omega)]
    simp only [mul_assoc]
    rfl

/-- Last s decoder stages, in their actual reverse-depth temporal
order. Inactive wires have all their faults moved to the output
boundary, not to an encoded child. -/
theorem localBellRange_decoder_factor {L : ℕ} (inst : Bool)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    ∀ s≤L, localBellRange inst P (6*L+4+16*(L-s)) (16*s)=editorIdleDec P s*editorActiveDec P s := by
  intro s
  induction s with
  | zero => intro _; simp [localBellRange,editorIdleDec,editorActiveDec]
  | succ s ih =>
    intro hs
    have hsl : s<L := by omega
    let j : Fin L := ⟨s,hsl⟩
    have hlen : 16*(s+1)=16+16*s := by omega
    have hstart : 6*L+4+16*(L-(s+1))+16=6*L+4+16*(L-s) := by omega
    rw [hlen,localBellRange_add,hstart,ih (by omega)]
    change _ * localBellRange inst P (decoderStart j) 16 = _
    rw [localBellRange_decoder_stage inst P j]
    simp only [editorIdleDec,editorActiveDec,dite_eq_left hsl]
    let a := editorActiveDec P s
    let d := editorIdleDec P s
    let c := frameBatch (frameDepth_eq j) (decoderFrameMatrix j P)
    let q := inactiveBatch (frameDepth_eq j) (decoderInactiveMatrix j P)
    change (d*a)*(c*q)=(d*q)*(a*c)
    have hc : c*q=q*c := frameBatch_inactive_comm _ _ _
    have ha : a*q=q*a :=
      editorActiveDec_comm_inactive j P (decoderInactiveMatrix j P) s (by change s≤s+1; omega)
    rw [mul_assoc,mul_assoc d, hc,←mul_assoc a,ha,mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
