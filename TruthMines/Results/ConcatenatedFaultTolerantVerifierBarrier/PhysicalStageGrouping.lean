module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.HierarchicalCircuitLevels

/-! Exact physical time slices of the noisy concatenated encoder and
decoder. Active representative sets are nested as the encoding
depth increases. Thus every inactive encoder wire can be moved to
the initial boundary, and every inactive decoder wire can be moved
to the final boundary, by exact disjoint-wire commutation. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Active representative lists are nested in physical order. -/
theorem frameActive_next {L j : ℕ} (hnext : j+1<L) :
    ∀ w, w∈frameActiveWireList (frameDepth_eq (⟨j,by omega⟩ : Fin L)) →
      w∈frameActiveWireList (frameDepth_eq (⟨j+1,hnext⟩ : Fin L)) := by
  intro w hw
  obtain ⟨⟨br,p⟩,k,hk⟩ := (mem_frameActiveWireList _ w).1 hw
  apply (mem_frameActiveWireList _ w).2
  refine ⟨(br,childPrefix p k),0,?_⟩
  rw [←hk]
  have he : shorStrideSubIdx (frameDepth_eq (⟨j+1,hnext⟩ : Fin L)) (childPrefix p k) 0 =
      shorStrideSubIdx (frameDepth_eq (⟨j,by omega⟩ : Fin L)) p k := by
    apply Fin.ext
    change (9*(9*p.1+k.1)+0)*9^(L-(j+1)-1)=(9*p.1+k.1)*9^(L-j-1)
    have hh : L-j-1=(L-(j+1)-1)+1 := by omega
    rw [hh,Nat.pow_succ]
    ring
  change localConcatDataIdx L (finProdFinEquiv (br,_)) =
    localConcatDataIdx L (finProdFinEquiv (br,_))
  rw [he]

theorem frameActive_mono {L : ℕ} (i j : Fin L) (hij : i.1≤j.1) :
    ∀ w, w∈frameActiveWireList (frameDepth_eq i) → w∈frameActiveWireList (frameDepth_eq j) := by
  suffices h : ∀ k (hkl : k<L), i.1≤k →
      ∀ w,w∈frameActiveWireList (frameDepth_eq i) →
        w∈frameActiveWireList (frameDepth_eq (⟨k,hkl⟩ : Fin L)) from h j.1 j.2 hij
  intro k
  induction k with
  | zero =>
    intro hk hi w hw
    have he : i=(⟨0,hk⟩ : Fin L) := Fin.ext (Nat.le_zero.mp hi)
    exact he ▸ hw
  | succ k ih =>
    intro hk hi w hw
    by_cases hie : i.1=k+1
    · have he : i=(⟨k+1,hk⟩ : Fin L) := Fin.ext hie
      exact he ▸ hw
    · exact frameActive_next hk w (ih (by omega) (by omega) w hw)

theorem frameBatch_inactive_comm_nested {L : ℕ} (i j : Fin L) (hij : i.1≤j.1)
    (A : (Fin (3^L) × Fin (9^i.1)) → Matrix (ABNOut 9) (ABNOut 9) ℂ)
    (B : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ) :
    frameBatch (frameDepth_eq i) A*inactiveBatch (frameDepth_eq j) B =
      inactiveBatch (frameDepth_eq j) B*frameBatch (frameDepth_eq i) A := by
  unfold inactiveBatch
  symm
  apply listProd_map_right_comm
  intro w hw
  symm
  unfold frameBatch
  apply listProd_map_right_comm
  intro bp _
  exact wireLift_comm_disjoint
    (fun k _ h => (mem_frameInactiveWireList _ w).1 hw
      (frameActive_mono i j hij w ((mem_frameActiveWireList _ w).2 ⟨bp,k,h⟩)))
    (A bp) (singleQubitOperator (B w))

def encoderLocalStep (s : ℕ) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  if h : s<6 then frameEncodeStep ⟨s,h⟩ else 1

def decoderLocalStep (s : ℕ) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  if h : s<16 then frameDecodeStep ⟨s,h⟩ else 1

def encoderStart {L : ℕ} (j : Fin L) : ℕ := 1+6*j.1
def decoderStart {L : ℕ} (j : Fin L) : ℕ := 6*L+4+16*(L-j.1-1)

def encoderFrameMatrix {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^j.1)) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  localNoisyFrameStage encoderLocalStep
    (fun s i => P (encoderStart j+s) (frameWireEmbedding (frameDepth_eq j) bp i)) 6

def decoderFrameMatrix {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^j.1)) : Matrix (ABNOut 9) (ABNOut 9) ℂ :=
  localNoisyFrameStage decoderLocalStep
    (fun s i => P (decoderStart j+s) (frameWireEmbedding (frameDepth_eq j) bp i)) 16

def encoderInactiveMatrix {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ :=
  idleBellStage (fun s => P (encoderStart j+s)) 6

def decoderInactiveMatrix {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ :=
  idleBellStage (fun s => P (decoderStart j+s)) 16

/-- Native interval evolution with the actual Bell Pauli before every
physical unitary, exactly as in the ABN noisy PEPS prefix. -/
def localBellRange {L : ℕ} (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (start : ℕ) :
    ℕ → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ
  | 0 => 1
  | s+1 => abnLayerUnitary (localConcatLayerNat inst L (start+s)) *
    bellPauliStringOp (P (start+s)) * localBellRange inst P start s

theorem localBellRange_add {L : ℕ} (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (start a b : ℕ) :
    localBellRange inst P start (a+b)=localBellRange inst P (start+a) b*localBellRange inst P start a := by
  induction b with
  | zero => simp [localBellRange]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,localBellRange,localBellRange,ih]
    rw [Nat.add_assoc start a b]
    simp only [mul_assoc]

theorem localBellRange_encoder_stage {L : ℕ} (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (j : Fin L) :
    localBellRange inst P (encoderStart j) 6 =
      frameBatch (frameDepth_eq j) (encoderFrameMatrix j P)*
        inactiveBatch (frameDepth_eq j) (encoderInactiveMatrix j P) := by
  have he : ∀ s≤6, localBellRange inst P (encoderStart j) s =
      noisyFrameStage (frameDepth_eq j) encoderLocalStep (fun t => P (encoderStart j+t)) s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [localBellRange,noisyFrameStage,ih (by omega)]
      have h : s<6 := by omega
      have hgate : localConcatLayerNat inst L (encoderStart j+s) =
          shorEncLevelLayer (frameDepth_eq j) ⟨s,h⟩ := by
        unfold encoderStart
        rw [localConcatLayerNat_enc inst j.2 ⟨s,h⟩]
        have hc {r₁ r₂ : ℕ} (h₁ : j.1+1+r₁=L) (h₂ : j.1+1+r₂=L) :
            shorEncLevelLayer h₁ (⟨s,h⟩ : Fin 6)=shorEncLevelLayer h₂ ⟨s,h⟩ := by
          have hr : r₁=r₂ := by omega
          subst r₂; rfl
        exact hc _ _
      rw [hgate,shorEncLevelLayer_wireLift]
      unfold encoderLocalStep
      rw [dite_eq_left h]
  rw [he 6 (le_refl _),noisyFrameStage_factor]
  rfl

theorem localBellRange_decoder_stage {L : ℕ} (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (j : Fin L) :
    localBellRange inst P (decoderStart j) 16 =
      frameBatch (frameDepth_eq j) (decoderFrameMatrix j P)*
        inactiveBatch (frameDepth_eq j) (decoderInactiveMatrix j P) := by
  have he : ∀ s≤16, localBellRange inst P (decoderStart j) s =
      noisyFrameStage (frameDepth_eq j) decoderLocalStep (fun t => P (decoderStart j+t)) s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [localBellRange,noisyFrameStage,ih (by omega)]
      have h : s<16 := by omega
      have hk : L-j.1-1<L := by have := j.2; omega
      have hgate : localConcatLayerNat inst L (decoderStart j+s) =
          shorDecLevelLayer (frameDepth_eq j) ⟨s,h⟩ := by
        unfold decoderStart
        rw [localConcatLayerNat_dec inst hk ⟨s,h⟩]
        exact shorDecLevelLayer_congr _ (frameDepth_eq j) (by have := j.2; omega) _ _ rfl
      rw [hgate,shorDecLevelLayer_wireLift]
      unfold decoderLocalStep
      rw [dite_eq_left h]
  rw [he 16 (le_refl _),noisyFrameStage_factor]
  rfl

theorem encoderFrameMatrix_clean {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^j.1))
    (h : ∀ s<6,∀ i,P (encoderStart j+s) (frameWireEmbedding (frameDepth_eq j) bp i)=.bI) :
    encoderFrameMatrix j P bp=frameEncoder := by
  unfold encoderFrameMatrix
  rw [localNoisyFrameStage_clean _ _ _ h]
  simp [localNoisyFrameStage,encoderLocalStep,bellPauliStringOp_bI,frameEncoder,mul_assoc]

theorem decoderFrameMatrix_clean {L : ℕ} (j : Fin L) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^j.1))
    (h : ∀ s<16,∀ i,P (decoderStart j+s) (frameWireEmbedding (frameDepth_eq j) bp i)=.bI) :
    decoderFrameMatrix j P bp=frameDecoder := by
  unfold decoderFrameMatrix
  rw [localNoisyFrameStage_clean _ _ _ h,←frameDecodeOperator_eq]
  simp [localNoisyFrameStage,decoderLocalStep,bellPauliStringOp_bI,frameDecodeOperator,mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
