module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.AccumulatorSupport

/-! The exact global Bell trajectory factorizes over the actual
tiled physical registers for product inputs. The populated YES input
is the actual magic tensor, not an additional verifier gate. A
separate linear prefix matrix handles arbitrary entangled NO inputs. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

theorem bellPauliStringOp_block_prod {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (P : Fin (2^D)→ABNBellLabel)
    (φ : Fin (ftConcatR D L)→(ABNOut (ftConcatM L)→ℂ)) :
    bellPauliStringOp P *ᵥ (fun x => ∏ b,φ b (ftConcatSlice hqD x b)) =
      fun y => ∏ b,(bellPauliStringOp (fun w => P (ftConcatBlockWire hqD b w)) *ᵥ φ b)
        (ftConcatSlice hqD y b) := by
  funext y
  rw [bellPauliStringOp_mulVec_apply]
  simp_rw [bellPauliStringOp_mulVec_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [←Equiv.prod_comp (ftConcatBlockEquiv hqD),Fintype.prod_prod_type]
    rfl

theorem abnCustomPrefix_blockFactor {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (inst : Bool) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (φ : Fin (ftConcatR D L)→(ABNOut (ftConcatM L)→ℂ)) :
    ∀ s (hs : s≤D),
      abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL inst D L ℓ))
        Q s hs (fun x => ∏ b,φ b (ftConcatSlice hqD x b)) =
      fun y => ∏ b,(localBellRange inst (blockBell hqD b Q) 0 s *ᵥ φ b) (ftConcatSlice hqD y b) := by
  intro s
  induction s with
  | zero =>
    intro hs
    simp [abnCustomPrefix,localBellRange]
  | succ s ih =>
    intro hs
    have ht : s<D := hs
    rw [abnCustomPrefix,ih (by omega),bellPauliStringOp_block_prod,
      show ftConcatVerifierLayersL inst D L ⟨s,ht⟩=
        tileConcatBlocks hqD (fun _ => localConcatLayerNat inst L s) by
          simp [ftConcatVerifierLayersL,hqD],
      abnLayerUnitary_tileConcatBlocks_mulVec_prod]
    funext y
    apply Finset.prod_congr rfl
    intro b _
    have hP : (fun w => Q (⟨s,ht⟩,ftConcatBlockWire hqD b w))=blockBell hqD b Q s := by
      funext w
      unfold blockBell
      rw [dite_eq_left ht]
    rw [hP,localBellRange]
    simp only [Nat.zero_add,←Matrix.mulVec_mulVec]

theorem witnessInputPrep_no (L : ℕ) (z : Fin 2) :
    fullSingleBatch (witnessInputPrep L false z)=1 := by
  have h : witnessInputPrep L false z=(fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    funext w; simp [witnessInputPrep]
  rw [h,fullSingleBatch_one]

theorem witnessInputPrep_yes (L : ℕ) (z : Fin 2) :
    fullSingleBatch (witnessInputPrep L true z) *ᵥ abnBasisKet 0 =
      localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L z) := by
  have he := localDataWitVec_prod_eq_sum_mkCodeMagicProdVec L (abnBasisKet 0) (fun _ => magicEigenVec z)
  change localDataWitVec L (abnBasisKet 0) (magicBlockWitnessVec L z)=_ at he
  rw [he,Finset.sum_eq_single 0]
  · have hket : abnBasisKet (0 : Qubits (Fin (ftConcatCodeLen L))) 0=1 := by simp [abnBasisKet]
    rw [hket,one_smul]
    funext y
    rw [entry_eq_mulVec_basis,fullSingleBatch_apply]
    unfold prodQubitVec
    apply Finset.prod_congr rfl
    intro w _
    change witnessInputPrep L true z w (y w) 0=mkCodeMagicProdVec L 0 (fun _ => magicEigenVec z) w (y w)
    by_cases hw : w∈witnessWireList L
    · obtain ⟨i,rfl⟩ := (witnessWireList_mem _ _).1 hw
      have hw' : localConcatWitIdx L i∈witnessWireList L := (witnessWireList_mem _ _).2 ⟨i,rfl⟩
      rw [mkCodeMagicProdVec_wit]
      simp [witnessInputPrep,hw',magicWitnessPrep]
    · have hw' : ¬(w∈witnessWireList L ∧ true=true) := fun hh => hw hh.1
      unfold witnessInputPrep
      rw [ite_eq_right hw']
      by_cases hd : ∃ i,localConcatDataIdx L i=w
      · obtain ⟨i,rfl⟩ := hd
        rw [mkCodeMagicProdVec_data]
        simp [Matrix.one_apply,qubitKet]
      · rw [mkCodeMagicProdVec_other _ _ _ (fun i => ⟨fun hh => hd ⟨i,hh.symm⟩,
          fun hh => hw ((witnessWireList_mem _ _).2 ⟨i,hh.symm⟩)⟩)]
        simp [Matrix.one_apply,qubitKet]
  · intro c _ hc
    simp [abnBasisKet,hc]
  · simp

def globalMagicInit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (z : Fin 2) : ABNOut (2^D)→ℂ :=
  embedBlockDataWitnessState (ftConcatDataWire hqD) (ftConcatWitWire hqD)
    (fun _ => abnBasisKet 0) (fun _ => magicBlockWitnessVec L z)

theorem globalMagicPrefix_factor {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (Q : Fin D × Fin (2^D)→ABNBellLabel) (z : Fin 2) (s : ℕ) (hs : s≤D) :
    abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL true D L ℓ)) Q s hs
      (globalMagicInit hqD z) =
      fun y => ∏ b:Fin (ftConcatR D L),
        preparedLocalOutput true z (blockBell hqD b Q) s 0 (ftConcatSlice hqD y b) := by
  unfold globalMagicInit
  rw [embedBlockDataWitnessState_eq_blockProd,abnCustomPrefix_blockFactor hqD true Q]
  funext y
  apply Finset.prod_congr rfl
  intro b _
  rw [←witnessInputPrep_yes L z,Matrix.mulVec_mulVec]
  rfl

theorem globalBasisPrefix_factor {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (Q : Fin D × Fin (2^D)→ABNBellLabel) (x : ABNOut (2^D)) (s : ℕ) (hs : s≤D) :
    abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) Q s hs (abnBasisKet x) =
      fun y => ∏ b:Fin (ftConcatR D L),
        preparedLocalOutput false 0 (blockBell hqD b Q) s (ftConcatSlice hqD x b) (ftConcatSlice hqD y b) := by
  rw [abnBasisKet_eq_prod_ftConcatSlice hqD x,abnCustomPrefix_blockFactor hqD false Q]
  funext y
  apply Finset.prod_congr rfl
  intro b _
  unfold preparedLocalOutput
  rw [witnessInputPrep_no,mul_one]

def customPrefixMatrix {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (Q : Fin D × Fin n→ABNBellLabel) :
    ∀ s, s≤D → Matrix (ABNOut n) (ABNOut n) ℂ
  | 0,_ => 1
  | s+1,hs => W ⟨s,hs⟩*bellPauliStringOp (fun w => Q (⟨s,hs⟩,w))*
      customPrefixMatrix W Q s (by omega)

theorem abnCustomPrefix_eq_mulVec {n D : ℕ} (W : Fin D → Matrix (ABNOut n) (ABNOut n) ℂ)
    (Q : Fin D × Fin n→ABNBellLabel) (v : ABNOut n→ℂ) :
    ∀ s (hs : s≤D),abnCustomPrefix W Q s hs v=customPrefixMatrix W Q s hs *ᵥ v := by
  intro s
  induction s with
  | zero => intro _; simp [abnCustomPrefix,customPrefixMatrix]
  | succ s ih =>
    intro hs
    rw [abnCustomPrefix,ih (by omega),customPrefixMatrix]
    simp only [mul_assoc,Matrix.mulVec_mulVec]

/-- Each Bell-resolved cut trajectory is the ordinary NO trajectory of
the initial all-one logical input, up to an exact scalar. -/
theorem cutPrefix_eq_phaseInput_scalar {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (hMem : 6*L+1<D) (Q : Fin D × Fin (2^D)→ABNBellLabel) :
    ∃ c : ℂ,∀ t (ht : t≤D),6*L+2≤t →
      abnCustomPrefix (ftConcatCutLayers hqD) Q t ht (abnBasisKet 0) =
        c • abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
          Q t ht (abnBasisKet (ftConcatPhaseInputBits hqD 1)) := by
  let layers := ftConcatVerifierLayersL false D L
  let P := prefixBellError layers Q (6*L+2) (by omega)
  let phase := prefixBellPhase layers Q (6*L+2) (by omega)
  let c := ftConcatCutSign hqD (fun i => (P i).xBit)
  refine ⟨c,?_⟩
  have hcl : ∀ ℓ : Fin D,ℓ.1<6*L+2 → ∀ g∈layers ℓ,
      g.U=gateHadamardLeft ∨ g.U=gateCtrl1 pauliXMat ∨ g.U=1 :=
    fun ℓ hℓ => ftConcatVerifierLayersL_prefix_clifford hqD false ℓ (by omega)
  have hp (v : ABNOut (2^D)→ℂ) :
      abnCustomPrefix (fun ℓ => abnLayerUnitary (layers ℓ)) Q (6*L+2) (by omega) v =
      phase • (bellPauliStringOp P *ᵥ abnCircuitRangeApply layers 0 (6*L+2) v) :=
    abnCustomPrefix_eq_bellError layers Q (6*L+2) (by omega) hcl v
  have henc0 : abnCircuitRangeApply layers 0 (6*L+1) (abnBasisKet 0)=ftConcatEncodedPhase hqD 0 := by
    simpa only [ftConcatPhaseInputBits_zero] using abnCircuitRangeApply_phaseInputBits hqD hMem false 0
  have henc1 := abnCircuitRangeApply_phaseInputBits hqD hMem false 1
  have hm (v : ABNOut (2^D)→ℂ) :
      abnCircuitRangeApply layers 0 (6*L+2) v=abnCircuitRangeApply layers 0 (6*L+1) v :=
    ideal_prefix_mem_identity hqD hMem v
  have hbase : abnCustomPrefix (ftConcatCutLayers hqD) Q (6*L+2) (by omega) (abnBasisKet 0) =
      c • abnCustomPrefix (fun ℓ => abnLayerUnitary (layers ℓ)) Q (6*L+2) (by omega)
        (abnBasisKet (ftConcatPhaseInputBits hqD 1)) := by
    rw [cut_prefix_mem hqD hMem Q,hp (abnBasisKet 0),hp (abnBasisKet (ftConcatPhaseInputBits hqD 1)),
      hm,hm,henc0,henc1,Matrix.mulVec_smul,ftConcatCutMat_bellEncodedPhase hqD]
    simp [c,smul_smul,mul_comm]
  intro t
  induction t with
  | zero => intro _ hh; omega
  | succ t ih =>
    intro ht hst
    by_cases ht' : 6*L+2≤t
    · rw [abnCustomPrefix,abnCustomPrefix,ih (by omega) ht']
      have he : ftConcatCutLayers hqD ⟨t,ht⟩=abnLayerUnitary (layers ⟨t,ht⟩) := by
        unfold ftConcatCutLayers ftConcatSignedLayers layers
        simp [show t≠6*L+1 by omega]
      rw [he,Matrix.mulVec_smul,Matrix.mulVec_smul]
    · have he : t=6*L+1 := by omega
      subst t
      exact hbase

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
