module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.LeafWitnessTransfer

/-! Exact factorization of the physical encoder, witness-coupling and
decoder body, including all spectator Bell factors at the boundaries.
The independence is derived from disjoint actual wire supports. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem wireLift_comm_fullSingleBatch {n k : ℕ} (e : Fin k ↪ Fin n)
    (B : Matrix (ABNOut k) (ABNOut k) ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i, A (e i)=1) :
    wireLift e B*fullSingleBatch A=fullSingleBatch A*wireLift e B := by
  unfold fullSingleBatch
  symm
  apply listProd_map_right_comm
  intro w _
  symm
  by_cases hw : ∃ i,e i=w
  · obtain ⟨i,rfl⟩ := hw
    rw [h i,wireSingleOperator_one,one_mul,mul_one]
  · exact wireLift_comm_disjoint (fun i _ he => hw ⟨i,he⟩) B (singleQubitOperator (A w))

theorem editorActiveEnc_comm_single_of_data_one {L : ℕ}
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (A : Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ idx,A (localConcatDataIdx L idx)=1) :
    ∀ s,editorActiveEnc P s*fullSingleBatch A=fullSingleBatch A*editorActiveEnc P s := by
  intro s
  induction s with
  | zero => simp [editorActiveEnc]
  | succ s ih =>
    by_cases hs : s<L
    · rw [editorActiveEnc,dite_eq_left hs,mul_assoc,ih,←mul_assoc]
      have hc : frameBatch (frameDepth_eq (⟨s,hs⟩ : Fin L))
          (encoderFrameMatrix ⟨s,hs⟩ P)*fullSingleBatch A =
        fullSingleBatch A*frameBatch (frameDepth_eq (⟨s,hs⟩ : Fin L))
          (encoderFrameMatrix ⟨s,hs⟩ P) := by
        unfold frameBatch
        apply listProd_map_right_comm
        intro bp _
        exact wireLift_comm_fullSingleBatch _ _ _ (fun i => h _)
      rw [hc,mul_assoc]
    · rw [editorActiveEnc,dite_eq_right hs,ih]

theorem leafRegisterGroup_mem_data (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    localConcatDataIdx L idx∈(leafRegisterGroup L).activeWires := by
  obtain ⟨bp,hbp⟩ := (finProdFinEquiv : Fin (3^L) × Fin (9^L) ≃ Fin (ftConcatCodeLen L)).surjective idx
  apply ((leafRegisterGroup L).mem_active _).2
  refine ⟨bp,mem_shorFrameList _ _ _,⟨0,by decide⟩,?_⟩
  change physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2 ⟨0,by decide⟩=_
  rw [physicalLeafEmbedding_eq]
  exact congrArg (localConcatDataIdx L) hbp

theorem leafRegisterGroup_mem_wit (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    localConcatWitIdx L idx∈(leafRegisterGroup L).activeWires := by
  obtain ⟨bp,hbp⟩ := (finProdFinEquiv : Fin (3^L) × Fin (9^L) ≃ Fin (ftConcatCodeLen L)).surjective idx
  apply ((leafRegisterGroup L).mem_active _).2
  refine ⟨bp,mem_shorFrameList _ _ _,⟨1,by decide⟩,?_⟩
  change physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2 ⟨1,by decide⟩=_
  rw [physicalLeafEmbedding_eq]
  exact congrArg (localConcatWitIdx L) hbp

theorem editorActiveEnc_comm_leaf_idle {L : ℕ} (P Q : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    editorActiveEnc P L*(leafRegisterGroup L).idle (leafIdleMatrix Q) =
    (leafRegisterGroup L).idle (leafIdleMatrix Q)*editorActiveEnc P L := by
  rw [RegisterGroup.idle_eq_fullSingle]
  exact editorActiveEnc_comm_single_of_data_one _ _ (fun idx =>
    ite_eq_left (leafRegisterGroup_mem_data L idx)) _

def branchRootWireList (L : ℕ) : List (Fin (ftConcatM L)) :=
  (List.finRange (3^L)).map (localBranchRootIdx L)

def branchRootSingle (L : ℕ) (w : Fin (ftConcatM L)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈branchRootWireList L then hadamard1Q else 1

theorem branchRootWireList_nodup (L : ℕ) :
    (branchRootWireList L).Nodup :=
  (List.nodup_finRange _).map (injective_localBranchRootIdx L)

private theorem hadamard_list_single {n : ℕ} (ps : List (Fin n × Fin n))
    (h : ∀ p∈ps,p.1≠p.2) :
    abnLayerUnitary (mkHadamardGateList ps h) =
      (ps.map fun p => wireSingleOperator p.1 hadamard1Q).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change abnGateUnitary ⟨p.1,p.2,h p List.mem_cons_self,gateHadamardLeft⟩ *
      abnLayerUnitary (mkHadamardGateList ps _) =
      wireSingleOperator p.1 hadamard1Q * (ps.map fun p => wireSingleOperator p.1 hadamard1Q).prod
    rw [ih,abnGateUnitary_hadamardLeft_single _ rfl]

theorem branchRootHadamardLayer_single (L : ℕ) :
    abnLayerUnitary (branchRootHadamardLayer L)=fullSingleBatch (branchRootSingle L) := by
  unfold branchRootHadamardLayer
  rw [abnLayerUnitary_padDisjointGates,hadamard_list_single]
  have ha : (List.finRange (ftConcatM L)).Perm
      (branchRootWireList L++(List.finRange (ftConcatM L)).filter (fun w => decide (w∉branchRootWireList L))) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _)
    · rw [List.nodup_append]
      refine ⟨branchRootWireList_nodup L,(List.nodup_finRange _).filter _,?_⟩
      intro w hw v hv he
      subst v
      exact (of_decide_eq_true (List.mem_filter.1 hv).2) hw
    · ext w
      simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_finRange,true_and,
        decide_eq_true_eq,true_iff]
      exact Classical.em _
  unfold fullSingleBatch
  change _=singleProduct (branchRootSingle L) (List.finRange (ftConcatM L))
  have hb := listProd_map_perm_distinct (fun w => wireSingleOperator w (branchRootSingle L w))
    (fun i j hn => wireSingleOperator_comm i j hn _ _) ha (List.nodup_finRange _)
  change singleProduct (branchRootSingle L) (List.finRange (ftConcatM L)) =
    singleProduct (branchRootSingle L) _ at hb
  rw [hb,singleProduct_append]
  have hc : singleProduct (branchRootSingle L)
      ((List.finRange (ftConcatM L)).filter (fun w => decide (w∉branchRootWireList L)))=1 := by
    unfold singleProduct
    apply List.prod_eq_one
    intro A hA
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hA
    rw [branchRootSingle,ite_eq_right (of_decide_eq_true (List.mem_filter.1 hw).2),wireSingleOperator_one]
  rw [hc,mul_one]
  unfold singleProduct
  have hd : (List.map (fun w => wireSingleOperator w (branchRootSingle L w)) (branchRootWireList L)) =
      (List.map (fun w => wireSingleOperator w hadamard1Q) (branchRootWireList L)) := by
    apply List.map_congr_left
    intro w hw
    rw [branchRootSingle,ite_eq_left hw]
  rw [hd]
  unfold branchRootWireList branchRootHadamardPairs
  simp only [List.map_map,Function.comp_def]

theorem branchRootHadamard_at_zero (inst : Bool) (L : ℕ) :
    abnLayerUnitary (localConcatLayerNat inst L 0)=fullSingleBatch (branchRootSingle L) :=
  branchRootHadamardLayer_single L

theorem branchRootHadamard_at_readout (inst : Bool) (L : ℕ) :
    abnLayerUnitary (localConcatLayerNat inst L (22*L+4))=fullSingleBatch (branchRootSingle L) := by
  unfold localConcatLayerNat
  have h0 : (22*L+4:ℕ)≠0 := by omega
  have h1 : ¬22*L+4≤6*L := by omega
  have h2 : (22*L+4:ℕ)≠6*L+1 := by omega
  have h3 : (22*L+4:ℕ)≠6*L+2 := by omega
  have h4 : (22*L+4:ℕ)≠6*L+3 := by omega
  have h5 : ¬22*L+4<22*L+4 := lt_irrefl _
  simp only [h0,h1,h2,h3,h4,h5,↓reduceDIte,ite_true]
  exact branchRootHadamardLayer_single L

def bodyPre {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (w : Fin (ftConcatM L)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (leafRegisterGroup L).maskedIdle (leafIdleMatrix P) w *
    editorIdleEncSingle P L w * branchRootSingle L w * (P 0 w).pauliMat

def bodyPost {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (w : Fin (ftConcatM L)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  branchRootSingle L w * (P (22*L+4) w).pauliMat * editorIdleDecSingle P L w

theorem localBellRange_body_factor {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    localBellRange inst P 0 (22*L+5) =
      fullSingleBatch (bodyPost P) *
        forestProduct (show 0+L=L by simp)
          (fun bp => (physicalHierarchy hqD b bp.1 P (leafMatrix inst P) L 0 (by simp) bp.2).operator) *
      fullSingleBatch (bodyPre P) := by
  have hLen : 22*L+5=(((1+6*L)+3)+16*L)+1 := by omega
  rw [hLen,localBellRange_add,localBellRange_add,localBellRange_add,localBellRange_add]
  have hRead : 0+(1+6*L+3+16*L)=22*L+4 := by omega
  have hDec : 0+(1+6*L+3)=6*L+4+16*(L-L) := by omega
  have hMid : 0+(1+6*L)=6*L+1 := by omega
  rw [hRead,hDec,hMid,Nat.zero_add]
  rw [localBellRange_decoder_factor inst P L (le_refl _),localBellRange_middle_factor,
    localBellRange_encoder_factor inst P L (le_refl _)]
  have hFirst : localBellRange inst P 0 1=
      fullSingleBatch (branchRootSingle L)*bellPauliStringOp (P 0) := by
    rw [localBellRange]
    simp only [Nat.add_zero,localBellRange,mul_one,branchRootHadamard_at_zero]
  have hLast : localBellRange inst P (22*L+4) 1=
      fullSingleBatch (branchRootSingle L)*bellPauliStringOp (P (22*L+4)) := by
    rw [localBellRange]
    simp only [Nat.add_zero,localBellRange,mul_one,branchRootHadamard_at_readout]
  rw [hFirst,hLast]
  rw [editorIdleEnc_eq_fullSingleBatch,editorIdleDec_eq_fullSingleBatch,
    ←fullSingleBatch_bell,←fullSingleBatch_bell]
  have hc := editorActiveEnc_comm_leaf_idle P P
  rw [physicalHierarchy_operator_eq]
  simp only [mul_assoc]
  rw [←mul_assoc ((leafRegisterGroup L).idle (leafIdleMatrix P)) (editorActiveEnc P L),←hc,
    mul_assoc (editorActiveEnc P L),RegisterGroup.idle_eq_fullSingle]
  unfold bodyPre bodyPost
  simp only [fullSingleBatch_mul,mul_assoc]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
