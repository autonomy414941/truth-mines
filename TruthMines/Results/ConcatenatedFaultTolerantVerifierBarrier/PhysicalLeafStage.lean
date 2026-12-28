module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RegisterGroupStage

/-! Exact middle-slice grouping into the real data/witness leaf
pairs. The NO controlled-magic reflections cancel, whereas the YES
single reflection applies the populated witness eigenphase. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def codePairEmbedding (L : ℕ) (idx : Fin (ftConcatCodeLen L)) : Fin 2 ↪ Fin (ftConcatM L) :=
  ⟨fun k => if k=0 then localConcatDataIdx L idx else localConcatWitIdx L idx,
    fun i j h => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (localConcatDataIdx_ne_wit L idx idx h)
      · exact False.elim (localConcatDataIdx_ne_wit L idx idx h.symm)
      · rfl⟩

theorem codePairEmbedding_disjoint (L : ℕ) {i j : Fin (ftConcatCodeLen L)} (h : i≠j) :
    WireDisjoint (codePairEmbedding L i) (codePairEmbedding L j) := by
  intro a b he
  fin_cases a <;> fin_cases b
  · exact h (injective_localConcatDataIdx L he)
  · exact localConcatDataIdx_ne_wit L i j he
  · exact localConcatDataIdx_ne_wit L j i he.symm
  · exact h (injective_localConcatWitIdx L he)

theorem physicalLeafEmbedding_eq (L : ℕ) (bp : Fin (3^L) × Fin (9^L)) :
    physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2 =
      codePairEmbedding L (finProdFinEquiv bp) := by
  apply Function.Embedding.ext
  intro k
  have hk : k=treePair 0 (⟨0,by decide⟩,k) := by
    fin_cases k <;> rfl
  have hp : subtreeIndex (show L+0=L by simp) bp.2 (⟨0,by decide⟩ : Fin (9^0))=bp.2 :=
    Fin.ext (by simp [subtreeIndex])
  conv_lhs => rw [hk,physicalTreeEmbedding_apply]
  simp only [Equiv.symm_apply_apply,hp]
  rw [Equiv.symm_apply_apply]
  rfl

def leafRegisterGroup (L : ℕ) :
    RegisterGroup (Fin (3^L) × Fin (9^L)) (ftConcatM L) (treeWireCount 0) :=
  ⟨fun bp => physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2,
    shorFrameList L L,nodup_shorFrameList L L,fun _ _ h => physicalTreeEmbedding_disjoint _ h⟩

theorem leafRegisterGroup_batch (L : ℕ)
    (A : Fin (3^L) × Fin (9^L) → Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) :
    (leafRegisterGroup L).batch A=forestProduct (show L+0=L by simp) A := rfl

def leafMagicOperator : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ :=
  @pairCtrlOperator (treeWireCount 0) magicRefl1Q (⟨0,by decide⟩,⟨1,by decide⟩)

theorem leafMagicOperator_sq : leafMagicOperator*leafMagicOperator=1 := by
  unfold leafMagicOperator pairCtrlOperator
  simp only [ne_eq, Fin.mk.injEq, Nat.zero_ne_one, not_false_eq_true, ↓reduceDIte]
  exact abnGateUnitary_mul_self_of_U_sq _ ctrlMagicReflMat_mul_self

theorem leafMagicOperator_physical (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    wireLift (codePairEmbedding L idx) leafMagicOperator =
      pairCtrlOperator magicRefl1Q (localConcatDataIdx L idx,localConcatWitIdx L idx) := by
  exact @wireLift_pairCtrl _ 2 (codePairEmbedding L idx) magicRefl1Q ((0:Fin 2),(1:Fin 2))

private theorem codeIndexList_perm (L : ℕ) :
    ((shorFrameList L L).map (fun bp => (finProdFinEquiv bp : Fin (ftConcatCodeLen L)))).Perm
      (List.finRange (ftConcatCodeLen L)) := by
  classical
  apply List.perm_of_nodup_nodup_toFinset_eq
    ((nodup_shorFrameList L L).map finProdFinEquiv.injective) (List.nodup_finRange _)
  ext i
  simp only [List.mem_toFinset,List.mem_map,List.mem_finRange]
  constructor
  · intro _; trivial
  intro _
  obtain ⟨bp,hp⟩ := (finProdFinEquiv : Fin (3^L) × Fin (9^L) ≃ Fin (ftConcatCodeLen L)).surjective i
  exact ⟨bp,mem_shorFrameList _ _ _,hp⟩

/-- The actual two-qubit magic-witness layer on all physical leaves
is their exact disjoint product. -/
theorem magicWitnessCouplingLayer_leafBatch (L : ℕ) :
    abnLayerUnitary (magicWitnessCouplingLayer L)=(leafRegisterGroup L).batch (fun _ => leafMagicOperator) := by
  unfold magicWitnessCouplingLayer
  rw [abnLayerUnitary_padDisjointGates,abnLayerUnitary_ctrl_eq_product]
  let f : Fin (ftConcatCodeLen L) → Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ :=
    fun idx => pairCtrlOperator magicRefl1Q (localConcatDataIdx L idx,localConcatWitIdx L idx)
  have hA : (leafRegisterGroup L).batch (fun _ => leafMagicOperator) =
      ((shorFrameList L L).map fun bp => f (finProdFinEquiv bp)).prod := by
    unfold RegisterGroup.batch wireFamilyProduct leafRegisterGroup
    congr 1
    apply List.map_congr_left
    intro bp _
    change wireLift (physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2) leafMagicOperator = _
    rw [physicalLeafEmbedding_eq]
    exact leafMagicOperator_physical L (finProdFinEquiv bp)
  rw [hA]
  unfold pairCtrlProduct magicWitnessPairs
  rw [List.map_map]
  change ((List.finRange (ftConcatCodeLen L)).map f).prod =
    ((shorFrameList L L).map fun bp => f (finProdFinEquiv bp)).prod
  have hh := listProd_map_perm_distinct f
    (fun i j h => by
      unfold f
      rw [←leafMagicOperator_physical L i,←leafMagicOperator_physical L j]
      exact wireLift_comm_disjoint (codePairEmbedding_disjoint L h) leafMagicOperator leafMagicOperator)
      (codeIndexList_perm L) ((nodup_shorFrameList L L).map finProdFinEquiv.injective)
  refine hh.symm.trans ?_
  exact congrArg List.prod (List.map_map (g:=f) (f:=fun bp : Fin (3^L) × Fin (9^L) =>
    (finProdFinEquiv bp : Fin (ftConcatCodeLen L))) (l:=shorFrameList L L))

def leafIdealStep (inst : Bool) (s : ℕ) : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ :=
  if s=1 then leafMagicOperator else if s=2 ∧ inst=false then leafMagicOperator else 1

def leafMatrix {L : ℕ} (inst : Bool) (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^L)) : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ :=
  registerGroupLocalStage (leafIdealStep inst)
    (fun s i => P (6*L+1+s) ((leafRegisterGroup L).embedding bp i)) 3

def leafIdleMatrix {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    Fin (ftConcatM L) → Matrix (Fin 2) (Fin 2) ℂ :=
  idleBellStage (fun s => P (6*L+1+s)) 3

theorem localMiddleLayer_eq {L : ℕ} (inst : Bool) (s : ℕ) (hs : s<3) :
    abnLayerUnitary (localConcatLayerNat inst L (6*L+1+s)) =
      (leafRegisterGroup L).batch (fun _ => leafIdealStep inst s) := by
  interval_cases s
  · have hm : 6*L+1+0=6*L+1 := by omega
    rw [hm]
    unfold localConcatLayerNat
    have h0 : (6*L+1:ℕ)≠0 := by omega
    have h1 : ¬6*L+1≤6*L := by omega
    simp only [h0,h1,↓reduceDIte]
    rw [abnLayerUnitary_eq_one_of_all_U_eq_one _ (dataDummyIdleLayer_U_eq_one L)]
    exact (RegisterGroup.batch_one _).symm
  · have hm : 6*L+1+1=6*L+2 := by omega
    rw [hm]
    unfold localConcatLayerNat
    have h0 : (6*L+2:ℕ)≠0 := by omega
    have h1 : ¬6*L+2≤6*L := by omega
    have h2 : (6*L+2:ℕ)≠6*L+1 := by omega
    simp only [h0,h1,h2,↓reduceDIte]
    exact magicWitnessCouplingLayer_leafBatch L
  · have hm : 6*L+1+2=6*L+3 := by omega
    rw [hm]
    unfold localConcatLayerNat
    have h0 : (6*L+3:ℕ)≠0 := by omega
    have h1 : ¬6*L+3≤6*L := by omega
    have h2 : (6*L+3:ℕ)≠6*L+1 := by omega
    have h3 : (6*L+3:ℕ)≠6*L+2 := by omega
    simp only [h0,h1,h2,h3,↓reduceDIte]
    cases inst
    · exact magicWitnessCouplingLayer_leafBatch L
    · change abnLayerUnitary (padDisjointGates (ftConcatM L) []) = _
      rw [abnLayerUnitary_padDisjointGates]
      exact (RegisterGroup.batch_one _).symm

theorem localBellRange_middle_factor {L : ℕ} (inst : Bool)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    localBellRange inst P (6*L+1) 3 =
      forestProduct (show L+0=L by simp) (leafMatrix inst P) *
        (leafRegisterGroup L).idle (leafIdleMatrix P) := by
  have h : ∀ s≤3, localBellRange inst P (6*L+1) s =
      (leafRegisterGroup L).noisyStage (fun j _ => leafIdealStep inst j)
        (fun j => P (6*L+1+j)) s := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs
      rw [localBellRange,RegisterGroup.noisyStage,ih (by omega),localMiddleLayer_eq inst s (by omega)]
  rw [h 3 (le_refl _),RegisterGroup.noisyStage_factor,leafRegisterGroup_batch]
  rfl

theorem leafMatrix_clean {L : ℕ} (inst : Bool)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (bp : Fin (3^L) × Fin (9^L))
    (h : ∀ s<3,∀ k,P (6*L+1+s) ((leafRegisterGroup L).embedding bp k)=.bI) :
    leafMatrix inst P bp=if inst then leafMagicOperator else 1 := by
  have h0 := funext (h 0 (by omega))
  have h1 := funext (h 1 (by omega))
  have h2 := funext (h 2 (by omega))
  unfold leafMatrix
  simp only [registerGroupLocalStage,h0,h1,h2,bellPauliStringOp_bI,mul_one]
  cases inst <;> simp [leafIdealStep,leafMagicOperator_sq]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
