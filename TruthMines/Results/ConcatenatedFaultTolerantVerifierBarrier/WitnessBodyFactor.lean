module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.BodyBoundaryFactor

/-! The genuine populated magic witness is moved into each physical
leaf pair, along with all preactivation spectator noise on that wire.
This gives the exact hierarchical operator for the prepared input,
not a circuit conditioned on a measurement of the witness. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def witnessWireList (L : ℕ) : List (Fin (ftConcatM L)) :=
  (List.finRange (ftConcatCodeLen L)).map (localConcatWitIdx L)

theorem witnessWireList_mem (L : ℕ) (w : Fin (ftConcatM L)) :
    w∈witnessWireList L ↔ ∃ i,localConcatWitIdx L i=w := by
  simp [witnessWireList]

theorem data_not_witnessWireList (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    localConcatDataIdx L idx∉witnessWireList L := by
  intro h
  obtain ⟨i,hi⟩ := (witnessWireList_mem _ _).1 h
  exact localConcatDataIdx_ne_wit L idx i hi.symm

theorem witnessWireList_subset_leaf (L : ℕ) (w : Fin (ftConcatM L))
    (h : w∈witnessWireList L) : w∈(leafRegisterGroup L).activeWires := by
  obtain ⟨i,rfl⟩ := (witnessWireList_mem _ _).1 h
  exact leafRegisterGroup_mem_wit L i

def witnessInputPrep (L : ℕ) (inst : Bool) (z : Fin 2) (w : Fin (ftConcatM L)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈witnessWireList L ∧ inst=true then magicWitnessPrep z else 1

def bodyPreWitness {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) (w : Fin (ftConcatM L)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈witnessWireList L then bodyPre P w * witnessInputPrep L inst z w else 1

def bodyPreRest {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (w : Fin (ftConcatM L)) : Matrix (Fin 2) (Fin 2) ℂ :=
  if w∈witnessWireList L then 1 else bodyPre P w

theorem bodyPre_split {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) :
    fullSingleBatch (bodyPre P)*fullSingleBatch (witnessInputPrep L inst z) =
      fullSingleBatch (bodyPreWitness P inst z)*fullSingleBatch (bodyPreRest P) := by
  rw [←fullSingleBatch_mul,←fullSingleBatch_mul]
  congr 1
  funext w
  by_cases h : w∈witnessWireList L <;> simp [bodyPreWitness,bodyPreRest,witnessInputPrep,h]

theorem editorActiveEnc_comm_witness {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) :
    editorActiveEnc P L*fullSingleBatch (bodyPreWitness P inst z) =
      fullSingleBatch (bodyPreWitness P inst z)*editorActiveEnc P L :=
  editorActiveEnc_comm_single_of_data_one P _ (fun idx =>
    ite_eq_right (data_not_witnessWireList L idx)) L

theorem leafRegisterGroup_embedding_witness (L : ℕ) (bp : Fin (3^L) × Fin (9^L)) :
    (leafRegisterGroup L).embedding bp leafWitness=localConcatWitIdx L (finProdFinEquiv bp) := by
  change physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2 leafWitness=_
  rw [physicalLeafEmbedding_eq]
  rfl

theorem leafRegisterGroup_embedding_root (L : ℕ) (bp : Fin (3^L) × Fin (9^L)) :
    (leafRegisterGroup L).embedding bp (treeRoot 0)=localConcatDataIdx L (finProdFinEquiv bp) := by
  change physicalTreeEmbedding (show L+0=L by simp) bp.1 bp.2 (treeRoot 0)=_
  rw [physicalLeafEmbedding_eq]
  rfl

def dressedLeafMatrix {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) (bp : Fin (3^L) × Fin (9^L)) :
    Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ :=
  leafMatrix inst P bp * wireSingleOperator leafWitness
    (bodyPreWitness P inst z (localConcatWitIdx L (finProdFinEquiv bp)))

theorem fullSingleBatch_witness_factor {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) :
    fullSingleBatch (bodyPreWitness P inst z) =
      forestProduct (show L+0=L by simp) (fun bp => wireSingleOperator leafWitness
        (bodyPreWitness P inst z (localConcatWitIdx L (finProdFinEquiv bp)))) := by
  rw [(leafRegisterGroup L).fullSingle_split]
  have hi : (leafRegisterGroup L).idle (bodyPreWitness P inst z)=1 := by
    apply (leafRegisterGroup L).idle_one_of
    intro w hw
    unfold bodyPreWitness
    exact ite_eq_right (fun h => ((leafRegisterGroup L).mem_inactive _).1 hw
      (witnessWireList_subset_leaf L w h))
  rw [hi,mul_one,←leafRegisterGroup_batch]
  congr 1
  funext bp
  have he : (fun i => bodyPreWitness P inst z ((leafRegisterGroup L).embedding bp i)) =
      fun i => if i=leafWitness then bodyPreWitness P inst z (localConcatWitIdx L (finProdFinEquiv bp)) else 1 := by
    funext i
    have hs : i=treeRoot 0 ∨ i=leafWitness := by
      fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hs with rfl|rfl
    · rw [leafRegisterGroup_embedding_root,ite_eq_right leafWitness_ne_root.symm]
      exact ite_eq_right (data_not_witnessWireList _ _)
    · rw [leafRegisterGroup_embedding_witness,ite_eq_left rfl]
  rw [he,fullSingleBatch_single]

/-- Complete physical body on the zero-witness basis input with the
actual YES magic-witness preparation included. On NO the preparation
is identity and the theorem holds for arbitrary witness input. -/
theorem localBellRange_dressedBody {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (inst : Bool) (z : Fin 2)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) :
    localBellRange inst P 0 (22*L+5)*fullSingleBatch (witnessInputPrep L inst z) =
      fullSingleBatch (bodyPost P) *
        forestProduct (show 0+L=L by simp)
          (fun bp => (physicalHierarchy hqD b bp.1 P (dressedLeafMatrix P inst z) L 0 (by simp) bp.2).operator) *
      fullSingleBatch (bodyPreRest P) := by
  rw [localBellRange_body_factor hqD b inst P,mul_assoc,bodyPre_split,
    physicalHierarchy_operator_eq,physicalHierarchy_operator_eq]
  simp only [mul_assoc]
  rw [←mul_assoc (editorActiveEnc P L) (fullSingleBatch (bodyPreWitness P inst z)),
    editorActiveEnc_comm_witness P inst z,mul_assoc,
    ←mul_assoc (forestProduct (show L+0=L by simp) (leafMatrix inst P))
      (fullSingleBatch (bodyPreWitness P inst z)),
    fullSingleBatch_witness_factor,←forestProduct_mul]
  rfl

theorem editorIdleEncSingle_clean_all {L : ℕ}
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (w : Fin (ftConcatM L))
    (h : ∀ t<6*L+1,P t w=.bI) :
    ∀ s≤L,editorIdleEncSingle P s w=1 := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hsl : s<L := by omega
    rw [editorIdleEncSingle,dite_eq_left hsl,ih (by omega),mul_one]
    unfold maskedInactive
    split_ifs
    · rfl
    · apply idleBellStage_clean
      intro t ht
      apply h
      unfold encoderStart
      change 1+6*s+t<6*L+1
      omega

theorem branchRootSingle_witness (L : ℕ) (idx : Fin (ftConcatCodeLen L)) :
    branchRootSingle L (localConcatWitIdx L idx)=1 := by
  unfold branchRootSingle
  apply ite_eq_right
  intro h
  obtain ⟨br,_,hb⟩ := List.mem_map.1 h
  exact localConcatDataIdx_ne_wit _ _ _ hb

theorem bodyPre_witness_clean {L : ℕ}
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (idx : Fin (ftConcatCodeLen L))
    (h : ∀ t<6*L+1,P t (localConcatWitIdx L idx)=.bI) :
    bodyPre P (localConcatWitIdx L idx)=1 := by
  unfold bodyPre
  rw [RegisterGroup.maskedIdle,ite_eq_left (leafRegisterGroup_mem_wit _ _),
    editorIdleEncSingle_clean_all _ _ h _ (le_refl _),branchRootSingle_witness,h 0 (by omega)]
  simp only [one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem dressedLeafMatrix_clean {L : ℕ}
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (inst : Bool) (z : Fin 2)
    (bp : Fin (3^L) × Fin (9^L))
    (h : ∀ s<3,∀ k,P (6*L+1+s) ((leafRegisterGroup L).embedding bp k)=.bI)
    (hw : ∀ t<6*L+1,P t (localConcatWitIdx L (finProdFinEquiv bp))=.bI) :
    dressedLeafMatrix P inst z bp =
      if inst then leafMagicOperator*wireSingleOperator leafWitness (magicWitnessPrep z) else 1 := by
  unfold dressedLeafMatrix bodyPreWitness
  have hm : localConcatWitIdx L (finProdFinEquiv bp)∈witnessWireList L :=
    (witnessWireList_mem _ _).2 ⟨_,rfl⟩
  rw [leafMatrix_clean _ _ _ h,ite_eq_left hm,bodyPre_witness_clean _ _ hw,one_mul]
  cases inst
  · simp [witnessInputPrep,wireSingleOperator_one]
  · simp [witnessInputPrep,hm]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
