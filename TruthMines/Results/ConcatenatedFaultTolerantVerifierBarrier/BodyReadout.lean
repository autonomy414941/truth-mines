module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.PhysicalCleanHierarchy

/-! Exact wrong-root exclusion on the full noisy physical body. All
other branches, the spectators, and the garbage left by recovery can
be arbitrary. Only the selected branch's true rectangle and its two
outer root Hadamards need be good. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem physicalBranchRoot (L : ℕ) (bp : Fin (3^L) × Fin (9^0)) :
    physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2 (treeRoot L)=localBranchRootIdx L bp.1 := by
  rw [physicalTreeEmbedding_apply]
  unfold treeRoot localBranchRootIdx
  simp only [Equiv.symm_apply_apply,↓reduceIte]
  congr 2
  refine Prod.ext ?_ ?_
  · rfl
  apply Fin.ext
  have hp : bp.2.1=0 := by
    have ht : bp.2.1<1 := bp.2.2
    omega
  change bp.2.1*9^L+0=0
  rw [hp,zero_mul,zero_add]

theorem branchRootSingle_root (L : ℕ) (br : Fin (3^L)) :
    branchRootSingle L (localBranchRootIdx L br)=hadamard1Q :=
  ite_eq_left (List.mem_map.2 ⟨br,by simp,rfl⟩)

theorem branchRoot_active_first {L : ℕ} (hL : 0<L) (br : Fin (3^L)) :
    localBranchRootIdx L br∈frameActiveWireList (frameDepth_eq (⟨0,hL⟩ : Fin L)) := by
  apply (mem_frameActiveWireList _ _).2
  refine ⟨(br,⟨0,by positivity⟩),0,?_⟩
  change localConcatDataIdx L (finProdFinEquiv (br,shorStrideSubIdx
    (frameDepth_eq (⟨0,hL⟩ : Fin L)) ⟨0,by positivity⟩ 0))=_
  unfold localBranchRootIdx
  congr 2
  refine Prod.ext ?_ ?_
  · rfl
  apply Fin.ext
  simp [shorStrideSubIdx]

theorem bodyPreRest_root_clean {L : ℕ} (hL : 0<L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (br : Fin (3^L))
    (h : P 0 (localBranchRootIdx L br)=.bI) :
    bodyPreRest P (localBranchRootIdx L br)=hadamard1Q := by
  let w := localBranchRootIdx L br
  let j : Fin L := ⟨0,hL⟩
  have hn : w∉witnessWireList L := data_not_witnessWireList _ _
  have ha : w∈(leafRegisterGroup L).activeWires := leafRegisterGroup_mem_data _ _
  have hi : editorIdleEncSingle P L w=1 :=
    editorIdleEncSingle_clean_activated P j w (branchRoot_active_first hL br)
      (fun t ht => by
        have he : t=0 := by change t<1 at ht; omega
        subst t; exact h) L (le_refl _)
  change bodyPreRest P w=_
  rw [bodyPreRest,ite_eq_right hn,bodyPre,RegisterGroup.maskedIdle,ite_eq_left ha,hi]
  have hr : branchRootSingle L w=hadamard1Q := branchRootSingle_root L br
  have hb : (P 0 w).pauliMat=1 := by rw [show P 0 w=.bI from h]; ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [hr,hb]
  simp

theorem bodyPost_root_clean {L : ℕ} (hL : 0<L)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (br : Fin (3^L))
    (h : P (22*L+4) (localBranchRootIdx L br)=.bI) :
    bodyPost P (localBranchRootIdx L br)=hadamard1Q := by
  let w := localBranchRootIdx L br
  let j : Fin L := ⟨0,hL⟩
  have hi : editorIdleDecSingle P L w=1 :=
    editorIdleDecSingle_root P j w (branchRoot_active_first hL br) L (le_refl _) (fun _ _ => Nat.zero_le _)
  change bodyPost P w=_
  unfold bodyPost
  have hr : branchRootSingle L w=hadamard1Q := branchRootSingle_root L br
  have hb : (P (22*L+4) w).pauliMat=1 := by rw [show P (22*L+4) w=.bI from h]; ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [hr,hb,hi]
  simp

def branchRegisterGroup (L : ℕ) :
    RegisterGroup (Fin (3^L) × Fin (9^0)) (ftConcatM L) (treeWireCount L) :=
  ⟨fun bp => physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2,shorFrameList L 0,
    nodup_shorFrameList L 0,fun _ _ h => physicalTreeEmbedding_disjoint _ h⟩

theorem branchRegisterGroup_batch (L : ℕ)
    (A : Fin (3^L) × Fin (9^0) → Matrix (ABNOut (treeWireCount L)) (ABNOut (treeWireCount L)) ℂ) :
    (branchRegisterGroup L).batch A=forestProduct (show 0+L=L by simp) A := rfl

def branchSelectedH {L : ℕ} (bp cq : Fin (3^L) × Fin (9^0)) :
    Matrix (ABNOut (treeWireCount L)) (ABNOut (treeWireCount L)) ℂ :=
  if cq=bp then wireSingleOperator (treeRoot L) hadamard1Q else 1

theorem forestProduct_selectedH {L : ℕ} (bp : Fin (3^L) × Fin (9^0)) :
    forestProduct (show 0+L=L by simp) (branchSelectedH bp)=wireSingleOperator (localBranchRootIdx L bp.1) hadamard1Q := by
  rw [←fullSingleBatch_single,(branchRegisterGroup L).fullSingle_split]
  have ha : (localBranchRootIdx L bp.1)∈(branchRegisterGroup L).activeWires :=
    ((branchRegisterGroup L).mem_active _).2 ⟨bp,mem_shorFrameList _ _ _,treeRoot L,physicalBranchRoot L bp⟩
  have hi : (branchRegisterGroup L).idle
    (fun w => if w=localBranchRootIdx L bp.1 then hadamard1Q else 1)=1 := by
    apply (branchRegisterGroup L).idle_one_of
    intro w hw
    apply ite_eq_right
    intro h
    subst w
    exact ((branchRegisterGroup L).mem_inactive _).1 hw ha
  rw [hi,mul_one,←branchRegisterGroup_batch]
  congr 1
  funext cq
  by_cases he : cq=bp
  · subst cq
    rw [branchSelectedH,ite_eq_left rfl,←fullSingleBatch_single]
    congr 1
    funext i
    have hiff : (branchRegisterGroup L).embedding bp i=localBranchRootIdx L bp.1 ↔ i=treeRoot L := by
      rw [←physicalBranchRoot L bp]
      change physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2 i=
        physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2 (treeRoot L) ↔ _
      exact ⟨fun hh => (physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2).injective hh,fun hh => congrArg _ hh⟩
    rw [if_congr hiff rfl rfl]
  · rw [branchSelectedH,ite_eq_right he]
    have hzero : (fun i => if (branchRegisterGroup L).embedding cq i=localBranchRootIdx L bp.1
        then hadamard1Q else 1)=(fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      funext i
      apply ite_eq_right
      intro h
      exact (branchRegisterGroup L).disjoint cq bp he i (treeRoot L) (h.trans (physicalBranchRoot L bp).symm)
    rw [hzero,fullSingleBatch_one]

def maskedRoot {n : ℕ} (i : Fin n) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (w : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if w=i then 1 else A w

theorem fullSingleBatch_mask_left {n : ℕ} (i : Fin n) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch A=fullSingleBatch (maskedRoot i A)*wireSingleOperator i (A i) := by
  rw [←fullSingleBatch_single,←fullSingleBatch_mul]
  congr 1
  funext w
  by_cases h : w=i <;> simp [maskedRoot,h]

theorem fullSingleBatch_mask_right {n : ℕ} (i : Fin n) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    fullSingleBatch A=wireSingleOperator i (A i)*fullSingleBatch (maskedRoot i A) := by
  rw [←fullSingleBatch_single,←fullSingleBatch_mul]
  congr 1
  funext w
  by_cases h : w=i <;> simp [maskedRoot,h]

def readoutSelected {L : ℕ} (bp cq : Fin (3^L) × Fin (9^0))
    (B : Matrix (ABNOut (treeWireCount L)) (ABNOut (treeWireCount L)) ℂ) :
    Matrix (ABNOut (treeWireCount L)) (ABNOut (treeWireCount L)) ℂ :=
  if cq=bp then rootReadoutOperator B else B

theorem localBellRange_selectedReadout {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (inst : Bool) (z : Fin 2)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (bp : Fin (3^L) × Fin (9^0))
    (h0 : P 0 (localBranchRootIdx L bp.1)=.bI) (h1 : P (22*L+4) (localBranchRootIdx L bp.1)=.bI) :
    localBellRange inst P 0 (22*L+5)*fullSingleBatch (witnessInputPrep L inst z) =
      fullSingleBatch (maskedRoot (localBranchRootIdx L bp.1) (bodyPost P)) *
        forestProduct (show 0+L=L by simp)
          (fun cq => readoutSelected bp cq ((physicalHierarchy hqD b cq.1 P
            (dressedLeafMatrix P inst z) L 0 (by simp) cq.2).operator)) *
      fullSingleBatch (maskedRoot (localBranchRootIdx L bp.1) (bodyPreRest P)) := by
  rw [localBellRange_dressedBody hqD b inst z P,
    fullSingleBatch_mask_left (localBranchRootIdx L bp.1) (bodyPost P),
    fullSingleBatch_mask_right (localBranchRootIdx L bp.1) (bodyPreRest P),
    bodyPost_root_clean hL P _ h1,bodyPreRest_root_clean hL P _ h0,←forestProduct_selectedH bp]
  let A := fun cq : Fin (3^L) × Fin (9^0) => (physicalHierarchy hqD b cq.1 P
    (dressedLeafMatrix P inst z) L 0 (by simp) cq.2).operator
  let B := forestProduct (show 0+L=L by simp) (branchSelectedH bp)
  let pre := fullSingleBatch (maskedRoot (localBranchRootIdx L bp.1) (bodyPreRest P))
  let post := fullSingleBatch (maskedRoot (localBranchRootIdx L bp.1) (bodyPost P))
  change (post*B*forestProduct (show 0+L=L by simp) A)*(B*pre)=_
  calc
    _ = post*(B*forestProduct (show 0+L=L by simp) A*B)*pre := by simp only [mul_assoc]
    _ = _ := by
      have he : B*forestProduct (show 0+L=L by simp) A*B =
        forestProduct (show 0+L=L by simp) (fun cq => readoutSelected bp cq (A cq)) := by
        unfold B
        rw [←forestProduct_mul,←forestProduct_mul]
        congr 1
        funext cq
        by_cases h : cq=bp <;> simp [branchSelectedH,readoutSelected,rootReadoutOperator,h]
      rw [he]

private theorem complexList_prod_zero_of_mem (xs : List ℂ) (h : 0∈xs) : xs.prod=0 := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rcases List.mem_cons.1 h with rfl|h
    · simp
    · simp [ih h]

theorem forestProduct_entry_zero_of_component {L j r : ℕ} (h : j+r=L)
    (A : Fin (3^L) × Fin (9^j) → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (bp : Fin (3^L) × Fin (9^j)) (x y : ABNOut (ftConcatM L))
    (hz : A bp (wireSlice (physicalTreeEmbedding h bp.1 bp.2) x)
      (wireSlice (physicalTreeEmbedding h bp.1 bp.2) y)=0) :
    forestProduct h A x y=0 := by
  classical
  unfold forestProduct
  rw [wireFamilyProduct_apply _ _ (fun _ _ hne => physicalTreeEmbedding_disjoint h hne) _
    (nodup_shorFrameList _ _)]
  split_ifs
  · exact complexList_prod_zero_of_mem _ (List.mem_map.2 ⟨bp,mem_shorFrameList _ _ _,hz⟩)
  · rfl

/-- Real output support at the selected decoded root, including noisy
preprocessing and all arbitrary spectator coordinates. -/
theorem localBellRange_body_wrongRoot_zero {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) (hz : inst=false → z=0)
    (bp : Fin (3^L) × Fin (9^0)) (x y : ABNOut (ftConcatM L))
    (hFresh : ∀ (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (bp.1,p) k)=0)
    (hWit : inst=true → ∀ i : Fin (9^L),x (localConcatWitIdx L (finProdFinEquiv (bp.1,i)))=0)
    (h0 : blockBell hqD b Q 0 (localBranchRootIdx L bp.1)=.bI)
    (h1 : blockBell hqD b Q (22*L+4) (localBranchRootIdx L bp.1)=.bI)
    (hg : ¬(frameTree hqD b bp.1 L 0 (by simp) bp.2).bad (fun loc => Q loc≠.bI))
    (hw : y (localBranchRootIdx L bp.1)≠x (localBranchRootIdx L bp.1)+z) :
    (localBellRange inst (blockBell hqD b Q) 0 (22*L+5)*
      fullSingleBatch (witnessInputPrep L inst z)) y x=0 := by
  rw [localBellRange_selectedReadout hqD hL b inst z _ bp h0 h1,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  let pre := maskedRoot (localBranchRootIdx L bp.1) (bodyPreRest (blockBell hqD b Q))
  let post := maskedRoot (localBranchRootIdx L bp.1) (bodyPost (blockBell hqD b Q))
  by_cases hu : fullSingleBatch pre u x=0
  · change _*fullSingleBatch pre u x=0
    rw [hu,mul_zero]
  · apply mul_eq_zero.mpr
    left
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : fullSingleBatch post y v=0
    · change fullSingleBatch post y v*_=0
      rw [hv,zero_mul]
    · apply mul_eq_zero.mpr
      right
      apply forestProduct_entry_zero_of_component _ _ bp
      rw [readoutSelected,ite_eq_left rfl]
      have huRoot : u (localBranchRootIdx L bp.1)=x (localBranchRootIdx L bp.1) := by
        by_contra hn
        exact hu (fullSingleBatch_identity_wire pre _ (ite_eq_left rfl) _ _ hn)
      have hvRoot : y (localBranchRootIdx L bp.1)=v (localBranchRootIdx L bp.1) := by
        by_contra hn
        exact hv (fullSingleBatch_identity_wire post _ (ite_eq_left rfl) _ _ hn)
      have hF (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9) (hk : k≠0)
          (hc : ¬∃ loc∈frameGlobalRegion hqD b bp.1 j p,Q loc≠.bI) :
          u (frameWireEmbedding (frameDepth_eq j) (bp.1,p) k)=0 := by
        let w := frameWireEmbedding (frameDepth_eq j) (bp.1,p) k
        have hi : pre w=1 := by
          unfold pre maskedRoot
          split_ifs
          · rfl
          · exact bodyPreRest_fresh_clean hqD b Q j (bp.1,p) k hk hc
        have he : u w=x w := by
          by_contra hn
          exact hu (fullSingleBatch_identity_wire pre w hi _ _ hn)
        exact he.trans (hFresh j p k hk)
      have hW (hi : inst=true) (i : Fin (9^L)) :
          u (localConcatWitIdx L (finProdFinEquiv (bp.1,i)))=0 := by
        let w := localConcatWitIdx L (finProdFinEquiv (bp.1,i))
        have he : pre w=1 := by
          unfold pre maskedRoot
          split_ifs
          · rfl
          · exact ite_eq_left ((witnessWireList_mem _ _).2 ⟨_,rfl⟩)
        have hw' : u w=x w := by
          by_contra hn
          exact hu (fullSingleBatch_identity_wire pre w he _ _ hn)
        exact hw'.trans (hWit hi i)
      apply HierarchicalCircuit.rootReadout_good (fun loc => Q loc≠.bI) z _ _ _
        (physicalHierarchy_cleanCompatible hqD b Q bp.1 inst z hz u v hF hW L 0 (by simp) bp.2) hg
      change v (physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2 (treeRoot L))≠
        u (physicalTreeEmbedding (show 0+L=L by simp) bp.1 bp.2 (treeRoot L))+z
      rw [physicalBranchRoot L bp,huRoot,←hvRoot]
      exact hw

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
