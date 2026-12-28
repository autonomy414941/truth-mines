module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.BodyReadout

/-! Actual repetition archive and retained post-copy root support.
The archive is initially zero and is untouched by the body; one
clean copy and the subsequent idle property preserve the genuine
fault-tolerant decoded bit through the complete physical schedule. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

theorem entry_eq_mulVec_basis {n : ℕ} (A : Matrix (ABNOut n) (ABNOut n) ℂ) (x y : ABNOut n) :
    (A *ᵥ abnBasisKet x) y=A y x := by
  classical
  simp [Matrix.mulVec,dotProduct,abnBasisKet]

theorem bitAtWire_bellString {n : ℕ} (P : Fin n → ABNBellLabel)
    (w : Fin n) (z : Fin 2) (h : P w=.bI) {v : ABNOut n→ℂ}
    (hv : BitAtWire w z v) : BitAtWire w z (bellPauliStringOp P *ᵥ v) := by
  intro y hy
  rw [bellPauliStringOp_mulVec_apply]
  have he : (y+fun i => (P i).xBit) w≠z := by
    change y w+(P w).xBit≠z
    rw [h]
    change y w+0≠z
    rwa [add_zero]
  rw [hv _ he,mul_zero]

theorem bitAtWire_fullSingle_identity {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin n) (z : Fin 2) (h : A w=1) {v : ABNOut n→ℂ}
    (hv : BitAtWire w z v) : BitAtWire w z (fullSingleBatch A *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x w=z
  · rw [fullSingleBatch_identity_wire A w h _ _ (by rw [hx]; exact hy),zero_mul]
  · rw [hv x hx,mul_zero]

theorem localConcatWitIdx_ne_rep (L : ℕ) (i : Fin (ftConcatCodeLen L)) (br : Fin (3^L)) :
    localConcatWitIdx L i≠localConcatRepIdx L br := by
  intro h
  have h1 := anc_le_localConcatWitIdx L i
  have h2 := localConcatRepIdx_lt_anc L br
  rw [h] at h1
  omega

theorem rep_outside_physicalTree {L j r : ℕ} (h : j+r=L)
    (br : Fin (3^L)) (bp : Fin (3^L) × Fin (9^j)) (k : Fin (treeWireCount r)) :
    physicalTreeEmbedding h bp.1 bp.2 k≠localConcatRepIdx L br := by
  rw [physicalTreeEmbedding_apply]
  split_ifs
  · exact localConcatDataIdx_ne_rep L _ _
  · exact localConcatWitIdx_ne_rep L _ _

theorem bitAtWire_forest_rep {L j r : ℕ} (h : j+r=L)
    (A : Fin (3^L) × Fin (9^j) → Matrix (ABNOut (treeWireCount r)) (ABNOut (treeWireCount r)) ℂ)
    (br : Fin (3^L)) (z : Fin 2) {v : ABNOut (ftConcatM L)→ℂ}
    (hv : BitAtWire (localConcatRepIdx L br) z v) :
    BitAtWire (localConcatRepIdx L br) z (forestProduct h A *ᵥ v) := by
  classical
  intro y hy
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x (localConcatRepIdx L br)=z
  · have hzero : forestProduct h A y x=0 := by
      unfold forestProduct
      rw [wireFamilyProduct_apply _ _ (fun _ _ hn => physicalTreeEmbedding_disjoint h hn) _ (nodup_shorFrameList _ _)]
      apply ite_eq_right
      intro he
      apply hy
      rw [←hx]
      exact he _ (fun bp _ ⟨k,hk⟩ => rep_outside_physicalTree h br bp k hk)
    rw [hzero,zero_mul]
  · rw [hv x hx,mul_zero]

theorem branchRootSingle_rep (L : ℕ) (br : Fin (3^L)) :
    branchRootSingle L (localConcatRepIdx L br)=1 := by
  unfold branchRootSingle
  apply ite_eq_right
  intro h
  obtain ⟨b,_,hb⟩ := List.mem_map.1 h
  exact localConcatDataIdx_ne_rep L _ _ hb

theorem rep_not_leaf_active (L : ℕ) (br : Fin (3^L)) :
    localConcatRepIdx L br∉(leafRegisterGroup L).activeWires := by
  intro h
  obtain ⟨bp,_,k,hk⟩ := ((leafRegisterGroup L).mem_active _).1 h
  exact rep_outside_physicalTree (show L+0=L by simp) br bp k hk

theorem rep_not_witness (L : ℕ) (br : Fin (3^L)) :
    localConcatRepIdx L br∉witnessWireList L := by
  intro h
  obtain ⟨i,hi⟩ := (witnessWireList_mem _ _).1 h
  exact localConcatWitIdx_ne_rep L i br hi

theorem editorIdleDecSingle_clean_all {L : ℕ}
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (w : Fin (ftConcatM L))
    (h : ∀ t<22*L+5,P t w=.bI) :
    ∀ s≤L,editorIdleDecSingle P s w=1 := by
  intro s
  induction s with
  | zero => intro _; rfl
  | succ s ih =>
    intro hs
    have hsl : s<L := by omega
    rw [editorIdleDecSingle,dite_eq_left hsl,ih (by omega),one_mul]
    unfold maskedInactive
    split_ifs
    · rfl
    · apply idleBellStage_clean
      intro t ht
      apply h
      unfold decoderStart
      change 6*L+4+16*(L-s-1)+t<22*L+5
      omega

theorem bodyPreRest_rep_clean {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (br : Fin (3^L)) (h : ∀ t<22*L+5,P t (localConcatRepIdx L br)=.bI) :
    bodyPreRest P (localConcatRepIdx L br)=1 := by
  let w := localConcatRepIdx L br
  change bodyPreRest P w=1
  rw [bodyPreRest,ite_eq_right (rep_not_witness L br),bodyPre,RegisterGroup.maskedIdle,
    ite_eq_right (rep_not_leaf_active L br)]
  have hm : leafIdleMatrix P w=1 := idleBellStage_clean _ _ _
    (fun t ht => h (6*L+1+t) (by omega))
  have he := editorIdleEncSingle_clean_all P w (fun t ht => h t (by omega)) L (le_refl _)
  have h0 := h 0 (by omega)
  rw [hm,he,branchRootSingle_rep,h0]
  simp only [one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem bodyPost_rep_clean {L : ℕ} (P : ℕ → Fin (ftConcatM L) → ABNBellLabel)
    (br : Fin (3^L)) (h : ∀ t<22*L+5,P t (localConcatRepIdx L br)=.bI) :
    bodyPost P (localConcatRepIdx L br)=1 := by
  unfold bodyPost
  rw [branchRootSingle_rep,h _ (by omega),editorIdleDecSingle_clean_all _ _ h _ (le_refl _),
    one_mul,mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem bitAtWire_body_rep {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (inst : Bool) (z : Fin 2)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (br : Fin (3^L))
    (h : ∀ t<22*L+5,P t (localConcatRepIdx L br)=.bI)
    (x : ABNOut (ftConcatM L)) (hx : x (localConcatRepIdx L br)=0) :
    BitAtWire (localConcatRepIdx L br) 0
      ((localBellRange inst P 0 (22*L+5)*fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x) := by
  rw [localBellRange_dressedBody hqD b inst z P,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  exact bitAtWire_fullSingle_identity _ _ _ (bodyPost_rep_clean P br h)
    (bitAtWire_forest_rep _ _ br _ (bitAtWire_fullSingle_identity _ _ _
      (bodyPreRest_rep_clean P br h) (bitAtWire_abnBasisKet hx)))

theorem bitAtWire_copy_rep {L : ℕ} (br : Fin (3^L)) (z : Fin 2)
    {v : ABNOut (ftConcatM L)→ℂ} (hroot : BitAtWire (localBranchRootIdx L br) z v)
    (hrep : BitAtWire (localConcatRepIdx L br) 0 v) :
    BitAtWire (localConcatRepIdx L br) z (abnLayerUnitary (concatRepCopyLayer L) *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hxr : x (localBranchRootIdx L br)=z
  · by_cases hxa : x (localConcatRepIdx L br)=0
    · have he := congrFun (abnLayerUnitary_concatRepCopyLayer_mulVec L x) y
      rw [entry_eq_mulVec_basis] at he
      have hne : y≠applyConcatRepCopyBits L x := by
        intro h
        apply hy
        rw [h,applyConcatRepCopyBits_rep,hxr,hxa,add_zero]
      rw [he]
      simp [abnBasisKet,hne]
    · rw [hrep x hxa,mul_zero]
  · rw [hroot x hxr,mul_zero]

theorem bitAtWire_copy_root {L : ℕ} (br : Fin (3^L)) (z : Fin 2)
    {v : ABNOut (ftConcatM L)→ℂ} (hroot : BitAtWire (localBranchRootIdx L br) z v) :
    BitAtWire (localBranchRootIdx L br) z (abnLayerUnitary (concatRepCopyLayer L) *ᵥ v) := by
  intro y hy
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x (localBranchRootIdx L br)=z
  · have he := congrFun (abnLayerUnitary_concatRepCopyLayer_mulVec L x) y
    rw [entry_eq_mulVec_basis] at he
    have hne : y≠applyConcatRepCopyBits L x := by
      intro h
      apply hy
      have hh := applyConcatRepCopyBits_ne_rep L x (u:=localBranchRootIdx L br)
        (fun br' => localConcatDataIdx_ne_rep L _ br')
      rw [h,hh,hx]
    rw [he]
    simp [abnBasisKet,hne]
  · rw [hroot x hx,mul_zero]

theorem localConcatLayerNat_copy (inst : Bool) (L : ℕ) :
    localConcatLayerNat inst L (22*L+5)=concatRepCopyLayer L := by
  unfold localConcatLayerNat
  have h0 : (22*L+5:ℕ)≠0 := by omega
  have h1 : ¬22*L+5≤6*L := by omega
  have h2 : (22*L+5:ℕ)≠6*L+1 := by omega
  have h3 : (22*L+5:ℕ)≠6*L+2 := by omega
  have h4 : (22*L+5:ℕ)≠6*L+3 := by omega
  have h5 : ¬22*L+5<22*L+4 := by omega
  have h6 : (22*L+5:ℕ)≠22*L+4 := by omega
  simp only [h0,h1,h2,h3,h4,h5,h6,↓reduceDIte,ite_true,ite_false]

theorem localBellRange_step_prepared {L : ℕ} (inst : Bool)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (A : Matrix (ABNOut (ftConcatM L)) (ABNOut (ftConcatM L)) ℂ)
    (x : ABNOut (ftConcatM L)) (s : ℕ) :
    ((localBellRange inst P 0 (s+1)*A) *ᵥ abnBasisKet x) =
      abnLayerUnitary (localConcatLayerNat inst L s) *ᵥ
        (bellPauliStringOp (P s) *ᵥ ((localBellRange inst P 0 s*A) *ᵥ abnBasisKet x)) := by
  rw [localBellRange]
  simp only [Nat.zero_add,mul_assoc,Matrix.mulVec_mulVec]

theorem prepared_copy_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) (hz : inst=false → z=0)
    (bp : Fin (3^L) × Fin (9^0)) (x : ABNOut (ftConcatM L))
    (hFresh : ∀ (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (bp.1,p) k)=0)
    (hWit : inst=true → ∀ i : Fin (9^L),x (localConcatWitIdx L (finProdFinEquiv (bp.1,i)))=0)
    (h0 : blockBell hqD b Q 0 (localBranchRootIdx L bp.1)=.bI)
    (h1 : blockBell hqD b Q (22*L+4) (localBranchRootIdx L bp.1)=.bI)
    (h2 : blockBell hqD b Q (22*L+5) (localBranchRootIdx L bp.1)=.bI)
    (hRepInit : x (localConcatRepIdx L bp.1)=0)
    (hRep : ∀ t,blockBell hqD b Q t (localConcatRepIdx L bp.1)=.bI)
    (hg : ¬(frameTree hqD b bp.1 L 0 (by simp) bp.2).bad (fun loc => Q loc≠.bI)) :
    let v := (localBellRange inst (blockBell hqD b Q) 0 (22*L+6)*
      fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x
    BitAtWire (localBranchRootIdx L bp.1) (x (localBranchRootIdx L bp.1)+z) v ∧
      BitAtWire (localConcatRepIdx L bp.1) (x (localBranchRootIdx L bp.1)+z) v := by
  let P := blockBell hqD b Q
  let A := fullSingleBatch (witnessInputPrep L inst z)
  let v := (localBellRange inst P 0 (22*L+5)*A) *ᵥ abnBasisKet x
  let bit := x (localBranchRootIdx L bp.1)+z
  have hr : BitAtWire (localBranchRootIdx L bp.1) bit v := by
    intro y hy
    change ((localBellRange inst P 0 (22*L+5)*A) *ᵥ abnBasisKet x) y=0
    rw [entry_eq_mulVec_basis]
    exact localBellRange_body_wrongRoot_zero hqD hL b Q inst z hz bp x y hFresh hWit h0 h1 hg hy
  have ha := bitAtWire_body_rep hqD b inst z P bp.1 (fun t _ => hRep t) x hRepInit
  have hroot := bitAtWire_bellString (P (22*L+5)) _ _ h2 hr
  have hrep := bitAtWire_bellString (P (22*L+5)) _ _ (hRep _) ha
  dsimp only
  rw [show 22*L+6=22*L+5+1 by omega,localBellRange_step_prepared,localConcatLayerNat_copy]
  exact ⟨bitAtWire_copy_root bp.1 bit hroot,bitAtWire_copy_rep bp.1 bit hroot hrep⟩

theorem localConcatLayerNat_tail_eq (inst : Bool) (L t : ℕ) (ht : 22*L+6≤t) :
    localConcatLayerNat inst L t=localConcatLayerNat false L t := by
  unfold localConcatLayerNat
  have h0 : t≠0 := by omega
  have h1 : ¬t≤6*L := by omega
  have h2 : t≠6*L+1 := by omega
  have h3 : t≠6*L+2 := by omega
  have h4 : t≠6*L+3 := by omega
  have h5 : ¬t<22*L+4 := by omega
  have h6 : t≠22*L+4 := by omega
  have h7 : t≠22*L+5 := by omega
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,↓reduceDIte,ite_false]

theorem prepared_archive_tail {L : ℕ} (inst : Bool) (z : Fin 2)
    (P : ℕ → Fin (ftConcatM L) → ABNBellLabel) (br : Fin (3^L)) (x : ABNOut (ftConcatM L))
    (bit : Fin 2) (hRep : ∀ t,P t (localConcatRepIdx L br)=.bI)
    (hCopy : BitAtWire (localConcatRepIdx L br) bit
      ((localBellRange inst P 0 (22*L+6)*fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x)) :
    ∀ k,BitAtWire (localConcatRepIdx L br) bit
      ((localBellRange inst P 0 (22*L+6+k)*fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x) := by
  intro k
  induction k with
  | zero => exact hCopy
  | succ k ih =>
    rw [←Nat.add_assoc,localBellRange_step_prepared]
    rw [localConcatLayerNat_tail_eq inst L (22*L+6+k) (by omega)]
    have hb := bitAtWire_bellString (P (22*L+6+k)) (localConcatRepIdx L br) bit (hRep _) ih
    exact bitAtWire_abnLayerUnitary (localConcatLayerNat_rep_idle_from_maj L br (t:=22*L+6+k) (by omega)) hb

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
