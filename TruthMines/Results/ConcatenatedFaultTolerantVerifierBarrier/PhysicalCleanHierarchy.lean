module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.WitnessBodyFactor

/-! The clean conditions of the coherent transfer theorem are proved
from the actual global Bell locations. In particular the input zeros
are justified by the full preactivation time windows of new roots. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def blockBell {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D) → ABNBellLabel) (t : ℕ) (w : Fin (ftConcatM L)) : ABNBellLabel :=
  if ht : t<D then Q (⟨t,ht⟩,ftConcatBlockWire hqD b w) else .bI

theorem blockBell_clean_frame {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D) → ABNBellLabel) (j : Fin L)
    (bp : Fin (3^L) × Fin (9^j.1)) (k : Fin 9) (t : ℕ)
    (ht : frameOwnsTime L j.1 k.1 t)
    (h : ¬∃ loc∈frameGlobalRegion hqD b bp.1 j bp.2,Q loc≠.bI) :
    blockBell hqD b Q t (frameWireEmbedding (frameDepth_eq j) bp k)=.bI := by
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    apply h
    refine ⟨_,mem_frameGlobalRegion.2 ⟨k,ht,rfl⟩,hn⟩
  · rfl

theorem blockBell_clean_encoder {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D) → ABNBellLabel) (j : Fin L)
    (bp : Fin (3^L) × Fin (9^j.1))
    (h : ¬∃ loc∈frameGlobalRegion hqD b bp.1 j bp.2,Q loc≠.bI) :
    encoderFrameMatrix j (blockBell hqD b Q) bp=frameEncoder := by
  apply encoderFrameMatrix_clean
  intro s hs k
  apply blockBell_clean_frame _ _ _ _ _ _ _ _ h
  left
  unfold encoderStart
  omega

theorem blockBell_clean_decoder {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D) → ABNBellLabel) (j : Fin L)
    (bp : Fin (3^L) × Fin (9^j.1))
    (h : ¬∃ loc∈frameGlobalRegion hqD b bp.1 j bp.2,Q loc≠.bI) :
    decoderFrameMatrix j (blockBell hqD b Q) bp=frameDecoder := by
  apply decoderFrameMatrix_clean
  intro s hs k
  apply blockBell_clean_frame _ _ _ _ _ _ _ _ h
  right
  unfold decoderStart
  omega

theorem blockBell_clean_leaf_data {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^L)) (t : ℕ) (ht : 6*L+1≤t ∧ t<6*L+4)
    (h : ¬∃ loc∈leafGlobalRegion hqD b bp.1 bp.2,Q loc≠.bI) :
    blockBell hqD b Q t (localConcatDataIdx L (finProdFinEquiv bp))=.bI := by
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    exact h ⟨_,mem_leafGlobalRegion.2 (Or.inl ⟨ht.1,ht.2,rfl⟩),hn⟩
  · rfl

theorem blockBell_clean_leaf_witness {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (bp : Fin (3^L) × Fin (9^L)) (t : ℕ) (ht : t<6*L+4)
    (h : ¬∃ loc∈leafGlobalRegion hqD b bp.1 bp.2,Q loc≠.bI) :
    blockBell hqD b Q t (localConcatWitIdx L (finProdFinEquiv bp))=.bI := by
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    exact h ⟨_,mem_leafGlobalRegion.2 (Or.inr ⟨ht,rfl⟩),hn⟩
  · rfl

theorem dressedLeafMatrix_clean_region {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (inst : Bool) (z : Fin 2) (bp : Fin (3^L) × Fin (9^L))
    (h : ¬∃ loc∈leafGlobalRegion hqD b bp.1 bp.2,Q loc≠.bI) :
    dressedLeafMatrix (blockBell hqD b Q) inst z bp =
      if inst then leafMagicOperator*wireSingleOperator leafWitness (magicWitnessPrep z) else 1 := by
  apply dressedLeafMatrix_clean
  · intro s hs k
    have hk : k=treeRoot 0 ∨ k=leafWitness := by
      fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases hk with rfl|rfl
    · rw [leafRegisterGroup_embedding_root]
      exact blockBell_clean_leaf_data _ _ _ _ _ (by omega) h
    · rw [leafRegisterGroup_embedding_witness]
      exact blockBell_clean_leaf_witness _ _ _ _ _ (by omega) h
  · intro t ht
    exact blockBell_clean_leaf_witness _ _ _ _ _ (by omega) h

theorem freshFrame_not_root {L : ℕ} (j : Fin L) (bp : Fin (3^L) × Fin (9^j.1))
    (k : Fin 9) (hk : k≠0) :
    frameWireEmbedding (frameDepth_eq j) bp k∉branchRootWireList L := by
  intro h
  obtain ⟨br,_,he⟩ := List.mem_map.1 h
  have hi := injective_localConcatDataIdx L he
  have hs := congrArg Fin.val (Prod.mk.inj (finProdFinEquiv.injective hi)).2
  change 0=(9*bp.2.1+k.1)*9^(L-j.1-1) at hs
  have hp : 0<9^(L-j.1-1) := by positivity
  have hkpos : 0<k.1 := Fin.pos_iff_ne_zero.2 hk
  have hm : 0<(9*bp.2.1+k.1)*9^(L-j.1-1) := Nat.mul_pos (by omega) hp
  omega

theorem bodyPreRest_fresh_clean {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (j : Fin L) (bp : Fin (3^L) × Fin (9^j.1)) (k : Fin 9) (hk : k≠0)
    (h : ¬∃ loc∈frameGlobalRegion hqD b bp.1 j bp.2,Q loc≠.bI) :
    bodyPreRest (blockBell hqD b Q) (frameWireEmbedding (frameDepth_eq j) bp k)=1 := by
  let w := frameWireEmbedding (frameDepth_eq j) bp k
  have hw : w∈frameActiveWireList (frameDepth_eq j) := (mem_frameActiveWireList _ _).2 ⟨bp,k,rfl⟩
  have hpre : ∀ t<encoderStart j,blockBell hqD b Q t w=.bI := by
    intro t ht
    apply blockBell_clean_frame _ _ _ _ _ _ _ _ h
    left
    have hk' : k.1≠0 := fun he => hk (Fin.ext he)
    unfold encoderStart at ht
    omega
  change bodyPreRest (blockBell hqD b Q) w=1
  have hn : w∉witnessWireList L := data_not_witnessWireList L (shorActiveCodeIdx (frameDepth_eq j) bp.1 bp.2 k)
  have ha : w∈(leafRegisterGroup L).activeWires := leafRegisterGroup_mem_data L (shorActiveCodeIdx (frameDepth_eq j) bp.1 bp.2 k)
  unfold bodyPreRest
  rw [ite_eq_right hn]
  unfold bodyPre
  rw [RegisterGroup.maskedIdle,ite_eq_left ha,
    editorIdleEncSingle_clean_activated _ j w hw hpre _ (le_refl _)]
  have hr : branchRootSingle L w=1 := ite_eq_right (freshFrame_not_root j bp k hk)
  rw [hr,hpre 0 (by unfold encoderStart; omega)]
  simp only [one_mul]
  ext i j'
  fin_cases i <;> fin_cases j' <;> rfl

private theorem frameWireEmbedding_depth_eq {L j r r' : ℕ} (h : j+1+r=L) (h' : j+1+r'=L)
    (bp : Fin (3^L) × Fin (9^j)) : frameWireEmbedding h bp=frameWireEmbedding h' bp := by
  have he : r=r' := by omega
  subst r'
  rfl

/-- Actual full physical rectangle compatibility. The only input
information needed is the zero of each clean newly activated data
representative and, for a populated YES witness, the zero basis input
at that witness before its leaf preparation. -/
theorem physicalHierarchy_cleanCompatible {D L : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D) → ABNBellLabel)
    (br : Fin (3^L)) (inst : Bool) (z : Fin 2) (hz : inst=false → z=0)
    (u v : ABNOut (ftConcatM L))
    (hFresh : ∀ (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      (¬∃ loc∈frameGlobalRegion hqD b br j p,Q loc≠.bI) →
        u (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ i : Fin (9^L),u (localConcatWitIdx L (finProdFinEquiv (br,i)))=0) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)),
    (physicalHierarchy hqD b br (blockBell hqD b Q) (dressedLeafMatrix (blockBell hqD b Q) inst z)
        r j h p).cleanCompatible (fun loc => Q loc≠.bI) z
      (wireSlice (physicalTreeEmbedding h br p) u) (wireSlice (physicalTreeEmbedding h br p) v) := by
  intro r
  induction r with
  | zero =>
    intro j h p
    have hj : j=L := by omega
    subst j
    change (¬∃ loc∈leafGlobalRegion hqD b br p,Q loc≠.bI) → _
    intro hc
    change ∃ c : ℂ, treeEffective (dressedLeafMatrix (blockBell hqD b Q) inst z (br,p))
      (wireSlice (physicalTreeEmbedding h br p) u) (wireSlice (physicalTreeEmbedding h br p) v) =
        c • frameIdealZ z
    let x := wireSlice (physicalTreeEmbedding h br p) u
    let y := wireSlice (physicalTreeEmbedding h br p) v
    change ∃ c : ℂ, treeEffective (dressedLeafMatrix (blockBell hqD b Q) inst z (br,p)) x y=c • frameIdealZ z
    have hm := dressedLeafMatrix_clean_region hqD b Q inst z (br,p) hc
    rw [hm]
    cases hi : inst
    · change ∃ c : ℂ, treeEffective (1 : Matrix (ABNOut (treeWireCount 0)) (ABNOut (treeWireCount 0)) ℂ) x y=c • frameIdealZ z
      rw [hz hi]
      exact leafEffective_no x y
    · have hu : x leafWitness=0 := by
        change u (physicalTreeEmbedding h br p leafWitness)=0
        rw [physicalLeafEmbedding_eq L (br,p)]
        exact hWit hi p
      exact ⟨_,leafEffective_yes z x y hu⟩
  | succ r ih =>
    intro j h p
    let j' : Fin L := ⟨j,by omega⟩
    change ((¬∃ loc∈frameGlobalRegion hqD b br j' p,Q loc≠.bI) →
        encoderFrameMatrix j' (blockBell hqD b Q) (br,p)=frameEncoder ∧
        decoderFrameMatrix j' (blockBell hqD b Q) (br,p)=frameDecoder ∧
        (parentFrameEnvironment r (wireSlice (physicalTreeEmbedding h br p) u)
          (wireSlice (physicalTreeEmbedding h br p) v)).input=0) ∧ _
    constructor
    · intro hc
      refine ⟨blockBell_clean_encoder _ _ _ _ _ hc,blockBell_clean_decoder _ _ _ _ _ hc,?_⟩
      funext k
      change (if k=0 then 0 else wireSlice (treeFrameEmbedding r)
        (wireSlice (physicalTreeEmbedding h br p) u) k)=0
      by_cases hk : k=0
      · rw [ite_eq_left hk]
      · rw [ite_eq_right hk]
        change u (((treeFrameEmbedding r).trans (physicalTreeEmbedding h br p)) k)=0
        rw [physicalTreeEmbedding_frame,frameWireEmbedding_depth_eq _ (frameDepth_eq j') (br,p)]
        exact hFresh j' p k hk hc
    · intro k
      have hu : wireSlice (treeChildEmbedding r k) (wireSlice (physicalTreeEmbedding h br p) u) =
          wireSlice (physicalTreeEmbedding (show j+1+r=L by omega) br (childPrefix p k)) u := by
        change wireSlice ((treeChildEmbedding r k).trans (physicalTreeEmbedding h br p)) u=_
        rw [physicalTreeEmbedding_child]
      have hv : wireSlice (treeChildEmbedding r k) (wireSlice (physicalTreeEmbedding h br p) v) =
          wireSlice (physicalTreeEmbedding (show j+1+r=L by omega) br (childPrefix p k)) v := by
        change wireSlice ((treeChildEmbedding r k).trans (physicalTreeEmbedding h br p)) v=_
        rw [physicalTreeEmbedding_child]
      rw [hu,hv]
      exact ih (j+1) (by omega) (childPrefix p k)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
