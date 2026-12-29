module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.EncoderPreactivation

/-! Actual Pauli propagation through a fault-free frame's six-step encoder.
The newly activated roots have no inherited error; the reused zero child
can carry an arbitrary previous Pauli. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Read the nine representative labels from the actual global register. -/
def globalFrameLabels {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (p : Fin (9^lv))
    (Q : Fin (2^D) → ABNBellLabel) : Fin 9 → ABNBellLabel :=
  frameLabelSlice hlv br p (fun v => Q (ftConcatBlockWire hqD b v))

theorem globalFrameLabels_encStep {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (s : Fin 6) (Q : Fin (2^D) → ABNBellLabel) :
    globalFrameLabels hqD hlv b br p
      (layerBellConj (ftConcatVerifierLayersL false D L ⟨1+6*lv+s.1,by omega⟩) Q) =
      encoderLabelStep s (globalFrameLabels hqD hlv b br p Q) := by
  have hl : lv<L := by omega
  have hft : ftConcatVerifierLayersL false D L ⟨1+6*lv+s.1,by omega⟩ =
      tileConcatBlocks hqD (fun _ => localConcatLayerNat false L (1+6*lv+s.1)) := by
    unfold ftConcatVerifierLayersL
    simp [hqD]
  rw [hft]
  have he : (fun v => layerBellConj
      (tileConcatBlocks hqD (fun _ => localConcatLayerNat false L (1+6*lv+s.1))) Q
      (ftConcatBlockWire hqD b v)) =
      layerBellConj (localConcatLayerNat false L (1+6*lv+s.1))
        (fun v => Q (ftConcatBlockWire hqD b v)) :=
    funext fun v => layerBellConj_tile hqD _ (fun _ => isWirePartitionLayer_localConcatLayerNat _ _ _) Q b v
  unfold globalFrameLabels
  rw [he,localConcatLayerNat_enc false hl s]
  have hr : r = L-1-lv := by omega
  subst r
  exact frameLabelSlice_encStep hlv br p s _

/-- Accumulated label slice at any one of the seven frame boundaries. -/
def frameLabelsAt {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (P : Fin D × Fin (2^D) → ABNBellLabel) (s : ℕ) (hs : s≤6) :
    Fin 9 → ABNBellLabel :=
  globalFrameLabels hqD hlv b br p
    (prefixBellError (ftConcatVerifierLayersL false D L) P (1+6*lv+s) (by omega))

private theorem frame_actual_location_mem {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (p : Fin (9^lv))
    (k : Fin 9) (t : Fin D) (ht : frameOwnsTime L lv k.1 t.1) :
    (t,ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) ∈
      frameGlobalRegion hqD b br ⟨lv,by omega⟩ p := by
  apply mem_frameGlobalRegion.2
  refine ⟨k,ht,?_⟩
  -- The two stride depths agree arithmetically.
  have hr : r=L-lv-1 := by omega
  subst r
  rfl

private theorem frame_noFault_of_clean {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (p : Fin (9^lv))
    (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨lv,by omega⟩ p, P loc ≠ .bI)
    (k : Fin 9) (t : Fin D) (ht : frameOwnsTime L lv k.1 t.1) :
    P (t,ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) = .bI := by
  by_contra h
  exact hClean ⟨_,frame_actual_location_mem hqD hlv b br p k t ht,h⟩

theorem frameLabelsAt_step_clean {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨lv,by omega⟩ p, P loc ≠ .bI)
    (s : Fin 6) :
    frameLabelsAt hqD hlv hMem b br p P (s.1+1) (by omega) =
      encoderLabelStep s (frameLabelsAt hqD hlv hMem b br p P s.1 (Nat.le_of_lt s.2)) := by
  let t := 1+6*lv+s.1
  let Q := prefixBellError (ftConcatVerifierLayersL false D L) P t (by dsimp [t]; omega)
  let A := fun i : Fin (2^D) => bellProductLabel (P (⟨t,by dsimp [t]; omega⟩,i)) (Q i)
  have hA : globalFrameLabels hqD hlv b br p A = globalFrameLabels hqD hlv b br p Q := by
    funext k
    change bellProductLabel (P (⟨t,by dsimp [t]; omega⟩,
      ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)))
      (Q (ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k))) = _
    rw [frame_noFault_of_clean hqD hlv b br p P hClean k _
      (Or.inl ⟨Or.inr (by dsimp [t]; omega),by dsimp [t]; omega⟩),
      bellProductLabel_bI_left]
    rfl
  change globalFrameLabels hqD hlv b br p
    (layerBellConj (ftConcatVerifierLayersL false D L ⟨t,by dsimp [t]; omega⟩) A) =
      encoderLabelStep s (globalFrameLabels hqD hlv b br p Q)
  rw [globalFrameLabels_encStep hqD hlv hMem b br p s A,hA]

theorem frameLabelsAt_six_clean {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨lv,by omega⟩ p, P loc ≠ .bI) :
    frameLabelsAt hqD hlv hMem b br p P 6 (by decide) =
      encoderFrameLabels (frameLabelsAt hqD hlv hMem b br p P 0 (by decide)) := by
  have h (s : Fin 6) := frameLabelsAt_step_clean hqD hlv hMem b br p P hClean s
  unfold encoderFrameLabels
  have h0 : frameLabelsAt hqD hlv hMem b br p P 1 (by decide) =
      encoderLabelStep 0 (frameLabelsAt hqD hlv hMem b br p P 0 (by decide)) := h ⟨0,by decide⟩
  have h1 : frameLabelsAt hqD hlv hMem b br p P 2 (by decide) =
      encoderLabelStep 1 (frameLabelsAt hqD hlv hMem b br p P 1 (by decide)) := h ⟨1,by decide⟩
  have h2 : frameLabelsAt hqD hlv hMem b br p P 3 (by decide) =
      encoderLabelStep 2 (frameLabelsAt hqD hlv hMem b br p P 2 (by decide)) := h ⟨2,by decide⟩
  have h3 : frameLabelsAt hqD hlv hMem b br p P 4 (by decide) =
      encoderLabelStep 3 (frameLabelsAt hqD hlv hMem b br p P 3 (by decide)) := h ⟨3,by decide⟩
  have h4 : frameLabelsAt hqD hlv hMem b br p P 5 (by decide) =
      encoderLabelStep 4 (frameLabelsAt hqD hlv hMem b br p P 4 (by decide)) := h ⟨4,by decide⟩
  have h5 : frameLabelsAt hqD hlv hMem b br p P 6 (by decide) =
      encoderLabelStep 5 (frameLabelsAt hqD hlv hMem b br p P 5 (by decide)) := h ⟨5,by decide⟩
  rw [h5,h4,h3,h2,h1,h0]

theorem frameLabelsAt_zero_clean_nonroot {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨lv,by omega⟩ p, P loc ≠ .bI)
    (k : Fin 9) (hk : k≠0) :
    frameLabelsAt hqD hlv hMem b br p P 0 (by decide) k = .bI := by
  have hP (t : Fin D) (ht : t.1<1+6*lv) :
      P (t,ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) = .bI :=
    frame_noFault_of_clean hqD hlv b br p P hClean k t
      (Or.inl ⟨Or.inl (fun he => hk (Fin.ext he)),by omega⟩)
  exact prefixBellError_new_child_bI hqD hlv hMem b br p k hk P hP

/-- On a clean real frame, the first row of the inherited X bit is
replicated and the other two rows are zero. The inherited Pauli itself
need not be trivial. -/
theorem frameLabelsAt_six_clean_xBit {D L lv r : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (hlv : lv+1+r=L) (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L))
    (p : Fin (9^lv)) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hClean : ¬∃ loc ∈ frameGlobalRegion hqD b br ⟨lv,by omega⟩ p, P loc ≠ .bI)
    (k : Fin 9) :
    (frameLabelsAt hqD hlv hMem b br p P 6 (by decide) k).xBit =
      if k.1<3 then (frameLabelsAt hqD hlv hMem b br p P 0 (by decide) 0).xBit else 0 := by
  rw [frameLabelsAt_six_clean hqD hlv hMem b br p P hClean]
  let Q := frameLabelsAt hqD hlv hMem b br p P 0 (by decide)
  have hQ : Q = fun k => if k=0 then Q 0 else .bI := by
    funext i
    by_cases hi : i=0
    · simp [hi]
    · exact (frameLabelsAt_zero_clean_nonroot hqD hlv hMem b br p P hClean i hi).trans
        (ite_eq_right hi).symm
  change (encoderFrameLabels Q k).xBit = if k.1<3 then (Q 0).xBit else 0
  rw [congrArg encoderFrameLabels hQ]
  exact encoderFrameLabels_root_xBit _ _

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
