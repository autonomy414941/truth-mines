module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.GlobalBellFactor

/-! Exact support of both native readouts on good Bell paths,
including arbitrary initial NO witness superpositions and the
phase-cut state. The decoder error events depend only on the
physical Bell locations, never on the input amplitudes. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

def archiveMajorBad {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D)→ABNBellLabel) : Prop :=
  3^L≤2*(Finset.univ.filter fun br : Fin (3^L) => branchBad hqD b br Q).card

def readoutBad {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (mode : Bool) (Q : Fin D × Fin (2^D)→ABNBellLabel) : Prop :=
  if mode then accumulatorBad hqD b Q else archiveMajorBad hqD b Q

def readoutErrorBound (mode : Bool) (D L : ℕ) (δ : ℝ) : ℝ :=
  if mode then 123*(D:ℝ)*δ^2 else
    (2:ℝ)^(3^L)*(60*(D:ℝ)*δ^2)^((3^L+1)/2)

theorem readoutBad_weight_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (mode : Bool) (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (readoutBad hqD b mode)≤readoutErrorBound mode D L δ := by
  cases mode
  · exact branchBad_majority_weight_le hqD b δ hp
  · exact accumulatorBad_weight_le hqD b δ hp

def localReadoutBit (L : ℕ) (mode : Bool) (y : ABNOut (ftConcatM L)) : Fin 2 :=
  if mode then y (localConcatAccIdx L) else
    if 2*hammingWeight (fun br : Fin (3^L) => y (localConcatRepIdx L br))<3^L then 0 else 1

def globalReadoutBit {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (mode : Bool) (y : ABNOut (2^D)) : Fin 2 :=
  localReadoutBit L mode (ftConcatSlice hqD y b)

theorem prepared_archive_correct {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (inst : Bool) (u z : Fin 2) (hz : inst=false → z=0)
    (x : ABNOut (ftConcatM L))
    (hroot : ∀ br,x (localBranchRootIdx L br)=u)
    (hFresh : ∀ br (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ idx,x (localConcatWitIdx L idx)=0)
    (hRep : ∀ br,x (localConcatRepIdx L br)=0)
    (hs : 22*L+6≤D) (hg : ¬archiveMajorBad hqD b Q)
    (y : ABNOut (ftConcatM L)) (hy : preparedLocalOutput inst z (blockBell hqD b Q) D x y≠0) :
    localReadoutBit L false y=u+z := by
  have hsub : (Finset.univ.filter (fun br : Fin (3^L) => y (localConcatRepIdx L br)≠u+z)) ⊆
      Finset.univ.filter (fun br => branchBad hqD b br Q) := by
    intro br hb
    by_contra hnot
    have hgood : ¬branchBad hqD b br Q := by simpa using hnot
    have hc := branchGood_archive_support hqD hL b Q inst z hz br x (hFresh br)
      (fun hi i => hWit hi _) (hRep br) hgood hs
    rw [hroot br] at hc
    exact hy (hc y (Finset.mem_filter.1 hb).2)
  have hcard := Finset.card_le_card hsub
  have hbadlt : 2*(Finset.univ.filter (fun br : Fin (3^L) => branchBad hqD b br Q)).card<3^L :=
    Nat.lt_of_not_ge hg
  rcases fin2_eq_zero_or_one (u+z) with h0|h1
  · rw [h0] at hcard ⊢
    unfold localReadoutBit
    change (if 2*hammingWeight (fun br : Fin (3^L) => y (localConcatRepIdx L br))<3^L then 0 else 1)=0
    have hwt : hammingWeight (fun br : Fin (3^L) => y (localConcatRepIdx L br))≤
        (Finset.univ.filter (fun br : Fin (3^L) => branchBad hqD b br Q)).card := hcard
    exact ite_eq_left (by omega)
  · rw [h1] at hcard ⊢
    have hc : (Finset.univ.filter (fun br : Fin (3^L) => y (localConcatRepIdx L br)≠1)).card+
        hammingWeight (fun br : Fin (3^L) => y (localConcatRepIdx L br))=3^L := by
      have he : (Finset.univ.filter (fun br : Fin (3^L) => y (localConcatRepIdx L br)≠1))=
          Finset.univ.filter (fun br : Fin (3^L) => y (localConcatRepIdx L br)=0) := by
        ext br
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rcases fin2_eq_zero_or_one (y (localConcatRepIdx L br)) with h|h <;> simp [h]
      rw [he]
      unfold hammingWeight
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin (3^L))))
          (fun br => y (localConcatRepIdx L br)=0))
    unfold localReadoutBit
    change (if 2*hammingWeight (fun br : Fin (3^L) => y (localConcatRepIdx L br))<3^L then 0 else 1)=1
    exact ite_eq_right (by omega)

theorem preparedLocalOutput_correct {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (mode inst : Bool) (u z : Fin 2) (hz : inst=false → z=0)
    (x : ABNOut (ftConcatM L))
    (hroot : ∀ br,x (localBranchRootIdx L br)=u)
    (hFresh : ∀ br (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ idx,x (localConcatWitIdx L idx)=0)
    (hRep : ∀ br,x (localConcatRepIdx L br)=0)
    (hs : 29*L+6≤D) (hg : ¬readoutBad hqD b mode Q)
    (y : ABNOut (ftConcatM L)) (hy : preparedLocalOutput inst z (blockBell hqD b Q) D x y≠0) :
    localReadoutBit L mode y=u+z := by
  cases mode
  · exact prepared_archive_correct hqD hL b Q inst u z hz x hroot hFresh hWit hRep (by omega) hg y hy
  · by_contra hn
    exact hy (accumulatorGood_support hqD hL b Q inst u z hz x hroot hFresh hWit hRep hs hg y hn)

theorem globalMagicPrefix_correct {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (mode : Bool) (z : Fin 2) (hs : 29*L+6≤D) (hg : ¬readoutBad hqD b mode Q)
    (y : ABNOut (2^D))
    (hy : abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL true D L ℓ)) Q D (le_refl _)
      (globalMagicInit hqD z) y≠0) :
    globalReadoutBit hqD b mode y=z := by
  rw [globalMagicPrefix_factor] at hy
  have hne : preparedLocalOutput true z (blockBell hqD b Q) D 0 (ftConcatSlice hqD y b)≠0 := by
    intro hn
    exact hy (Finset.prod_eq_zero (Finset.mem_univ b) hn)
  have hc := preparedLocalOutput_correct hqD hL b Q mode true 0 z (fun h => Bool.noConfusion h)
    0 (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hs hg _ hne
  simpa [globalReadoutBit] using hc

theorem globalBasisPrefix_correct {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (mode : Bool) (u : Fin 2) (hs : 29*L+6≤D) (hg : ¬readoutBad hqD b mode Q)
    (x y : ABNOut (2^D))
    (hroot : ∀ br,ftConcatSlice hqD x b (localBranchRootIdx L br)=u)
    (hFresh : ∀ br (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      ftConcatSlice hqD x b (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hRep : ∀ br,ftConcatSlice hqD x b (localConcatRepIdx L br)=0)
    (hy : abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) Q D (le_refl _)
      (abnBasisKet x) y≠0) :
    globalReadoutBit hqD b mode y=u := by
  rw [globalBasisPrefix_factor hqD Q x D (le_refl _)] at hy
  have hne : preparedLocalOutput false 0 (blockBell hqD b Q) D (ftConcatSlice hqD x b)
      (ftConcatSlice hqD y b)≠0 :=
    fun hn => hy (Finset.prod_eq_zero (Finset.mem_univ b) hn)
  have hc := preparedLocalOutput_correct hqD hL b Q mode false u 0 (fun _ => rfl)
    (ftConcatSlice hqD x b) hroot hFresh (fun h => Bool.noConfusion h) hRep hs hg _ hne
  simpa [globalReadoutBit] using hc

/-- The NO support statement is valid for arbitrary, even entangled,
legal initial witnesses, using linearity on actual global basis columns. -/
theorem globalNoPrefix_readout_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (mode : Bool) (hs : 29*L+6≤D) (hg : ¬readoutBad hqD b mode Q)
    (ξ : ABNOut (2^D)→ℂ) (hξ : ABNInitValid (ftConcatAncCount D L) ξ) :
    ∀ y,globalReadoutBit hqD b mode y≠0 →
      abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)) Q D (le_refl _) ξ y=0 := by
  intro y hy
  let W := fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ)
  rw [abnCustomPrefix_eq_mulVec W Q ξ]
  rw [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : ξ x=0
  · rw [hx,mul_zero]
  · have hanc (i : Fin (2^D)) (hi : i.1<ftConcatAncCount D L) : x i=0 :=
      by_contra fun hn => hx (hξ x ⟨i,hi,hn⟩)
    have hzero : customPrefixMatrix W Q D (le_refl _) y x=0 := by
      by_contra hn
      apply hy
      have hc : abnCustomPrefix W Q D (le_refl _) (abnBasisKet x) y≠0 := by
        rwa [abnCustomPrefix_eq_mulVec,entry_eq_mulVec_basis]
      apply globalBasisPrefix_correct hqD hL b Q mode 0 hs hg x y _ _ _ hc
      · intro br
        exact hanc _ (ftConcatDataWire_lt_anc hqD b _)
      · intro br j p k _
        exact hanc _ (ftConcatDataWire_lt_anc hqD b _)
      · intro br
        exact hanc _ (ftConcatRepWire_lt_anc hqD b br)
    rw [hzero,zero_mul]

theorem globalCutPrefix_readout_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (mode : Bool) (hs : 29*L+6≤D) (hg : ¬readoutBad hqD b mode Q) :
    ∀ y,globalReadoutBit hqD b mode y≠1 →
      abnCustomPrefix (ftConcatCutLayers hqD) Q D (le_refl _) (abnBasisKet 0) y=0 := by
  intro y hy
  obtain ⟨c,hc⟩ := cutPrefix_eq_phaseInput_scalar hqD (by omega) Q
  rw [hc D (le_refl _) (by omega)]
  change c*abnCustomPrefix (fun ℓ => abnLayerUnitary (ftConcatVerifierLayersL false D L ℓ))
    Q D (le_refl _) (abnBasisKet (ftConcatPhaseInputBits hqD 1)) y=0
  apply mul_eq_zero.mpr
  right
  by_contra hn
  apply hy
  apply globalBasisPrefix_correct hqD hL b Q mode 1 hs hg (ftConcatPhaseInputBits hqD 1) y _ _ _ hn
  · intro br
    rw [ftConcatSlice_phaseInputBits,mkStrideDataWitBits_zero_root]
  · intro br j p k hk
    rw [ftConcatSlice_phaseInputBits]
    exact mkStrideDataWitBits_fresh_zero 1 0 br j p k hk
  · intro br
    rw [ftConcatSlice_phaseInputBits,mkStrideDataWitBits_zero_rep]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
