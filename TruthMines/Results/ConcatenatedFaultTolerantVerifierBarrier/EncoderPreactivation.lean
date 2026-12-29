module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.EncoderFrameUpdate

/-! A nonzero child representative is untouched by every earlier
encoder gate. Its own frame therefore owns all of its preactivation
idle faults, whereas the inherited zero child is deliberately excluded. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

private theorem frameHadamard_idle_inactive {L lv r : ℕ} (hlv : lv+1+r=L)
    (ks : List (Fin 9)) (idx : Fin (ftConcatCodeLen L))
    (hx : ∀ br p k, idx ≠ shorActiveCodeIdx hlv br p k)
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    layerBellConj (shorFrameHadamardLayer hlv ks) Q (localConcatDataIdx L idx) =
      Q (localConcatDataIdx L idx) := by
  apply layerBellConj_idle_wire
  intro g hg hu
  unfold shorFrameHadamardLayer padDisjointGates at hg
  rcases List.mem_append.1 hg with hg|hg
  · have hpair := (mkHadamardGateList_mem_pair _ _ hg).1
    unfold shorFrameHadamardPairs at hpair
    obtain ⟨bp,_,hh⟩ := List.mem_flatMap.mp hpair
    obtain ⟨k,_,he⟩ := List.mem_map.mp hh
    have h1 := (Prod.mk.inj he).1
    have h2 := (Prod.mk.inj he).2
    rcases hu with hu|hu
    · exact False.elim (hx _ _ _ (injective_localConcatDataIdx L (hu.trans h1.symm)))
    · exact False.elim (localConcatDataIdx_ne_dummy L _ _ (hu.trans h2.symm))
  · exact pairIdleGates_U_eq_one _ _ g hg

private theorem frameCnot_idle_inactive {L lv r : ℕ} (hlv : lv+1+r=L)
    (ps : List (Fin 9 × Fin 9)) (hps : ∀ kp∈ps, kp.1≠kp.2)
    (idx : Fin (ftConcatCodeLen L))
    (hx : ∀ br p k, idx ≠ shorActiveCodeIdx hlv br p k)
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    layerBellConj (shorFrameCnotLayer hlv ps hps) Q (localConcatDataIdx L idx) =
      Q (localConcatDataIdx L idx) := by
  apply layerBellConj_idle_wire
  intro g hg hu
  unfold shorFrameCnotLayer padDisjointGates at hg
  rcases List.mem_append.1 hg with hg|hg
  · have hpair := (mkCtrlGateList_mem_pair _ _ hg).1
    unfold shorFrameCnotPairs at hpair
    obtain ⟨bp,_,hh⟩ := List.mem_flatMap.mp hpair
    obtain ⟨k,_,he⟩ := List.mem_map.mp hh
    have h1 := (Prod.mk.inj he).1
    have h2 := (Prod.mk.inj he).2
    rcases hu with hu|hu
    · exact False.elim (hx _ _ _ (injective_localConcatDataIdx L (hu.trans h1.symm)))
    · exact False.elim (hx _ _ _ (injective_localConcatDataIdx L (hu.trans h2.symm)))
  · exact pairIdleGates_U_eq_one _ _ g hg

theorem shorEncLevelLayer_idle_inactive {L lv r : ℕ} (hlv : lv+1+r=L)
    (s : Fin 6) (idx : Fin (ftConcatCodeLen L))
    (hx : ∀ br p k, idx ≠ shorActiveCodeIdx hlv br p k)
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    layerBellConj (shorEncLevelLayer hlv s) Q (localConcatDataIdx L idx) =
      Q (localConcatDataIdx L idx) := by
  fin_cases s <;> unfold shorEncLevelLayer <;> dsimp
  · exact frameHadamard_idle_inactive hlv _ idx hx Q
  · exact frameCnot_idle_inactive hlv _ _ idx hx Q
  · exact frameCnot_idle_inactive hlv _ _ idx hx Q
  · exact frameHadamard_idle_inactive hlv _ idx hx Q
  · exact frameCnot_idle_inactive hlv _ _ idx hx Q
  · exact frameCnot_idle_inactive hlv _ _ idx hx Q

private theorem branchRoot_idle_nonroot {L : ℕ} (idx : Fin (ftConcatCodeLen L))
    (hx : ∀ br : Fin (3^L), idx ≠ finProdFinEquiv (br,0))
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    layerBellConj (branchRootHadamardLayer L) Q (localConcatDataIdx L idx) =
      Q (localConcatDataIdx L idx) := by
  apply layerBellConj_idle_wire
  intro g hg hu
  unfold branchRootHadamardLayer padDisjointGates at hg
  rcases List.mem_append.1 hg with hg|hg
  · have hpair := (mkHadamardGateList_mem_pair _ _ hg).1
    unfold branchRootHadamardPairs at hpair
    obtain ⟨br,_,he⟩ := List.mem_map.mp hpair
    have h1 := (Prod.mk.inj he).1
    have h2 := (Prod.mk.inj he).2
    rcases hu with hu|hu
    · have hh := injective_localConcatDataIdx L (hu.trans h1.symm)
      exact False.elim (hx br hh)
    · exact False.elim (localConcatDataIdx_ne_dummy L _ _ (hu.trans h2.symm))
  · exact pairIdleGates_U_eq_one _ _ g hg

/-- Every earlier physical layer is idle on a newly activated nonzero
child root, even if that wire has accumulated arbitrary Bell faults. -/
theorem localConcatLayerNat_idle_before_activation {L lv r : ℕ} (hlv : lv+1+r=L)
    (br : Fin (3^L)) (p : Fin (9^lv)) (k : Fin 9) (hk : k≠0)
    (inst : Bool) (t : ℕ) (ht : t<1+6*lv)
    (Q : Fin (ftConcatM L) → ABNBellLabel) :
    layerBellConj (localConcatLayerNat inst L t) Q
        (localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) =
      Q (localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) := by
  have hl : lv<L := by omega
  by_cases h0 : t=0
  · subst t
    unfold localConcatLayerNat
    simp only [↓reduceDIte]
    apply branchRoot_idle_nonroot
    intro br' he
    have hh := (Prod.mk.inj (finProdFinEquiv.injective he)).2
    have hv := congrArg Fin.val hh
    change (9*p.1+k.1)*9^r = 0 at hv
    rcases Nat.mul_eq_zero.mp hv with hu|hu
    · apply hk; exact Fin.ext (by omega)
    · exact (pow_ne_zero _ (by decide)) hu
  · let j := (t-1)/6
    let s : Fin 6 := ⟨(t-1)%6,by omega⟩
    have hj : j<lv := by dsimp [j]; omega
    have hjL : j<L := hj.trans hl
    have he : t=1+6*j+s.1 := by dsimp [j,s]; omega
    rw [he, localConcatLayerNat_enc inst hjL s]
    apply shorEncLevelLayer_idle_inactive
    intro br' p' k' h
    have hh := (Prod.mk.inj (finProdFinEquiv.injective h)).2
    have hv := congrArg Fin.val hh
    have hr : r=L-lv-1 := by omega
    have hsub : L-1-j = L-j-1 := by omega
    change (9*p.1+k.1)*9^r = (9*p'.1+k'.1)*9^(L-1-j) at hv
    rw [hr,hsub] at hv
    have heq : shorStrideSubIdx (frameDepth_eq (⟨j,hjL⟩ : Fin L)) p' k' =
        shorStrideSubIdx (frameDepth_eq (⟨lv,hl⟩ : Fin L)) p k := Fin.ext hv.symm
    exact hk (shorStrideSubIdx_deeper_zero_child (j:=(⟨j,hjL⟩ : Fin L))
      (j':=(⟨lv,hl⟩ : Fin L)) hj heq)

@[simp] theorem bellProductLabel_bI_left (q : ABNBellLabel) :
    bellProductLabel .bI q = q := by cases q <;> rfl

/-- A child with no preactivation faults is exactly the identity Pauli
on entry to the six-step encoder, not merely correct in distribution. -/
theorem prefixBellError_new_child_bI {D L lv r : ℕ}
    (hqD : ftConcatBlockExp L ≤ D) (hlv : lv+1+r=L)
    (hMem : 6*L+1<D) (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (p : Fin (9^lv))
    (k : Fin 9) (hk : k≠0) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (hP : ∀ (t : Fin D), t.1<1+6*lv →
      P (t,ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) = .bI) :
    prefixBellError (ftConcatVerifierLayersL false D L) P (1+6*lv) (by omega)
      (ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) = .bI := by
  have h (t : ℕ) (ht : t≤1+6*lv) :
      prefixBellError (ftConcatVerifierLayersL false D L) P t (by omega)
        (ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)) = .bI := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let W := fun i : Fin (2^D) =>
        bellProductLabel (P (⟨t,by omega⟩,i))
          (prefixBellError (ftConcatVerifierLayersL false D L) P t (by omega) i)
      change layerBellConj (ftConcatVerifierLayersL false D L ⟨t,by omega⟩) W
          (ftConcatBlockWire hqD b (localConcatDataIdx L (shorActiveCodeIdx hlv br p k))) = _
      have hft : ftConcatVerifierLayersL false D L ⟨t,by omega⟩ =
          tileConcatBlocks hqD (fun _ => localConcatLayerNat false L t) := by
        unfold ftConcatVerifierLayersL
        simp [hqD]
      rw [hft,layerBellConj_tile hqD (fun _ => localConcatLayerNat false L t)]
      · change layerBellConj (localConcatLayerNat false L t)
          (fun v => W (ftConcatBlockWire hqD b v))
          (localConcatDataIdx L (shorActiveCodeIdx hlv br p k)) = _
        rw [localConcatLayerNat_idle_before_activation hlv br p k hk false t (by omega)]
        change bellProductLabel (P (⟨t,by omega⟩,ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k)))
          (prefixBellError (ftConcatVerifierLayersL false D L) P t (by omega)
            (ftConcatDataWire hqD b (shorActiveCodeIdx hlv br p k))) = _
        rw [hP ⟨t,by omega⟩ (by change t<1+6*lv; omega),
          ih (by omega), bellProductLabel_bI_left]
      · intro _
        exact isWirePartitionLayer_localConcatLayerNat false L t
  exact h _ (le_refl _)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
