module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.MajorityFaultTree

/-! Propagate the genuine decoded value through the coherent ternary
majority tree and the actual trailing padding. The retained output
wire has error weight at most 123 D delta^2, independently of L. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

theorem exists_two_good (E : Fin 3→Prop) (h : ¬∃ k k' : Fin 3,k≠k' ∧ E k ∧ E k') :
    ∃ k k' : Fin 3,k≠k' ∧ ¬E k ∧ ¬E k' := by
  classical
  by_cases h0 : E 0
  · have h1 : ¬E 1 := fun h1 => h ⟨0,1,by decide,h0,h1⟩
    have h2 : ¬E 2 := fun h2 => h ⟨0,2,by decide,h0,h2⟩
    exact ⟨1,2,by decide,h1,h2⟩
  · by_cases h1 : E 1
    · exact ⟨0,2,by decide,h0,fun h2 => h ⟨1,2,by decide,h1,h2⟩⟩
    · exact ⟨0,1,by decide,h0,h1⟩

def preparedLocalOutput {L : ℕ} (inst : Bool) (z : Fin 2)
    (P : ℕ → Fin (ftConcatM L)→ABNBellLabel) (s : ℕ) (x : ABNOut (ftConcatM L)) :
    ABNOut (ftConcatM L)→ℂ :=
  (localBellRange inst P 0 s*fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x

theorem prepared_majority_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (inst : Bool) (u z : Fin 2) (hz : inst=false → z=0)
    (x : ABNOut (ftConcatM L))
    (hroot : ∀ br,x (localBranchRootIdx L br)=u)
    (hFresh : ∀ br (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ idx,x (localConcatWitIdx L idx)=0)
    (hRep : ∀ br,x (localConcatRepIdx L br)=0) :
    ∀ r (h : r≤L) (p : Fin (3^(L-r))), ¬majorityBad hqD b Q r h p →
      BitAtWire (localBranchRootIdx L (majLeader h p)) (u+z)
        (preparedLocalOutput inst z (blockBell hqD b Q) (22*L+6+7*r) x) := by
  intro r
  induction r with
  | zero =>
    intro h p hg
    have hc := (branchGood_copy_support hqD hL b Q inst z hz p x (hFresh p)
      (fun hi i => hWit hi _) (hRep p) hg).1
    have he : majLeader h p=p := Fin.ext (by simp [majLeader])
    rw [he]
    rw [hroot p] at hc
    exact hc
  | succ r ih =>
    intro h p hg
    let j : Fin L := ⟨r,by omega⟩
    let q := majNodeQ h p
    have hn : ¬∃ loc∈majNodeRegion hqD b j q,Q loc≠.bI := fun hn => hg (Or.inl hn)
    have hng : ¬∃ k k' : Fin 3,k≠k' ∧
        majorityBad hqD b Q r (by omega) (majChild h p k) ∧
        majorityBad hqD b Q r (by omega) (majChild h p k') := fun hn => hg (Or.inr hn)
    obtain ⟨a,c,hac,ha,hc⟩ := exists_two_good
      (fun k => majorityBad hqD b Q r (by omega) (majChild h p k)) hng
    have hA := ih (by omega) (majChild h p a) ha
    have hC := ih (by omega) (majChild h p c) hc
    let v := preparedLocalOutput inst z (blockBell hqD b Q) (22*L+6+7*r) x
    have hA' : BitAtWire (majEmbedding j q a) (u+z) v := by
      change BitAtWire (localBranchRootIdx L (majBranch j q a)) (u+z) v
      rw [majNode_child_branch h p a]
      exact hA
    have hC' : BitAtWire (majEmbedding j q c) (u+z) v := by
      change BitAtWire (localBranchRootIdx L (majBranch j q c)) (u+z) v
      rw [majNode_child_branch h p c]
      exact hC
    have ho := bitAtWire_majStage inst j (blockBell hqD b Q) q (u+z) a c hac
      (majNodeRegion_clean hqD b Q j q hn) hA' hC'
    have ht : majEmbedding j q 0=localBranchRootIdx L (majLeader h p) :=
      congrArg (localBranchRootIdx L) (majNode_parent_branch h p)
    rw [ht] at ho
    have hv : preparedLocalOutput inst z (blockBell hqD b Q) (22*L+6+7*(r+1)) x =
        localBellRange inst (blockBell hqD b Q) (majStageStart j) 7 *ᵥ v := by
      change (localBellRange inst (blockBell hqD b Q) 0 (22*L+6+7*(r+1)) *
        fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x =
        localBellRange inst (blockBell hqD b Q) (22*L+6+7*r) 7 *ᵥ
          ((localBellRange inst (blockBell hqD b Q) 0 (22*L+6+7*r)*
            fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x)
      rw [show 22*L+6+7*(r+1)=(22*L+6+7*r)+7 by omega,localBellRange_add,Nat.zero_add,mul_assoc,
        ←Matrix.mulVec_mulVec]
    rw [hv]
    exact ho

def accumulatorTailRegion {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L)) :
    Finset (Fin D × Fin (2^D)) :=
  ((Finset.univ : Finset (Fin D)).filter (fun t => 29*L+6≤t.1)).image
    (fun t => (t,ftConcatAccWire hqD b))

theorem accumulatorTailRegion_card {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L)) :
    (accumulatorTailRegion hqD b).card≤D := by
  unfold accumulatorTailRegion
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

def accumulatorBad {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D)→ABNBellLabel) : Prop :=
  majorityBad hqD b Q L (le_refl _) ⟨0,by rw [Nat.sub_self]; decide⟩ ∨
    ∃ loc∈accumulatorTailRegion hqD b,Q loc≠.bI

theorem accumulatorBad_weight_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (accumulatorBad hqD b)≤123*(D:ℝ)*δ^2 := by
  have hmaj := majorityBad_weight_le hqD b δ hp L (le_refl _) ⟨0,by rw [Nat.sub_self]; decide⟩
  have htail : bellEventWeight δ (fun Q => ∃ loc∈accumulatorTailRegion hqD b,Q loc≠.bI)≤3*(D:ℝ)*δ^2 := by
    rw [bellEventWeight_eq_sum]
    refine (prob_exists_nonBI_le δ (accumulatorTailRegion hqD b)).trans ?_
    have hc : ((accumulatorTailRegion hqD b).card:ℝ)≤D := by exact_mod_cast accumulatorTailRegion_card hqD b
    gcongr
  unfold accumulatorBad
  refine (bellEventWeight_union_le δ _ _).trans ((add_le_add hmaj htail).trans ?_)
  ring_nf
  exact le_rfl

theorem localConcatLayerNat_padding (inst : Bool) (L t : ℕ) (ht : 29*L+6≤t) :
    abnLayerUnitary (localConcatLayerNat inst L t)=1 := by
  unfold localConcatLayerNat
  have h0 : t≠0 := by omega
  have h1 : ¬t≤6*L := by omega
  have h2 : t≠6*L+1 := by omega
  have h3 : t≠6*L+2 := by omega
  have h4 : t≠6*L+3 := by omega
  have h5 : ¬t<22*L+4 := by omega
  have h6 : t≠22*L+4 := by omega
  have h7 : t≠22*L+5 := by omega
  have h8 : ¬t<29*L+6 := by omega
  simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,↓reduceDIte,ite_false]
  exact abnLayerUnitary_eq_one_of_all_U_eq_one _ (fun g hg => padDisjointGates_nil_U_eq_one _ _ hg)

theorem accumulatorGood_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (inst : Bool) (u z : Fin 2) (hz : inst=false → z=0)
    (x : ABNOut (ftConcatM L))
    (hroot : ∀ br,x (localBranchRootIdx L br)=u)
    (hFresh : ∀ br (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ idx,x (localConcatWitIdx L idx)=0)
    (hRep : ∀ br,x (localConcatRepIdx L br)=0)
    (hs : 29*L+6≤D) (hg : ¬accumulatorBad hqD b Q) :
    BitAtWire (localConcatAccIdx L) (u+z)
      (preparedLocalOutput inst z (blockBell hqD b Q) D x) := by
  let p : Fin (3^(L-L)) := ⟨0,by rw [Nat.sub_self]; decide⟩
  have hmaj : ¬majorityBad hqD b Q L (le_refl _) p := fun hh => hg (Or.inl hh)
  have hlast := prepared_majority_support hqD hL b Q inst u z hz x hroot hFresh hWit hRep
    L (le_refl _) p hmaj
  have he : localBranchRootIdx L (majLeader (le_refl L) p)=localConcatAccIdx L := by
    unfold localConcatAccIdx
    congr 1
    apply Fin.ext
    change 0*3^L=0
    simp
  rw [he,show 22*L+6+7*L=29*L+6 by omega] at hlast
  have htail : ∀ t≥29*L+6,blockBell hqD b Q t (localConcatAccIdx L)=.bI := by
    intro t ht
    unfold blockBell
    split_ifs with hd
    · by_contra hn
      apply hg
      right
      refine ⟨_,Finset.mem_image.2 ⟨⟨t,hd⟩,Finset.mem_filter.2 ⟨Finset.mem_univ _,ht⟩,rfl⟩,hn⟩
    · rfl
  have hout : ∀ k,BitAtWire (localConcatAccIdx L) (u+z)
      (preparedLocalOutput inst z (blockBell hqD b Q) (29*L+6+k) x) := by
    intro k
    induction k with
    | zero => exact hlast
    | succ k ih =>
      unfold preparedLocalOutput
      rw [←Nat.add_assoc,localBellRange_step_prepared,localConcatLayerNat_padding inst L _ (by omega),
        Matrix.one_mulVec]
      exact bitAtWire_bellString _ _ _ (htail _ (by omega)) ih
  have hfinal := hout (D-(29*L+6))
  rwa [show 29*L+6+(D-(29*L+6))=D by omega] at hfinal

theorem mkStrideDataWitBits_fresh_zero {L : ℕ} (u : Fin 2)
    (w : Qubits (Fin (ftConcatCodeLen L))) (br : Fin (3^L)) (j : Fin L)
    (p : Fin (9^j.1)) (k : Fin 9) (hk : k≠0) :
    mkStrideDataWitBits (Nat.zero_add L) (fun _ _ => u) w
      (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0 := by
  let idx := shorStrideSubIdx (frameDepth_eq j) p k
  have hidx : 0 < idx.1 := by
    change 0<(9*p.1+k.1)*9^(L-j.1-1)
    exact Nat.mul_pos (by have := Fin.pos_iff_ne_zero.2 hk; omega) (by positivity)
  have hlt := idx.2
  let ww := frameWireEmbedding (frameDepth_eq j) (br,p) k
  have hv : ww.1=br.1*9^L+idx.1 := by
    have hw : ww=localConcatDataIdx L (finProdFinEquiv (br,idx)) := rfl
    rw [hw]
    dsimp [localConcatDataIdx,finProdFinEquiv]
    ring
  have hmod : ww.1%9^L=idx.1 := by
    rw [hv,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hlt]
  have hnot : (ww.1%9^L)%9^L≠0 := by
    rw [hmod,Nat.mod_eq_of_lt hlt]
    omega
  have hData : ww.1<3^L*9^L := (finProdFinEquiv (br,idx)).2
  unfold mkStrideDataWitBits
  change (if hu_d : ww.1<3^L*9^L then
    (if (ww.1%9^L)%9^L=0 then u else 0) else _) =0
  rw [dite_eq_left hData,ite_eq_right hnot]

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
