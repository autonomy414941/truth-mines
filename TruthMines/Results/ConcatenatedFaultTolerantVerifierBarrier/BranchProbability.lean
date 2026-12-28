module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ArchiveReadout

/-! Independent physical branch failures. The retained root's outer
pre-copy interval and the single archive wire are charged linearly
in D; the exponentially large concatenated trees are charged through
the disjoint recursive one-child-correcting rectangles. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def branchRootPrefix {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) : FaultRectangle (Fin D × Fin (2^D)) 9 L :=
  frameTree hqD b br L 0 (by simp) 0

def branchOuterRegion {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) : Finset (Fin D × Fin (2^D)) :=
  ((Finset.univ.filter fun t : Fin D => t.1<22*L+6).image
    (fun t => (t,ftConcatBlockWire hqD b (localBranchRootIdx L br)))) ∪
  (Finset.univ.image (fun t : Fin D => (t,ftConcatRepWire hqD b br)))

theorem branchOuterRegion_card {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) : (branchOuterRegion hqD b br).card≤2*D := by
  unfold branchOuterRegion
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s:=Finset.univ.filter fun t : Fin D => t.1<22*L+6)
    (f:=fun t => (t,ftConcatBlockWire hqD b (localBranchRootIdx L br)))
  have h2 := Finset.card_filter_le (s:=(Finset.univ : Finset (Fin D))) (fun t => t.1<22*L+6)
  have h3 := Finset.card_image_le (s:=(Finset.univ : Finset (Fin D)))
    (f:=fun t => (t,ftConcatRepWire hqD b br))
  simp only [Finset.card_univ,Fintype.card_fin] at h2 h3
  omega

theorem mem_branchOuterRegion {D L : ℕ} {hqD : ftConcatBlockExp L≤D} {b : Fin (ftConcatR D L)}
    {br : Fin (3^L)} {loc : Fin D × Fin (2^D)} :
    loc∈branchOuterRegion hqD b br ↔
      (loc.1.1<22*L+6 ∧ loc.2=ftConcatBlockWire hqD b (localBranchRootIdx L br)) ∨
      loc.2=ftConcatRepWire hqD b br := by
  unfold branchOuterRegion
  rw [Finset.mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.1 h
      have hp := Prod.mk.inj (show (t,ftConcatBlockWire hqD b (localBranchRootIdx L br))=(loc.1,loc.2) from he)
      exact Or.inl ⟨hp.1 ▸ (Finset.mem_filter.1 ht).2,hp.2.symm⟩
    · obtain ⟨t,_,he⟩ := Finset.mem_image.1 h
      exact Or.inr (Prod.mk.inj he).2.symm
  · rintro (⟨ht,he⟩|he)
    · exact Or.inl (Finset.mem_image.2 ⟨loc.1,Finset.mem_filter.2 ⟨Finset.mem_univ _,ht⟩,
        Prod.ext rfl he.symm⟩)
    · exact Or.inr (Finset.mem_image.2 ⟨loc.1,Finset.mem_univ _,Prod.ext rfl he.symm⟩)

def branchFaultRegion {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) : Finset (Fin D × Fin (2^D)) :=
  (branchRootPrefix hqD b br).locations ∪ branchOuterRegion hqD b br

def branchBad {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (Q : Fin D × Fin (2^D)→ABNBellLabel) : Prop :=
  (branchRootPrefix hqD b br).bad (fun loc => Q loc≠.bI) ∨
    ∃ loc∈branchOuterRegion hqD b br,Q loc≠.bI

theorem branchBad_congr {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (P Q : Fin D × Fin (2^D)→ABNBellLabel)
    (h : ∀ loc∈branchFaultRegion hqD b br,P loc=Q loc) :
    branchBad hqD b br P ↔ branchBad hqD b br Q := by
  unfold branchBad
  apply or_congr
  · exact (branchRootPrefix hqD b br).bad_congr _ _ (fun loc ht => by
      rw [h loc (Finset.mem_union_left _ ht)])
  · constructor <;> rintro ⟨loc,hl,hb⟩ <;> refine ⟨loc,hl,?_⟩
    · rw [←h loc (Finset.mem_union_right _ hl)]
      exact hb
    · rw [h loc (Finset.mem_union_right _ hl)]
      exact hb

def globalWireBranch {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (w : Fin (2^D)) :
    Option (Fin (3^L)) :=
  wireBranchOf L ((ftConcatBlockEquiv hqD).symm w).2

theorem globalWireBranch_block {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (w : Fin (ftConcatM L)) :
    globalWireBranch hqD (ftConcatBlockWire hqD b w)=wireBranchOf L w := by
  unfold globalWireBranch
  change wireBranchOf L ((ftConcatBlockEquiv hqD).symm (ftConcatBlockEquiv hqD (b,w))).2=_
  rw [Equiv.symm_apply_apply]

theorem branchFaultRegion_classifies {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (loc : Fin D × Fin (2^D)) (h : loc∈branchFaultRegion hqD b br) :
    globalWireBranch hqD loc.2=some br := by
  rcases Finset.mem_union.1 h with ht|ht
  · obtain ⟨i,_,_,hi⟩ := frameTree_locations_in_range hqD b br L 0 (by simp) 0 loc ht
    rcases hi with hi|hi
    · rw [hi]
      exact (globalWireBranch_block hqD b _).trans (wireBranchOf_data L br i)
    · rw [hi]
      exact (globalWireBranch_block hqD b _).trans (wireBranchOf_wit L br i)
  · rcases mem_branchOuterRegion.1 ht with ⟨_,hr⟩|hr
    · rw [hr,globalWireBranch_block]
      exact wireBranchOf_data L br _
    · rw [hr]
      exact (globalWireBranch_block hqD b _).trans (wireBranchOf_rep L br)

theorem branchFaultRegion_disjoint {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    {br cq : Fin (3^L)} (h : br≠cq) :
    Disjoint (branchFaultRegion hqD b br) (branchFaultRegion hqD b cq) := by
  apply Finset.disjoint_left.2
  intro loc hl hr
  exact h (Option.some.inj ((branchFaultRegion_classifies hqD b br loc hl).symm.trans
    (branchFaultRegion_classifies hqD b cq loc hr)))

theorem branchBad_weight_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (branchBad hqD b br)≤60*(D:ℝ)*δ^2 := by
  have hsep : (branchRootPrefix hqD b br).separated (9*D) :=
    frameTree_separated hqD b br L 0 (by simp) 0
  have hc : 3*((9*D:ℕ):ℝ)*δ^2≤1/144 := by push_cast; nlinarith
  have ht := (branchRootPrefix hqD b br).bad_bellWeight_le hsep δ (by decide) hc
  have ho : bellEventWeight δ (fun Q => ∃ loc∈branchOuterRegion hqD b br,Q loc≠.bI)≤
      6*(D:ℝ)*δ^2 := by
    rw [bellEventWeight_eq_sum]
    refine (prob_exists_nonBI_le δ (branchOuterRegion hqD b br)).trans ?_
    have hcard : ((branchOuterRegion hqD b br).card:ℝ)≤2*(D:ℝ) := by
      exact_mod_cast branchOuterRegion_card hqD b br
    nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)]
  unfold branchBad
  refine (bellEventWeight_union_le δ _ _).trans ?_
  refine (add_le_add ht ho).trans ?_
  push_cast
  ring_nf
  exact le_rfl

theorem branchBad_majority_weight_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    bellEventWeight δ (fun Q => 3^L≤2*(Finset.univ.filter (fun br : Fin (3^L) =>
      branchBad hqD b br Q)).card) ≤
      (2:ℝ)^(3^L)*(60*(D:ℝ)*δ^2)^((3^L+1)/2) := by
  classical
  rw [bellEventWeight_eq_sum]
  apply prob_majority_of_disjoint_le δ (branchFaultRegion hqD b) (branchBad hqD b)
    (by positivity) (by nlinarith) (fun _ _ h => branchFaultRegion_disjoint hqD b h)
  · exact branchBad_congr hqD b
  · intro br
    simpa only [bellEventWeight_eq_sum] using branchBad_weight_le hqD b br δ hp

theorem branchGood_root_clean {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (Q : Fin D × Fin (2^D)→ABNBellLabel) (h : ¬branchBad hqD b br Q)
    (t : ℕ) (ht : t<22*L+6) :
    blockBell hqD b Q t (localBranchRootIdx L br)=.bI := by
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    exact h (Or.inr ⟨_,mem_branchOuterRegion.2 (Or.inl ⟨ht,rfl⟩),hn⟩)
  · rfl

theorem branchGood_rep_clean {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (br : Fin (3^L)) (Q : Fin D × Fin (2^D)→ABNBellLabel) (h : ¬branchBad hqD b br Q)
    (t : ℕ) :
    blockBell hqD b Q t (localConcatRepIdx L br)=.bI := by
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    exact h (Or.inr ⟨_,mem_branchOuterRegion.2 (Or.inr rfl),hn⟩)
  · rfl

theorem branchGood_copy_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (inst : Bool) (z : Fin 2) (hz : inst=false → z=0)
    (br : Fin (3^L)) (x : ABNOut (ftConcatM L))
    (hFresh : ∀ (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ i : Fin (9^L),x (localConcatWitIdx L (finProdFinEquiv (br,i)))=0)
    (hRep : x (localConcatRepIdx L br)=0) (hg : ¬branchBad hqD b br Q) :
    let v := (localBellRange inst (blockBell hqD b Q) 0 (22*L+6)*
      fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x
    BitAtWire (localBranchRootIdx L br) (x (localBranchRootIdx L br)+z) v ∧
      BitAtWire (localConcatRepIdx L br) (x (localBranchRootIdx L br)+z) v :=
  prepared_copy_support hqD hL b Q inst z hz (br,0) x hFresh hWit
    (branchGood_root_clean hqD b br Q hg _ (by omega))
    (branchGood_root_clean hqD b br Q hg _ (by omega))
    (branchGood_root_clean hqD b br Q hg _ (by omega)) hRep
    (branchGood_rep_clean hqD b br Q hg)
    (fun h => hg (Or.inl h))

theorem branchGood_archive_support {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (hL : 0<L)
    (b : Fin (ftConcatR D L)) (Q : Fin D × Fin (2^D)→ABNBellLabel)
    (inst : Bool) (z : Fin 2) (hz : inst=false → z=0)
    (br : Fin (3^L)) (x : ABNOut (ftConcatM L))
    (hFresh : ∀ (j : Fin L) (p : Fin (9^j.1)) (k : Fin 9),k≠0 →
      x (frameWireEmbedding (frameDepth_eq j) (br,p) k)=0)
    (hWit : inst=true → ∀ i : Fin (9^L),x (localConcatWitIdx L (finProdFinEquiv (br,i)))=0)
    (hRep : x (localConcatRepIdx L br)=0) (hg : ¬branchBad hqD b br Q)
    (hs : 22*L+6≤D) :
    BitAtWire (localConcatRepIdx L br) (x (localBranchRootIdx L br)+z)
      ((localBellRange inst (blockBell hqD b Q) 0 D*fullSingleBatch (witnessInputPrep L inst z)) *ᵥ abnBasisKet x) := by
  have hc := (branchGood_copy_support hqD hL b Q inst z hz br x hFresh hWit hRep hg).2
  have ht := prepared_archive_tail inst z (blockBell hqD b Q) br x _
    (branchGood_rep_clean hqD b br Q hg) hc (D-(22*L+6))
  rwa [show 22*L+6+(D-(22*L+6))=D by omega] at ht

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
