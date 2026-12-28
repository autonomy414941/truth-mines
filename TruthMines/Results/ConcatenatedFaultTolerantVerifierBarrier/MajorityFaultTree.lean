module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.MajorityStageSupport

/-! A ternary rectangle tree over the actual decoded branches.
Each node's seven local gate layers depend on its own three physical
representatives. The children occupy disjoint spatial intervals of
branch indices, so no independence is asserted without disjoint
underlying Bell locations. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Classical

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

def majLeader {L r : ℕ} (h : r≤L) (p : Fin (3^(L-r))) : Fin (3^L) :=
  ⟨p.1*3^r,by
    have he : 3^(L-r)*3^r=3^L := by rw [←Nat.pow_add,Nat.sub_add_cancel h]
    rw [←he]
    exact Nat.mul_lt_mul_of_pos_right p.2 (by positivity)⟩

def majChild {L r : ℕ} (h : r+1≤L) (p : Fin (3^(L-(r+1)))) (k : Fin 3) : Fin (3^(L-r)) :=
  ⟨3*p.1+k.1,by
    have he : L-r=L-(r+1)+1 := by omega
    rw [he,Nat.pow_succ]
    have hp := p.2
    have hk := k.2
    omega⟩

def majNodeQ {L r : ℕ} (h : r+1≤L) (p : Fin (3^(L-(r+1)))) :
    Fin (3^(L-1-r)) := ⟨p.1,by
  have he : L-1-r=L-(r+1) := by omega
  rw [he]
  exact p.2⟩

theorem majNode_child_branch {L r : ℕ} (h : r+1≤L) (p : Fin (3^(L-(r+1)))) (k : Fin 3) :
    majBranch (⟨r,by omega⟩ : Fin L) (majNodeQ h p) k=majLeader (show r≤L by omega) (majChild h p k) := rfl

theorem majNode_parent_branch {L r : ℕ} (h : r+1≤L) (p : Fin (3^(L-(r+1)))) :
    majBranch (⟨r,by omega⟩ : Fin L) (majNodeQ h p) 0=majLeader h p := by
  apply Fin.ext
  change (3*p.1+0)*3^r=p.1*3^(r+1)
  rw [Nat.pow_succ]
  ring

def majNodeRegion {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (j : Fin L) (q : Fin (3^(L-1-j.1))) : Finset (Fin D × Fin (2^D)) :=
  ((Finset.univ : Finset (Fin D × Fin 3)).filter
    (fun tk => majStageStart j≤tk.1.1 ∧ tk.1.1<majStageStart j+7)).image
      (fun tk => (tk.1,ftConcatBlockWire hqD b (majEmbedding j q tk.2)))

theorem majNodeRegion_card {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (j : Fin L) (q : Fin (3^(L-1-j.1))) : (majNodeRegion hqD b j q).card≤3*D := by
  unfold majNodeRegion
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  omega

theorem mem_majNodeRegion {D L : ℕ} {hqD : ftConcatBlockExp L≤D} {b : Fin (ftConcatR D L)}
    {j : Fin L} {q : Fin (3^(L-1-j.1))} {loc : Fin D × Fin (2^D)} :
    loc∈majNodeRegion hqD b j q ↔
      majStageStart j≤loc.1.1 ∧ loc.1.1<majStageStart j+7 ∧
      ∃ k : Fin 3,loc.2=ftConcatBlockWire hqD b (majEmbedding j q k) := by
  unfold majNodeRegion
  constructor
  · intro h
    obtain ⟨⟨t,k⟩,ht,he⟩ := Finset.mem_image.1 h
    have hh := (Finset.mem_filter.1 ht).2
    have hp := Prod.mk.inj (show (t,ftConcatBlockWire hqD b (majEmbedding j q k))=(loc.1,loc.2) from he)
    exact ⟨hp.1 ▸ hh.1,hp.1 ▸ hh.2,k,hp.2.symm⟩
  · rintro ⟨h1,h2,k,hk⟩
    exact Finset.mem_image.2 ⟨(loc.1,k),Finset.mem_filter.2 ⟨Finset.mem_univ _,h1,h2⟩,Prod.ext rfl hk.symm⟩

theorem majNodeRegion_clean {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D)→ABNBellLabel) (j : Fin L) (q : Fin (3^(L-1-j.1)))
    (h : ¬∃ loc∈majNodeRegion hqD b j q,Q loc≠.bI) :
    ∀ s<7,∀ k,blockBell hqD b Q (majStageStart j+s) (majEmbedding j q k)=.bI := by
  intro s hs k
  unfold blockBell
  split_ifs with hd
  · by_contra hn
    refine h ⟨_,mem_majNodeRegion.2 ⟨?_,?_,k,rfl⟩,hn⟩
    · change majStageStart j≤majStageStart j+s; omega
    · change majStageStart j+s<majStageStart j+7; omega
  · rfl

def majorityRegion {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L)) :
    ∀ r, r≤L → Fin (3^(L-r)) → Finset (Fin D × Fin (2^D))
  | 0,_,p => branchFaultRegion hqD b p
  | r+1,h,p =>
      majNodeRegion hqD b ⟨r,by omega⟩ (majNodeQ h p) ∪
      Finset.univ.biUnion (fun k : Fin 3 => majorityRegion hqD b r (by omega) (majChild h p k))

def majorityBad {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (Q : Fin D × Fin (2^D)→ABNBellLabel) :
    ∀ r, r≤L → Fin (3^(L-r)) → Prop
  | 0,_,p => branchBad hqD b p Q
  | r+1,h,p =>
      (∃ loc∈majNodeRegion hqD b ⟨r,by omega⟩ (majNodeQ h p),Q loc≠.bI) ∨
      ∃ k k' : Fin 3,k≠k' ∧ majorityBad hqD b Q r (by omega) (majChild h p k) ∧
        majorityBad hqD b Q r (by omega) (majChild h p k')

theorem majorityRegion_classifies {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L)) :
    ∀ r (h : r≤L) (p : Fin (3^(L-r))) (loc : Fin D × Fin (2^D)),
      loc∈majorityRegion hqD b r h p →
      ∃ br : Fin (3^L),globalWireBranch hqD loc.2=some br ∧
        p.1*3^r≤br.1 ∧ br.1<(p.1+1)*3^r := by
  intro r
  induction r with
  | zero =>
    intro h p loc hl
    exact ⟨p,branchFaultRegion_classifies hqD b p loc hl,by simp,by simp⟩
  | succ r ih =>
    intro h p loc hl
    change loc∈majNodeRegion hqD b (⟨r,by omega⟩ : Fin L) (majNodeQ h p) ∪
      Finset.univ.biUnion (fun k : Fin 3 => majorityRegion hqD b r (by omega) (majChild h p k)) at hl
    rcases Finset.mem_union.1 hl with hl|hl
    · obtain ⟨_,_,k,hk⟩ := mem_majNodeRegion.1 hl
      let br := majBranch (⟨r,by omega⟩ : Fin L) (majNodeQ h p) k
      have hcls : globalWireBranch hqD loc.2=some br := by
        rw [hk,globalWireBranch_block]
        exact wireBranchOf_data L br _
      have hv : br.1=(3*p.1+k.1)*3^r := rfl
      have hk' := k.2
      have hp : 0<3^r := by positivity
      refine ⟨br,hcls,?_,?_⟩ <;> rw [hv,Nat.pow_succ]
      · calc p.1*(3^r*3)= (3*p.1)*3^r := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      · calc (3*p.1+k.1)*3^r < (3*(p.1+1))*3^r := Nat.mul_lt_mul_of_pos_right (by omega) hp
          _ = _ := by ring
    · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.1 hl
      obtain ⟨br,hbr,hlo,hhi⟩ := ih (by omega) (majChild h p k) loc hk
      change (3*p.1+k.1)*3^r≤br.1 at hlo
      change br.1<(3*p.1+k.1+1)*3^r at hhi
      refine ⟨br,hbr,?_,?_⟩ <;> rw [Nat.pow_succ]
      · calc p.1*(3^r*3)= (3*p.1)*3^r := by ring
          _ ≤ (3*p.1+k.1)*3^r := Nat.mul_le_mul_right _ (by omega)
          _ ≤ _ := hlo
      · exact hhi.trans_le (calc
          (3*p.1+k.1+1)*3^r ≤ (3*(p.1+1))*3^r := Nat.mul_le_mul_right _ (by have := k.2; omega)
          _ = _ := by ring)

theorem majorityRegion_children_disjoint {D L r : ℕ} (hqD : ftConcatBlockExp L≤D)
    (b : Fin (ftConcatR D L)) (h : r+1≤L) (p : Fin (3^(L-(r+1))))
    {k k' : Fin 3} (hne : k≠k') :
    Disjoint (majorityRegion hqD b r (by omega) (majChild h p k))
      (majorityRegion hqD b r (by omega) (majChild h p k')) := by
  apply Finset.disjoint_left.2
  intro loc hl hr
  obtain ⟨br,he,hlo,hhi⟩ := majorityRegion_classifies hqD b r (by omega) (majChild h p k) loc hl
  obtain ⟨cq,he',hlo',hhi'⟩ := majorityRegion_classifies hqD b r (by omega) (majChild h p k') loc hr
  have hh : br=cq := Option.some.inj (he.symm.trans he')
  subst cq
  change (3*p.1+k.1)*3^r≤br.1 at hlo
  change br.1<(3*p.1+k.1+1)*3^r at hhi
  change (3*p.1+k'.1)*3^r≤br.1 at hlo'
  change br.1<(3*p.1+k'.1+1)*3^r at hhi'
  rcases lt_or_gt_of_ne hne with huk|huk
  · have hh := Nat.mul_le_mul_right (3^r) (show 3*p.1+k.1+1≤3*p.1+k'.1 by have := Fin.val_fin_lt.2 huk; omega)
    omega
  · have hh := Nat.mul_le_mul_right (3^r) (show 3*p.1+k'.1+1≤3*p.1+k.1 by have := Fin.val_fin_lt.2 huk; omega)
    omega

theorem majorityBad_congr {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (P Q : Fin D × Fin (2^D)→ABNBellLabel) :
    ∀ r (h : r≤L) (p : Fin (3^(L-r))),
      (∀ loc∈majorityRegion hqD b r h p,P loc=Q loc) →
      (majorityBad hqD b P r h p ↔ majorityBad hqD b Q r h p) := by
  intro r
  induction r with
  | zero => intro h p hp; exact branchBad_congr hqD b p P Q hp
  | succ r ih =>
    intro h p hp
    rw [majorityBad,majorityBad]
    apply or_congr
    · constructor <;> rintro ⟨loc,hl,hb⟩ <;> refine ⟨loc,hl,?_⟩
      · rw [←hp loc (Finset.mem_union_left _ hl)]
        exact hb
      · rw [hp loc (Finset.mem_union_left _ hl)]
        exact hb
    · have hchild (k : Fin 3) : majorityBad hqD b P r (by omega) (majChild h p k) ↔
          majorityBad hqD b Q r (by omega) (majChild h p k) := by
        apply ih
        intro loc hl
        exact hp loc (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k,Finset.mem_univ _,hl⟩))
      constructor <;> rintro ⟨k,k',hn,hk,hk'⟩
      · exact ⟨k,k',hn,(hchild k).1 hk,(hchild k').1 hk'⟩
      · exact ⟨k,k',hn,(hchild k).2 hk,(hchild k').2 hk'⟩

theorem majorityBad_weight_le {D L : ℕ} (hqD : ftConcatBlockExp L≤D) (b : Fin (ftConcatR D L))
    (δ : ℝ) (hp : 27*(D:ℝ)*δ^2≤1/144) :
    ∀ r (h : r≤L) (p : Fin (3^(L-r))),
      bellEventWeight δ (fun Q => majorityBad hqD b Q r h p)≤120*(D:ℝ)*δ^2 := by
  let c : ℝ := 120*(D:ℝ)*δ^2
  have hc : 0≤c := by dsimp [c]; positivity
  intro r
  induction r with
  | zero =>
    intro h p
    exact (branchBad_weight_le hqD b p δ hp).trans (by nlinarith [show 0≤(D:ℝ)*δ^2 by positivity])
  | succ r ih =>
    intro h p
    let j : Fin L := ⟨r,by omega⟩
    let q := majNodeQ h p
    let S := majNodeRegion hqD b j q
    let E := fun (k : Fin 3) Q => majorityBad hqD b Q r (by omega) (majChild h p k)
    have hLocal : bellEventWeight δ (fun Q => ∃ loc∈S,Q loc≠.bI)≤9*(D:ℝ)*δ^2 := by
      rw [bellEventWeight_eq_sum]
      refine (prob_exists_nonBI_le δ S).trans ?_
      have hcard : (S.card:ℝ)≤3*(D:ℝ) := by exact_mod_cast majNodeRegion_card hqD b j q
      nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg δ)]
    have hMany : bellEventWeight δ (fun Q => ∃ k k' : Fin 3,k≠k'∧E k Q∧E k' Q)≤3*c^2 := by
      calc
        _ ≤ bellEventWeight δ (fun Q => 2≤(Finset.univ.filter fun k : Fin 3 => E k Q).card) :=
          bellEventWeight_mono δ _ _ (fun Q hh => by
            obtain ⟨k,k',hne,hk,hk'⟩ := hh
            have hsub : ({k,k'} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun k => E k Q) := by
              intro a ha
              rcases Finset.mem_insert.1 ha with rfl|ha
              · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hk⟩
              · have he := Finset.mem_singleton.1 ha
                subst a
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _,hk'⟩
            have hc := Finset.card_le_card hsub
            simpa [Finset.card_pair hne] using hc)
        _ ≤ ((Finset.univ.filter (fun ij : Fin 3 × Fin 3 => ij.1 < ij.2)).card:ℝ)*c^2 := by
          rw [bellEventWeight_eq_sum]
          apply prob_atLeastTwo_of_disjoint_le δ (fun k => majorityRegion hqD b r (by omega) (majChild h p k))
            E hc (fun _ _ hn => majorityRegion_children_disjoint hqD b h p hn)
          · intro k Q Q' hh
            exact majorityBad_congr hqD b Q Q' r (by omega) (majChild h p k) hh
          · intro k
            simpa only [bellEventWeight_eq_sum] using ih (by omega) (majChild h p k)
        _ = _ := by
          have h3 : (Finset.univ.filter (fun ij : Fin 3 × Fin 3 => ij.1 < ij.2)).card=3 := by decide
          rw [h3]
          norm_num
    change bellEventWeight δ (fun Q => (∃ loc∈S,Q loc≠.bI) ∨
      ∃ k k' : Fin 3,k≠k'∧E k Q∧E k' Q)≤c
    refine (bellEventWeight_union_le δ _ _).trans ((add_le_add hLocal hMany).trans ?_)
    have ht : 0≤(D:ℝ)*δ^2 := by positivity
    have hsmall : 43200*((D:ℝ)*δ^2)^2≤111*((D:ℝ)*δ^2) := by
      have hm : 43200*((D:ℝ)*δ^2)≤111 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hm ht]
    dsimp [c]
    nlinarith

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
