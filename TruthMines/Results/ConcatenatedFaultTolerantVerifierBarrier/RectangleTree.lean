module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.RectangleGeometry

/-! Actual global fault rectangles for each of the 9-ary Shor trees.
At a leaf the data/witness pair owns the middle circuit interval and
the witness's preactivation idle locations. Internal rectangles own their
time windows and only their own physical representatives. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Leaf middle-interval data faults and all witness faults through its
last coupling gate. After that coupling the witness is a spectator. -/
def leafGlobalRegion {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (i : Fin (9^L)) :
    Finset (Fin D × Fin (2^D)) :=
  ((Finset.univ.filter (fun t : Fin D => 6*L+1≤t.1 ∧ t.1<6*L+4)).image
    (fun t => (t,ftConcatDataWire hqD b (finProdFinEquiv (br,i))))) ∪
  ((Finset.univ.filter (fun t : Fin D => t.1<6*L+4)).image
    (fun t => (t,ftConcatWitWire hqD b (finProdFinEquiv (br,i)))))

theorem leafGlobalRegion_card_le {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (i : Fin (9^L)) :
    (leafGlobalRegion hqD b br i).card ≤ 2*D := by
  unfold leafGlobalRegion
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((Finset.univ.filter (fun t : Fin D => 6*L+1≤t.1 ∧ t.1<6*L+4)).image
    (fun t => (t,ftConcatDataWire hqD b (finProdFinEquiv (br,i))))).card ≤ D :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  have h2 : ((Finset.univ.filter (fun t : Fin D => t.1<6*L+4)).image
    (fun t => (t,ftConcatWitWire hqD b (finProdFinEquiv (br,i))))).card ≤ D :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))
  omega

theorem mem_leafGlobalRegion {D L : ℕ} {hqD : ftConcatBlockExp L ≤ D}
    {b : Fin (ftConcatR D L)} {br : Fin (3^L)} {i : Fin (9^L)}
    {loc : Fin D × Fin (2^D)} :
    loc ∈ leafGlobalRegion hqD b br i ↔
      (6*L+1 ≤ loc.1.1 ∧ loc.1.1 < 6*L+4 ∧
        loc.2 = ftConcatDataWire hqD b (finProdFinEquiv (br,i))) ∨
      (loc.1.1 < 6*L+4 ∧ loc.2 = ftConcatWitWire hqD b (finProdFinEquiv (br,i))) := by
  unfold leafGlobalRegion
  rw [Finset.mem_union]
  constructor
  · intro h
    rcases h with h|h
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.1 h
      have hh := (Finset.mem_filter.mp ht).2
      have hpair := Prod.mk.inj (show (t,ftConcatDataWire hqD b (finProdFinEquiv (br,i))) =
        (loc.1,loc.2) from he)
      exact Or.inl ⟨hpair.1 ▸ hh.1,hpair.1 ▸ hh.2,hpair.2.symm⟩
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.1 h
      have hh := (Finset.mem_filter.mp ht).2
      have hp := Prod.mk.inj (show (t,ftConcatWitWire hqD b (finProdFinEquiv (br,i))) =
        (loc.1,loc.2) from he)
      exact Or.inr ⟨hp.1 ▸ hh,hp.2.symm⟩
  · rintro (⟨h1,h2,h3⟩|⟨h1,h2⟩)
    · exact Or.inl (Finset.mem_image.mpr ⟨loc.1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h1,h2⟩,Prod.ext rfl h3.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨loc.1,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h1⟩,Prod.ext rfl h2.symm⟩)

theorem mem_frameGlobalRegion {D L : ℕ} {hqD : ftConcatBlockExp L ≤ D}
    {b : Fin (ftConcatR D L)} {br : Fin (3^L)} {j : Fin L} {p : Fin (9^j.1)}
    {loc : Fin D × Fin (2^D)} :
    loc ∈ frameGlobalRegion hqD b br j p ↔
      ∃ k : Fin 9, frameOwnsTime L j.1 k.1 loc.1.1 ∧
        loc.2 = ftConcatDataWire hqD b (finProdFinEquiv (br,shorStrideSubIdx (frameDepth_eq j) p k)) := by
  unfold frameGlobalRegion
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Finset.mem_image.1 h
    obtain ⟨k,hk,ht⟩ := mem_frameDataRegion.1 hx
    have hpair := Prod.mk.inj (show (x.1,ftConcatDataWire hqD b (finProdFinEquiv (br,x.2))) =
      (loc.1,loc.2) from he)
    exact ⟨k,hpair.1 ▸ ht,by rw [← hk]; exact hpair.2.symm⟩
  · rintro ⟨k,ht,hw⟩
    exact Finset.mem_image.mpr
      ⟨(loc.1,shorStrideSubIdx (frameDepth_eq j) p k),
        mem_frameDataRegion.2 ⟨k,rfl,ht⟩,Prod.ext rfl hw.symm⟩

theorem frameGlobalRegion_disjoint_leaf {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (j : Fin L)
    (p : Fin (9^j.1)) (i : Fin (9^L)) :
    Disjoint (frameGlobalRegion hqD b br j p) (leafGlobalRegion hqD b br i) := by
  apply Finset.disjoint_left.mpr
  intro loc hx hy
  obtain ⟨k,ht,hw⟩ := mem_frameGlobalRegion.1 hx
  rcases mem_leafGlobalRegion.1 hy with ⟨h1,h2,_⟩|⟨_,he⟩
  · have hj := j.2
    unfold frameOwnsTime at ht
    rcases ht with ht | ht <;> omega
  · have h1 := ftConcatDataWire_lt_anc hqD b
        (finProdFinEquiv (br,shorStrideSubIdx (frameDepth_eq j) p k))
    have h2 := anc_le_ftConcatWitWire hqD b (finProdFinEquiv (br,i))
    rw [← hw] at h1
    rw [← he] at h2
    omega

/-- Address of the child in the actual prefix order. -/
def childPrefix {j : ℕ} (p : Fin (9^j)) (k : Fin 9) : Fin (9^(j+1)) :=
  ⟨9*p.1+k.1,by rw [Nat.pow_succ]; omega⟩

/-- Native rectangle tree for any physical branch subtree. -/
def frameTree {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) :
    ∀ (r j : ℕ), j+r=L → Fin (9^j) → FaultRectangle (Fin D × Fin (2^D)) 9 r
  | 0,j,h,p => .leaf (leafGlobalRegion hqD b br (Fin.cast (congrArg (fun x : ℕ => 9^x) (show j=L by omega)) p))
  | r+1,j,h,p => .node (frameGlobalRegion hqD b br ⟨j,by omega⟩ p)
      (fun k => frameTree hqD b br r (j+1) (by omega) (childPrefix p k))

/-- Containment in a single spatial subtree; both actual data and witness
ranges are included, but they cannot overlap. -/
def inFrameRange {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (r j : ℕ) (p : Fin (9^j))
    (loc : Fin D × Fin (2^D)) : Prop :=
  ∃ i : Fin (9^L), p.1*9^r ≤ i.1 ∧ i.1 < (p.1+1)*9^r ∧
    (loc.2 = ftConcatDataWire hqD b (finProdFinEquiv (br,i)) ∨
      loc.2 = ftConcatWitWire hqD b (finProdFinEquiv (br,i)))

private theorem inFrameRange_parent {D L : ℕ} {hqD : ftConcatBlockExp L ≤ D}
    {b : Fin (ftConcatR D L)} {br : Fin (3^L)} {r j : ℕ}
    {p : Fin (9^j)} (k : Fin 9) (loc : Fin D × Fin (2^D))
    (h : inFrameRange hqD b br r (j+1) (childPrefix p k) loc) :
    inFrameRange hqD b br (r+1) j p loc := by
  obtain ⟨i,hlo,hhi,hw⟩ := h
  change (9*p.1+k.1)*9^r ≤ i.1 at hlo
  change i.1 < (9*p.1+k.1+1)*9^r at hhi
  refine ⟨i,?_,?_,hw⟩
  · rw [Nat.pow_succ]
    have hh := Nat.mul_le_mul_right (9^r) (show 9*p.1 ≤ 9*p.1+k.1 by omega)
    nlinarith
  · rw [Nat.pow_succ]
    have hk := k.2
    have hh := Nat.mul_le_mul_right (9^r) (show 9*p.1+k.1+1 ≤ 9*(p.1+1) by omega)
    nlinarith

theorem frameTree_locations_in_range {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)) (loc : Fin D × Fin (2^D)),
    loc ∈ (frameTree hqD b br r j h p).locations →
    inFrameRange hqD b br r j p loc
  | 0,j,h,p,loc,hl => by
    change loc ∈ leafGlobalRegion hqD b br (Fin.cast (congrArg (fun x : ℕ => 9^x) (show j=L by omega)) p) at hl
    let i : Fin (9^L) := Fin.cast (congrArg (fun x : ℕ => 9^x) (show j=L by omega)) p
    exact ⟨i,by simp [i],by simp [i],
      (mem_leafGlobalRegion.1 hl).elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2)⟩
  | r+1,j,h,p,loc,hl => by
    change loc ∈ frameGlobalRegion hqD b br ⟨j,by omega⟩ p ∪
      Finset.univ.biUnion (fun k : Fin 9 => (frameTree hqD b br r (j+1) (by omega) (childPrefix p k)).locations) at hl
    rcases Finset.mem_union.mp hl with hl|hl
    · obtain ⟨k,_,hw⟩ := mem_frameGlobalRegion.1 hl
      let i : Fin (9^L) := shorStrideSubIdx (frameDepth_eq (⟨j,by omega⟩ : Fin L)) p k
      have hi : i.1 = (9*p.1+k.1)*9^r := by
        change (9*p.1+k.1)*9^(L-j-1) = _
        have he : L-j-1=r := by omega
        rw [he]
      have hchild : inFrameRange hqD b br r (j+1) (childPrefix p k) loc := by
        refine ⟨i,?_,?_,Or.inl hw⟩
        · change (9*p.1+k.1)*9^r ≤ i.1
          rw [hi]
        · change i.1 < (9*p.1+k.1+1)*9^r
          rw [hi]
          have hh : 0<9^r := by positivity
          nlinarith
      exact inFrameRange_parent k loc hchild
    · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.1 hl
      exact inFrameRange_parent k loc
        (frameTree_locations_in_range hqD b br r (j+1) (by omega) (childPrefix p k) loc hk)

private theorem ranges_disjoint_children {D L : ℕ} {hqD : ftConcatBlockExp L ≤ D}
    {b : Fin (ftConcatR D L)} {br : Fin (3^L)} {r j : ℕ}
    {p : Fin (9^j)} {k k' : Fin 9} (h : k ≠ k') (loc : Fin D × Fin (2^D))
    (h1 : inFrameRange hqD b br r (j+1) (childPrefix p k) loc)
    (h2 : inFrameRange hqD b br r (j+1) (childPrefix p k') loc) : False := by
  obtain ⟨i,hlo,hhi,hi⟩ := h1
  obtain ⟨i',hlo',hhi',hi'⟩ := h2
  have hEq : i = i' := by
    rcases hi with hi|hi <;> rcases hi' with hi'|hi'
    · have hw := injective_uncurry_ftConcatDataWire hqD
        (show Function.uncurry (ftConcatDataWire hqD) (b,finProdFinEquiv (br,i)) =
          Function.uncurry (ftConcatDataWire hqD) (b,finProdFinEquiv (br,i')) from hi.symm.trans hi')
      exact (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj hw).2)).2
    · exfalso
      have hd := ftConcatDataWire_lt_anc hqD b (finProdFinEquiv (br,i))
      have hw := anc_le_ftConcatWitWire hqD b (finProdFinEquiv (br,i'))
      rw [←hi] at hd; rw [←hi'] at hw; omega
    · exfalso
      have hw := anc_le_ftConcatWitWire hqD b (finProdFinEquiv (br,i))
      have hd := ftConcatDataWire_lt_anc hqD b (finProdFinEquiv (br,i'))
      rw [←hi] at hw; rw [←hi'] at hd; omega
    · have hw := injective_uncurry_ftConcatWitWire hqD
        (show Function.uncurry (ftConcatWitWire hqD) (b,finProdFinEquiv (br,i)) =
          Function.uncurry (ftConcatWitWire hqD) (b,finProdFinEquiv (br,i')) from hi.symm.trans hi')
      exact (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj hw).2)).2
  subst i'
  change (9*p.1+k.1)*9^r ≤ i.1 at hlo
  change i.1 < (9*p.1+k.1+1)*9^r at hhi
  change (9*p.1+k'.1)*9^r ≤ i.1 at hlo'
  change i.1 < (9*p.1+k'.1+1)*9^r at hhi'
  rcases lt_or_gt_of_ne h with hh|hh
  · have he := Nat.mul_le_mul_right (9^r) (show 9*p.1+k.1+1≤9*p.1+k'.1 by omega)
    omega
  · have he := Nat.mul_le_mul_right (9^r) (show 9*p.1+k'.1+1≤9*p.1+k.1 by omega)
    omega

private theorem frameGlobalRegion_disjoint_descendants {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) (j₀ : Fin L) (p₀ : Fin (9^j₀.1)) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)), j₀.1<j →
      Disjoint (frameGlobalRegion hqD b br j₀ p₀) (frameTree hqD b br r j h p).locations := by
  intro r
  induction r with
  | zero =>
    intro j h p _
    exact frameGlobalRegion_disjoint_leaf hqD b br j₀ p₀ _
  | succ r ih =>
    intro j h p hj
    let j₁ : Fin L := ⟨j,by omega⟩
    have hlt : j₀.1 < j₁.1 := hj
    apply Finset.disjoint_left.mpr
    intro loc h₀ h₁
    change loc ∈ frameGlobalRegion hqD b br j₁ p ∪
      Finset.univ.biUnion (fun k : Fin 9 => (frameTree hqD b br r (j+1) (by omega) (childPrefix p k)).locations) at h₁
    rcases Finset.mem_union.mp h₁ with h₁|h₁
    · have hd : Disjoint (frameDataRegion D L j₀ p₀) (frameDataRegion D L j₁ p) :=
        frameDataRegion_disjoint_levels (j:=j₀) (j':=j₁) hlt p₀ p
      exact (Finset.disjoint_left.mp (frameGlobalRegion_disjoint_of_local hqD b br hd)) h₀ h₁
    · obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.1 h₁
      exact (Finset.disjoint_left.mp (ih (j+1) (by omega) (childPrefix p k) (by omega))) h₀ hk

/-- Every actual rectangle tree has disjoint local/child regions and a
uniform 9D local cardinality cap, despite arbitrarily large depth. -/
theorem frameTree_separated {D L : ℕ} (hqD : ftConcatBlockExp L ≤ D)
    (b : Fin (ftConcatR D L)) (br : Fin (3^L)) :
    ∀ r j (h : j+r=L) (p : Fin (9^j)), (frameTree hqD b br r j h p).separated (9*D) := by
  intro r
  induction r with
  | zero =>
    intro j h p
    exact (leafGlobalRegion_card_le hqD b br _).trans (by omega)
  | succ r ih =>
    intro j h p
    let j₀ : Fin L := ⟨j,by omega⟩
    change (frameGlobalRegion hqD b br j₀ p).card ≤ 9*D ∧
      (∀ k, Disjoint (frameGlobalRegion hqD b br j₀ p)
        (frameTree hqD b br r (j+1) (by omega) (childPrefix p k)).locations) ∧
      (∀ k k', k ≠ k' → Disjoint (frameTree hqD b br r (j+1) (by omega) (childPrefix p k)).locations
        (frameTree hqD b br r (j+1) (by omega) (childPrefix p k')).locations) ∧
      ∀ k, (frameTree hqD b br r (j+1) (by omega) (childPrefix p k)).separated (9*D)
    refine ⟨frameGlobalRegion_card_le hqD b br _ _,?_,?_,?_⟩
    · intro k
      have hj : j₀.1 < j+1 := by change j<j+1; omega
      exact frameGlobalRegion_disjoint_descendants hqD b br j₀ p
        r (j+1) (by omega) (childPrefix p k) hj
    · intro k k' hne
      apply Finset.disjoint_left.mpr
      intro loc h1 h2
      exact ranges_disjoint_children hne loc
        (frameTree_locations_in_range hqD b br r (j+1) (by omega) (childPrefix p k) loc h1)
        (frameTree_locations_in_range hqD b br r (j+1) (by omega) (childPrefix p k') loc h2)
    · intro k
      exact ih (j+1) (by omega) (childPrefix p k)

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
