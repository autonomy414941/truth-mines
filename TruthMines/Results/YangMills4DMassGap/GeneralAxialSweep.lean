/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence

/-!
# Triangular plaquettes on a finite-dimensional periodic torus

The coordinate-ordered maximal axial comb tree leaves one axial winding link per
direction outside the sweep. Every other free link is the unique highest
priority swept occurrence of an explicitly chosen elementary plaquette.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset

namespace TruthMines.Results.YangMills4DMassGap.GeneralAxialSweep


abbrev Site {d : ℕ} (L : Fin d → ℕ) := (i : Fin d) → ZMod (L i)
abbrev Link {d : ℕ} (L : Fin d → ℕ) := Site L × Fin d
abbrev Plaquette {d : ℕ} (L : Fin d → ℕ) := {p : Site L × Fin d × Fin d // p.2.1 < p.2.2}

def shiftSite {d : ℕ} {L : Fin d → ℕ} (x : Site L) (i : Fin d) : Site L :=
  Function.update x i (x i + 1)

def plaquetteEdge {d : ℕ} {L : Fin d → ℕ} (p : Plaquette L) (s : Fin 4) : Link L :=
  ![(p.1.1, p.1.2.1), (shiftSite p.1.1 p.1.2.1, p.1.2.2),
    (shiftSite p.1.1 p.1.2.2, p.1.2.1), (p.1.1, p.1.2.2)] s

def axialSiteRank {d : ℕ} {L : Fin d → ℕ} [∀ i, NeZero (L i)] (x : Site L) : ℕ :=
  ∑ i : Fin d, (x i).val

def maximalAxialCombTree {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] : Finset (Link L) :=
  univ.filter fun e => (e.1 e.2).val+1 < L e.2 ∧ ∀ j, e.2 < j → e.1 j = 0

variable {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)]

/-- The backward shift, inverse to the native forward shift. -/
def backShift (x : Site L) (i : Fin d) : Site L :=
  Function.update x i (x i - 1)

omit [∀ i, NeZero (L i)] in
theorem shift_backShift (x : Site L) (i : Fin d) :
    shiftSite (backShift L x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [shiftSite, backShift]
  · simp [shiftSite, backShift, Function.update_of_ne hj]

omit [∀ i, NeZero (L i)] in
theorem backShift_shift (x : Site L) (i : Fin d) :
    backShift L (shiftSite x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [shiftSite, backShift]
  · simp [shiftSite, backShift, Function.update_of_ne hj]

/-- The last positive-directed link on a coordinate axis. -/
def windingLink (i : Fin d) : Link L := (backShift L 0 i,i)

/-- One axial winding link per direction. -/
def windingLinks : Finset (Link L) := univ.image (windingLink L)

/-- Links removed from the free set after keeping four winding links. -/
def sweptLinks : Finset (Link L) :=
  (univ \ maximalAxialCombTree L) \ windingLinks L

omit [∀ i, NeZero (L i)] in
theorem card_windingLinks : (windingLinks L).card = d := by
  rw [windingLinks, card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.snd h

private theorem winding_not_tree (i : Fin d) :
    windingLink L i ∉ maximalAxialCombTree L := by
  intro h
  have hlt : ((backShift L 0 i) i).val+1 < L i := (mem_filter.mp h).2.1
  have hv : ((shiftSite (backShift L 0 i) i) i).val = ((backShift L 0 i) i).val+1 := by
    have he : shiftSite (backShift L 0 i) i i =
        ((((backShift L 0 i) i).val+1 : ℕ) : ZMod (L i)) := by simp [shiftSite]
    rw [he,ZMod.val_natCast_of_lt hlt]
  rw [shift_backShift] at hv
  simp at hv

private theorem windingLinks_subset_free :
    windingLinks L ⊆ univ \ maximalAxialCombTree L := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_sdiff.mpr ⟨mem_univ _, winding_not_tree L i⟩

private theorem not_swept_of_tree {e : Link L} (he : e ∈ maximalAxialCombTree L) :
    e ∉ sweptLinks L := by
  simp [sweptLinks, he]

def relevantAxes (x : Site L) (i : Fin d) : Finset (Fin d) :=
  insert i (univ.filter fun j => x j ≠ 0)

/-- The highest direction among the link direction and the nonzero
coordinates of its source. -/
def highestAxis (x : Site L) (i : Fin d) : Fin d :=
  (relevantAxes L x i).max' (by simp [relevantAxes])

omit [∀ i, NeZero (L i)] in
private theorem le_highestAxis (x : Site L) (i j : Fin d)
    (h : j = i ∨ x j ≠ 0) : j ≤ highestAxis L x i := by
  unfold highestAxis
  apply le_max'
  simpa [relevantAxes] using h

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_mem (x : Site L) (i : Fin d) :
    highestAxis L x i = i ∨ x (highestAxis L x i) ≠ 0 := by
  have h : highestAxis L x i ∈ relevantAxes L x i := max'_mem _ _
  simpa [relevantAxes] using h

omit [∀ i, NeZero (L i)] in
private theorem above_highest_zero (x : Site L) (i j : Fin d)
    (h : highestAxis L x i < j) : x j = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (le_highestAxis L x i j (Or.inr hn))

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_le (x : Site L) (i b : Fin d) (hi : i ≤ b)
    (hzero : ∀ j, b < j → x j = 0) : highestAxis L x i ≤ b := by
  unfold highestAxis
  apply max'_le
  intro j h
  simp [relevantAxes] at h
  rcases h with rfl | h
  · exact hi
  · exact le_of_not_gt fun hj => h (hzero j hj)

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_eq (x : Site L) (i : Fin d)
    (hzero : ∀ j, i < j → x j = 0) : highestAxis L x i = i :=
  le_antisymm (highestAxis_le L x i i le_rfl hzero)
    (le_highestAxis L x i i (Or.inl rfl))

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_back_le (x : Site L) (i j : Fin d) (hj : x j ≠ 0) :
    highestAxis L (backShift L x j) i ≤ highestAxis L x i := by
  apply highestAxis_le L _ i _
    (le_highestAxis L x i i (Or.inl rfl))
  intro k hk
  have hkj : k ≠ j := fun he => hj (above_highest_zero L x i j (he ▸ hk))
  simp [backShift, Function.update_of_ne hkj, above_highest_zero L x i k hk]

def depthBound : ℕ := 1 + ∑ i : Fin d, L i

private theorem depth_lt (x : Site L) : axialSiteRank x < depthBound L := by
  have h : axialSiteRank x ≤ ∑ i : Fin d,L i :=
    sum_le_sum fun i _ => (ZMod.val_lt (x i)).le
  unfold depthBound
  omega

def band (e : Link L) : ℕ :=
  2 * (highestAxis L e.1 e.2).val +
    if e.2 = highestAxis L e.1 e.2 then 1 else 0

/-- Numeric priority encoding highest direction, axial versus transverse
status within that direction, and total coordinate depth. -/
def priority (e : Link L) : ℕ := band L e * depthBound L + axialSiteRank e.1

private theorem priority_lt_of_band_lt {e f : Link L} (h : band L e < band L f) :
    priority L e < priority L f := by
  have hm : (band L e + 1) * depthBound L ≤ band L f * depthBound L :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rw [Nat.add_mul, one_mul] at hm
  have hd := depth_lt L e.1
  unfold priority
  omega

private theorem priority_lt_of_highest_lt {e f : Link L}
    (h : highestAxis L e.1 e.2 < highestAxis L f.1 f.2) :
    priority L e < priority L f := by
  apply priority_lt_of_band_lt L
  have hh : (highestAxis L e.1 e.2).val < (highestAxis L f.1 f.2).val := h
  unfold band
  split <;> split <;> omega

private theorem priority_lt_same_axis {e f : Link L}
    (ha : e.2 = f.2) (ht : highestAxis L e.1 e.2 = highestAxis L f.1 f.2)
    (hd : axialSiteRank e.1 < axialSiteRank f.1) : priority L e < priority L f := by
  have hb : band L e = band L f := by
    unfold band
    rw [ht, ha]
  unfold priority
  rw [hb]
  omega

private theorem priority_lt_transverse {e f : Link L}
    (ht : highestAxis L e.1 e.2 = highestAxis L f.1 f.2)
    (he : e.2 ≠ highestAxis L e.1 e.2) (hf : f.2 = highestAxis L f.1 f.2) :
    priority L e < priority L f := by
  apply priority_lt_of_band_lt L
  unfold band
  have he' : e.2 ≠ highestAxis L f.1 f.2 := by rwa [← ht]
  simp only [ht, ite_eq_right he', ite_eq_left hf, add_zero]
  omega

private theorem backShift_val (hL : ∀ i, 2 ≤ L i)
    (x : Site L) (j : Fin d) (hj : x j ≠ 0) :
    ((backShift L x j) j).val + 1 = (x j).val := by
  have hp : 0 < (x j).val := Nat.pos_of_ne_zero fun he => hj ((ZMod.val_eq_zero _).mp he)
  have h1 : (1 : ZMod (L j)).val = 1 := ZMod.val_one'' (by have := hL j; omega)
  rw [backShift, Function.update_self, ZMod.val_sub (by omega), h1]
  omega

private theorem depth_backShift (hL : ∀ i, 2 ≤ L i)
    (x : Site L) (j : Fin d) (hj : x j ≠ 0) :
    axialSiteRank (backShift L x j) < axialSiteRank x := by
  have he : ∑ k ∈ univ.erase j, ((backShift L x j) k).val =
      ∑ k ∈ univ.erase j, (x k).val := by
    refine sum_congr rfl fun k hk => ?_
    simp [backShift, Function.update_of_ne (ne_of_mem_erase hk)]
  unfold axialSiteRank
  rw [← add_sum_erase univ _ (mem_univ j), ← add_sum_erase univ (fun k => (x k).val) (mem_univ j), he]
  have hv := backShift_val L hL x j hj
  omega

private theorem priority_backShift (hL : ∀ i, 2 ≤ L i)
    (x : Site L) (i j : Fin d) (hj : x j ≠ 0) :
    priority L (backShift L x j,i) < priority L (x,i) := by
  rcases lt_or_eq_of_le (highestAxis_back_le L x i j hj) with h | h
  · exact priority_lt_of_highest_lt L h
  · exact priority_lt_same_axis L rfl h (depth_backShift L hL x j hj)

private theorem tree_mem (x : Site L) (i : Fin d)
    (hn : (x i).val+1 < L i) (hz : ∀ j, i < j → x j = 0) :
    (x,i) ∈ maximalAxialCombTree L := by
  simpa [maximalAxialCombTree] using And.intro hn hz

private theorem shift_wrap_zero (x : Site L) (i : Fin d)
    (h : (x i).val+1 = L i) : (shiftSite x i) i = 0 := by
  calc
    _ = (((x i).val + 1 : ℕ) : ZMod (L i)) := by simp [shiftSite]
    _ = _ := by rw [h, ZMod.natCast_self]


/-- Tree target increments the chosen coordinate without wrapping. -/
private theorem tree_target_val {x : Site L} {i : Fin d} (h : (x i).val+1 < L i) :
    ((shiftSite x i) i).val = (x i).val+1 := by
  have he : shiftSite x i i = (((x i).val+1 : ℕ) : ZMod (L i)) := by simp [shiftSite]
  rw [he,ZMod.val_natCast_of_lt h]

theorem tree_rank_lt (e : Link L) (he : e ∈ maximalAxialCombTree L) :
    axialSiteRank e.1 < axialSiteRank (shiftSite e.1 e.2) := by
  rcases e with ⟨x,i⟩
  dsimp only at he ⊢
  have hv := tree_target_val L (mem_filter.mp he).2.1
  dsimp only at hv
  have hrest : ∑ j ∈ univ.erase i, ((shiftSite x i) j).val =
      ∑ j ∈ univ.erase i,(x j).val := by
    refine sum_congr rfl fun j hj => ?_
    simp [shiftSite,Function.update_of_ne (ne_of_mem_erase hj)]
  unfold axialSiteRank
  rw [← add_sum_erase univ _ (mem_univ i),
    ← add_sum_erase univ (fun j => ((shiftSite x i) j).val) (mem_univ i),hrest,hv]
  omega

/-- Every nonzero site has exactly one incoming tree link; the root has none. -/
theorem tree_target_injective {e f : Link L} (he : e ∈ maximalAxialCombTree L)
    (hf : f ∈ maximalAxialCombTree L) (h : shiftSite e.1 e.2 = shiftSite f.1 f.2) : e=f := by
  rcases e with ⟨x,i⟩
  rcases f with ⟨y,j⟩
  have hx := (mem_filter.mp he).2
  have hy := (mem_filter.mp hf).2
  dsimp only at hx hy h
  have hi : i=j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · have hz : shiftSite x i j = 0 := by simp [shiftSite,Function.update_of_ne (ne_of_gt hij),hx.2 j hij]
      have hv := tree_target_val L hy.1
      rw [← h,hz,ZMod.val_zero] at hv
      omega
    · exact hij
    · have hz : shiftSite y j i = 0 := by simp [shiftSite,Function.update_of_ne (ne_of_gt hji),hy.2 i hji]
      have hv := tree_target_val L hx.1
      rw [h,hz,ZMod.val_zero] at hv
      omega
  subst j
  have hxy := congrArg (fun z => backShift L z i) h
  rw [backShift_shift,backShift_shift] at hxy
  exact congrArg (fun z : Site L => (z,i)) hxy

theorem tree_target_ne_zero (e : Link L) (he : e ∈ maximalAxialCombTree L) :
    shiftSite e.1 e.2 ≠ 0 := by
  intro h
  have hv := tree_target_val L (mem_filter.mp he).2.1
  rw [h] at hv
  simp at hv

theorem tree_target_surjective (hL : ∀ i, 2 ≤ L i) (y : Site L) (hy : y ≠ 0) :
    ∃ e ∈ maximalAxialCombTree L, shiftSite e.1 e.2 = y := by
  classical
  let nz := univ.filter fun i : Fin d => y i ≠ 0
  have hne : nz.Nonempty := by
    by_contra! h
    apply hy
    funext i
    by_contra hi
    have hm : i ∈ nz := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [h] at hm
  let i := nz.max' hne
  have hiy := (mem_filter.mp (max'_mem nz hne)).2
  let x := backShift L y i
  have hv : (x i).val+1 < L i :=
    (backShift_val L hL y i hiy).trans_lt (ZMod.val_lt _)
  have hz : ∀ j, i<j → x j=0 := by
    intro j hj
    have hyj : y j=0 := by
      by_contra h
      exact (not_le_of_gt hj) (le_max' nz j (mem_filter.mpr ⟨mem_univ _,h⟩))
    simp [x,backShift,Function.update_of_ne (ne_of_gt hj),hyj]
  exact ⟨(x,i),tree_mem L x i hv hz,shift_backShift L y i⟩

/-- Directed tree paths from the root reach every site. -/
theorem tree_reachable (hL : ∀ i, 2 ≤ L i) (y : Site L) :
    Relation.ReflTransGen (fun x z : Site L =>
      ∃ i, (x,i) ∈ maximalAxialCombTree L ∧ shiftSite x i=z) 0 y := by
  refine (measure axialSiteRank).wf.induction y ?_
  intro y ih
  by_cases hy : y=0
  · subst y; exact Relation.ReflTransGen.refl
  · obtain ⟨e,he,ht⟩ := tree_target_surjective L hL y hy
    have hr := tree_rank_lt L e he
    rw [ht] at hr
    exact (ih e.1 hr).tail ⟨e.2,he,ht⟩

theorem card_maximalAxialCombTree (hL : ∀ i, 2 ≤ L i) :
    (maximalAxialCombTree L).card = Fintype.card (Site L)-1 := by
  have hbij : (maximalAxialCombTree L).card = (univ.erase (0 : Site L)).card := by
    refine card_bij (fun e _ => shiftSite e.1 e.2) ?_ ?_ ?_
    · intro e he
      exact mem_erase.mpr ⟨tree_target_ne_zero L e he,mem_univ _⟩
    · intro e he f hf h
      exact tree_target_injective L he hf h
    · intro y hy
      obtain ⟨e,he,ht⟩ := tree_target_surjective L hL y (mem_erase.mp hy).1
      exact ⟨e,he,ht⟩
  rw [hbij,card_erase_of_mem (mem_univ _),card_univ]

theorem card_freeLinks (hL : ∀ i, 2 ≤ L i) (hd : 0<d) :
    (univ \ maximalAxialCombTree L : Finset (Link L)).card =
      (d-1)*Fintype.card (Site L)+1 := by
  have hc : 0<Fintype.card (Site L) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hm : d*Fintype.card (Site L) =
      (d-1)*Fintype.card (Site L)+Fintype.card (Site L) := by
    calc
      _ = ((d-1)+1)*Fintype.card (Site L) := by rw [Nat.sub_add_cancel hd]
      _ = _ := by rw [Nat.add_mul,one_mul]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,Fintype.card_fin,
    card_maximalAxialCombTree L hL,mul_comm _ d,hm]
  omega

theorem card_sweptLinks (hL : ∀ i, 2 ≤ L i) :
    (sweptLinks L).card = (d-1)*(Fintype.card (Site L)-1) := by
  by_cases hd : d=0
  · subst d
    have h : IsEmpty (Link L) := inferInstance
    simp [sweptLinks,maximalAxialCombTree,windingLinks]
  have hc : 0<Fintype.card (Site L) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hm : (d-1)*Fintype.card (Site L) =
      (d-1)*(Fintype.card (Site L)-1)+(d-1) := by
    calc
      _ = (d-1)*((Fintype.card (Site L)-1)+1) := by rw [Nat.sub_add_cancel hc]
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  rw [sweptLinks,card_sdiff_of_subset (windingLinks_subset_free L),
    card_freeLinks L hL (Nat.pos_of_ne_zero hd),card_windingLinks L,hm]
  omega

/-- Every swept link has a plaquette with that link as its only maximal
swept boundary occurrence. This is the actual triangular order, not a
dimension count. -/
theorem exists_sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : Link L)
    (he : e ∈ sweptLinks L) :
    ∃ p : Plaquette L, ∃ s : Fin 4,
      plaquetteEdge p s = e ∧ ∀ t : Fin 4, t ≠ s →
        plaquetteEdge p t ∉ sweptLinks L ∨ priority L (plaquetteEdge p t) < priority L e := by
  classical
  rcases e with ⟨x,i⟩
  let j := highestAxis L x i
  by_cases hij : i < j
  · have hj : x j ≠ 0 := (highestAxis_mem L x i).resolve_left (ne_of_gt hij)
    let z := backShift L x j
    let p : Plaquette L := ⟨(z,i,j),hij⟩
    have hn : (z j).val+1 < L j :=
      (backShift_val L hL x j hj).trans_lt (ZMod.val_lt _)
    have htree1 : (shiftSite z i,j) ∈ maximalAxialCombTree L := by
      apply tree_mem L
      · simpa [shiftSite, Function.update_of_ne (ne_of_gt hij)] using hn
      · intro k hk
        have hk' : k ≠ j := ne_of_gt hk
        have hki : k ≠ i := ne_of_gt (hij.trans hk)
        simp [shiftSite, z, backShift, Function.update_of_ne hki,
          Function.update_of_ne hk', above_highest_zero L x i k hk]
    have htree3 : (z,j) ∈ maximalAxialCombTree L := by
      apply tree_mem L _ _ hn
      intro k hk
      simp [z, backShift, Function.update_of_ne (ne_of_gt hk),
        above_highest_zero L x i k hk]
    have h0 : priority L (z,i) < priority L (x,i) := priority_backShift L hL x i j hj
    refine ⟨p,2,?_,?_⟩
    · simp [p, plaquetteEdge, z, shift_backShift]
    intro t ht
    fin_cases t
    · exact Or.inr h0
    · exact Or.inl (not_swept_of_tree L htree1)
    · contradiction
    · exact Or.inl (not_swept_of_tree L htree3)
  · have hji : j = i :=
      le_antisymm (le_of_not_gt hij) (le_highestAxis L x i i (Or.inl rfl))
    have hhigh (k : Fin d) (hk : i < k) : x k = 0 :=
      above_highest_zero L x i k (by change j < k; rw [hji]; exact hk)
    have hnt : (x,i) ∉ maximalAxialCombTree L := (mem_sdiff.mp (mem_sdiff.mp he).1).2
    have hwrap : (x i).val+1 = L i := by
      have hle := ZMod.val_lt (x i)
      by_contra hn
      exact hnt (tree_mem L x i (by omega) hhigh)
    have hxi : x i ≠ 0 := by
      intro h
      have hh := hL i
      rw [h, ZMod.val_zero] at hwrap
      omega
    let low := univ.filter (fun k : Fin d => k < i ∧ x k ≠ 0)
    have hlow : low.Nonempty := by
      by_contra! h
      have hx0 : shiftSite x i = 0 := by
        funext k
        by_cases hki : k = i
        · subst k
          exact shift_wrap_zero L x i hwrap
        by_cases hik : i < k
        · simp [shiftSite, Function.update_of_ne hki, hhigh k hik]
        have hki' : k < i := lt_of_le_of_ne (le_of_not_gt hik) hki
        have hxk : x k = 0 := by
          by_contra hxk
          have hm : k ∈ low := mem_filter.mpr ⟨mem_univ _,hki',hxk⟩
          simp [h] at hm
        simp [shiftSite, Function.update_of_ne hki, hxk]
      have hx : x = backShift L 0 i := by
        rw [← hx0, backShift_shift]
      exact (mem_sdiff.mp he).2 (mem_image.mpr ⟨i,mem_univ _,by simp [windingLink,hx]⟩)
    let k := low.max' hlow
    have hk : k < i ∧ x k ≠ 0 := (mem_filter.mp (max'_mem low hlow)).2
    let z := backShift L x k
    let p : Plaquette L := ⟨(z,k,i),hk.1⟩
    have hn : (z k).val+1 < L k :=
      (backShift_val L hL x k hk.2).trans_lt (ZMod.val_lt _)
    have hzi : z i = x i := by simp [z,backShift,Function.update_of_ne (ne_of_gt hk.1)]
    have hzabove (a : Fin d) (ha : i < a) : z a = 0 := by
      simp [z,backShift,Function.update_of_ne (ne_of_gt (hk.1.trans ha)),hhigh a ha]
    have htop : highestAxis L z k = i := le_antisymm
      (highestAxis_le L z k i hk.1.le hzabove)
      (le_highestAxis L z k i (Or.inr (hzi.symm ▸ hxi)))
    have h0 : priority L (z,k) < priority L (x,i) :=
      priority_lt_transverse L (htop.trans hji.symm) (by rw [htop]; exact hk.1.ne) hji.symm
    have h3 : priority L (z,i) < priority L (x,i) :=
      priority_backShift L hL x i k hk.2
    have htree2 : (shiftSite z i,k) ∈ maximalAxialCombTree L := by
      apply tree_mem L
      · simpa [shiftSite, Function.update_of_ne hk.1.ne] using hn
      · intro a ha
        by_cases hai : a = i
        · subst a
          exact shift_wrap_zero L z i (by rw [hzi]; exact hwrap)
        have hne : a ≠ k := ne_of_gt ha
        by_cases hia : i < a
        · simp [shiftSite, Function.update_of_ne hai, hzabove a hia]
        have hai' : a < i := lt_of_le_of_ne (le_of_not_gt hia) hai
        have hxaz : x a = 0 := by
          by_contra hxa
          have hm : a ∈ low := mem_filter.mpr ⟨mem_univ _,hai',hxa⟩
          exact (not_le_of_gt ha) (le_max' low a hm)
        simp [shiftSite,z,backShift,Function.update_of_ne hai,
          Function.update_of_ne hne,hxaz]
    refine ⟨p,1,?_,?_⟩
    · simp [p,plaquetteEdge,z,shift_backShift]
    intro t ht
    fin_cases t
    · exact Or.inr h0
    · contradiction
    · exact Or.inl (not_swept_of_tree L htree2)
    · exact Or.inr h3

/-- A chosen plaquette for each swept link. -/
def sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) : Plaquette L :=
  (exists_sweepPlaquette L hL e.val e.property).choose

/-- Its distinguished signed occurrence. -/
def sweepSlot (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) : Fin 4 :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose

theorem sweepSlot_eq (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) :
    plaquetteEdge (sweepPlaquette L hL e) (sweepSlot L hL e) = e.val :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose_spec.1

theorem sweepSlot_lower (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) (t : Fin 4)
    (ht : t ≠ sweepSlot L hL e) :
    plaquetteEdge (sweepPlaquette L hL e) t ∉ sweptLinks L ∨
      priority L (plaquetteEdge (sweepPlaquette L hL e) t) < priority L e.val :=
  (exists_sweepPlaquette L hL e.val e.property).choose_spec.choose_spec.2 t ht

theorem sweepPlaquette_injective (hL : ∀ i, 2 ≤ L i) :
    Function.Injective (sweepPlaquette L hL) := by
  intro e f h
  by_cases hs : sweepSlot L hL e = sweepSlot L hL f
  · apply Subtype.ext
    rw [← sweepSlot_eq L hL e, ← sweepSlot_eq L hL f, h, hs]
  · have he := sweepSlot_lower L hL e (sweepSlot L hL f) (Ne.symm hs)
    rw [h, sweepSlot_eq L hL f] at he
    have hf := sweepSlot_lower L hL f (sweepSlot L hL e) hs
    rw [← h, sweepSlot_eq L hL e] at hf
    exact False.elim ((not_lt_of_ge (he.resolve_left (fun hh => hh f.property)).le)
      (hf.resolve_left (fun hh => hh e.property)))

/-- Exactly (d−1)(|Λ|−1) distinct plaquettes are selected by the triangular sweep. -/
theorem card_sweepPlaquettes (hL : ∀ i, 2 ≤ L i) :
    (univ.image (sweepPlaquette L hL)).card = (d-1)*(Fintype.card (Site L)-1) := by
  rw [card_image_of_injective _ (sweepPlaquette_injective L hL), card_univ,
    Fintype.card_coe, card_sweptLinks L hL]

end TruthMines.Results.YangMills4DMassGap.GeneralAxialSweep
