/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence

/-!
# Triangular plaquettes on the periodic four-dimensional torus

The existing maximal axial comb tree leaves one axial winding link per
direction outside the sweep. Every other free link is the unique highest
priority swept occurrence of an explicitly chosen elementary plaquette.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

namespace TruthMines.Results.YangMills4DMassGap.AxialSweep

variable (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]

/-- The backward shift, inverse to the native forward shift. -/
def backShift (x : Site4D L) (i : Fin 4) : Site4D L :=
  Function.update x i (x i - 1)

omit [∀ i, NeZero (L i)] in
theorem shift_backShift (x : Site4D L) (i : Fin 4) :
    shiftSite (backShift L x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [shiftSite, backShift]
  · simp [shiftSite, backShift, Function.update_of_ne hj]

omit [∀ i, NeZero (L i)] in
theorem backShift_shift (x : Site4D L) (i : Fin 4) :
    backShift L (shiftSite x i) i = x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [shiftSite, backShift]
  · simp [shiftSite, backShift, Function.update_of_ne hj]

/-- The last positive-directed link on a coordinate axis. -/
def windingLink (i : Fin 4) : Link4D L := (backShift L 0 i,i)

/-- Four axial winding links. -/
def windingLinks : Finset (Link4D L) := univ.image (windingLink L)

/-- Links removed from the free set after keeping four winding links. -/
def sweptLinks : Finset (Link4D L) :=
  (univ \ maximalAxialCombTree L) \ windingLinks L

omit [∀ i, NeZero (L i)] in
theorem card_windingLinks : (windingLinks L).card = 4 := by
  rw [windingLinks, card_image_of_injective]
  · simp
  · intro i j h
    exact congrArg Prod.snd h

private theorem winding_not_tree (i : Fin 4) :
    windingLink L i ∉ maximalAxialCombTree L := by
  intro h
  have hr := (isRankedForest_maximalAxialCombTree L).rank_lt _ h
  change axialSiteRank (backShift L 0 i) < axialSiteRank (shiftSite (backShift L 0 i) i) at hr
  rw [shift_backShift] at hr
  simp [axialSiteRank] at hr

private theorem windingLinks_subset_free :
    windingLinks L ⊆ univ \ maximalAxialCombTree L := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact mem_sdiff.mpr ⟨mem_univ _, winding_not_tree L i⟩

theorem card_freeLinks :
    (univ \ maximalAxialCombTree L : Finset (Link4D L)).card =
      3 * Fintype.card (Site4D L) + 1 := by
  have hc : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨0⟩
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_prod,
    Fintype.card_fin, card_maximalAxialCombTree L]
  omega

theorem card_sweptLinks : (sweptLinks L).card =
    3 * Fintype.card (Site4D L) - 3 := by
  rw [sweptLinks, card_sdiff_of_subset (windingLinks_subset_free L),
    card_freeLinks L, card_windingLinks L]
  omega

theorem card_uniformSites (n : ℕ) [NeZero n] :
    Fintype.card (Site4D (fun _ => n)) = n^4 := by
  simp [Site4D, Fintype.card_pi, ZMod.card]

private theorem not_swept_of_tree {e : Link4D L} (he : e ∈ maximalAxialCombTree L) :
    e ∉ sweptLinks L := by
  simp [sweptLinks, he]

def relevantAxes (x : Site4D L) (i : Fin 4) : Finset (Fin 4) :=
  insert i (univ.filter fun j => x j ≠ 0)

/-- The highest direction among the link direction and the nonzero
coordinates of its source. -/
def highestAxis (x : Site4D L) (i : Fin 4) : Fin 4 :=
  (relevantAxes L x i).max' (by simp [relevantAxes])

omit [∀ i, NeZero (L i)] in
private theorem le_highestAxis (x : Site4D L) (i j : Fin 4)
    (h : j = i ∨ x j ≠ 0) : j ≤ highestAxis L x i := by
  unfold highestAxis
  apply le_max'
  simpa [relevantAxes] using h

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_mem (x : Site4D L) (i : Fin 4) :
    highestAxis L x i = i ∨ x (highestAxis L x i) ≠ 0 := by
  have h : highestAxis L x i ∈ relevantAxes L x i := max'_mem _ _
  simpa [relevantAxes] using h

omit [∀ i, NeZero (L i)] in
private theorem above_highest_zero (x : Site4D L) (i j : Fin 4)
    (h : highestAxis L x i < j) : x j = 0 := by
  by_contra hn
  exact (not_le_of_gt h) (le_highestAxis L x i j (Or.inr hn))

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_le (x : Site4D L) (i b : Fin 4) (hi : i ≤ b)
    (hzero : ∀ j, b < j → x j = 0) : highestAxis L x i ≤ b := by
  unfold highestAxis
  apply max'_le
  intro j h
  simp [relevantAxes] at h
  rcases h with rfl | h
  · exact hi
  · exact le_of_not_gt fun hj => h (hzero j hj)

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_eq (x : Site4D L) (i : Fin 4)
    (hzero : ∀ j, i < j → x j = 0) : highestAxis L x i = i :=
  le_antisymm (highestAxis_le L x i i le_rfl hzero)
    (le_highestAxis L x i i (Or.inl rfl))

omit [∀ i, NeZero (L i)] in
private theorem highestAxis_back_le (x : Site4D L) (i j : Fin 4) (hj : x j ≠ 0) :
    highestAxis L (backShift L x j) i ≤ highestAxis L x i := by
  apply highestAxis_le L _ i _
    (le_highestAxis L x i i (Or.inl rfl))
  intro k hk
  have hkj : k ≠ j := fun he => hj (above_highest_zero L x i j (he ▸ hk))
  simp [backShift, Function.update_of_ne hkj, above_highest_zero L x i k hk]

def depthBound : ℕ := 1 + ∑ i : Fin 4, L i

private theorem depth_lt (x : Site4D L) : axialSiteRank x < depthBound L := by
  have h : axialSiteRank x ≤ ∑ i : Fin 4,L i :=
    sum_le_sum fun i _ => (ZMod.val_lt (x i)).le
  unfold depthBound
  omega

def band (e : Link4D L) : ℕ :=
  2 * (highestAxis L e.1 e.2).val +
    if e.2 = highestAxis L e.1 e.2 then 1 else 0

/-- Numeric priority encoding highest direction, axial versus transverse
status within that direction, and total coordinate depth. -/
def priority (e : Link4D L) : ℕ := band L e * depthBound L + axialSiteRank e.1

private theorem priority_lt_of_band_lt {e f : Link4D L} (h : band L e < band L f) :
    priority L e < priority L f := by
  have hm : (band L e + 1) * depthBound L ≤ band L f * depthBound L :=
    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
  rw [Nat.add_mul, one_mul] at hm
  have hd := depth_lt L e.1
  unfold priority
  omega

private theorem priority_lt_of_highest_lt {e f : Link4D L}
    (h : highestAxis L e.1 e.2 < highestAxis L f.1 f.2) :
    priority L e < priority L f := by
  apply priority_lt_of_band_lt L
  have hh : (highestAxis L e.1 e.2).val < (highestAxis L f.1 f.2).val := h
  unfold band
  split <;> split <;> omega

private theorem priority_lt_same_axis {e f : Link4D L}
    (ha : e.2 = f.2) (ht : highestAxis L e.1 e.2 = highestAxis L f.1 f.2)
    (hd : axialSiteRank e.1 < axialSiteRank f.1) : priority L e < priority L f := by
  have hb : band L e = band L f := by
    unfold band
    rw [ht, ha]
  unfold priority
  rw [hb]
  omega

private theorem priority_lt_transverse {e f : Link4D L}
    (ht : highestAxis L e.1 e.2 = highestAxis L f.1 f.2)
    (he : e.2 ≠ highestAxis L e.1 e.2) (hf : f.2 = highestAxis L f.1 f.2) :
    priority L e < priority L f := by
  apply priority_lt_of_band_lt L
  unfold band
  have he' : e.2 ≠ highestAxis L f.1 f.2 := by rwa [← ht]
  simp only [ht, ite_eq_right he', ite_eq_left hf, add_zero]
  omega

private theorem backShift_val (hL : ∀ i, 2 ≤ L i)
    (x : Site4D L) (j : Fin 4) (hj : x j ≠ 0) :
    ((backShift L x j) j).val + 1 = (x j).val := by
  have hp : 0 < (x j).val := Nat.pos_of_ne_zero fun he => hj ((ZMod.val_eq_zero _).mp he)
  have h1 : (1 : ZMod (L j)).val = 1 := ZMod.val_one'' (by have := hL j; omega)
  rw [backShift, Function.update_self, ZMod.val_sub (by omega), h1]
  omega

private theorem depth_backShift (hL : ∀ i, 2 ≤ L i)
    (x : Site4D L) (j : Fin 4) (hj : x j ≠ 0) :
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
    (x : Site4D L) (i j : Fin 4) (hj : x j ≠ 0) :
    priority L (backShift L x j,i) < priority L (x,i) := by
  rcases lt_or_eq_of_le (highestAxis_back_le L x i j hj) with h | h
  · exact priority_lt_of_highest_lt L h
  · exact priority_lt_same_axis L rfl h (depth_backShift L hL x j hj)

private theorem tree_mem (x : Site4D L) (i : Fin 4)
    (hn : (x i).val+1 < L i) (hz : ∀ j, i < j → x j = 0) :
    (x,i) ∈ maximalAxialCombTree L := by
  simpa [maximalAxialCombTree] using And.intro hn hz

private theorem shift_wrap_zero (x : Site4D L) (i : Fin 4)
    (h : (x i).val+1 = L i) : (shiftSite x i) i = 0 := by
  calc
    _ = (((x i).val + 1 : ℕ) : ZMod (L i)) := by simp [shiftSite]
    _ = _ := by rw [h, ZMod.natCast_self]

/-- Every swept link has a plaquette with that link as its only maximal
swept boundary occurrence. This is the actual triangular order, not a
dimension count. -/
theorem exists_sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : Link4D L)
    (he : e ∈ sweptLinks L) :
    ∃ p : Plaquette4D L, ∃ s : Fin 4,
      plaquetteEdge p s = e ∧ ∀ t : Fin 4, t ≠ s →
        plaquetteEdge p t ∉ sweptLinks L ∨ priority L (plaquetteEdge p t) < priority L e := by
  classical
  rcases e with ⟨x,i⟩
  let j := highestAxis L x i
  by_cases hij : i < j
  · have hj : x j ≠ 0 := (highestAxis_mem L x i).resolve_left (ne_of_gt hij)
    let z := backShift L x j
    let p : Plaquette4D L := ⟨(z,i,j),hij⟩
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
    have hhigh (k : Fin 4) (hk : i < k) : x k = 0 :=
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
    let low := univ.filter (fun k : Fin 4 => k < i ∧ x k ≠ 0)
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
    let p : Plaquette4D L := ⟨(z,k,i),hk.1⟩
    have hn : (z k).val+1 < L k :=
      (backShift_val L hL x k hk.2).trans_lt (ZMod.val_lt _)
    have hzi : z i = x i := by simp [z,backShift,Function.update_of_ne (ne_of_gt hk.1)]
    have hzabove (a : Fin 4) (ha : i < a) : z a = 0 := by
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
def sweepPlaquette (hL : ∀ i, 2 ≤ L i) (e : sweptLinks L) : Plaquette4D L :=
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

/-- Exactly 3|Λ|−3 distinct plaquettes are selected by the triangular sweep. -/
theorem card_sweepPlaquettes (hL : ∀ i, 2 ≤ L i) :
    (univ.image (sweepPlaquette L hL)).card = 3 * Fintype.card (Site4D L) - 3 := by
  rw [card_image_of_injective _ (sweepPlaquette_injective L hL), card_univ,
    Fintype.card_coe, card_sweptLinks L]

end TruthMines.Results.YangMills4DMassGap.AxialSweep
