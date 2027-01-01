/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.ScottContinuity

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Way-Below Relation and Continuous Lattices

This module develops the order-theoretic foundation of continuous lattices following
Gierz–Hofmann–Keimel–Lawson–Mislove–Scott, *Continuous Lattices and Domains* (Cambridge University
Press, 2003), Chapter I:

- `WayBelow`, `wayBelowSet`, `wayAboveSet`: the way-below (approximation) relation `x ≪ y` in a
  complete lattice, together with its basic algebraic properties and exact identification
  `wayBelow_self_iff_isCompactElement` with Mathlib's `IsCompactElement`.
- `IsContinuousLattice`: complete lattices in which every element is the supremum of its way-below
  set, with `isContinuousLattice_of_isCompactlyGenerated` linking Mathlib's algebraic
  (`IsCompactlyGenerated`) lattices.
- `wayBelow_interpolation`: the Way-Below Interpolation Theorem (Gierz et al., Theorem I-1.9).
- `meetContinuous_of_isContinuousLattice`: meet-continuity of every continuous lattice
  (Gierz et al., Proposition I-1.8 / Theorem I-2.3).
- `isContinuousLattice_of_scottRetract`: closure of continuous lattices under Scott-continuous
  retracts.
- `wayBelow_pi_iff` and `isContinuousLattice_pi`: characterization of the way-below relation and
  closure of continuous lattices under arbitrary Cartesian products.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Order.ContinuousDomains

section WayBelow

variable {L : Type*} [CompleteLattice L]

/-- In a complete lattice `L`, `x` is way-below `y` (`x ≪ y`) if every nonempty directed subset
`D ⊆ L` with `y ≤ sSup D` contains an element `d ∈ D` such that `x ≤ d`. -/
def WayBelow (x y : L) : Prop :=
  ∀ D : Set L, D.Nonempty → DirectedOn (· ≤ ·) D → y ≤ sSup D → ∃ d ∈ D, x ≤ d

/-- The set `{x | WayBelow x y}` of elements way-below `y`. -/
def wayBelowSet (y : L) : Set L :=
  {x | WayBelow x y}

/-- The set `{y | WayBelow x y}` of elements way-above `x`. -/
def wayAboveSet (x : L) : Set L :=
  {y | WayBelow x y}

@[simp]
theorem mem_wayBelowSet {x y : L} : x ∈ wayBelowSet y ↔ WayBelow x y :=
  Iff.rfl

@[simp]
theorem mem_wayAboveSet {x y : L} : y ∈ wayAboveSet x ↔ WayBelow x y :=
  Iff.rfl

/-- If `x` is way-below `y`, then `x ≤ y`. -/
theorem WayBelow.le {x y : L} (h : WayBelow x y) : x ≤ y := by
  have hdir : DirectedOn (· ≤ ·) ({y} : Set L) := by
    intro a ha b hb
    rw [Set.mem_singleton_iff] at ha hb
    exact ⟨y, Set.mem_singleton y, ha.le, hb.le⟩
  obtain ⟨d, hd, hxd⟩ := h {y} (Set.singleton_nonempty y) hdir (by simp)
  rw [Set.mem_singleton_iff] at hd
  exact hd ▸ hxd

/-- Transitivity with `≤` on the right: `x ≪ y ≤ z` implies `x ≪ z`. -/
theorem WayBelow.trans_le {x y z : L} (hxy : WayBelow x y) (hyz : y ≤ z) : WayBelow x z :=
  fun D hne hdir hz => hxy D hne hdir (hyz.trans hz)

/-- Transitivity with `≤` on the left: `x ≤ y ≪ z` implies `x ≪ z`. -/
theorem le_trans_wayBelow {x y z : L} (hxy : x ≤ y) (hyz : WayBelow y z) : WayBelow x z :=
  fun D hne hdir hz =>
    let ⟨d, hd, hyd⟩ := hyz D hne hdir hz
    ⟨d, hd, hxy.trans hyd⟩

/-- Transitivity of the way-below relation. -/
theorem WayBelow.trans {x y z : L} (hxy : WayBelow x y) (hyz : WayBelow y z) : WayBelow x z :=
  hxy.trans_le hyz.le

/-- The bottom element is way-below every element. -/
theorem bot_wayBelow (y : L) : WayBelow (⊥ : L) y :=
  fun _ ⟨d, hd⟩ _ _ => ⟨d, hd, bot_le⟩

/-- `x ⊔ y` is way-below `z` if and only if both `x` and `y` are way-below `z`. -/
theorem wayBelow_sup_iff {x y z : L} : WayBelow (x ⊔ y) z ↔ WayBelow x z ∧ WayBelow y z := by
  constructor
  · intro h
    exact ⟨le_trans_wayBelow le_sup_left h, le_trans_wayBelow le_sup_right h⟩
  · rintro ⟨hx, hy⟩ D hne hdir hz
    obtain ⟨d₁, hd₁, hxd₁⟩ := hx D hne hdir hz
    obtain ⟨d₂, hd₂, hyd₂⟩ := hy D hne hdir hz
    obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
    exact ⟨d, hd, sup_le (hxd₁.trans hd₁d) (hyd₂.trans hd₂d)⟩

/-- A finite supremum is way-below `z` if every summand is way-below `z`. -/
theorem wayBelow_finset_sup {ι : Type*} {s : Finset ι} {f : ι → L} {z : L}
    (h : ∀ i ∈ s, WayBelow (f i) z) : WayBelow (s.sup f) z := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using bot_wayBelow z
  | insert a s _ ih =>
    rw [Finset.sup_insert, wayBelow_sup_iff]
    exact ⟨h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

/-- The way-below set of any element is nonempty (it contains `⊥`). -/
theorem wayBelowSet_nonempty (y : L) : (wayBelowSet y).Nonempty :=
  ⟨⊥, bot_wayBelow y⟩

/-- The way-below set of any element is directed upwards. -/
theorem directedOn_wayBelowSet (y : L) : DirectedOn (· ≤ ·) (wayBelowSet y) := by
  intro a ha b hb
  exact ⟨a ⊔ b, wayBelow_sup_iff.mpr ⟨ha, hb⟩, le_sup_left, le_sup_right⟩

/-- An element is way-below itself if and only if it is compact (`IsCompactElement`). -/
theorem wayBelow_self_iff_isCompactElement (x : L) : WayBelow x x ↔ IsCompactElement x :=
  (isCompactElement_iff_le_of_directed_sSup_le x).symm

/-- For a compact element `k`, `k ≪ y` is equivalent to `k ≤ y`. -/
theorem wayBelow_iff_le_of_isCompactElement {k y : L} (hk : IsCompactElement k) :
    WayBelow k y ↔ k ≤ y :=
  ⟨WayBelow.le, fun hky => ((wayBelow_self_iff_isCompactElement k).mpr hk).trans_le hky⟩

end WayBelow

section ContinuousLattice

private theorem directedOn_image_of_monotone {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : Monotone f) {D : Set α} (hdir : DirectedOn (· ≤ ·) D) :
    DirectedOn (· ≤ ·) (f '' D) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
  exact ⟨f c, ⟨c, hc, rfl⟩, hf hac, hf hbc⟩

/-- A complete lattice `L` is continuous if every element is the supremum of the elements
way-below it (Gierz et al., Definition I-1.6). -/
def IsContinuousLattice (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x : L, sSup (wayBelowSet x) = x

/-- Every algebraic (`IsCompactlyGenerated`) complete lattice is a continuous lattice. -/
theorem isContinuousLattice_of_isCompactlyGenerated {L : Type*} [CompleteLattice L]
    [IsCompactlyGenerated L] : IsContinuousLattice L := by
  intro x
  apply le_antisymm
  · exact sSup_le fun w hw => hw.le
  · have hlub : IsLUB {k ≤ x | IsCompactElement k} x :=
      isLUB_setOfPred_le_and_isCompactElement x
    calc
      x = sSup {k ≤ x | IsCompactElement k} := hlub.sSup_eq.symm
      _ ≤ sSup (wayBelowSet x) := sSup_le_sSup fun k ⟨hkx, hk⟩ =>
        (wayBelow_iff_le_of_isCompactElement hk).mpr hkx

/-- The two-element lattice `Prop` is a continuous lattice. -/
theorem isContinuousLattice_prop : IsContinuousLattice Prop := by
  intro p
  apply le_antisymm
  · exact sSup_le fun w hw => hw.le
  · refine le_sSup ?_
    show WayBelow p p
    intro D hne _ hp
    obtain ⟨d, hd⟩ := hne
    by_cases hpd : p
    · have : ∃ d' ∈ D, d' := by
        have hs : sSup D := hp hpd
        simpa [sSup_eq_iSup] using hs
      obtain ⟨d', hd', hd't⟩ := this
      exact ⟨d', hd', fun _ => hd't⟩
    · exact ⟨d, hd, fun hp' => absurd hp' hpd⟩

/-- In a continuous lattice, `x ≤ y` iff every element way-below `x` lies below `y`. -/
theorem IsContinuousLattice.le_iff_forall_wayBelow {L : Type*} [CompleteLattice L]
    (hL : IsContinuousLattice L) {x y : L} :
    x ≤ y ↔ ∀ w : L, WayBelow w x → w ≤ y := by
  constructor
  · intro hxy w hwx
    exact hwx.le.trans hxy
  · intro h
    rw [← hL x]
    exact sSup_le h

/-- **Way-Below Interpolation Theorem** (Gierz et al., Theorem I-1.9):
in any continuous lattice, if `x ≪ z`, then there exists `y` with `x ≪ y` and `y ≪ z`. -/
theorem wayBelow_interpolation {L : Type*} [CompleteLattice L]
    (hL : IsContinuousLattice L) {x z : L} (hxz : WayBelow x z) :
    ∃ y : L, WayBelow x y ∧ WayBelow y z := by
  let I : Set L := {w | ∃ y : L, WayBelow w y ∧ WayBelow y z}
  have hIne : I.Nonempty := ⟨⊥, ⊥, bot_wayBelow ⊥, bot_wayBelow z⟩
  have hIdir : DirectedOn (· ≤ ·) I := by
    rintro w₁ ⟨y₁, hw₁, hy₁⟩ w₂ ⟨y₂, hw₂, hy₂⟩
    refine ⟨w₁ ⊔ w₂, ⟨y₁ ⊔ y₂, ?_, wayBelow_sup_iff.mpr ⟨hy₁, hy₂⟩⟩, le_sup_left, le_sup_right⟩
    exact wayBelow_sup_iff.mpr ⟨hw₁.trans_le le_sup_left, hw₂.trans_le le_sup_right⟩
  have hzI : z ≤ sSup I := by
    rw [← hL z]
    refine sSup_le fun y hy => ?_
    rw [← hL y]
    refine sSup_le fun w hw => le_sSup ⟨y, hw, hy⟩
  obtain ⟨w, ⟨y, hwy, hyz⟩, hxw⟩ := hxz I hIne hIdir hzI
  exact ⟨y, le_trans_wayBelow hxw hwy, hyz⟩

/-- **Meet-Continuity of Continuous Lattices** (Gierz et al., Proposition I-1.8 / Theorem I-2.3):
in a continuous lattice, binary infima distribute over arbitrary nonempty directed suprema. -/
theorem meetContinuous_of_isContinuousLattice {L : Type*} [CompleteLattice L]
    (hL : IsContinuousLattice L) (x : L) {D : Set L}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    x ⊓ sSup D = ⨆ d ∈ D, x ⊓ d := by
  apply le_antisymm
  · rw [← hL (x ⊓ sSup D)]
    refine sSup_le fun w hw => ?_
    have hwx : w ≤ x := hw.le.trans inf_le_left
    have hwD : WayBelow w (sSup D) := hw.trans_le inf_le_right
    obtain ⟨d, hd, hwd⟩ := hwD D hne hdir le_rfl
    exact le_iSup₂_of_le d hd (le_inf hwx hwd)
  · refine iSup₂_le fun d hd => inf_le_inf_left x (le_sSup hd)

/-- A Scott-continuous retraction sends elements way-below `s m` to elements way-below `m`. -/
theorem WayBelow.map_of_scottRetract {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    {r : L → M} {s : M → L} (hr : ScottContinuous r) (hs : ScottContinuous s)
    (hrs : ∀ m : M, r (s m) = m) {w : L} {m : M} (hw : WayBelow w (s m)) :
    WayBelow (r w) m := by
  intro D hne hdir hm
  have hsD_lub : IsLUB (s '' D) (s (sSup D)) := hs hne hdir (isLUB_sSup D)
  have hsm : s m ≤ sSup (s '' D) := by
    rw [hsD_lub.sSup_eq]
    exact hs.monotone hm
  obtain ⟨_, ⟨d, hd, rfl⟩, hwd⟩ :=
    hw (s '' D) (hne.image s) (directedOn_image_of_monotone hs.monotone hdir) hsm
  exact ⟨d, hd, (hr.monotone hwd).trans_eq (hrs d)⟩

/-- Continuous lattices are closed under Scott-continuous retracts. -/
theorem isContinuousLattice_of_scottRetract {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (hL : IsContinuousLattice L) {r : L → M} {s : M → L}
    (hr : ScottContinuous r) (hs : ScottContinuous s) (hrs : ∀ m : M, r (s m) = m) :
    IsContinuousLattice M := by
  intro m
  apply le_antisymm
  · exact sSup_le fun u hu => hu.le
  · have h_lub : IsLUB (wayBelowSet (s m)) (s m) := by
      have h0 := isLUB_sSup (wayBelowSet (s m))
      rwa [hL (s m)] at h0
    have hr_lub : IsLUB (r '' wayBelowSet (s m)) (r (s m)) :=
      hr (wayBelowSet_nonempty (s m)) (directedOn_wayBelowSet (s m)) h_lub
    calc
      m = r (s m) := (hrs m).symm
      _ = sSup (r '' wayBelowSet (s m)) := hr_lub.sSup_eq.symm
      _ ≤ sSup (wayBelowSet m) := sSup_le_sSup <| by
        rintro _ ⟨w, hw, rfl⟩
        exact hw.map_of_scottRetract hr hs hrs

/-- Single-coordinate update of `⊥` preserves the way-below relation into a Cartesian product. -/
theorem wayBelow_update_bot {ι : Type*} [DecidableEq ι] {L : ι → Type*}
    [∀ i, CompleteLattice (L i)] {i₀ : ι} {w : L i₀} {f : ∀ i, L i}
    (hw : WayBelow w (f i₀)) :
    WayBelow (Function.update (⊥ : ∀ i, L i) i₀ w) f := by
  intro D hne hdir hf
  let proj : (∀ i, L i) → L i₀ := fun h => h i₀
  have hproj_mono : Monotone proj := fun a b hab => hab i₀
  have hD'_eq : sSup (proj '' D) = (sSup D) i₀ := by
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨h, hh, rfl⟩
      exact (le_sSup hh : h ≤ sSup D) i₀
    · have hle : sSup D ≤ Function.update (sSup D) i₀ (sSup (proj '' D)) := by
        refine sSup_le fun h hh j => ?_
        by_cases hj : j = i₀
        · subst hj
          simpa using (le_sSup ⟨h, hh, rfl⟩ : proj h ≤ sSup (proj '' D))
        · simpa [Function.update_of_ne hj] using (le_sSup hh : h ≤ sSup D) j
      simpa using hle i₀
  have hf₀ : f i₀ ≤ sSup (proj '' D) := by
    rw [hD'_eq]
    exact hf i₀
  obtain ⟨_, ⟨h, hhD, rfl⟩, hwh⟩ :=
    hw (proj '' D) (hne.image proj) (directedOn_image_of_monotone hproj_mono hdir) hf₀
  refine ⟨h, hhD, fun j => ?_⟩
  by_cases hj : j = i₀
  · subst hj
    simpa [Function.update_self] using hwh
  · simp [Function.update_of_ne hj]

/-- Characterization of the way-below relation in an arbitrary Cartesian product of complete
lattices (Gierz et al., Proposition I-1.12): `g ≪ f` iff `g i ≪ f i` in every coordinate and
`{i | g i ≠ ⊥}` is finite. -/
theorem wayBelow_pi_iff {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
    {g f : ∀ i, L i} :
    WayBelow g f ↔ (∀ i, WayBelow (g i) (f i)) ∧ {i : ι | g i ≠ ⊥}.Finite := by
  classical
  constructor
  · intro hgf
    refine ⟨fun i D hne hdir hfi => ?_, ?_⟩
    · let emb : L i → ∀ j, L j := fun a => Function.update f i a
      have hemb_mono : Monotone emb := by
        intro a b hab j
        by_cases hj : j = i
        · subst hj; simpa [emb] using hab
        · simp [emb, hj]
      have hf_le : f ≤ sSup (emb '' D) := by
        intro j
        by_cases hj : j = i
        · subst hj
          refine hfi.trans (sSup_le fun d hd => ?_)
          have hle : emb d ≤ sSup (emb '' D) := le_sSup ⟨d, hd, rfl⟩
          simpa [emb] using hle j
        · obtain ⟨d, hd⟩ := hne
          have hle : emb d ≤ sSup (emb '' D) := le_sSup ⟨d, hd, rfl⟩
          simpa [emb, hj] using hle j
      obtain ⟨_, ⟨d, hd, rfl⟩, hgd⟩ :=
        hgf (emb '' D) (hne.image emb) (directedOn_image_of_monotone hemb_mono hdir) hf_le
      refine ⟨d, hd, ?_⟩
      simpa [emb] using hgd i
    · let cut : Finset ι → ∀ i, L i := fun F i => if i ∈ F then f i else ⊥
      let D : Set (∀ i, L i) := Set.range cut
      have hDne : D.Nonempty := ⟨cut ∅, ∅, rfl⟩
      have hDdir : DirectedOn (· ≤ ·) D := by
        rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
        refine ⟨cut (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩, ?_, ?_⟩
        · intro i
          by_cases hi : i ∈ F₁ <;> simp [cut, hi]
        · intro i
          by_cases hi : i ∈ F₂ <;> simp [cut, hi]
      have hf_le : f ≤ sSup D := by
        intro i
        have hle : cut {i} ≤ sSup D := le_sSup ⟨{i}, rfl⟩
        simpa [cut] using hle i
      obtain ⟨_, ⟨F, rfl⟩, hgF⟩ := hgf D hDne hDdir hf_le
      refine F.finite_toSet.subset fun i hi => ?_
      by_contra hiF
      rw [Finset.mem_coe] at hiF
      have hle : g i ≤ cut F i := hgF i
      simp only [cut, hiF, ↓reduceIte, le_bot_iff] at hle
      exact hi hle
  · rintro ⟨hcoord, hfin⟩
    have hg_eq : g = hfin.toFinset.sup (fun i => Function.update (⊥ : ∀ j, L j) i (g i)) := by
      ext j
      rw [Finset.sup_apply]
      apply le_antisymm
      · by_cases hj : g j = ⊥
        · simp [hj]
        · have hjF : j ∈ hfin.toFinset := hfin.mem_toFinset.mpr hj
          refine le_trans ?_
            (Finset.le_sup (f := fun i => Function.update (⊥ : ∀ k, L k) i (g i) j) hjF)
          simp
      · refine Finset.sup_le fun i _ => ?_
        by_cases hij : j = i
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    rw [hg_eq]
    exact wayBelow_finset_sup fun i _ => wayBelow_update_bot (hcoord i)

/-- Arbitrary Cartesian products of continuous lattices are continuous lattices. -/
theorem isContinuousLattice_pi {ι : Type*} {L : ι → Type*} [∀ i, CompleteLattice (L i)]
    (hL : ∀ i, IsContinuousLattice (L i)) :
    IsContinuousLattice (∀ i, L i) := by
  classical
  intro f
  apply le_antisymm
  · exact sSup_le fun g hg => hg.le
  · intro i
    rw [← hL i (f i)]
    refine sSup_le fun w hw => ?_
    have hmem : Function.update (⊥ : ∀ j, L j) i w ∈ wayBelowSet f :=
      wayBelow_update_bot hw
    have hle : Function.update (⊥ : ∀ j, L j) i w ≤ sSup (wayBelowSet f) := le_sSup hmem
    simpa using hle i

end ContinuousLattice

end TruthMines.Core.Order.ContinuousDomains
