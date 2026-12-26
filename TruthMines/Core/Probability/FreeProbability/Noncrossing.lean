/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Defs

/-! # Noncrossing partitions on a finite linear order -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

def IsNoncrossing (P : Finpartition s) : Prop :=
  ∀ ⦃a b c d : α⦄, a∈s → b∈s → c∈s → d∈s →
    a<b → b<c → c<d → P.part a=P.part c → P.part b=P.part d → P.part a=P.part b

theorem nc_interval_const (P : Finpartition s) (hP : IsNoncrossing P)
    {a b x y : α} (ha : a∈s) (hb : b∈s) (hx : x∈s) (hy : y∈s)
    (_hab : a<b) (hAB : P.part a=P.part b) (hXY : P.part x=P.part y)
    (hneq : P.part a≠P.part x) (hxi : a<x ∧ x<b) : a<y ∧ y<b := by
  have hay : a≠y := by intro h; apply hneq; rw [h,← hXY]
  have hby : b≠y := by intro h; apply hneq; rw [hAB,h,← hXY]
  constructor
  · by_contra h
    have hya : y<a := lt_of_le_of_ne (le_of_not_gt h) hay.symm
    have he := hP hy ha hx hb hya hxi.1 hxi.2 (hXY.symm) hAB
    exact hneq (he.symm.trans hXY.symm)
  · by_contra h
    have hby' : b<y := lt_of_le_of_ne (le_of_not_gt h) hby
    exact hneq (hP ha hx hb hy hxi.1 hxi.2 hby' hAB hXY)

private def intervalHull (s p : Finset α) : Finset α :=
  s.filter (fun x => ∃ a∈p, ∃ b∈p, a≤x ∧ x≤b)

theorem intervalPart_exists (P : Finpartition s) (hP : IsNoncrossing P) (hs : s.Nonempty) :
    ∃ p∈P.parts, ∀ ⦃a b x : α⦄, a∈p → b∈p → x∈s → a≤x → x≤b → x∈p := by
  classical
  have hparts : P.parts.Nonempty := by
    obtain ⟨x,hx⟩ := hs
    obtain ⟨p,hp,_⟩ := P.exists_mem hx
    exact ⟨p,hp⟩
  obtain ⟨p,hp,hmin⟩ := P.parts.exists_min_image (fun p => (intervalHull s p).card) hparts
  refine ⟨p,hp,?_⟩
  intro a b x ha hb hx hax hxb
  by_contra hxp
  have hax' : a<x := lt_of_le_of_ne hax (fun h => hxp (h ▸ ha))
  have hxb' : x<b := lt_of_le_of_ne hxb (fun h => hxp (h.symm ▸ hb))
  let q := P.part x
  have hq : q∈P.parts := P.part_mem.mpr hx
  have haS := P.subset hp ha
  have hbS := P.subset hp hb
  have hab : P.part a=P.part b := (P.part_eq_of_mem hp ha).trans (P.part_eq_of_mem hp hb).symm
  have hneq : P.part a≠P.part x := by
    intro he
    apply hxp
    have hp' := P.part_eq_of_mem hp ha
    rw [← hp',he]
    exact P.mem_part hx
  have hqinside (y : α) (hy : y∈q) : a<y ∧ y<b := by
    have hyS := P.subset hq hy
    have hxy : P.part x=P.part y := (P.part_eq_of_mem hq hy).symm
    exact nc_interval_const P hP haS hbS hx hyS (hax'.trans hxb') hab hxy hneq ⟨hax',hxb'⟩
  have hsub : intervalHull s q ⊆ intervalHull s p := by
    intro y hy
    obtain ⟨hyS,u,hu,v,hv,huy,hyv⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyS,a,ha,b,hb,(hqinside u hu).1.le.trans huy,hyv.trans (hqinside v hv).2.le⟩
  have haHull : a∈intervalHull s p := mem_filter.mpr ⟨haS,a,ha,a,ha,le_rfl,le_rfl⟩
  have haNot : a∉intervalHull s q := by
    intro hh
    obtain ⟨_,u,hu,v,hv,hua,hav⟩ := mem_filter.mp hh
    exact (not_lt_of_ge hua) (hqinside u hu).1
  have hstrict : intervalHull s q ⊂ intervalHull s p := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun h => haNot (h.symm ▸ haHull)⟩
  exact (not_lt_of_ge (hmin q hq)) (card_lt_card hstrict)

abbrev NCPartition (s : Finset α) := {P : Finpartition s // IsNoncrossing P}

noncomputable instance ncFintype (s : Finset α) : Fintype (NCPartition s) :=
  Fintype.ofFinite _

theorem nc_top (s : Finset α) : IsNoncrossing (⊤ : Finpartition s) := by
  intro a b c d ha hb _ _ _ _ _ _ _
  exact Finpartition.parts_top_subsingleton s
    ((⊤ : Finpartition s).part_mem.mpr ha) ((⊤ : Finpartition s).part_mem.mpr hb)

theorem nc_bot (s : Finset α) : IsNoncrossing (⊥ : Finpartition s) := by
  intro a b c d ha _ hc _ hab hbc _ hac _
  have hsing (x : α) (hx : x∈s) : (⊥ : Finpartition s).part x={x} :=
    (⊥ : Finpartition s).part_eq_of_mem (Finpartition.mem_bot_iff.mpr ⟨x,hx,rfl⟩) (mem_singleton_self x)
  rw [hsing a ha,hsing c hc] at hac
  exact False.elim ((hab.trans hbc).ne (Finset.singleton_injective hac))

instance ncOrderTop (s : Finset α) : OrderTop (NCPartition s) where
  top := ⟨⊤,nc_top s⟩
  le_top P := show P.val≤⊤ from le_top
instance ncOrderBot (s : Finset α) : OrderBot (NCPartition s) where
  bot := ⟨⊥,nc_bot s⟩
  bot_le P := show ⊥≤P.val from bot_le
noncomputable instance ncDecidableLE (s : Finset α) : DecidableLE (NCPartition s) :=
  Classical.decRel _
noncomputable instance ncDecidableLT (s : Finset α) : DecidableLT (NCPartition s) :=
  Classical.decRel _
noncomputable instance ncLocallyFiniteOrder (s : Finset α) : LocallyFiniteOrder (NCPartition s) :=
  Fintype.toLocallyFiniteOrder

theorem nc_blocks_iff (P : Finpartition s) :
    IsNoncrossing P ↔ ∀ ⦃B C : Finset α⦄, B∈P.parts → C∈P.parts →
      ∀ ⦃a b c d : α⦄, a∈B → c∈B → b∈C → d∈C → a<b → b<c → c<d → B=C := by
  constructor
  · intro h B C hB hC a b c d ha hc hb hd h₁ h₂ h₃
    have ea := P.part_eq_of_mem hB ha
    have ec := P.part_eq_of_mem hB hc
    have eb := P.part_eq_of_mem hC hb
    have ed := P.part_eq_of_mem hC hd
    exact ea.symm.trans ((h (P.subset hB ha) (P.subset hC hb) (P.subset hB hc)
      (P.subset hC hd) h₁ h₂ h₃ (ea.trans ec.symm) (eb.trans ed.symm)).trans eb)
  · intro h a b c d ha hb hc hd h₁ h₂ h₃ hac hbd
    exact h (P.part_mem.mpr ha) (P.part_mem.mpr hb) (P.mem_part ha)
      (hac ▸ P.mem_part hc) (P.mem_part hb) (hbd ▸ P.mem_part hd) h₁ h₂ h₃

end TruthMines.Core.Probability.FreeProbability
