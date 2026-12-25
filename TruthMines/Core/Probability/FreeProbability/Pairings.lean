/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Relabel
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

/-! # Noncrossing pair partitions

The smallest element and its partner decompose a noncrossing pairing
into independent inner and outer interval pairings. This is the actual
Catalan recurrence on noncrossing pair partitions.
-/

@[expose] public section
set_option autoImplicit false
open Finset
open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}

abbrev NCPairing (s : Finset α) := {P : NCPartition s // ∀ B∈P.val.parts,B.card=2}

instance (s : Finset α) : Fintype (NCPairing s) := Fintype.ofFinite _

theorem even_card_of_pairing (P : NCPairing s) : Even s.card := by
  have h := P.val.val.sum_card_parts
  have hh : (∑ i∈P.val.val.parts,i.card)=∑ _∈P.val.val.parts,(2:ℕ) := Finset.sum_congr rfl (fun i hi=>P.property i hi)
  rw [hh] at h
  refine ⟨P.val.val.parts.card,?_⟩
  rw [← h,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_two]

private theorem pair_part_eq (P : NCPairing s) {a b : α} (ha : a∈s)
    (hb : b∈P.val.val.part a) (hne : a≠b) :
    P.val.val.part a={a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact insert_subset_iff.mpr ⟨P.val.val.mem_part ha,singleton_subset_iff.mpr hb⟩
  · rw [P.property _ (P.val.val.part_mem.mpr ha)]
    simp [hne]

theorem partner_exists (P : NCPairing s) {a : α} (ha : a∈s) :
    ∃! b : α,b∈s ∧ a≠b ∧ P.val.val.part a={a,b} := by
  have hcard := P.property _ (P.val.val.part_mem.mpr ha)
  have ham := P.val.val.mem_part ha
  have he : ((P.val.val.part a).erase a).card=1 := by
    rw [card_erase_of_mem ham,hcard]
  obtain ⟨b,hb⟩ := card_eq_one.mp he
  have hbm : b∈(P.val.val.part a).erase a := by rw [hb]; simp
  obtain ⟨hne,hbp⟩ := mem_erase.mp hbm
  have hbs := P.val.val.subset (P.val.val.part_mem.mpr ha) hbp
  refine ⟨b,⟨hbs,hne.symm,pair_part_eq P ha hbp hne.symm⟩,?_⟩
  intro c hc
  have hcm : c∈(P.val.val.part a).erase a := by rw [hc.2.2]; simp [hc.2.1.symm]
  rwa [hb,mem_singleton] at hcm

def inner (s : Finset α) (a b : α) : Finset α := s.filter (fun x=>a<x ∧ x<b)
def outer (s : Finset α) (b : α) : Finset α := s.filter (fun x=>b<x)

private theorem inner_sub (a b : α) : inner s a b⊆s := filter_subset _ _
private theorem outer_sub (b : α) : outer s b⊆s := filter_subset _ _

private theorem split_block (P : NCPairing s) {a b : α} (ha : a∈s) (hb : b∈s)
    (hmin : ∀ x∈s,a≤x) (hab : a<b) (hpair : P.val.val.part a={a,b})
    (B : Finset α) (hB : B∈P.val.val.parts) (hne : B≠{a,b}) :
    B⊆inner s a b ∨ B⊆outer s b := by
  obtain ⟨x,hx⟩ := P.val.val.nonempty_of_mem_parts hB
  have hxS := P.val.val.subset hB hx
  have hp : P.val.val.part x=B := P.val.val.part_eq_of_mem hB hx
  have hneq : P.val.val.part a≠P.val.val.part x := by rw [hpair,hp]; exact Ne.symm hne
  have hAB : P.val.val.part a=P.val.val.part b := by
    rw [hpair]
    symm
    exact P.val.val.part_eq_of_mem (hpair ▸ P.val.val.part_mem.mpr ha) (by simp)
  have hnot (y : α) (hy : y∈B) : y≠a ∧ y≠b := by
    constructor <;> intro e
    · apply hne
      exact (P.val.val.part_eq_of_mem hB (e ▸ hy)).symm.trans hpair
    · apply hne
      exact (P.val.val.part_eq_of_mem hB (e ▸ hy)).symm.trans (hAB.symm.trans hpair)
  have hax : a<x := lt_of_le_of_ne (hmin x hxS) (hnot x hx).1.symm
  by_cases hxb : x<b
  · left
    intro y hy
    have hyS := P.val.val.subset hB hy
    have hxy : P.val.val.part x=P.val.val.part y := hp.trans (P.val.val.part_eq_of_mem hB hy).symm
    exact mem_filter.mpr ⟨hyS,nc_interval_const P.val.val P.val.property ha hb hxS hyS hab hAB hxy hneq ⟨hax,hxb⟩⟩
  · right
    intro y hy
    have hyS := P.val.val.subset hB hy
    refine mem_filter.mpr ⟨hyS,?_⟩
    by_contra h
    have hyb : y<b := lt_of_le_of_ne (le_of_not_gt h) (hnot y hy).2
    have hay : a<y := lt_of_le_of_ne (hmin y hyS) (hnot y hy).1.symm
    have hyx : P.val.val.part y=P.val.val.part x := (P.val.val.part_eq_of_mem hB hy).trans hp.symm
    exact hxb (nc_interval_const P.val.val P.val.property ha hb hyS hxS hab hAB hyx
      (by rw [P.val.val.part_eq_of_mem hB hy,← hp];exact hneq) ⟨hay,hyb⟩).2

private theorem restrict_parts_closed (P : Finpartition s) {t : Finset α} (ht : t⊆s)
    (h : ∀ B∈P.parts, (B∩t).Nonempty→B⊆t) :
    (P.restrict ht).parts=P.parts.filter (fun B=>B⊆t) := by
  ext B
  rw [Finpartition.parts_restrict,mem_erase,mem_image,mem_filter]
  constructor
  · rintro ⟨hne,C,hC,rfl⟩
    have hc := h C hC (nonempty_iff_ne_empty.mpr hne)
    change C∩t∈P.parts ∧ C∩t⊆t
    rw [inter_eq_left.mpr hc]
    exact ⟨hC,hc⟩
  · rintro ⟨hB,hBt⟩
    exact ⟨P.ne_empty hB,B,hB,inter_eq_left.mpr hBt⟩

private def closed_restriction (P : NCPairing s) {t : Finset α} (ht : t⊆s)
    (h : ∀ B∈P.val.val.parts, (B∩t).Nonempty→B⊆t) : NCPairing t := by
  let Q := P.val.val.restrict ht
  have hparts : Q.parts=P.val.val.parts.filter (fun B=>B⊆t) := restrict_parts_closed P.val.val ht h
  have hp (x : α) (hx : x∈t) : Q.part x=P.val.val.part x := by
    have hq := Q.part_mem.mpr hx
    rw [hparts] at hq
    exact (P.val.val.part_eq_of_mem (mem_filter.mp hq).1 (Q.mem_part hx)).symm
  refine ⟨⟨Q,?_⟩,?_⟩
  · intro a b c d ha hb hc hd hab hbc hcd hAC hBD
    simp_rw [hp _ ha,hp _ hb,hp _ hc,hp _ hd] at hAC hBD ⊢
    exact P.val.property (ht ha) (ht hb) (ht hc) (ht hd) hab hbc hcd hAC hBD
  · intro B hB
    rw [hparts] at hB
    exact P.property B (mem_filter.mp hB).1

private theorem inner_closed (P : NCPairing s) {a b : α} (ha : a∈s) (hb : b∈s)
    (hmin : ∀ x∈s,a≤x) (hab : a<b) (hpair : P.val.val.part a={a,b}) :
    ∀ B∈P.val.val.parts,(B∩inner s a b).Nonempty→B⊆inner s a b := by
  intro B hB h
  obtain ⟨x,hx⟩ := h
  obtain ⟨hxB,hxt⟩ := mem_inter.mp hx
  have hh := (mem_filter.mp hxt).2
  have hne : B≠{a,b} := by
    intro e
    rw [e,mem_insert,mem_singleton] at hxB
    rcases hxB with rfl|rfl
    · exact lt_irrefl _ hh.1
    · exact lt_irrefl _ hh.2
  rcases split_block P ha hb hmin hab hpair B hB hne with hL|hR
  · exact hL
  · exact False.elim (lt_asymm hh.2 (mem_filter.mp (hR hxB)).2)

private theorem outer_closed (P : NCPairing s) {a b : α} (ha : a∈s) (hb : b∈s)
    (hmin : ∀ x∈s,a≤x) (hab : a<b) (hpair : P.val.val.part a={a,b}) :
    ∀ B∈P.val.val.parts,(B∩outer s b).Nonempty→B⊆outer s b := by
  intro B hB h
  obtain ⟨x,hx⟩ := h
  obtain ⟨hxB,hxt⟩ := mem_inter.mp hx
  have hh := (mem_filter.mp hxt).2
  have hne : B≠{a,b} := by
    intro e
    rw [e,mem_insert,mem_singleton] at hxB
    rcases hxB with rfl|rfl
    · exact lt_asymm hab hh
    · exact lt_irrefl _ hh
  rcases split_block P ha hb hmin hab hpair B hB hne with hL|hR
  · exact False.elim (lt_asymm hh (mem_filter.mp (hL hxB)).2.2)
  · exact hR


theorem pair_region {a b x : α} (hmin : ∀ x∈s,a≤x) (hx : x∈s) :
    x∈({a,b} : Finset α) ∨ x∈inner s a b ∨ x∈outer s b := by
  by_cases hxa : x=a
  · exact Or.inl (by simp [hxa])
  by_cases hxb : x=b
  · exact Or.inl (by simp [hxb])
  have hax := lt_of_le_of_ne (hmin x hx) (Ne.symm hxa)
  rcases lt_trichotomy x b with hlt|heq|hgt
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hx,hax,hlt⟩))
  · exact False.elim (hxb heq)
  · exact Or.inr (Or.inr (mem_filter.mpr ⟨hx,hgt⟩))

private theorem pair_not_inner {a b x : α} (hx : x∈({a,b}:Finset α)) :
    x∉inner s a b := by
  intro hi
  have h := (mem_filter.mp hi).2
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

private theorem pair_not_outer {a b x : α} (hab : a<b) (hx : x∈({a,b}:Finset α)) :
    x∉outer s b := by
  intro hi
  have h := (mem_filter.mp hi).2
  rw [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact lt_asymm hab h
  · exact lt_irrefl _ h

private theorem inner_not_outer {a b x : α} (hx : x∈inner s a b) :
    x∉outer s b := by
  intro hy
  exact lt_asymm (mem_filter.mp hx).2.2 (mem_filter.mp hy).2

def joinedParts {a b : α} (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    Finset (Finset α) := insert {a,b} (L.val.val.parts∪R.val.val.parts)

def joinPartition {a b : α} (ha : a∈s) (hb : b∈s)
    (hmin : ∀ x∈s,a≤x) (hab : a<b) (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    Finpartition s :=
  Finpartition.ofExistsUnique (joinedParts L R)
    (by
      intro B hB
      rcases mem_insert.mp hB with rfl|hB
      · exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
      rcases mem_union.mp hB with hB|hB
      · exact (L.val.val.subset hB).trans (inner_sub _ _)
      · exact (R.val.val.subset hB).trans (outer_sub _))
    (by
      intro x hx
      rcases pair_region hmin hx (a:=a) (b:=b) with hp|hL|hR
      · refine ⟨{a,b},⟨mem_insert_self _ _,hp⟩,?_⟩
        intro B hB
        rcases mem_insert.mp hB.1 with he|hB'
        · exact he
        rcases mem_union.mp hB' with hBL|hBR
        · exact False.elim (pair_not_inner hp (L.val.val.subset hBL hB.2))
        · exact False.elim (pair_not_outer hab hp (R.val.val.subset hBR hB.2))
      · refine ⟨L.val.val.part x,⟨mem_insert_of_mem (mem_union_left _ (L.val.val.part_mem.mpr hL)),L.val.val.mem_part hL⟩,?_⟩
        intro B hB
        rcases mem_insert.mp hB.1 with he|hB'
        · exact False.elim (pair_not_inner (he ▸ hB.2) hL)
        rcases mem_union.mp hB' with hBL|hBR
        · exact (L.val.val.part_eq_of_mem hBL hB.2).symm
        · exact False.elim (inner_not_outer hL (R.val.val.subset hBR hB.2))
      · refine ⟨R.val.val.part x,⟨mem_insert_of_mem (mem_union_right _ (R.val.val.part_mem.mpr hR)),R.val.val.mem_part hR⟩,?_⟩
        intro B hB
        rcases mem_insert.mp hB.1 with he|hB'
        · exact False.elim (pair_not_outer hab (he ▸ hB.2) hR)
        rcases mem_union.mp hB' with hBL|hBR
        · exact False.elim (inner_not_outer (L.val.val.subset hBL hB.2) hR)
        · exact (R.val.val.part_eq_of_mem hBR hB.2).symm)
    (by
      intro hB
      rcases mem_insert.mp hB with he|hB'
      · have he' : a∈({a,b}:Finset α) := by simp
        rw [← he] at he'
        simpa using he'
      rcases mem_union.mp hB' with hBL|hBR
      · exact L.val.val.ne_empty hBL rfl
      · exact R.val.val.ne_empty hBR rfl)

def joinPairing {a b : α} (ha : a∈s) (hb : b∈s)
    (hmin : ∀ x∈s,a≤x) (hab : a<b) (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    NCPairing s := by
  let Q := joinPartition ha hb hmin hab L R
  have hp (x : α) (hx : x∈({a,b}:Finset α)) : Q.part x={a,b} :=
    Q.part_eq_of_mem (mem_insert_self _ _) hx
  have hL (x : α) (hx : x∈inner s a b) : Q.part x=L.val.val.part x :=
    Q.part_eq_of_mem (mem_insert_of_mem (mem_union_left _ (L.val.val.part_mem.mpr hx))) (L.val.val.mem_part hx)
  have hR (x : α) (hx : x∈outer s b) : Q.part x=R.val.val.part x :=
    Q.part_eq_of_mem (mem_insert_of_mem (mem_union_right _ (R.val.val.part_mem.mpr hx))) (R.val.val.mem_part hx)
  refine ⟨⟨Q,?_⟩,?_⟩
  · intro u v w z hu hv hw hz huv hvw hwz huw hvz
    have hwpart : w∈Q.part u := by rw [huw]; exact Q.mem_part hw
    have hzpart : z∈Q.part v := by rw [hvz]; exact Q.mem_part hz
    rcases pair_region hmin hu (a:=a) (b:=b) with hup|huL|huR
    · rw [hp _ hup] at hwpart
      have hu_a : u=a := by
        rw [mem_insert,mem_singleton] at hup hwpart
        rcases hup with rfl|rfl
        · rfl
        · rcases hwpart with he|he
          · exact False.elim (lt_asymm hab (he ▸ huv.trans hvw))
          · exact False.elim (lt_irrefl _ (he ▸ huv.trans hvw))
      have hw_b : w=b := by
        rw [mem_insert,mem_singleton] at hwpart
        rcases hwpart with he|he
        · exact False.elim (lt_irrefl _ (hu_a ▸ he ▸ huv.trans hvw))
        · exact he
      have hvL : v∈inner s a b := mem_filter.mpr ⟨hv,hu_a ▸ huv,hw_b ▸ hvw⟩
      rw [hL _ hvL] at hzpart
      have hzL := L.val.val.subset (L.val.val.part_mem.mpr hvL) hzpart
      exact False.elim (lt_asymm (mem_filter.mp hzL).2.2 (hw_b ▸ hwz))
    · rw [hL _ huL] at hwpart
      have hwL := L.val.val.subset (L.val.val.part_mem.mpr huL) hwpart
      have hvL : v∈inner s a b := mem_filter.mpr ⟨hv,(mem_filter.mp huL).2.1.trans huv,hvw.trans (mem_filter.mp hwL).2.2⟩
      rw [hL _ hvL] at hzpart
      have hzL := L.val.val.subset (L.val.val.part_mem.mpr hvL) hzpart
      rw [hL _ huL,hL _ hwL] at huw
      rw [hL _ hvL,hL _ hzL] at hvz
      rw [hL _ huL,hL _ hvL]
      exact L.val.property huL hvL hwL hzL huv hvw hwz huw hvz
    · rw [hR _ huR] at hwpart
      have hwR := R.val.val.subset (R.val.val.part_mem.mpr huR) hwpart
      have hvR : v∈outer s b := mem_filter.mpr ⟨hv,(mem_filter.mp huR).2.trans huv⟩
      rw [hR _ hvR] at hzpart
      have hzR := R.val.val.subset (R.val.val.part_mem.mpr hvR) hzpart
      rw [hR _ huR,hR _ hwR] at huw
      rw [hR _ hvR,hR _ hzR] at hvz
      rw [hR _ huR,hR _ hvR]
      exact R.val.property huR hvR hwR hzR huv hvw hwz huw hvz
  · intro B hB
    rcases mem_insert.mp hB with rfl|hB
    · simp [hab.ne]
    rcases mem_union.mp hB with hBL|hBR
    · exact L.property B hBL
    · exact R.property B hBR


private theorem joinedParts_inner {a b : α} (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    (joinedParts L R).filter (fun B=>B⊆inner s a b)=L.val.val.parts := by
  ext B
  rw [mem_filter]
  constructor
  · rintro ⟨hB,hsub⟩
    rcases mem_insert.mp hB with he|hB'
    · subst B
      exact False.elim (pair_not_inner (by simp : a∈({a,b}:Finset α)) (hsub (by simp)))
    rcases mem_union.mp hB' with hL|hR
    · exact hL
    · obtain ⟨x,hx⟩ := R.val.val.nonempty_of_mem_parts hR
      exact False.elim (inner_not_outer (hsub hx) (R.val.val.subset hR hx))
  · intro hB
    exact ⟨mem_insert_of_mem (mem_union_left _ hB),L.val.val.subset hB⟩

private theorem joinedParts_outer {a b : α} (hab : a<b) (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    (joinedParts L R).filter (fun B=>B⊆outer s b)=R.val.val.parts := by
  ext B
  rw [mem_filter]
  constructor
  · rintro ⟨hB,hsub⟩
    rcases mem_insert.mp hB with he|hB'
    · subst B
      exact False.elim (pair_not_outer hab (by simp : a∈({a,b}:Finset α)) (hsub (by simp)))
    rcases mem_union.mp hB' with hL|hR
    · obtain ⟨x,hx⟩ := L.val.val.nonempty_of_mem_parts hL
      exact False.elim (inner_not_outer (L.val.val.subset hL hx) (hsub hx))
    · exact hR
  · intro hB
    exact ⟨mem_insert_of_mem (mem_union_right _ hB),R.val.val.subset hB⟩

abbrev PairChoice (s : Finset α) (a : α) :=
  Σ b : {b : α // b∈s ∧ a<b}, NCPairing (inner s a b.val) × NCPairing (outer s b.val)

def joinChoice {a : α} (ha : a∈s) (hmin : ∀ x∈s,a≤x) (c : PairChoice s a) : NCPairing s :=
  joinPairing ha c.1.property.1 hmin c.1.property.2 c.2.1 c.2.2

theorem joinChoice_bijective {a : α} (ha : a∈s) (hmin : ∀ x∈s,a≤x) :
    Function.Bijective (joinChoice ha hmin) := by
  constructor
  · rintro ⟨b,L,R⟩ ⟨c,L',R'⟩ h
    have hbp : (joinChoice ha hmin ⟨b,L,R⟩).val.val.part a={a,b.val} := by
      apply Finpartition.part_eq_of_mem
      · exact mem_insert_self _ _
      · simp
    have hcp : (joinChoice ha hmin ⟨c,L',R'⟩).val.val.part a={a,c.val} := by
      apply Finpartition.part_eq_of_mem
      · exact mem_insert_self _ _
      · simp
    have he : ({a,b.val}:Finset α)={a,c.val} := hbp.symm.trans ((congrArg (fun P : NCPairing s=>P.val.val.part a) h).trans hcp)
    have hc : b=c := by
      apply Subtype.ext
      have hm : b.val∈({a,c.val}:Finset α) := he ▸ (by simp)
      rcases mem_insert.mp hm with e|e
      · exact False.elim (b.property.2.ne e.symm)
      · exact mem_singleton.mp e
    subst c
    have hp : joinedParts L R=joinedParts L' R' := congrArg (fun P : NCPairing s=>P.val.val.parts) h
    have hl : L=L' := by
      apply Subtype.ext
      apply Subtype.ext
      apply Finpartition.ext
      rw [← joinedParts_inner L R,hp,joinedParts_inner]
    have hr : R=R' := by
      apply Subtype.ext
      apply Subtype.ext
      apply Finpartition.ext
      rw [← joinedParts_outer b.property.2 L R,hp,joinedParts_outer b.property.2]
    subst L'; subst R'; rfl
  · intro P
    obtain ⟨b,hb,_⟩ := partner_exists P ha
    obtain ⟨hbs,hne,hpair⟩ := hb
    have hab : a<b := lt_of_le_of_ne (hmin b hbs) hne
    let L := closed_restriction P (inner_sub a b) (inner_closed P ha hbs hmin hab hpair)
    let R := closed_restriction P (outer_sub b) (outer_closed P ha hbs hmin hab hpair)
    refine ⟨⟨⟨b,hbs,hab⟩,L,R⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Finpartition.ext
    change joinedParts L R=P.val.val.parts
    have hL : L.val.val.parts=P.val.val.parts.filter (fun B=>B⊆inner s a b) :=
      restrict_parts_closed P.val.val (inner_sub a b) (inner_closed P ha hbs hmin hab hpair)
    have hR : R.val.val.parts=P.val.val.parts.filter (fun B=>B⊆outer s b) :=
      restrict_parts_closed P.val.val (outer_sub b) (outer_closed P ha hbs hmin hab hpair)
    ext B
    change B∈insert {a,b} (L.val.val.parts∪R.val.val.parts) ↔ _
    rw [hL,hR,mem_insert,mem_union,mem_filter,mem_filter]
    constructor
    · rintro (rfl|h|h)
      · rw [← hpair]
        exact P.val.val.part_mem.mpr ha
      · exact h.1
      · exact h.1
    · intro hB
      by_cases he : B={a,b}
      · exact Or.inl he
      · rcases split_block P ha hbs hmin hab hpair B hB he with hL'|hR'
        · exact Or.inr (Or.inl ⟨hB,hL'⟩)
        · exact Or.inr (Or.inr ⟨hB,hR'⟩)

def pairingDecomposition {a : α} (ha : a∈s) (hmin : ∀ x∈s,a≤x) :
    PairChoice s a ≃ NCPairing s := Equiv.ofBijective _ (joinChoice_bijective ha hmin)


section Enumeration

variable {β : Type*} [LinearOrder β]

/-- Ordered relabeling preserves the exact two-point block condition. -/
def mapPairingEquiv (e : α ↪o β) : NCPairing s ≃ NCPairing (s.map e.toEmbedding) :=
  (mapNCEquiv e).subtypeEquiv (by
    intro P
    change (∀ B∈P.val.parts,B.card=2) ↔ ∀ B∈(mapNC e P).val.parts,B.card=2
    change (∀ B∈P.val.parts,B.card=2) ↔ ∀ B∈(mapPartition e P.val).parts,B.card=2
    rw [mapPartition_parts]
    constructor
    · intro h B hB
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
      rw [card_map,h C hC]
    · intro h B hB
      have hm : B.map e.toEmbedding∈P.val.parts.image (Finset.map e.toEmbedding) :=
        mem_image.mpr ⟨B,hB,rfl⟩
      simpa using h _ hm)

theorem pairing_card_eq_initial (s : Finset α) :
    Fintype.card (NCPairing s)=Fintype.card (NCPairing (univ : Finset (Fin s.card))) := by
  have h := Fintype.card_congr (mapPairingEquiv (s:=univ) (s.orderEmbOfFin rfl))
  rw [Finset.map_orderEmbOfFin_univ] at h
  exact h.symm

theorem pairing_card_congr {s : Finset α} {t : Finset β} (h : s.card=t.card) :
    Fintype.card (NCPairing s)=Fintype.card (NCPairing t) := by
  calc
    _ = Fintype.card (NCPairing (univ : Finset (Fin s.card))) := pairing_card_eq_initial s
    _ = Fintype.card (NCPairing (univ : Finset (Fin t.card))) := by rw [h]
    _ = _ := (pairing_card_eq_initial t).symm

theorem pairing_card_empty : Fintype.card (NCPairing (∅ : Finset α))=1 := by
  have hparts (P : Finpartition (∅:Finset α)) : P.parts=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    exact P.ne_empty hB (Finset.subset_empty.mp (P.subset hB))
  let P : NCPairing (∅ : Finset α) := ⟨⊥,by
    intro B hB
    change B∈(⊥ : Finpartition (∅:Finset α)).parts at hB
    rw [hparts] at hB
    simpa using hB⟩
  haveI : Unique (NCPairing (∅ : Finset α)) :=
    ⟨⟨P⟩,fun Q=>Subtype.ext (Subtype.ext (Finpartition.ext ((hparts Q.val.val).trans (hparts P.val.val).symm)))⟩
  exact Fintype.card_unique

theorem pairing_card_odd (h : Odd s.card) : Fintype.card (NCPairing s)=0 := by
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun P=>by obtain ⟨k,hk⟩ := h; obtain ⟨l,hl⟩ := even_card_of_pairing P; omega⟩

private theorem range_inner_card {n b : ℕ} (hb : b<n) :
    (inner (range n) 0 b).card=b-1 := by
  have h : inner (range n) 0 b=Ioo 0 b := by
    ext x
    simp [inner,mem_Ioo]
    omega
  rw [h,Nat.card_Ioo,Nat.sub_zero]

private theorem range_outer_card (n b : ℕ) :
    (outer (range n) b).card=n-b-1 := by
  have h : outer (range n) b=Ioo b n := by
    ext x
    simp [outer,mem_Ioo,and_comm]
  rw [h,Nat.card_Ioo]

def oddPartner (n : ℕ) (i : Fin (n+1)) :
    {b : ℕ // b∈range (2*(n+1)) ∧ 0<b} :=
  ⟨2*i.val+1,mem_range.mpr (by omega),by omega⟩

abbrev OddPairChoice (n : ℕ) :=
    Σ i : Fin (n+1), NCPairing (inner (range (2*(n+1))) 0 (oddPartner n i).val) ×
      NCPairing (outer (range (2*(n+1))) (oddPartner n i).val)

def oddChoice (n : ℕ) (c : OddPairChoice n) : PairChoice (range (2*(n+1))) 0 :=
  ⟨oddPartner n c.1,c.2⟩

theorem oddChoice_bijective (n : ℕ) : Function.Bijective (oddChoice n) := by
  constructor
  · rintro ⟨i,L⟩ ⟨j,R⟩ h
    have he := congrArg (fun p : PairChoice (range (2*(n+1))) 0 => p.1.val) h
    change 2*i.val+1=2*j.val+1 at he
    have hij : i=j := Fin.ext (by omega)
    subst j
    have hLR : L=R := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst R
    rfl
  · rintro ⟨b,L,R⟩
    obtain ⟨k,hk⟩ := even_card_of_pairing L
    have hb := mem_range.mp b.property.1
    have hp := b.property.2
    rw [range_inner_card hb] at hk
    let i : Fin (n+1) := ⟨k,by omega⟩
    have he : oddPartner n i=b := by
      apply Subtype.ext
      change 2*k+1=b.val
      omega
    let v : NCPairing (inner (range (2*(n+1))) 0 (oddPartner n i).val) ×
        NCPairing (outer (range (2*(n+1))) (oddPartner n i).val) :=
      cast (congrArg (fun c : {b : ℕ // b∈range (2*(n+1)) ∧ 0<b} =>
        NCPairing (inner (range (2*(n+1))) 0 c.val) × NCPairing (outer (range (2*(n+1))) c.val)) he.symm) (L,R)
    refine ⟨⟨i,v⟩,?_⟩
    apply Sigma.ext he
    change v ≍ (L,R)
    exact cast_heq _ _

/-- Each partner of zero is odd, with a freely chosen inner and outer pairing. -/
def oddPairingDecomposition (n : ℕ) : OddPairChoice n ≃ NCPairing (range (2*(n+1))) :=
  (Equiv.ofBijective (oddChoice n) (oddChoice_bijective n)).trans
    (pairingDecomposition (mem_range.mpr (by omega : 0<2*(n+1))) (fun _ _=>Nat.zero_le _))

theorem pairing_card_catalan (n : ℕ) : Fintype.card (NCPairing (range (2*n)))=catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using (pairing_card_empty (α:=ℕ))
    | succ n =>
      rw [← Fintype.card_congr (oddPairingDecomposition n),Fintype.card_sigma,catalan_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.card_prod]
      have h1 : (inner (range (2*(n+1))) 0 (oddPartner n i).val).card=(range (2*i.val)).card := by
        rw [range_inner_card (mem_range.mp (oddPartner n i).property.1),card_range]
        change 2*i.val+1-1=2*i.val
        omega
      have h2 : (outer (range (2*(n+1))) (oddPartner n i).val).card=(range (2*(n-i.val))).card := by
        rw [range_outer_card,card_range]
        change 2*(n+1)-(2*i.val+1)-1=2*(n-i.val)
        omega
      rw [pairing_card_congr h1,pairing_card_congr h2,ih i.val (by omega),ih (n-i.val) (by omega)]

theorem pairing_card_even {s : Finset α} {n : ℕ} (h : s.card=2*n) :
    Fintype.card (NCPairing s)=catalan n := by
  rw [pairing_card_congr (s:=s) (t:=range (2*n)) (by simpa using h),pairing_card_catalan]

end Enumeration
end TruthMines.Core.Probability.FreeProbability
