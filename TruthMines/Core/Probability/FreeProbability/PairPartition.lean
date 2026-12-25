/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finset.Sort

/-! # Genuine finite pair partitions

A pair partition is a native finite partition with two-element blocks.
Deleting the block containing one point gives the exact partner and residual pairing equivalence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
open Finset
open scoped BigOperators
noncomputable section
namespace TruthMines.Core.Probability.GaussianWick

variable {α : Type*} [LinearOrder α] {s : Finset α} {a b : α}

abbrev PairPartition (s : Finset α) :=
  {P : Finpartition s // ∀ B∈P.parts,B.card=2}

instance (s : Finset α) : Fintype (PairPartition s) := Fintype.ofFinite _

theorem partner_exists (P : PairPartition s) {a : α} (ha : a∈s) :
    ∃! b : α,b∈s.erase a ∧ P.val.part a={a,b} := by
  have hcard := P.property _ (P.val.part_mem.mpr ha)
  have ham := P.val.mem_part ha
  have he : ((P.val.part a).erase a).card=1 := by rw [card_erase_of_mem ham,hcard]
  obtain ⟨b,hb⟩ := card_eq_one.mp he
  have hbm : b∈(P.val.part a).erase a := by rw [hb]; simp
  obtain ⟨hne,hbp⟩ := mem_erase.mp hbm
  have hbs := P.val.subset (P.val.part_mem.mpr ha) hbp
  have hpart : P.val.part a={a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨ham,singleton_subset_iff.mpr hbp⟩
    · simp [hcard,hne.symm]
  refine ⟨b,⟨mem_erase.mpr ⟨hne,hbs⟩,hpart⟩,?_⟩
  intro c hc
  have hcm : c∈(P.val.part a).erase a := by rw [hc.2]; simp [(mem_erase.mp hc.1).1]
  rwa [hb,mem_singleton] at hcm

def pairPartner (P : PairPartition s) (a : α) (ha : a∈s) : {b // b∈s.erase a} :=
  ⟨(partner_exists P ha).choose,(partner_exists P ha).choose_spec.1.1⟩

theorem pairPartner_spec (P : PairPartition s) (a : α) (ha : a∈s) :
    P.val.part a={a,(pairPartner P a ha).val} :=
  (partner_exists P ha).choose_spec.1.2

def pairResidual (s : Finset α) (a b : α) : Finset α := s \ {a,b}

theorem pairResidual_card (ha : a∈s) (hb : b∈s.erase a) :
    (pairResidual s a b).card+2=s.card := by
  unfold pairResidual
  have hab : a≠b := (mem_erase.mp hb).1.symm
  have hsub : ({a,b} : Finset α)⊆s := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr (mem_erase.mp hb).2⟩
  rw [card_sdiff_of_subset hsub]
  have hc : ({a,b} : Finset α).card=2 := by simp [hab]
  have hle := card_le_card hsub
  omega

theorem other_part_disjoint (P : PairPartition s) {a b : α} (ha : a∈s)
    (hpart : P.val.part a={a,b}) {B : Finset α} (hB : B∈P.val.parts)
    (hne : B≠{a,b}) : Disjoint B {a,b} := by
  exact P.val.disjoint hB (hpart ▸ P.val.part_mem.mpr ha) hne

def deletePair (P : PairPartition s) {a b : α} (ha : a∈s)
    (hpart : P.val.part a={a,b}) : PairPartition (pairResidual s a b) := by
  classical
  refine ⟨P.val.avoid {a,b},?_⟩
  intro B hB
  obtain ⟨C,hC,hnle,rfl⟩ := (Finpartition.mem_avoid P.val).mp hB
  have hne : C≠{a,b} := fun h=>hnle (h ▸ le_rfl)
  have hd := other_part_disjoint P ha hpart hC hne
  rw [sdiff_eq_self_of_disjoint hd]
  exact P.property _ hC

theorem deletePair_parts (P : PairPartition s) {a b : α} (ha : a∈s)
    (hpart : P.val.part a={a,b}) :
    (deletePair P ha hpart).val.parts=P.val.parts.erase {a,b} := by
  ext B
  constructor
  · intro hB
    obtain ⟨C,hC,hnle,hCB⟩ := (Finpartition.mem_avoid P.val).mp hB
    have hne : C≠{a,b} := fun h=>hnle (h ▸ le_rfl)
    rw [sdiff_eq_self_of_disjoint (other_part_disjoint P ha hpart hC hne)] at hCB
    exact mem_erase.mpr ⟨hCB ▸ hne,hCB ▸ hC⟩
  · intro hB
    obtain ⟨hne,hm⟩ := mem_erase.mp hB
    have hd := other_part_disjoint P ha hpart hm hne
    apply (Finpartition.mem_avoid P.val).mpr
    exact ⟨B,hm,fun hle=>P.val.ne_bot hm (hd.eq_bot_of_le hle),sdiff_eq_self_of_disjoint hd⟩

def insertPair {a b : α} (ha : a∈s) (hb : b∈s.erase a)
    (Q : PairPartition (pairResidual s a b)) : PairPartition s := by
  classical
  have hab : a≠b := (mem_erase.mp hb).1.symm
  have hsub : ({a,b} : Finset α)⊆s := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr (mem_erase.mp hb).2⟩
  let P := Q.val.extend (b:={a,b}) (c:=s) (by simp)
    (show Disjoint (pairResidual s a b) {a,b} from disjoint_sdiff_self_left)
    (show pairResidual s a b ⊔ {a,b}=s from sdiff_union_of_subset hsub)
  refine ⟨P,?_⟩
  intro B hB
  rcases mem_insert.mp hB with rfl|hB
  · simp [hab]
  · exact Q.property _ hB

theorem insertPair_parts {a b : α} (ha : a∈s) (hb : b∈s.erase a)
    (Q : PairPartition (pairResidual s a b)) :
    (insertPair ha hb Q).val.parts=insert {a,b} Q.val.parts := rfl

theorem insertPair_part {a b : α} (ha : a∈s) (hb : b∈s.erase a)
    (Q : PairPartition (pairResidual s a b)) :
    (insertPair ha hb Q).val.part a={a,b} := by
  apply Finpartition.part_eq_of_mem
  · rw [insertPair_parts]; exact mem_insert_self _ _
  · simp

def pairingSplit {a : α} (ha : a∈s) :
    PairPartition s ≃ Σ b : {b // b∈s.erase a},PairPartition (pairResidual s a b.val) where
  toFun P := ⟨pairPartner P a ha,deletePair P ha (pairPartner_spec P a ha)⟩
  invFun q := insertPair ha q.1.property q.2
  left_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    rw [insertPair_parts,deletePair_parts,insert_erase]
    rw [← pairPartner_spec P a ha]
    exact P.val.part_mem.mpr ha
  right_inv q := by
    rcases q with ⟨b,Q⟩
    have h : pairPartner (insertPair ha b.property Q) a ha = b := by
      apply Subtype.ext
      symm
      exact (partner_exists (insertPair ha b.property Q) ha).choose_spec.2 _ ⟨b.property,insertPair_part ha b.property Q⟩
    dsimp
    apply Sigma.ext h
    have H : ∀ (b' : {b // b∈s.erase a}) (hb' : b'=b)
      (R : PairPartition (pairResidual s a b'.val)),
      R.val.parts=Q.val.parts → R ≍ Q := by
      intro b' hb' R hparts
      subst b'
      exact heq_of_eq (Subtype.ext (Finpartition.ext hparts))
    apply H _ h
    rw [deletePair_parts,insertPair_parts,show (pairPartner (insertPair ha b.property Q) a ha).val=b.val from congrArg Subtype.val h,erase_insert]
    intro hm
    have hsub := Q.val.subset hm
    exact (mem_sdiff.mp (hsub (show a∈({a,b.val}:Finset α) by simp))).2 (by simp)

end TruthMines.Core.Probability.GaussianWick
