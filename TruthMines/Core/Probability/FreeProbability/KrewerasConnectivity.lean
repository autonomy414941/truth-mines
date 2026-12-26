/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.InterleavedPartitions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # The block-count and connectivity characterization of the Kreweras complement

The actual bipartite graph of original and complementary blocks is
connected. Its finite edge bound and the distinct gap representatives
give the exact block count and the connected-fiber criterion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}

def nonmaxPoints (P : Finpartition s) : Finset α :=
  s.filter (fun a=>∃ b∈s,a < b ∧ P.part a=P.part b)

theorem nonmaxPoints_card (P : Finpartition s) : (nonmaxPoints P).card+P.parts.card=s.card := by
  classical
  let f (B : P.parts) : α := B.val.max' (P.nonempty_of_mem_parts B.property)
  have hf_mem (B : P.parts) : f B∈B.val := B.val.max'_mem _
  have hf_inj : Function.Injective f := by
    intro B C h
    apply Subtype.ext
    exact P.eq_of_mem_parts B.property C.property (hf_mem B) (h ▸ hf_mem C)
  have he : s.filter (fun a=>¬∃ b∈s,a < b ∧ P.part a=P.part b)=P.parts.attach.image f := by
    ext x
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,hnot⟩
      let B : P.parts := ⟨P.part x,P.part_mem.mpr hx⟩
      refine ⟨B,mem_attach _ _,?_⟩
      apply le_antisymm
      · by_contra hh
        have hxlt : x < f B := lt_of_not_ge hh
        have hBS : f B∈s := P.subset B.property (hf_mem B)
        have he' : P.part (f B)=P.part x := P.part_eq_of_mem B.property (hf_mem B)
        exact hnot ⟨f B,hBS,hxlt,he'.symm⟩
      · exact B.val.le_max' x (P.mem_part hx)
    · rintro ⟨B,_,rfl⟩
      refine ⟨P.subset B.property (hf_mem B),?_⟩
      rintro ⟨y,hy,hlt,he'⟩
      have hyB : y∈B.val := by rw [← P.part_eq_of_mem B.property (hf_mem B),he']; exact P.mem_part hy
      exact (not_lt_of_ge (B.val.le_max' y hyB)) hlt
  have hc := Finset.card_filter_add_card_filter_not (s:=s) (fun a=>∃ b∈s,a < b ∧ P.part a=P.part b)
  rwa [he,Finset.card_image_of_injective _ hf_inj,card_attach] at hc

theorem gapComplement_card_lower (P : Finpartition s) (hs : s.Nonempty) :
    s.card+1 ≤ P.parts.card+(gapComplement P).parts.card := by
  classical
  let m := s.max' hs
  let t := insert m (nonmaxPoints P)
  have hm : m∈s := s.max'_mem hs
  have hmnot : m∉nonmaxPoints P := by
    intro h
    obtain ⟨_,b,hb,hmb,_⟩ := mem_filter.mp h
    exact (not_lt_of_ge (s.le_max' b hb)) hmb
  have ht : t⊆s := insert_subset_iff.mpr ⟨hm,filter_subset _ _⟩
  have hdist (a b : α) (ha : a∈t) (hb : b∈t) (hab : a < b) :
      gapSignature P a≠gapSignature P b := by
    intro he
    rcases mem_insert.mp hb with rfl|hbN
    · have haN : a∈nonmaxPoints P := (mem_insert.mp ha).resolve_left hab.ne
      obtain ⟨haS,c,hc,hac,hacP⟩ := mem_filter.mp haN
      have hsig : gapSignature P a (a,c) := ⟨⟨haS,hc,hac,hacP⟩,le_rfl,hac⟩
      have hbad := Eq.mp (congrFun he (a,c)) hsig
      exact (not_lt_of_ge (s.le_max' c hc)) hbad.2.2
    · obtain ⟨hbS,c,hc,hbc,hbcP⟩ := mem_filter.mp hbN
      have hsig : gapSignature P b (b,c) := ⟨⟨hbS,hc,hbc,hbcP⟩,le_rfl,hbc⟩
      have hbad := Eq.mpr (congrFun he (b,c)) hsig
      exact (not_le_of_gt hab) hbad.2.1
  have hinj : Set.InjOn (gapComplement P).part t := by
    intro a ha b hb he
    have ha' : a∈t := ha
    have hb' : b∈t := hb
    have hsig := (gapComplement_part_eq P (ht ha') (ht hb')).mp he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact hdist a b ha' hb' hlt hsig
    · exact hdist b a hb' ha' hgt hsig.symm
  have hsub : t.image (gapComplement P).part⊆(gapComplement P).parts := by
    intro B hB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hB
    exact (gapComplement P).part_mem.mpr (ht ha)
  have hc := card_le_card hsub
  rw [Finset.card_image_of_injOn hinj,show t.card=(nonmaxPoints P).card+1 from card_insert_of_notMem hmnot] at hc
  have hn := nonmaxPoints_card P
  omega

def joinEdge (P Q : Finpartition s) (i j : α) : Prop :=
  i∈s ∧ j∈s ∧ (P.part i=P.part j ∨ Q.part i=Q.part j)

def JoinConnected (P Q : Finpartition s) : Prop :=
  ∀ i∈s,∀ j∈s,Relation.EqvGen (joinEdge P Q) i j

private theorem adjacent_gap_iff {i j a c : α} (hij : adjacentIn s i j) (ha : a∈s) (hc : c∈s) :
    (a ≤ i ∧ i < c) ↔ (a < j ∧ j ≤ c) := by
  constructor
  · rintro ⟨hai,hic⟩
    exact ⟨hai.trans_lt hij.2.2.1,(hij.2.2.2 c hc).resolve_left (not_le_of_gt hic)⟩
  · rintro ⟨haj,hjc⟩
    exact ⟨(hij.2.2.2 a ha).resolve_right (not_le_of_gt haj),hij.2.2.1.trans_le hjc⟩

theorem adjacent_join_kreweras (P : NCPartition s) {i j : α} (hij : adjacentIn s i j) :
    Relation.EqvGen (joinEdge P.val (gapComplement P.val)) i j := by
  classical
  let B := P.val.part j
  have hB := P.val.part_mem.mpr hij.2.1
  have hjB := P.val.mem_part hij.2.1
  let L := B.filter (fun x=>x < j)
  by_cases hL : L.Nonempty
  · let p := L.max' hL
    have hpL : p∈L := L.max'_mem hL
    obtain ⟨hpB,hpj⟩ := mem_filter.mp hpL
    have hpS := P.val.subset hB hpB
    have hpJ : P.val.part p=P.val.part j := P.val.part_eq_of_mem hB hpB
    have hsig : gapSignature P.val i=gapSignature P.val p := by
      funext ⟨a,c⟩
      apply propext
      by_cases hact : a∈s ∧ c∈s ∧ a < c ∧ P.val.part a=P.val.part c
      · simp only [gapSignature,hact,true_and]
        obtain ⟨ha,hc,hac,hacP⟩ := hact
        rw [adjacent_gap_iff hij ha hc]
        by_cases hsame : P.val.part a=P.val.part j
        · have haB : a∈B := by change a∈P.val.part j; rw [← hsame]; exact P.val.mem_part ha
          have hcB : c∈B := by change c∈P.val.part j; rw [← hsame,hacP]; exact P.val.mem_part hc
          constructor
          · rintro ⟨haj,hjc⟩
            exact ⟨L.le_max' a (mem_filter.mpr ⟨haB,haj⟩),hpj.trans_le hjc⟩
          · rintro ⟨hpa,hpc⟩
            have hjc : j ≤ c := by
              by_contra hnot
              exact (not_le_of_gt hpc) (L.le_max' c (mem_filter.mpr ⟨hcB,lt_of_not_ge hnot⟩))
            exact ⟨hpa.trans_lt hpj,hjc⟩
        · have hneq : P.val.part a≠P.val.part p := fun h=>hsame (h.trans hpJ)
          have hcnj : c≠j := fun h=>hsame (hacP.trans (congrArg P.val.part h))
          have hnap : a≠p := fun h=>hneq (congrArg P.val.part h)
          constructor
          · rintro ⟨haj,hjc⟩
            have hjc' := lt_of_le_of_ne hjc hcnj.symm
            have h := nc_interval_const P.val P.property ha hc hij.2.1 hpS hac hacP hpJ.symm hsame ⟨haj,hjc'⟩
            exact ⟨h.1.le,h.2⟩
          · rintro ⟨hap,hpc⟩
            have hap' := lt_of_le_of_ne hap hnap
            have h := nc_interval_const P.val P.property ha hc hpS hij.2.1 hac hacP hpJ hneq ⟨hap',hpc⟩
            exact ⟨h.1,h.2.le⟩
      · simp [gapSignature,hact]
    refine Relation.EqvGen.trans _ p _ (Relation.EqvGen.rel _ _ ⟨hij.1,hpS,Or.inr ((gapComplement_part_eq _ hij.1 hpS).mpr hsig)⟩)
      (Relation.EqvGen.rel _ _ ⟨hpS,hij.2.1,Or.inl hpJ⟩)
  · let p := B.max' (P.val.nonempty_of_mem_parts hB)
    have hpB : p∈B := B.max'_mem _
    have hpS := P.val.subset hB hpB
    have hpJ : P.val.part p=P.val.part j := P.val.part_eq_of_mem hB hpB
    have hsig : gapSignature P.val i=gapSignature P.val p := by
      funext ⟨a,c⟩
      apply propext
      by_cases hact : a∈s ∧ c∈s ∧ a < c ∧ P.val.part a=P.val.part c
      · simp only [gapSignature,hact,true_and]
        obtain ⟨ha,hc,hac,hacP⟩ := hact
        rw [adjacent_gap_iff hij ha hc]
        by_cases hsame : P.val.part a=P.val.part j
        · have haB : a∈B := by change a∈P.val.part j; rw [← hsame]; exact P.val.mem_part ha
          have hcB : c∈B := by change c∈P.val.part j; rw [← hsame,hacP]; exact P.val.mem_part hc
          constructor
          · rintro ⟨haj,_⟩
            exact False.elim (hL ⟨a,mem_filter.mpr ⟨haB,haj⟩⟩)
          · rintro ⟨_,hpc⟩
            exact False.elim ((not_lt_of_ge (B.le_max' c hcB)) hpc)
        · have hneq : P.val.part a≠P.val.part p := fun h=>hsame (h.trans hpJ)
          have hcnj : c≠j := fun h=>hsame (hacP.trans (congrArg P.val.part h))
          have hnap : a≠p := fun h=>hneq (congrArg P.val.part h)
          constructor
          · rintro ⟨haj,hjc⟩
            have hjc' := lt_of_le_of_ne hjc hcnj.symm
            have h := nc_interval_const P.val P.property ha hc hij.2.1 hpS hac hacP hpJ.symm hsame ⟨haj,hjc'⟩
            exact ⟨h.1.le,h.2⟩
          · rintro ⟨hap,hpc⟩
            have hap' := lt_of_le_of_ne hap hnap
            have h := nc_interval_const P.val P.property ha hc hpS hij.2.1 hac hacP hpJ hneq ⟨hap',hpc⟩
            exact ⟨h.1,h.2.le⟩
      · simp [gapSignature,hact]
    refine Relation.EqvGen.trans _ p _ (Relation.EqvGen.rel _ _ ⟨hij.1,hpS,Or.inr ((gapComplement_part_eq _ hij.1 hpS).mpr hsig)⟩)
      (Relation.EqvGen.rel _ _ ⟨hpS,hij.2.1,Or.inl hpJ⟩)

theorem joinConnected_of_adjacent (P Q : Finpartition s)
    (h : ∀ i j,adjacentIn s i j → Relation.EqvGen (joinEdge P Q) i j) :
    JoinConnected P Q := by
  classical
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    have hm := s.min'_mem hs
    have hall : ∀ j∈s,Relation.EqvGen (joinEdge P Q) m j := by
      by_contra hnot
      let B := s.filter (fun x=>¬Relation.EqvGen (joinEdge P Q) m x)
      have hB : B.Nonempty := by
        push Not at hnot
        obtain ⟨x,hx,hn⟩ := hnot
        exact ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
      let b := B.min' hB
      have hbB := B.min'_mem hB
      obtain ⟨hb,hbad⟩ := mem_filter.mp hbB
      have hmb : m < b := lt_of_le_of_ne (s.min'_le b hb) (fun he=>by
        have he' : Relation.EqvGen (joinEdge P Q) m b := by rw [← he]; exact Relation.EqvGen.refl m
        exact hbad he')
      let L := s.filter (fun x=>x < b)
      have hL : L.Nonempty := ⟨m,mem_filter.mpr ⟨hm,hmb⟩⟩
      let a := L.max' hL
      obtain ⟨ha,hab⟩ := mem_filter.mp (L.max'_mem hL)
      have hag : Relation.EqvGen (joinEdge P Q) m a := by
        by_contra hna
        exact (not_le_of_gt hab) (B.min'_le a (mem_filter.mpr ⟨ha,hna⟩))
      have hadj : adjacentIn s a b := ⟨ha,hb,hab,fun z hz=>by
        by_cases hzb : z < b
        · exact Or.inl (L.le_max' z (mem_filter.mpr ⟨hz,hzb⟩))
        · exact Or.inr (le_of_not_gt hzb)⟩
      exact hbad (Relation.EqvGen.trans _ _ _ hag (h a b hadj))
    intro i hi j hj
    exact Relation.EqvGen.trans _ m _ (Relation.EqvGen.symm _ _ (hall i hi)) (hall j hj)
  · intro i hi
    exact False.elim (hs ⟨i,hi⟩)

theorem joinConnected_kreweras (P : NCPartition s) : JoinConnected P.val (kreweras P).val :=
  joinConnected_of_adjacent _ _ (fun _ _=>adjacent_join_kreweras P)


private theorem joinEqvGen_mem (P Q : Finpartition s) {a b : α}
    (h : Relation.EqvGen (joinEdge P Q) a b) : a∈s ↔ b∈s := by
  induction h with
  | rel _ _ h => exact ⟨fun _=>h.2.1,fun _=>h.1⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

abbrev BlockVertex (P Q : Finpartition s) := Sum P.parts Q.parts

def leftVertex (P Q : Finpartition s) (i : α) (hi : i∈s) : BlockVertex P Q :=
  Sum.inl ⟨P.part i,P.part_mem.mpr hi⟩

def rightVertex (P Q : Finpartition s) (i : α) (hi : i∈s) : BlockVertex P Q :=
  Sum.inr ⟨Q.part i,Q.part_mem.mpr hi⟩

def incidenceEdge (P Q : Finpartition s) (i : s) : Sym2 (BlockVertex P Q) :=
  s(leftVertex P Q i.val i.property,rightVertex P Q i.val i.property)

def incidenceGraph (P Q : Finpartition s) : SimpleGraph (BlockVertex P Q) :=
  SimpleGraph.fromEdgeSet (Set.range (incidenceEdge P Q))

theorem incidenceGraph_adj (P Q : Finpartition s) (i : α) (hi : i∈s) :
    (incidenceGraph P Q).Adj (leftVertex P Q i hi) (rightVertex P Q i hi) :=
  by
    apply (SimpleGraph.fromEdgeSet_adj (s:=Set.range (incidenceEdge P Q))).mpr
    exact ⟨⟨⟨i,hi⟩,rfl⟩,by simp [leftVertex,rightVertex]⟩

theorem joinEqvGen_reachable (P Q : Finpartition s) {a b : α}
    (h : Relation.EqvGen (joinEdge P Q) a b) :
    ∀ (ha : a∈s) (hb : b∈s),(incidenceGraph P Q).Reachable (leftVertex P Q a ha) (leftVertex P Q b hb) := by
  induction h with
  | rel a b h =>
    intro ha hb
    rcases h.2.2 with he|he
    · have hh : leftVertex P Q a ha=leftVertex P Q b hb := congrArg Sum.inl (Subtype.ext he)
      rw [hh]
    · have hh : rightVertex P Q a ha=rightVertex P Q b hb := congrArg Sum.inr (Subtype.ext he)
      exact (incidenceGraph_adj P Q a ha).reachable.trans (hh.symm ▸ (incidenceGraph_adj P Q b hb).reachable.symm)
  | refl => intros; exact SimpleGraph.Reachable.rfl
  | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
  | trans a b c h₁ h₂ ih₁ ih₂ =>
    intro ha hc
    have hb := (joinEqvGen_mem P Q h₁).mp ha
    exact (ih₁ ha hb).trans (ih₂ hb hc)

theorem incidenceGraph_connected (P Q : Finpartition s) (hs : s.Nonempty) (h : JoinConnected P Q) :
    (incidenceGraph P Q).Connected := by
  obtain ⟨m,hm⟩ := hs
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨leftVertex P Q m hm,?_⟩
  intro v
  cases v with
  | inl B =>
    obtain ⟨i,hi⟩ := P.nonempty_of_mem_parts B.property
    have hiS := P.subset B.property hi
    have he : leftVertex P Q i hiS=Sum.inl B := congrArg Sum.inl (Subtype.ext (P.part_eq_of_mem B.property hi))
    rw [← he]
    exact joinEqvGen_reachable P Q (h m hm i hiS) hm hiS
  | inr B =>
    obtain ⟨i,hi⟩ := Q.nonempty_of_mem_parts B.property
    have hiS := Q.subset B.property hi
    have he : rightVertex P Q i hiS=Sum.inr B := congrArg Sum.inr (Subtype.ext (Q.part_eq_of_mem B.property hi))
    rw [← he]
    exact (joinEqvGen_reachable P Q (h m hm i hiS) hm hiS).trans (incidenceGraph_adj P Q i hiS).reachable

theorem joinConnected_card_bound (P Q : Finpartition s) (hs : s.Nonempty) (h : JoinConnected P Q) :
    P.parts.card+Q.parts.card ≤ s.card+1 := by
  classical
  have hG := (incidenceGraph_connected P Q hs h).card_vert_le_card_edgeSet_add_one
  letI : Fintype (incidenceGraph P Q).edgeSet := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe] at hG
  have hsub : (incidenceGraph P Q).edgeSet⊆Set.range (incidenceEdge P Q) := by
    unfold incidenceGraph
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  letI : Fintype (Set.range (incidenceEdge P Q)) := Fintype.ofFinite _
  let f : (incidenceGraph P Q).edgeSet → Set.range (incidenceEdge P Q) := fun e=>⟨e.val,hsub e.property⟩
  have he₁ := Fintype.card_le_of_injective f (fun x y h=>Subtype.ext (congrArg (fun e : Set.range (incidenceEdge P Q)=>e.val) h))
  let g : s → Set.range (incidenceEdge P Q) := fun i=>⟨incidenceEdge P Q i,⟨i,rfl⟩⟩
  have he₂ := Fintype.card_le_of_surjective g (fun ⟨_,i,rfl⟩=>⟨i,rfl⟩)
  rw [Fintype.card_coe] at he₂
  omega

private noncomputable def blockOwner (P Q : Finpartition s) (B : P.parts) : Q.parts :=
  let a := B.val.max' (P.nonempty_of_mem_parts B.property)
  ⟨Q.part a,Q.part_mem.mpr (P.subset B.property (B.val.max'_mem _))⟩

private theorem blockOwner_surjective {P Q : Finpartition s} (h : P≤Q) : Function.Surjective (blockOwner P Q) := by
  intro C
  obtain ⟨B,hB,hBC⟩ := Finpartition.exists_le_of_le h C.property
  let B' : P.parts := ⟨B,hB⟩
  let m := B.max' (P.nonempty_of_mem_parts hB)
  refine ⟨B',Subtype.ext ?_⟩
  change Q.part m=C.val
  exact Q.part_eq_of_mem C.property (hBC (B.max'_mem _))

theorem refinement_card_lt {P Q : Finpartition s} (h : P ≤ Q) (hne : P≠Q) : Q.parts.card < P.parts.card := by
  classical
  have hsurj := blockOwner_surjective h
  have hn : ¬Function.Injective (blockOwner P Q) := by
    intro hinj
    apply hne
    apply le_antisymm h
    apply partition_le_of_part_imp
    intro a ha b hb he
    let B : P.parts := ⟨P.part a,P.part_mem.mpr ha⟩
    let C : P.parts := ⟨P.part b,P.part_mem.mpr hb⟩
    let m := B.val.max' (P.nonempty_of_mem_parts B.property)
    let n := C.val.max' (P.nonempty_of_mem_parts C.property)
    have hmB : m∈B.val := B.val.max'_mem _
    have hnC : n∈C.val := C.val.max'_mem _
    have hmS := P.subset B.property hmB
    have hnS := P.subset C.property hnC
    have hmA : P.part m=P.part a := P.part_eq_of_mem B.property hmB
    have hnB : P.part n=P.part b := P.part_eq_of_mem C.property hnC
    have he' : blockOwner P Q B=blockOwner P Q C := by
      apply Subtype.ext
      change Q.part m=Q.part n
      exact (samePart_refines h hmS ha hmA).trans (he.trans (samePart_refines h hnS hb hnB).symm)
    exact congrArg Subtype.val (hinj he')
  have hc := Fintype.card_lt_of_surjective_not_injective (blockOwner P Q) hsurj hn
  simpa only [Fintype.card_coe] using hc

theorem kreweras_card_sum (P : NCPartition s) (hs : s.Nonempty) :
    P.val.parts.card+(kreweras P).val.parts.card=s.card+1 :=
  le_antisymm (joinConnected_card_bound _ _ hs (joinConnected_kreweras P)) (gapComplement_card_lower _ hs)

theorem joinConnected_iff_kreweras {P Q : NCPartition s} (hle : Q ≤ kreweras P) (hs : s.Nonempty) :
    JoinConnected P.val Q.val  ↔  Q=kreweras P := by
  constructor
  · intro h
    by_contra hne
    have he : Q.val≠(kreweras P).val := fun e=>hne (Subtype.ext e)
    have hc := refinement_card_lt hle he
    have hb := joinConnected_card_bound P.val Q.val hs h
    have hk := kreweras_card_sum P hs
    omega
  · rintro rfl
    exact joinConnected_kreweras P


end TruthMines.Core.Probability.FreeProbability
