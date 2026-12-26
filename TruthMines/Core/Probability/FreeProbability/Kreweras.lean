/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Noncrossing
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Prod

/-! # The genuine Kreweras complement

Equal signatures of gaps with respect to all block-chord intervals give
the canonical complement. The actual alternating union is noncrossing
exactly when the second partition refines this complement.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}

def gapSignature (P : Finpartition s) (i : α) (p : α×α) : Prop :=
  (p.1∈s ∧ p.2∈s ∧ p.1 < p.2 ∧ P.part p.1=P.part p.2) ∧ (p.1 ≤ i ∧ i < p.2)

def gapComplement (P : Finpartition s) : Finpartition s := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (gapSignature P)) s

theorem gapComplement_part_eq (P : Finpartition s) {i j : α} (hi : i∈s) (hj : j∈s) :
    (gapComplement P).part i=(gapComplement P).part j  ↔  gapSignature P i=gapSignature P j := by
  classical
  unfold gapComplement
  rw [← Finpartition.mem_part_iff_part_eq_part _ hi hj,Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [hi,hj,Setoid.ker,eq_comm]

theorem gapComplement_nc (P : Finpartition s) : IsNoncrossing (gapComplement P) := by
  intro a b c d ha hb hc hd hab hbc hcd hac hbd
  have hac' := (gapComplement_part_eq P ha hc).mp hac
  have hbd' := (gapComplement_part_eq P hb hd).mp hbd
  apply (gapComplement_part_eq P ha hb).mpr
  funext p
  apply propext
  constructor
  · intro h
    have h' := Eq.mp (congrFun hac' p) h
    exact ⟨h.1,h.2.1.trans hab.le,hbc.trans h'.2.2⟩
  · intro h
    have h' := Eq.mp (congrFun hbd' p) h
    have hc' : gapSignature P c p := ⟨h.1,h.2.1.trans hbc.le,hcd.trans h'.2.2⟩
    exact Eq.mpr (congrFun hac' p) hc'

def kreweras (P : NCPartition s) : NCPartition s :=
  ⟨gapComplement P.val,gapComplement_nc P.val⟩

def GapCompatible (P Q : Finpartition s) : Prop :=
  ∀ i∈s,∀ j∈s,Q.part i=Q.part j → gapSignature P i=gapSignature P j

theorem partition_le_of_part_imp {γ : Type*} [DecidableEq γ] {t : Finset γ}
    {P Q : Finpartition t}
    (h : ∀ a∈t,∀ b∈t,P.part a=P.part b → Q.part a=Q.part b) : P ≤ Q := by
  intro B hB
  obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hB
  have haS := P.subset hB ha
  refine ⟨Q.part a,Q.part_mem.mpr haS,?_⟩
  intro b hb
  have hbS := P.subset hB hb
  have he := h b hbS a haS ((P.part_eq_of_mem hB hb).trans (P.part_eq_of_mem hB ha).symm)
  rw [← he]
  exact Q.mem_part hbS

theorem partition_eq_of_part_iff {γ : Type*} [DecidableEq γ] {t : Finset γ}
    {P Q : Finpartition t}
    (h : ∀ a∈t,∀ b∈t,P.part a=P.part b ↔ Q.part a=Q.part b) : P=Q :=
  le_antisymm (partition_le_of_part_imp (fun a ha b hb=>(h a ha b hb).mp))
    (partition_le_of_part_imp (fun a ha b hb=>(h a ha b hb).mpr))

theorem samePart_refines {P Q : Finpartition s} (h : P ≤ Q) {i j : α}
    (hi : i∈s) (hj : j∈s) (he : P.part i=P.part j) : Q.part i=Q.part j := by
  obtain ⟨B,hB,hsub⟩ := h (P.part_mem.mpr hi)
  exact (Q.part_eq_of_mem hB (hsub (P.mem_part hi))).trans
    (Q.part_eq_of_mem hB (hsub (he ▸ P.mem_part hj))).symm

theorem gapCompatible_iff_le (P Q : Finpartition s) :
    GapCompatible P Q ↔ Q≤gapComplement P := by
  constructor
  · intro h
    exact partition_le_of_part_imp (fun i hi j hj he=>(gapComplement_part_eq P hi hj).mpr (h i hi j hj he))
  · intro h i hi j hj he
    exact (gapComplement_part_eq P hi hj).mp (samePart_refines h hi hj he)

theorem gapCompatible_iff_cut (P Q : Finpartition s) :
    GapCompatible P Q  ↔
      ∀ a∈s,∀ c∈s,a < c → P.part a=P.part c → ∀ i∈s,∀ j∈s,Q.part i=Q.part j →
        ((a ≤ i ∧ i < c)  ↔  (a ≤ j ∧ j < c)) := by
  constructor
  · intro h a ha c hc hac hp i hi j hj hq
    have he := Iff.of_eq (congrFun (h i hi j hj hq) (a,c))
    simpa [gapSignature,ha,hc,hac,hp] using he
  · intro h i hi j hj hq
    funext ⟨a,c⟩
    apply propext
    constructor
    · rintro ⟨⟨ha,hc,hac,hp⟩,hd⟩
      exact ⟨⟨ha,hc,hac,hp⟩,(h a ha c hc hac hp i hi j hj hq).mp hd⟩
    · rintro ⟨⟨ha,hc,hac,hp⟩,hd⟩
      exact ⟨⟨ha,hc,hac,hp⟩,(h a ha c hc hac hp i hi j hj hq).mpr hd⟩

abbrev AlternatingIndex (α : Type*) := α ×ₗ Bool

def alternatingSet (s : Finset α) : Finset (AlternatingIndex α) :=
  (s ×ˢ (univ : Finset Bool)).map toLex.toEmbedding

theorem mem_alternatingSet {x : AlternatingIndex α} : x∈alternatingSet s  ↔  (ofLex x).1∈s := by
  unfold alternatingSet
  simp

def alternatingLabel (P Q : Finpartition s) (x : AlternatingIndex α) : Sum (Finset α) (Finset α) :=
  if (ofLex x).2 then Sum.inr (Q.part (ofLex x).1) else Sum.inl (P.part (ofLex x).1)

def alternatingUnion (P Q : Finpartition s) : Finpartition (alternatingSet s) := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (alternatingLabel P Q)) (alternatingSet s)

theorem alternatingUnion_part_eq (P Q : Finpartition s) {i j : AlternatingIndex α}
    (hi : i∈alternatingSet s) (hj : j∈alternatingSet s) :
    (alternatingUnion P Q).part i=(alternatingUnion P Q).part j  ↔  alternatingLabel P Q i=alternatingLabel P Q j := by
  classical
  unfold alternatingUnion
  rw [← Finpartition.mem_part_iff_part_eq_part _ hi hj,Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [hi,hj,Setoid.ker,eq_comm]

theorem alternatingUnion_nc_iff (P Q : NCPartition s) :
    IsNoncrossing (alternatingUnion P.val Q.val)  ↔  GapCompatible P.val Q.val := by
  rw [gapCompatible_iff_cut]
  constructor
  · intro h a ha c hc hac hp i hi j hj hq
    have hA : toLex (a,false)∈alternatingSet s := mem_alternatingSet.mpr ha
    have hC : toLex (c,false)∈alternatingSet s := mem_alternatingSet.mpr hc
    have hI : toLex (i,true)∈alternatingSet s := mem_alternatingSet.mpr hi
    have hJ : toLex (j,true)∈alternatingSet s := mem_alternatingSet.mpr hj
    have hAC := (alternatingUnion_part_eq P.val Q.val hA hC).mpr (by simp [alternatingLabel,hp])
    have hIJ := (alternatingUnion_part_eq P.val Q.val hI hJ).mpr (by simp [alternatingLabel,hq])
    have hc' (hin : a ≤ i ∧ i < c) : a ≤ j ∧ j < c := by
      by_contra hnot
      by_cases hj_a : j < a
      · have hJI : toLex (j,true) < toLex (a,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hj_a)
        have hAI : toLex (a,false) < toLex (i,true) := Prod.Lex.toLex_lt_toLex.mpr (by
          rcases hin.1.lt_or_eq with hlt|he
          · exact Or.inl hlt
          · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
        have hIC : toLex (i,true) < toLex (c,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hin.2)
        have hbad := h hJ hA hI hC hJI hAI hIC hIJ.symm hAC
        have he := (alternatingUnion_part_eq P.val Q.val hJ hA).mp hbad
        simp [alternatingLabel] at he
      · have hcj : c ≤ j := by by_contra hh; exact hnot ⟨le_of_not_gt hj_a,lt_of_not_ge hh⟩
        have hAI : toLex (a,false) < toLex (i,true) := Prod.Lex.toLex_lt_toLex.mpr (by
          rcases hin.1.lt_or_eq with hlt|he
          · exact Or.inl hlt
          · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
        have hIC : toLex (i,true) < toLex (c,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hin.2)
        have hCJ : toLex (c,false) < toLex (j,true) := Prod.Lex.toLex_lt_toLex.mpr (by
          rcases hcj.lt_or_eq with hlt|he
          · exact Or.inl hlt
          · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
        have hbad := h hA hI hC hJ hAI hIC hCJ hAC hIJ
        have he := (alternatingUnion_part_eq P.val Q.val hA hI).mp hbad
        simp [alternatingLabel] at he
    refine ⟨hc',?_⟩
    intro hjIn
    -- same argument with the gaps reversed
    by_contra hiNot
    have hIJ' := hIJ.symm
    by_cases hi_a : i < a
    · have hIA : toLex (i,true) < toLex (a,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi_a)
      have hAJ : toLex (a,false) < toLex (j,true) := Prod.Lex.toLex_lt_toLex.mpr (by
        rcases hjIn.1.lt_or_eq with hlt|he
        · exact Or.inl hlt
        · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
      have hJC : toLex (j,true) < toLex (c,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hjIn.2)
      have hbad := h hI hA hJ hC hIA hAJ hJC hIJ hAC
      have he := (alternatingUnion_part_eq P.val Q.val hI hA).mp hbad
      simp [alternatingLabel] at he
    · have hci : c ≤ i := by by_contra hh; exact hiNot ⟨le_of_not_gt hi_a,lt_of_not_ge hh⟩
      have hAJ : toLex (a,false) < toLex (j,true) := Prod.Lex.toLex_lt_toLex.mpr (by
        rcases hjIn.1.lt_or_eq with hlt|he
        · exact Or.inl hlt
        · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
      have hJC : toLex (j,true) < toLex (c,false) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hjIn.2)
      have hCI : toLex (c,false) < toLex (i,true) := Prod.Lex.toLex_lt_toLex.mpr (by
        rcases hci.lt_or_eq with hlt|he
        · exact Or.inl hlt
        · exact Or.inr ⟨he,by change (false:Bool) < true; decide⟩)
      have hbad := h hA hJ hC hI hAJ hJC hCI hAC hIJ'
      have he := (alternatingUnion_part_eq P.val Q.val hA hJ).mp hbad
      simp [alternatingLabel] at he
  · intro h u v w z hu hv hw hz huv hvw hwz huw hvz
    -- split by the two alternating labels; equal labels force equal parities
    have hu' := mem_alternatingSet.mp hu
    have hv' := mem_alternatingSet.mp hv
    have hw' := mem_alternatingSet.mp hw
    have hz' := mem_alternatingSet.mp hz
    rw [alternatingUnion_part_eq P.val Q.val hu hw] at huw
    rw [alternatingUnion_part_eq P.val Q.val hv hz] at hvz
    rw [alternatingUnion_part_eq P.val Q.val hu hv]
    obtain ⟨⟨a,ea⟩,rfl⟩ := toLex.surjective u
    obtain ⟨⟨b,eb⟩,rfl⟩ := toLex.surjective v
    obtain ⟨⟨c,ec⟩,rfl⟩ := toLex.surjective w
    obtain ⟨⟨d,ed⟩,rfl⟩ := toLex.surjective z
    simp only [ofLex_toLex] at hu' hv' hw' hz'
    simp only [Prod.Lex.toLex_lt_toLex] at huv hvw hwz
    cases ea <;> cases eb <;> cases ec <;> cases ed <;>
      simp [alternatingLabel] at huw hvz ⊢ <;>
      simp [show ¬(true:Bool) < false by decide,show (false:Bool) < true by decide] at huv hvw hwz
    · exact P.property hu' hv' hw' hz' huv hvw hwz huw hvz
    · have hab : a ≤ b := huv.elim le_of_lt (fun e=>e.le)
      have hcd : c ≤ d := hwz.elim le_of_lt (fun e=>e.le)
      have hac : a < c := hab.trans_lt hvw
      have hb := (h a hu' c hw' hac huw b hv' d hz' hvz).mp ⟨hab,hvw⟩
      exact (not_lt_of_ge hcd) hb.2
    · have hbc : b ≤ c := hvw.elim le_of_lt (fun e=>e.le)
      have hbd : b < d := hbc.trans_lt hwz
      have ha := (h b hv' d hz' hbd hvz a hu' c hw' huw).mpr ⟨hbc,hwz⟩
      exact (not_le_of_gt huv) ha.1
    · exact Q.property hu' hv' hw' hz' huv hvw hwz huw hvz


/-- The genuine Kreweras complement is the greatest partition that is
compatible with the given partition in the alternating order. -/
theorem kreweras_maximum (P Q : NCPartition s) :
    IsNoncrossing (alternatingUnion P.val Q.val) ↔ Q ≤ kreweras P :=
  (alternatingUnion_nc_iff P Q).trans (gapCompatible_iff_le P.val Q.val)

end TruthMines.Core.Probability.FreeProbability
