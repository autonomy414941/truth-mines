/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Kreweras
public import TruthMines.Core.Probability.FreeProbability.CentralLimit
public import Mathlib.Data.Fintype.BigOperators

/-! # Interleaving and the moment formula for free multiplication

The actual two-color noncrossing partitions correspond bijectively to
a partition and a refinement of its Kreweras complement. This gives
Nica--Speicher Theorem 14.4, equation (14.3), by mixed cumulant vanishing.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

def sideEmb (tag : Bool) : α ↪o AlternatingIndex α :=
  OrderEmbedding.ofStrictMono (fun a=>toLex (a,tag)) (fun _ _ h=>Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))

theorem sideEmb_apply (tag : Bool) (a : α) : sideEmb tag a=toLex (a,tag) := rfl

theorem sideEmb_mem (tag : Bool) {a : α} (ha : a∈s) : sideEmb tag a∈alternatingSet s :=
  mem_alternatingSet.mpr ha

def sidePartition (R : Finpartition (alternatingSet s)) (tag : Bool) : Finpartition s := by
  classical
  exact Finpartition.ofSetSetoid (Setoid.ker (fun a=>R.part (sideEmb tag a))) s

theorem sidePartition_part_eq (R : Finpartition (alternatingSet s)) (tag : Bool)
    {a b : α} (ha : a∈s) (hb : b∈s) :
    (sidePartition R tag).part a=(sidePartition R tag).part b  ↔
      R.part (sideEmb tag a)=R.part (sideEmb tag b) := by
  classical
  unfold sidePartition
  rw [← Finpartition.mem_part_iff_part_eq_part _ ha hb,Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp [ha,hb,Setoid.ker,eq_comm]

def sideNC (R : NCPartition (alternatingSet s)) (tag : Bool) : NCPartition s :=
  ⟨sidePartition R.val tag,by
    intro a b c d ha hb hc hd hab hbc hcd hac hbd
    rw [sidePartition_part_eq R.val tag ha hc] at hac
    rw [sidePartition_part_eq R.val tag hb hd] at hbd
    rw [sidePartition_part_eq R.val tag ha hb]
    exact R.property (sideEmb_mem tag ha) (sideEmb_mem tag hb)
      (sideEmb_mem tag hc) (sideEmb_mem tag hd) ((sideEmb tag).strictMono hab)
      ((sideEmb tag).strictMono hbc) ((sideEmb tag).strictMono hcd) hac hbd⟩

theorem sidePartition_alternatingUnion (P Q : Finpartition s) (tag : Bool) :
    sidePartition (alternatingUnion P Q) tag=(if tag then Q else P) := by
  apply partition_eq_of_part_iff
  intro a ha b hb
  rw [sidePartition_part_eq _ tag ha hb,alternatingUnion_part_eq _ _ (sideEmb_mem tag ha) (sideEmb_mem tag hb)]
  cases tag <;> simp [alternatingLabel,sideEmb_apply]

def TagHomogeneous (R : Finpartition (alternatingSet s)) : Prop :=
  ∀ i∈alternatingSet s,∀ j∈alternatingSet s,R.part i=R.part j → (ofLex i).2=(ofLex j).2

theorem alternatingUnion_homogeneous (P Q : Finpartition s) : TagHomogeneous (alternatingUnion P Q) := by
  intro i hi j hj h
  rw [alternatingUnion_part_eq P Q hi hj] at h
  obtain ⟨⟨a,ta⟩,rfl⟩ := toLex.surjective i
  obtain ⟨⟨b,tb⟩,rfl⟩ := toLex.surjective j
  cases ta <;> cases tb <;> simp [alternatingLabel] at h ⊢

theorem alternatingUnion_sides (R : Finpartition (alternatingSet s)) (h : TagHomogeneous R) :
    alternatingUnion (sidePartition R false) (sidePartition R true)=R := by
  apply partition_eq_of_part_iff
  intro i hi j hj
  rw [alternatingUnion_part_eq _ _ hi hj]
  have hiS := mem_alternatingSet.mp hi
  have hjS := mem_alternatingSet.mp hj
  obtain ⟨⟨a,ta⟩,rfl⟩ := toLex.surjective i
  obtain ⟨⟨b,tb⟩,rfl⟩ := toLex.surjective j
  simp only [ofLex_toLex] at hiS hjS
  cases ta <;> cases tb <;> simp [alternatingLabel]
  · exact sidePartition_part_eq R false hiS hjS
  · intro he
    have hb := h _ hi _ hj he
    simp at hb
  · intro he
    have hb := h _ hi _ hj he
    simp at hb
  · exact sidePartition_part_eq R true hiS hjS

abbrev CompatiblePairs (s : Finset α) := Σ P : NCPartition s, {Q : NCPartition s // Q ≤ kreweras P}
abbrev HomogeneousAlternating (s : Finset α) := {R : NCPartition (alternatingSet s)//TagHomogeneous R.val}

def compatibleToAlternating (p : CompatiblePairs s) : HomogeneousAlternating s :=
  ⟨⟨alternatingUnion p.1.val p.2.val.val,
    (alternatingUnion_nc_iff p.1 p.2.val).mpr ((gapCompatible_iff_le p.1.val p.2.val.val).mpr p.2.property)⟩,
    alternatingUnion_homogeneous p.1.val p.2.val.val⟩

theorem compatibleToAlternating_bijective :
    Function.Bijective (compatibleToAlternating (s:=s)) := by
  constructor
  · rintro ⟨P,Q⟩ ⟨P',Q'⟩ h
    have he : alternatingUnion P.val Q.val.val=alternatingUnion P'.val Q'.val.val :=
      congrArg (fun R : HomogeneousAlternating s=>R.val.val) h
    have hp := congrArg (fun R=>sidePartition R false) he
    simp only [sidePartition_alternatingUnion,Bool.false_eq_true,ite_false] at hp
    have hP : P=P' := Subtype.ext hp
    subst P'
    have hq := congrArg (fun R=>sidePartition R true) he
    simp only [sidePartition_alternatingUnion,ite_true] at hq
    have hQ : Q=Q' := Subtype.ext (Subtype.ext hq)
    subst Q'
    rfl
  · intro R
    let P := sideNC R.val false
    let Q := sideNC R.val true
    have he : alternatingUnion P.val Q.val=R.val.val := alternatingUnion_sides _ R.property
    have hnc : IsNoncrossing (alternatingUnion P.val Q.val) := he.symm ▸ R.val.property
    have hq := (gapCompatible_iff_le P.val Q.val).mp ((alternatingUnion_nc_iff P Q).mp hnc)
    exact ⟨⟨P,⟨Q,hq⟩⟩,Subtype.ext (Subtype.ext he)⟩


theorem alternatingUnion_side_part (P Q : Finpartition s) (tag : Bool) {a : α} (ha : a∈s) :
    (alternatingUnion P Q).part (sideEmb tag a)=
      ((if tag then Q.part a else P.part a).map (sideEmb tag).toEmbedding) := by
  classical
  ext x
  obtain ⟨⟨b,t⟩,rfl⟩ := toLex.surjective x
  unfold alternatingUnion
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  by_cases h : t=tag
  · subst t
    rw [← sideEmb_apply tag b]
    change _  ↔  (sideEmb tag).toEmbedding b∈(if tag then Q.part a else P.part a).map (sideEmb tag).toEmbedding
    rw [Finset.mem_map']
    cases tag <;>
      simp only [sideEmb_apply,mem_alternatingSet,ofLex_toLex,alternatingLabel,Setoid.ker,ha,true_and,
        Bool.false_eq_true,ite_false,ite_true,Sum.inl.injEq,Sum.inr.injEq]
    · change b∈s ∧ alternatingLabel P Q (toLex (a,false))=alternatingLabel P Q (toLex (b,false))  ↔  b∈P.part a
      simp only [alternatingLabel,ofLex_toLex,Bool.false_eq_true,ite_false,Sum.inl.injEq]
      rw [show P.part a=P.part b  ↔  P.part b=P.part a from eq_comm,P.part_eq_iff_mem (P.part_mem.mpr ha)]
      exact ⟨And.right,fun hb=>⟨P.subset (P.part_mem.mpr ha) hb,hb⟩⟩
    · change b∈s ∧ alternatingLabel P Q (toLex (a,true))=alternatingLabel P Q (toLex (b,true))  ↔  b∈Q.part a
      simp only [alternatingLabel,ofLex_toLex,ite_true,Sum.inr.injEq]
      rw [show Q.part a=Q.part b  ↔  Q.part b=Q.part a from eq_comm,Q.part_eq_iff_mem (Q.part_mem.mpr ha)]
      exact ⟨And.right,fun hb=>⟨Q.subset (Q.part_mem.mpr ha) hb,hb⟩⟩
  · cases tag <;> cases t <;>
      simp [sideEmb_apply,mem_alternatingSet,alternatingLabel,Setoid.ker,Finset.mem_map] at h ⊢

theorem alternatingUnion_parts (P Q : Finpartition s) :
    (alternatingUnion P Q).parts=
      P.parts.image (Finset.map (sideEmb false).toEmbedding)∪Q.parts.image (Finset.map (sideEmb true).toEmbedding) := by
  ext B
  rw [mem_union]
  constructor
  · intro hB
    obtain ⟨x,hx⟩ := (alternatingUnion P Q).nonempty_of_mem_parts hB
    have hxS := (alternatingUnion P Q).subset hB hx
    obtain ⟨⟨a,t⟩,rfl⟩ := toLex.surjective x
    have ha : a∈s := mem_alternatingSet.mp hxS
    rw [← (alternatingUnion P Q).part_eq_of_mem hB hx,← sideEmb_apply t a,
      alternatingUnion_side_part P Q t ha]
    cases t
    · exact Or.inl (mem_image.mpr ⟨P.part a,P.part_mem.mpr ha,by simp⟩)
    · exact Or.inr (mem_image.mpr ⟨Q.part a,Q.part_mem.mpr ha,by simp⟩)
  · rintro (hB|hB)
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
      obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hC
      have haS := P.subset hC ha
      have he := alternatingUnion_side_part P Q false haS
      simp only [Bool.false_eq_true,ite_false] at he
      rw [← P.part_eq_of_mem hC ha,← he]
      exact (alternatingUnion P Q).part_mem.mpr (sideEmb_mem false haS)
    · obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
      obtain ⟨a,ha⟩ := Q.nonempty_of_mem_parts hC
      have haS := Q.subset hC ha
      have he := alternatingUnion_side_part P Q true haS
      simp only [ite_true] at he
      rw [← Q.part_eq_of_mem hC ha,← he]
      exact (alternatingUnion P Q).part_mem.mpr (sideEmb_mem true haS)

theorem side_parts_disjoint (P Q : Finpartition s) : Disjoint
    (P.parts.image (Finset.map (sideEmb false).toEmbedding))
    (Q.parts.image (Finset.map (sideEmb true).toEmbedding)) := by
  rw [Finset.disjoint_left]
  intro B hB hB'
  obtain ⟨C,hC,rfl⟩ := mem_image.mp hB
  obtain ⟨E,hE,hEq⟩ := mem_image.mp hB'
  obtain ⟨a,ha⟩ := P.nonempty_of_mem_parts hC
  have hm : sideEmb false a∈C.map (sideEmb false).toEmbedding := mem_map_of_mem _ ha
  rw [← hEq] at hm
  obtain ⟨b,hb,he⟩ := mem_map.mp hm
  have ht := congrArg (fun x : AlternatingIndex α=>(ofLex x).2) he
  change true=false at ht
  contradiction


def alternatingWord (a b : α → A) (x : AlternatingIndex α) : A :=
  if (ofLex x).2 then b (ofLex x).1 else a (ofLex x).1

theorem alternatingUnion_cumulantPart (φ : A →ₗ[ℂ] ℂ) (a b : α → A) (P Q : NCPartition s)
    (h : GapCompatible P.val Q.val) :
    cumulantPart φ (alternatingWord a b) (⟨alternatingUnion P.val Q.val,(alternatingUnion_nc_iff P Q).mpr h⟩ : NCPartition (alternatingSet s)) =
      cumulantPart φ a P*cumulantPart φ b Q := by
  classical
  simp_rw [cumulantPart_factor]
  change (∏ B∈(alternatingUnion P.val Q.val).parts,freeCum φ (alternatingWord a b) B)=_
  rw [alternatingUnion_parts,Finset.prod_union (side_parts_disjoint P.val Q.val),
    Finset.prod_image (Finset.map_injective (sideEmb false).toEmbedding).injOn,
    Finset.prod_image (Finset.map_injective (sideEmb true).toEmbedding).injOn]
  simp_rw [freeCum_map]
  have ha : alternatingWord a b ∘ sideEmb false=a := by funext i; rfl
  have hb : alternatingWord a b ∘ sideEmb true=b := by funext i; rfl
  rw [ha,hb]


theorem alternatingSet_insert (a : α) (s : Finset α) :
    alternatingSet (insert a s)=insert (sideEmb false a) (insert (sideEmb true a) (alternatingSet s)) := by
  ext x
  obtain ⟨⟨b,t⟩,rfl⟩ := toLex.surjective x
  cases t <;> simp [mem_alternatingSet,sideEmb_apply,eq_comm]

theorem wordProd_alternating (s : Finset α) (a b : α → A) :
    wordProd (alternatingSet s) (alternatingWord a b)=wordProd s (fun i=>a i*b i) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hs : s.Nonempty
    · let i := s.min' hs
      have hi : i∈s := s.min'_mem hs
      let t := s.erase i
      have ht : t⊂s := erase_ssubset hi
      have hnot : i∉t := notMem_erase _ _
      have hmin : ∀ x∈t,i < x := by
        intro x hx
        exact lt_of_le_of_ne (s.min'_le x (mem_of_mem_erase hx)) (mem_erase.mp hx).1.symm
      have he : insert i t=s := insert_erase hi
      rw [← he,alternatingSet_insert]
      unfold wordProd
      have hnotR : sideEmb true i∉alternatingSet t := by simpa [mem_alternatingSet,sideEmb_apply] using hnot
      have hnotL : sideEmb false i∉insert (sideEmb true i) (alternatingSet t) := by
        simp [mem_alternatingSet,sideEmb_apply,hnot]
      have hL : ∀ x∈insert (sideEmb true i) (alternatingSet t),sideEmb false i ≤ x := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact Prod.Lex.le_iff.mpr (Or.inr ⟨rfl,by change (false:Bool) ≤ true; decide⟩)
        · exact Prod.Lex.le_iff.mpr (Or.inl (hmin _ (mem_alternatingSet.mp hx)))
      have hR : ∀ x∈alternatingSet t,sideEmb true i ≤ x :=
        fun x hx=>Prod.Lex.le_iff.mpr (Or.inl (hmin _ (mem_alternatingSet.mp hx)))
      rw [Finset.sort_insert (· ≤ ·) hL hnotL,Finset.sort_insert (· ≤ ·) hR hnotR,Finset.sort_insert (· ≤ ·) (fun x hx=>(hmin x hx).le) hnot]
      simp only [List.map_cons,List.prod_cons,sideEmb_apply,alternatingWord,ofLex_toLex,Bool.false_eq_true,
        ite_false,ite_true]
      rw [mul_assoc]
      exact congrArg (fun y=>a i*(b i*y)) (ih t ht)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [alternatingSet,wordProd]

theorem alternating_not_homogeneous_zero (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : Bool → Subalgebra ℂ A) (hFree : FreelyIndependent φ S) (a b : α → A)
    (ha : ∀ i,a i∈S false) (hb : ∀ i,b i∈S true) (R : NCPartition (alternatingSet s))
    (hR : ¬ TagHomogeneous R.val) :
    cumulantPart φ (alternatingWord a b) R=0 := by
  classical
  unfold TagHomogeneous at hR
  push Not at hR
  obtain ⟨i,hi,j,hj,he,hne⟩ := hR
  have hV := (freelyIndependent_iff_mixedCumulantsVanish φ hφ S).mp hFree
  rw [cumulantPart_factor]
  apply Finset.prod_eq_zero (R.val.part_mem.mpr hi)
  have hM : Mixed (R.val.part i) (fun x : AlternatingIndex α => (ofLex x).2) := by
    refine ⟨i,R.val.mem_part hi,j,?_,hne⟩
    rw [he]
    exact R.val.mem_part hj
  exact mixed_freeCum_zero_relabel φ S hV _ _ _ hM
    (fun x _=>by
      obtain ⟨⟨i,t⟩,rfl⟩ := toLex.surjective x
      cases t <;> simp [alternatingWord,ha,hb])

theorem free_multiplication_moment (s : Finset α) (φ : A →ₗ[ℂ] ℂ) (hφ : φ 1=1)
    (S : Bool → Subalgebra ℂ A) (hFree : FreelyIndependent φ S) (a b : α → A)
    (ha : ∀ i,a i∈S false) (hb : ∀ i,b i∈S true) :
    φ (wordProd s (fun i=>a i*b i))=
      ∑ P : NCPartition s,cumulantPart φ a P*momentPart φ b (kreweras P) := by
  classical
  have hm := momentPart_sum φ (alternatingWord a b) (⊤ : NCPartition (alternatingSet s))
  rw [momentPart_top_all _ φ hφ,wordProd_alternating,Iic_top] at hm
  rw [hm]
  have hz : (∑ R : NCPartition (alternatingSet s),cumulantPart φ (alternatingWord a b) R)=
      ∑ R : NCPartition (alternatingSet s),if TagHomogeneous R.val then cumulantPart φ (alternatingWord a b) R else 0 := by
    apply Finset.sum_congr rfl
    intro R _
    by_cases h : TagHomogeneous R.val
    · rw [ite_eq_left h]
    · rw [ite_eq_right h,alternating_not_homogeneous_zero φ hφ S hFree a b ha hb R h]
  rw [hz,← Finset.sum_filter,Finset.sum_subtype (p:=fun R : NCPartition (alternatingSet s)=>TagHomogeneous R.val) _ (by simp)]
  let e : CompatiblePairs s ≃ HomogeneousAlternating s := Equiv.ofBijective _ compatibleToAlternating_bijective
  rw [← e.sum_comp]
  have he (p : CompatiblePairs s) : cumulantPart φ (alternatingWord a b) (e p).val=
      cumulantPart φ a p.1*cumulantPart φ b p.2.val :=
    alternatingUnion_cumulantPart φ a b p.1 p.2.val ((gapCompatible_iff_le _ _).mpr p.2.property)
  simp_rw [he]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  change (∑ Q : {Q : NCPartition s // Q ≤ kreweras P},cumulantPart φ a P*cumulantPart φ b Q.val)=_
  rw [← mul_sum,momentPart_sum]
  congr 1
  exact (Finset.sum_subtype (Iic (kreweras P)) (by simp) (fun Q=>cumulantPart φ b Q)).symm


end TruthMines.Core.Probability.FreeProbability
