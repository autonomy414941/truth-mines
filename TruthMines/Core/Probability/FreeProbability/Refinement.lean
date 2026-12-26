/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Noncrossing
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Complex.Basic

/-! # Noncrossing refinements are independent block partitions -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

theorem restrict_parts_eq_filter (P Q : Finpartition s) (hQP : Q≤P)
    (B : Finset α) (hB : B∈P.parts) :
    (Q.restrict (P.subset hB)).parts=Q.parts.filter (·⊆B) := by
  ext C
  rw [Finpartition.parts_restrict,mem_erase,mem_image,mem_filter]
  constructor
  · rintro ⟨hne,D,hD,rfl⟩
    obtain ⟨E,hE,hDE⟩ := hQP hD
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    have hxD := (mem_inter.mp hx).1
    have hxB := (mem_inter.mp hx).2
    have hEB := P.eq_of_mem_parts hE hB (hDE hxD) hxB
    have hDB : D⊆B := hEB ▸ hDE
    rw [inf_eq_left.mpr hDB]
    exact ⟨hD,hDB⟩
  · rintro ⟨hC,hsub⟩
    exact ⟨Q.ne_empty hC,C,hC,inf_eq_left.mpr hsub⟩

theorem nc_restrict_refinement (P Q : Finpartition s) (hQP : Q≤P) (hQ : IsNoncrossing Q)
    (B : Finset α) (hB : B∈P.parts) : IsNoncrossing (Q.restrict (P.subset hB)) := by
  rw [nc_blocks_iff] at hQ ⊢
  intro C D hC hD a b c d ha hc hb hd h₁ h₂ h₃
  rw [restrict_parts_eq_filter P Q hQP B hB,mem_filter] at hC hD
  exact hQ hC.1 hD.1 ha hc hb hd h₁ h₂ h₃

theorem bind_le (P : Finpartition s) (Q : ∀ B∈P.parts, Finpartition B) : P.bind Q≤P := by
  intro C hC
  obtain ⟨B,hB,hCB⟩ := Finpartition.mem_bind.mp hC
  exact ⟨B,hB,(Q B hB).subset hCB⟩

theorem nc_bind (P : Finpartition s) (hP : IsNoncrossing P) (Q : ∀ B∈P.parts, Finpartition B)
    (hQ : ∀ B hB, IsNoncrossing (Q B hB)) : IsNoncrossing (P.bind Q) := by
  rw [nc_blocks_iff] at hP ⊢
  intro C D hC hD a b c d ha hc hb hd h₁ h₂ h₃
  obtain ⟨B,hB,hCB⟩ := Finpartition.mem_bind.mp hC
  obtain ⟨E,hE,hDE⟩ := Finpartition.mem_bind.mp hD
  have hsubC := (Q B hB).subset hCB
  have hsubD := (Q E hE).subset hDE
  have he := hP hB hE (hsubC ha) (hsubC hc) (hsubD hb) (hsubD hd) h₁ h₂ h₃
  subst E
  exact (nc_blocks_iff _).mp (hQ B hB) hCB hDE ha hc hb hd h₁ h₂ h₃

noncomputable def refineEquiv (P : NCPartition s) :
    {Q : NCPartition s // Q≤P} ≃ (∀ B : P.val.parts, NCPartition B.val) where
  toFun Q B := ⟨Q.val.val.restrict (P.val.subset B.property),
    nc_restrict_refinement P.val Q.val.val Q.property Q.val.property B.val B.property⟩
  invFun f := ⟨⟨P.val.bind (fun B hB => (f ⟨B,hB⟩).val),
    nc_bind P.val P.property (fun B hB => (f ⟨B,hB⟩).val) (fun B hB => (f ⟨B,hB⟩).property)⟩,
    bind_le P.val (fun B hB => (f ⟨B,hB⟩).val)⟩
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finpartition.ext
    ext C
    change C∈(P.val.bind (fun B hB => Q.val.val.restrict (P.val.subset hB))).parts ↔ C∈Q.val.val.parts
    rw [Finpartition.mem_bind]
    constructor
    · rintro ⟨B,hB,hC⟩
      rw [restrict_parts_eq_filter P.val Q.val.val Q.property B hB,mem_filter] at hC
      exact hC.1
    · intro hC
      obtain ⟨B,hB,hsub⟩ := Q.property hC
      refine ⟨B,hB,?_⟩
      rw [restrict_parts_eq_filter P.val Q.val.val Q.property B hB,mem_filter]
      exact ⟨hC,hsub⟩
  right_inv f := by
    funext B
    apply Subtype.ext
    apply Finpartition.ext
    change ((P.val.bind (fun C hC => (f ⟨C,hC⟩).val)).restrict (P.val.subset B.property)).parts=(f B).val.parts
    rw [restrict_parts_eq_filter P.val _ (bind_le _ _) B.val B.property]
    ext C
    rw [mem_filter,Finpartition.mem_bind]
    constructor
    · rintro ⟨⟨E,hE,hCE⟩,hsub⟩
      obtain ⟨x,hx⟩ := (f ⟨E,hE⟩).val.nonempty_of_mem_parts hCE
      have e := P.val.eq_of_mem_parts hE B.property ((f ⟨E,hE⟩).val.subset hCE hx) (hsub hx)
      have ee : (⟨E,hE⟩ : P.val.parts)=B := Subtype.ext e
      have eparts := congrArg (fun x => (f x).val.parts) ee
      rwa [eparts] at hCE
    · intro hC
      exact ⟨⟨B.val,B.property,hC⟩,(f B).val.subset hC⟩

private theorem prod_bind_parts (P : Finpartition s) (f : ∀ B∈P.parts, Finpartition B)
    (k : Finset α→ℂ) :
    ∏ C∈(P.bind f).parts, k C=∏ B : P.parts, ∏ C∈(f B.val B.property).parts, k C := by
  classical
  rw [Finpartition.bind_parts,Finset.prod_biUnion]
  · simp
  · rintro ⟨B,hB⟩ _ ⟨C,hC⟩ _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro D hDB hDC
    obtain ⟨x,hx⟩ := (f B hB).nonempty_of_mem_parts hDB
    exact hne (Subtype.ext (P.eq_of_mem_parts hB hC ((f B hB).subset hDB hx) ((f C hC).subset hDC hx)))

theorem sum_refinement_product (P : NCPartition s) (k : Finset α→ℂ) :
    (∑ Q∈Iic P, ∏ C∈Q.val.parts, k C)=
      ∏ B : P.val.parts, ∑ R : NCPartition B.val, ∏ C∈R.val.parts, k C := by
  classical
  rw [Fintype.prod_sum]
  rw [Finset.sum_subtype (Iic P) (by intro Q; exact mem_Iic) (fun Q => ∏ C∈Q.val.parts,k C)]
  symm
  apply Fintype.sum_equiv (refineEquiv P).symm
  intro f
  change (∏ B : P.val.parts, ∏ C∈(f B).val.parts,k C)=
    ∏ C∈(P.val.bind (fun B hB => (f ⟨B,hB⟩).val)).parts,k C
  exact (prod_bind_parts P.val (fun B hB => (f ⟨B,hB⟩).val) k).symm

end TruthMines.Core.Probability.FreeProbability
