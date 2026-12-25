/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GaussianWick
public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulants

/-! # Wick pairings refining a partition factor over its blocks -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

def pairRefineEquiv (P : Finpartition s) :
    {Q : PairPartition s // Q.val≤P} ≃ (∀ B : P.parts,PairPartition B.val) where
  toFun Q B := ⟨Q.val.val.restrict (P.subset B.property),by
    intro C hC
    rw [restrict_parts_eq_filter P Q.val.val Q.property B.val B.property,mem_filter] at hC
    exact Q.val.property C hC.1⟩
  invFun f := ⟨⟨P.bind (fun B hB=>(f ⟨B,hB⟩).val),by
    intro C hC
    obtain ⟨B,hB,hC⟩ := Finpartition.mem_bind.mp hC
    exact (f ⟨B,hB⟩).property C hC⟩,
    bind_le _ _⟩
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Finpartition.ext
    ext C
    change C∈(P.bind (fun B hB=>Q.val.val.restrict (P.subset hB))).parts ↔ C∈Q.val.val.parts
    rw [Finpartition.mem_bind]
    constructor
    · rintro ⟨B,hB,hC⟩
      rw [restrict_parts_eq_filter P Q.val.val Q.property B hB,mem_filter] at hC
      exact hC.1
    · intro hC
      obtain ⟨B,hB,hsub⟩ := Q.property hC
      exact ⟨B,hB,by rw [restrict_parts_eq_filter P Q.val.val Q.property B hB,mem_filter]; exact ⟨hC,hsub⟩⟩
  right_inv f := by
    funext B
    apply Subtype.ext
    apply Finpartition.ext
    change ((P.bind (fun C hC=>(f ⟨C,hC⟩).val)).restrict (P.subset B.property)).parts=(f B).val.parts
    rw [restrict_parts_eq_filter P _ (bind_le _ _) B.val B.property]
    ext C
    rw [mem_filter,Finpartition.mem_bind]
    constructor
    · rintro ⟨⟨E,hE,hCE⟩,hsub⟩
      obtain ⟨x,hx⟩ := (f ⟨E,hE⟩).val.nonempty_of_mem_parts hCE
      have e := P.eq_of_mem_parts hE B.property ((f ⟨E,hE⟩).val.subset hCE hx) (hsub hx)
      have ee : (⟨E,hE⟩ : P.parts)=B := Subtype.ext e
      have eparts := congrArg (fun x=>(f x).val.parts) ee
      rwa [eparts] at hCE
    · intro hC
      exact ⟨⟨B.val,B.property,hC⟩,(f B).val.subset hC⟩

theorem pairingWeight_bind {ι : Type*} [Fintype ι] (g : α→GaussianLinear ι) (P : Finpartition s)
    (f : ∀ B : P.parts,PairPartition B.val) :
    pairingWeight g ((pairRefineEquiv P).symm f).val=∏ B : P.parts,pairingWeight g (f B) := by
  classical
  unfold pairingWeight
  change (∏ C∈(P.bind (fun B hB=>(f ⟨B,hB⟩).val)).parts,blockCovariance g C)=_
  rw [Finpartition.bind_parts,Finset.prod_biUnion]
  · simp
  · rintro ⟨B,hB⟩ _ ⟨C,hC⟩ _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro D hDB hDC
    obtain ⟨x,hx⟩ := (f ⟨B,hB⟩).val.nonempty_of_mem_parts hDB
    exact hne (Subtype.ext (P.eq_of_mem_parts hB hC ((f ⟨B,hB⟩).val.subset hDB hx) ((f ⟨C,hC⟩).val.subset hDC hx)))

theorem sum_pairWeight_refine {ι : Type*} [Fintype ι] (g : α→GaussianLinear ι) (P : Finpartition s) :
    (∑ R : PairPartition s,if R.val≤P then pairingWeight g R else 0)=
      ∏ B : P.parts,∑ R : PairPartition B.val,pairingWeight g R := by
  classical
  rw [Fintype.prod_sum,← sum_filter,Finset.sum_subtype (p:=fun R : PairPartition s=>R.val≤P) _
    (by intro R; simp)]
  symm
  apply Fintype.sum_equiv (pairRefineEquiv P).symm
  intro f
  exact (pairingWeight_bind g P f).symm

end TruthMines.Core.Probability.GaussianWick
