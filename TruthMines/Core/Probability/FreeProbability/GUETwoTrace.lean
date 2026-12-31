/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.GUEModel
public import Mathlib.Order.Sum.Order

/-! # Connected two-trace Wick pairings and the inverse-square variance bound

The product of expected traces consists exactly of pairings confined to their original trace cycles. A cross pair forces a connected graph and rules out its extremal tree case, since a bridge cannot be traversed just once by a closed trace walk. The full centered complex-trace variance is therefore O(N^-2).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory MvPolynomial
open scoped BigOperators
namespace TruthMines.Core.Probability.GaussianWick

open TruthMines.Core.LinearAlgebra
open Equiv TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [Fintype α] [LinearOrder α]

abbrev PairInvolution (α : Type*) :=
  {τ : Equiv.Perm α // Function.Involutive τ ∧ ∀ i,τ i≠i}

def pairingSetoid (τ : PairInvolution α) : Setoid α where
  r a b := b=a ∨ b=τ.val a
  iseqv :=
    ⟨fun _=>Or.inl rfl,
      by intro a b h; rcases h with rfl|rfl; exact Or.inl rfl; exact Or.inr (τ.property.1 a).symm,
      by intro a b c h₁ h₂; rcases h₁ with rfl|rfl <;>
         rcases h₂ with rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl (τ.property.1 a)⟩

def fromInvolutionPartition (τ : PairInvolution α) : Finpartition (univ : Finset α) := by
  classical
  exact Finpartition.ofSetSetoid (pairingSetoid τ) univ

theorem fromInvolution_part (τ : PairInvolution α) (a : α) :
    (fromInvolutionPartition τ).part a={a,τ.val a} := by
  classical
  ext b
  unfold fromInvolutionPartition
  rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp only [mem_univ,true_and,mem_insert,mem_singleton]
  rfl

def fromInvolution (τ : PairInvolution α) : FullPairing α := by
  classical
  refine ⟨fromInvolutionPartition τ,?_⟩
  intro B hB
  obtain ⟨a,ha⟩ := (fromInvolutionPartition τ).nonempty_of_mem_parts hB
  rw [← (fromInvolutionPartition τ).part_eq_of_mem hB ha,fromInvolution_part]
  simp [(τ.property.2 a).symm]

theorem fromInvolution_partner (τ : PairInvolution α) (a : α) :
    pairingPerm (fromInvolution τ) a=τ.val a := by
  have h := fromInvolution_part τ a
  change (fromInvolution τ).val.part a={a,τ.val a} at h
  have hh := (partner_exists (fromInvolution τ) (mem_univ a)).choose_spec.2 (τ.val a)
    ⟨mem_erase.mpr ⟨τ.property.2 a,mem_univ _⟩,h⟩
  exact hh.symm

def pairingEquivInvolution : FullPairing α ≃ PairInvolution α where
  toFun P := ⟨pairingPerm P,pairingPerm_sq P,partner_ne P⟩
  invFun := fromInvolution
  left_inv P := by
    apply Subtype.ext
    apply partition_eq_of_part_iff
    intro a _ b _
    rw [samePart_iff_pairingPerm,samePart_iff_pairingPerm,fromInvolution_partner]
  right_inv τ := Subtype.ext (Equiv.ext (fromInvolution_partner τ))

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]

scoped instance sumPairingLinearOrder : LinearOrder (α ⊕ β) := inferInstanceAs (LinearOrder (α ⊕ₗ β))
open scoped GaussianWick

def sumPairing (P : FullPairing α) (Q : FullPairing β) : FullPairing (α ⊕ β) :=
  fromInvolution ⟨Equiv.sumCongr (pairingPerm P) (pairingPerm Q),
    by intro i; cases i <;> simp [pairingPerm_sq],
    by intro i; cases i <;> simp [pairingPerm_apply,partner_ne]⟩

theorem sumPairing_perm (P : FullPairing α) (Q : FullPairing β) :
    pairingPerm (sumPairing P Q)=Equiv.sumCongr (pairingPerm P) (pairingPerm Q) := by
  ext i
  exact fromInvolution_partner _ i

theorem sumPairing_injective :
    Function.Injective (fun q : FullPairing α × FullPairing β => sumPairing q.1 q.2) := by
  intro p q h
  have he := congrArg pairingPerm h
  rw [sumPairing_perm,sumPairing_perm] at he
  apply Prod.ext
  · apply pairingEquivInvolution.injective
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Sum.inl.inj (congrFun (congrArg Equiv.toFun he) (.inl i))
  · apply pairingEquivInvolution.injective
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Sum.inr.inj (congrFun (congrArg Equiv.toFun he) (.inr i))

theorem sumPairing_card (P : FullPairing α) (Q : FullPairing β) :
    (sumPairing P Q).val.parts.card=P.val.parts.card+Q.val.parts.card := by
  have h₁ := pair_count P
  have h₂ := pair_count Q
  have h₃ := pair_count (sumPairing P Q)
  change 2*(sumPairing P Q).val.parts.card=Fintype.card (α⊕β) at h₃
  rw [Fintype.card_sum] at h₃
  omega

def CrossesSum (R : FullPairing (α ⊕ β)) : Prop :=
  ∃ i : α,∃ j : β,pairingPerm R (Sum.inl i)=Sum.inr j

theorem sumPairing_no_cross (P : FullPairing α) (Q : FullPairing β) :
    ¬CrossesSum (sumPairing P Q) := by
  rintro ⟨i,j,h⟩
  rw [sumPairing_perm] at h
  cases h

theorem not_cross_implies_sumPairing (R : FullPairing (α ⊕ β)) (h : ¬CrossesSum R) :
    ∃ P : FullPairing α,∃ Q : FullPairing β,sumPairing P Q=R := by
  classical
  let τ := pairingPerm R
  have hL (i : α) : ∃ j : α,τ (Sum.inl i)=Sum.inl j := by
    cases he : τ (Sum.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact False.elim (h ⟨i,j,he⟩)
  have hR (j : β) : ∃ k : β,τ (Sum.inr j)=Sum.inr k := by
    cases he : τ (Sum.inr j) with
    | inr k => exact ⟨k,rfl⟩
    | inl i =>
      have hh := congrArg τ he
      change τ (τ (.inr j))=τ (.inl i) at hh
      change pairingPerm R (pairingPerm R (.inr j))=pairingPerm R (.inl i) at hh
      rw [pairingPerm_sq R] at hh
      exact False.elim (h ⟨i,j,hh.symm⟩)
  let l : α→α := fun i=>(hL i).choose
  let r : β→β := fun j=>(hR j).choose
  have hl (i : α) : τ (.inl i)=.inl (l i) := (hL i).choose_spec
  have hr (j : β) : τ (.inr j)=.inr (r j) := (hR j).choose_spec
  have hli : Function.Involutive l := by
    intro i
    apply Sum.inl.inj (β:=β)
    rw [← hl,← hl]
    exact pairingPerm_sq R (.inl i)
  have hri : Function.Involutive r := by
    intro j
    apply Sum.inr.inj (α:=α)
    rw [← hr,← hr]
    exact pairingPerm_sq R (.inr j)
  have hln (i : α) : l i≠i := by
    intro he
    apply partner_ne R (Sum.inl i)
    change τ (Sum.inl i)=Sum.inl i
    exact (hl i).trans (congrArg Sum.inl he)
  have hrn (j : β) : r j≠j := by
    intro he
    apply partner_ne R (Sum.inr j)
    change τ (Sum.inr j)=Sum.inr j
    exact (hr j).trans (congrArg Sum.inr he)
  let P := fromInvolution ⟨hli.toPerm _,hli,hln⟩
  let Q := fromInvolution ⟨hri.toPerm _,hri,hrn⟩
  refine ⟨P,Q,?_⟩
  apply pairingEquivInvolution.injective
  apply Subtype.ext
  change pairingPerm (sumPairing P Q)=pairingPerm R
  rw [sumPairing_perm]
  ext i
  cases i with
  | inl i =>
    change Sum.inl (pairingPerm P i)=τ (.inl i)
    rw [fromInvolution_partner]
    exact (hl i).symm
  | inr j =>
    change Sum.inr (pairingPerm Q j)=τ (.inr j)
    rw [fromInvolution_partner]
    exact (hr j).symm

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv
variable {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]

open scoped GaussianWick

theorem sumCongr_pow_inl (σ : Equiv.Perm α) (τ : Equiv.Perm β) (k : ℕ) (i : α) :
    ((Equiv.sumCongr σ τ)^k) (Sum.inl i)=Sum.inl ((σ^k) i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]; rfl

theorem sumCongr_pow_inr (σ : Equiv.Perm α) (τ : Equiv.Perm β) (k : ℕ) (j : β) :
    ((Equiv.sumCongr σ τ)^k) (Sum.inr j)=Sum.inr ((τ^k) j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]; rfl

theorem sameCycle_sumCongr_inl {σ : Equiv.Perm α} {τ : Equiv.Perm β} {i j : α} (h : σ.SameCycle i j) :
    Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (Sum.inl i) (Sum.inl j) := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  exact ⟨k,by rw [zpow_natCast,sumCongr_pow_inl,hk]⟩

theorem sameCycle_sumCongr_inr {σ : Equiv.Perm α} {τ : Equiv.Perm β} {i j : β} (h : τ.SameCycle i j) :
    Equiv.Perm.SameCycle (Equiv.sumCongr σ τ) (Sum.inr i) (Sum.inr j) := by
  obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
  exact ⟨k,by rw [zpow_natCast,sumCongr_pow_inr,hk]⟩

theorem crossPairingGraph_connected (P : FullPairing (α ⊕ β)) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hσ : ∀ i j,σ.SameCycle i j) (hτ : ∀ i j,τ.SameCycle i j) (h : CrossesSum P) :
    (pairingGraph P (Equiv.sumCongr σ τ)).Connected := by
  obtain ⟨i,j,hij⟩ := h
  let γ : Equiv.Perm (α⊕β) := Equiv.sumCongr σ τ
  let q := cycleVertex P γ
  have hb : (pairingGraph P γ).Reachable (q (.inl i)) (q (.inr j)) := by
    have he := cycleVertex_step P γ (.inl i)
    rw [hij] at he
    change q (γ (.inl i))=q (.inr j) at he
    rw [← he]
    exact pairingGraph_step P γ _
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨q (.inl i),?_⟩
  intro v
  induction v using Quotient.inductionOn with
  | h k =>
    cases k with
    | inl k => exact pairingGraph_reachable_of_sameCycle P γ (sameCycle_sumCongr_inl (hσ i k))
    | inr k => exact hb.trans (pairingGraph_reachable_of_sameCycle P γ (sameCycle_sumCongr_inr (hτ j k)))

theorem crossPairing_cycle_bound (P : FullPairing (α ⊕ β)) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (hσ : ∀ i j,σ.SameCycle i j) (hτ : ∀ i j,τ.SameCycle i j) (h : CrossesSum P) :
    Nat.card (PairCycleVertex P (Equiv.sumCongr σ τ))≤P.val.parts.card := by
  classical
  let γ : Equiv.Perm (α⊕β) := Equiv.sumCongr σ τ
  let q := cycleVertex P γ
  have hc := crossPairingGraph_connected P σ τ hσ hτ h
  have hb := cycleVertices_card_bound P γ hc
  by_contra! hn
  have heq : Nat.card (PairCycleVertex P γ)=P.val.parts.card+1 := by
    change P.val.parts.card<Nat.card (PairCycleVertex P γ) at hn
    omega
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨_,hinj,_⟩ := pairingGraph_tree_of_max P γ hc heq
  let e := pairingEdge P γ (.inl i)
  let G := (pairingGraph P γ).deleteEdges {e}
  have hstep (l : α) (hl : l≠i) : G.Reachable (q (.inl l)) (q (γ (.inl l))) := by
    apply pairingGraph_step_avoid
    apply pairingEdge_ne_of_part_ne P γ hinj
    intro he
    rcases (samePart_iff_pairingPerm P (.inl i) (.inl l)).mp he.symm with h|h
    · exact hl (Sum.inl.inj h)
    · rw [hij] at h; cases h
  have hex : ∃ k : ℕ, (σ^k) (σ i)=i := (hσ (σ i) i).exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (σ^k) (σ i)=i := Nat.find_spec hex
  have hreach (l : ℕ) (hl : l≤k) :
      G.Reachable (q (.inl (σ i))) (q (.inl ((σ^l) (σ i)))) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact (ih (by omega)).trans (hstep ((σ^l) (σ i)) (Nat.find_min hex (by omega)))
  have hr := hreach k le_rfl
  rw [hk] at hr
  have hh := cycleVertex_step P γ (.inl i)
  rw [hij] at hh
  change q (.inl (σ i))=q (.inr j) at hh
  rw [hh] at hr
  have hbridge := pairingEdge_bridge P γ hc heq (.inl i)
  rw [hij] at hbridge
  exact hbridge hr.symm

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
open scoped GaussianWick
variable {α β ι : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β] [Fintype ι] [DecidableEq ι]

private theorem fixedColor_card_generic {κ : Type*} [Fintype κ] (N : ℕ) (σ : Equiv.Perm κ) :
    Nat.card {x : κ→Fin N // x∘σ=x}=N^Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  classical
  rw [Nat.card_congr (TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.fixedColorEquiv (N:=N) σ)]
  letI : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.card_eq_fintype_card]

private def fixedColorSumEquiv (N : ℕ) (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    {x : α⊕β→Fin N // x∘(Equiv.sumCongr σ τ)=x} ≃
      {x : α→Fin N // x∘σ=x} × {x : β→Fin N // x∘τ=x} where
  toFun x := ⟨⟨fun i=>x.val (.inl i),funext (fun i=>congrFun x.property (.inl i))⟩,
    ⟨fun i=>x.val (.inr i),funext (fun i=>congrFun x.property (.inr i))⟩⟩
  invFun q := ⟨Sum.elim q.1.val q.2.val,funext (fun i=>by cases i with
    | inl i => exact congrFun q.1.property i
    | inr i => exact congrFun q.2.property i)⟩
  left_inv x := Subtype.ext (funext (fun i=>by cases i <;> rfl))
  right_inv q := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

private theorem sumPairing_vertex_factor (N : ℕ) (P : FullPairing α) (Q : FullPairing β)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) :
    N^Nat.card (PairCycleVertex (sumPairing P Q) (Equiv.sumCongr σ τ))=
      N^Nat.card (PairCycleVertex P σ)*N^Nat.card (PairCycleVertex Q τ) := by
  unfold PairCycleVertex
  rw [sumPairing_perm]
  have h : (Equiv.sumCongr σ τ : Equiv.Perm (α⊕β))*(Equiv.sumCongr (pairingPerm P) (pairingPerm Q))=
      Equiv.sumCongr (σ*pairingPerm P) (τ*pairingPerm Q) := by ext i; cases i <;> rfl
  rw [h,← fixedColor_card_generic,← fixedColor_card_generic,← fixedColor_card_generic]
  rw [Nat.card_congr (fixedColorSumEquiv N (σ*pairingPerm P) (τ*pairingPerm Q)),Nat.card_prod]

theorem sumPairing_colorRespect (P : FullPairing α) (Q : FullPairing β)
    (c : α→ι) (d : β→ι) :
    colorRespect (sumPairing P Q) (Sum.elim c d) ↔ colorRespect P c ∧ colorRespect Q d := by
  unfold colorRespect
  rw [sumPairing_perm]
  constructor
  · intro h
    exact ⟨fun i=>h (.inl i),fun j=>h (.inr j)⟩
  · rintro ⟨h₁,h₂⟩ i
    cases i with
    | inl i => exact h₁ i
    | inr j => exact h₂ j

noncomputable def traceTerm (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (P : FullPairing α) : ℂ :=
  if colorRespect P c then (N:ℂ)^Nat.card (PairCycleVertex P γ)*((N:ℂ)⁻¹)^P.val.parts.card else 0

theorem sumPairing_traceTerm (N : ℕ) (P : FullPairing α) (Q : FullPairing β)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (c : α→ι) (d : β→ι) :
    traceTerm N (Equiv.sumCongr σ τ) (Sum.elim c d) (sumPairing P Q)=
      traceTerm N σ c P*traceTerm N τ d Q := by
  classical
  unfold traceTerm
  by_cases hc : colorRespect P c <;> by_cases hd : colorRespect Q d
  · rw [if_pos ((sumPairing_colorRespect P Q c d).mpr ⟨hc,hd⟩),if_pos hc,if_pos hd,sumPairing_card,pow_add]
    have h := congrArg (fun n : ℕ=>(n:ℂ)) (sumPairing_vertex_factor N P Q σ τ)
    simp only [Nat.cast_pow,Nat.cast_mul] at h
    rw [h]
    ring
  · rw [if_pos hc,if_neg hd,if_neg (fun h=>hd ((sumPairing_colorRespect P Q c d).mp h).2),mul_zero]
  · rw [if_neg hc,if_pos hd,if_neg (fun h=>hc ((sumPairing_colorRespect P Q c d).mp h).1),zero_mul]
  · rw [if_neg hc,if_neg hd,if_neg (fun h=>hc ((sumPairing_colorRespect P Q c d).mp h).1),mul_zero]

local instance (P : FullPairing (α⊕β)) : Decidable (CrossesSum P) := Classical.propDecidable _

theorem permTrace_covariance_connected (N : ℕ) [NeZero N] (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (c : α→ι) (d : β→ι) :
    (∫ z,permTrace (fun i=>gueMatrix N z (c i)) σ *
      permTrace (fun j=>gueMatrix N z (d j)) τ ∂iidComplexGaussian (GUECoordinates ι N)) -
    (∫ z,permTrace (fun i=>gueMatrix N z (c i)) σ ∂iidComplexGaussian (GUECoordinates ι N)) *
    (∫ z,permTrace (fun j=>gueMatrix N z (d j)) τ ∂iidComplexGaussian (GUECoordinates ι N)) =
    ∑ P : FullPairing (α⊕β),if CrossesSum P then traceTerm N (Equiv.sumCongr σ τ) (Sum.elim c d) P else 0 := by
  classical
  have hsum (z : GUECoordinates ι N→ℂ) :
      permTrace (fun i=>gueMatrix N z (c i)) σ * permTrace (fun j=>gueMatrix N z (d j)) τ =
        permTrace (fun k=>gueMatrix N z (Sum.elim c d k)) (Equiv.sumCongr σ τ) := by
    rw [← permTrace_sum]
    congr 1
    funext k
    cases k <;> rfl
  simp_rw [hsum,expectation_permTrace]
  change (∑ P,traceTerm N (Equiv.sumCongr σ τ) (Sum.elim c d) P) -
    (∑ P,traceTerm N σ c P)*(∑ Q,traceTerm N τ d Q)=_
  let S : Finset (FullPairing (α⊕β)) :=
    (univ : Finset (FullPairing α × FullPairing β)).image (fun q=>sumPairing q.1 q.2)
  have hS (P : FullPairing (α⊕β)) : P∈S ↔ ¬CrossesSum P := by
    constructor
    · intro h
      obtain ⟨⟨P,Q⟩,_,rfl⟩ := mem_image.mp h
      exact sumPairing_no_cross P Q
    · intro h
      obtain ⟨A,B,rfl⟩ := not_cross_implies_sumPairing P h
      exact mem_image.mpr ⟨(A,B),mem_univ _,rfl⟩
  have hsumS :
      (∑ P∈S,traceTerm N (Equiv.sumCongr σ τ) (Sum.elim c d) P) =
      (∑ P,traceTerm N σ c P)*(∑ Q,traceTerm N τ d Q) := by
    rw [Finset.sum_image (fun _ _ _ _ h=>sumPairing_injective h)]
    simp_rw [sumPairing_traceTerm]
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    rw [← sum_mul]
  have htotal := sum_sdiff (f:=traceTerm N (Equiv.sumCongr σ τ) (Sum.elim c d)) (subset_univ S)
  rw [← hsumS,← htotal,add_sub_cancel_right]
  rw [← Finset.sum_filter]
  congr 1
  ext P
  simp [hS]

end TruthMines.Core.Probability.GaussianWick

namespace TruthMines.Core.Probability.GaussianWick
open Equiv Matrix Filter MeasureTheory
open scoped GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
open TruthMines.Core.LinearAlgebra
variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [DecidableEq ι]
local instance (P : FullPairing (α⊕α)) : Decidable (CrossesSum P) := Classical.propDecidable _

def normalizedPermTrace (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (z : GUECoordinates ι N→ℂ) : ℂ :=
  (N:ℂ)⁻¹*permTrace (fun i=>gueMatrix N z (c i)) γ

theorem normalizedPermTrace_realize (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (z : GUECoordinates ι N→ℂ) :
    realize (C ((N:ℂ)⁻¹)*tracePolynomial N γ c) z=normalizedPermTrace N γ c z := by
  simp only [realize,map_mul,eval_C,normalizedPermTrace]
  rw [← tracePolynomial_realize]
  rfl

theorem normalizedPermTrace_integrable (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) :
    Integrable (normalizedPermTrace N γ c) (iidComplexGaussian (GUECoordinates ι N)) := by
  simpa only [show normalizedPermTrace N γ c=
      realize (C ((N:ℂ)⁻¹)*tracePolynomial N γ c) from funext (fun z=>(normalizedPermTrace_realize N γ c z).symm)]
    using realize_integrable (C ((N:ℂ)⁻¹)*tracePolynomial N γ c)

theorem star_normalizedPermTrace (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) (z : GUECoordinates ι N→ℂ) :
    star (normalizedPermTrace N γ c z)=normalizedPermTrace N γ⁻¹ (c∘γ.symm) z := by
  unfold normalizedPermTrace
  rw [star_mul,star_permTrace]
  simp only [star_inv₀,star_natCast]
  rw [mul_comm]
  congr 1
  congr 1
  funext t
  exact gueMatrix_hermitian N z (c (γ.symm t))

theorem normalizedPermTrace_mul_integrable (N : ℕ) (γ τ : Equiv.Perm α) (c d : α→ι) :
    Integrable (fun z=>normalizedPermTrace N γ c z*normalizedPermTrace N τ d z)
      (iidComplexGaussian (GUECoordinates ι N)) := by
  let p := C ((N:ℂ)⁻¹)*tracePolynomial N γ c
  let q := C ((N:ℂ)⁻¹)*tracePolynomial N τ d
  have he : (fun z=>normalizedPermTrace N γ c z*normalizedPermTrace N τ d z)=realize (p*q) := by
    funext z
    rw [← normalizedPermTrace_realize,← normalizedPermTrace_realize]
    simp [realize,p,q]
  rw [he]
  exact realize_integrable _

theorem normalizedPermTrace_covariance (N : ℕ) [NeZero N] (γ τ : Equiv.Perm α) (c d : α→ι) :
    let μ := iidComplexGaussian (GUECoordinates ι N)
    (∫ z,normalizedPermTrace N γ c z*normalizedPermTrace N τ d z ∂μ) -
      (∫ z,normalizedPermTrace N γ c z ∂μ)*(∫ z,normalizedPermTrace N τ d z ∂μ) =
      ((N:ℂ)⁻¹)^2 * ∑ P : FullPairing (α⊕α),if CrossesSum P then
        traceTerm N (Equiv.sumCongr γ τ) (Sum.elim c d) P else 0 := by
  dsimp
  have h := permTrace_covariance_connected N γ τ c d
  simp_rw [normalizedPermTrace,show ∀ a b : ℂ, (N:ℂ)⁻¹*a*((N:ℂ)⁻¹*b)=
    ((N:ℂ)⁻¹)^2*(a*b) from fun _ _=>by ring,integral_const_mul]
  simp_rw [show ∀ a b : ℂ,(N:ℂ)⁻¹*a*((N:ℂ)⁻¹*b)=((N:ℂ)⁻¹)^2*(a*b) from fun _ _=>by ring]
  rw [← mul_sub,h]

theorem centered_trace_square (N : ℕ) (γ : Equiv.Perm α) (c : α→ι) :
    let μ := iidComplexGaussian (GUECoordinates ι N)
    let f := normalizedPermTrace N γ c
    let m := ∫ z,f z ∂μ
    Integrable (fun z=>‖f z-m‖^2) μ ∧
      Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ) =
      (∫ z,f z*normalizedPermTrace N γ⁻¹ (c∘γ.symm) z ∂μ) -
        m*(∫ z,normalizedPermTrace N γ⁻¹ (c∘γ.symm) z ∂μ) := by
  dsimp
  let μ := iidComplexGaussian (GUECoordinates ι N)
  let f := normalizedPermTrace N γ c
  let g := normalizedPermTrace N γ⁻¹ (c∘γ.symm)
  let m := ∫ z,f z ∂μ
  let k := ∫ z,g z ∂μ
  have hf : Integrable f μ := normalizedPermTrace_integrable ..
  have hg : Integrable g μ := normalizedPermTrace_integrable ..
  have hfg : Integrable (fun z=>f z*g z) μ := normalizedPermTrace_mul_integrable ..
  have hstar (z) : star (f z)=g z := star_normalizedPermTrace N γ c z
  have hmk : star m=k := by
    symm
    unfold k m
    simp_rw [← hstar]
    exact integral_conj
  have hpoint (z) : Complex.ofReal (‖f z-m‖^2)=f z*g z-k*f z-m*g z+m*k := by
    rw [← complex_mul_star_eq_norm_sq,star_sub,hstar,hmk]
    ring
  have hI : Integrable (fun z=>Complex.ofReal (‖f z-m‖^2)) μ := by
    simp_rw [hpoint]
    exact ((hfg.sub (hf.const_mul k)).sub (hg.const_mul m)).add (integrable_const _)
  have hIr : Integrable (fun z=>‖f z-m‖^2) μ := by
    have hh := hI.re
    have he : (fun z=>RCLike.re (Complex.ofReal (‖f z-m‖^2)))=(fun z=>‖f z-m‖^2) := by
      funext z
      exact Complex.ofReal_re _
    change Integrable (fun z=>RCLike.re (Complex.ofReal (‖f z-m‖^2))) μ at hh
    rwa [he] at hh
  refine ⟨hIr,?_⟩
  change Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ)=(∫ z,f z*g z ∂μ)-m*k
  rw [← integral_complex_ofReal]
  simp_rw [hpoint]
  have h₁ : Integrable (fun z=>k*f z) μ := hf.const_mul k
  have h₂ : Integrable (fun z=>m*g z) μ := hg.const_mul m
  have h₃ : Integrable (fun z=>f z*g z-k*f z) μ := hfg.sub h₁
  have h₄ : Integrable (fun z=>f z*g z-k*f z-m*g z) μ := h₃.sub h₂
  rw [integral_add h₄ (integrable_const (m*k)),integral_sub h₃ h₂,integral_sub hfg h₁,
    integral_const_mul,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change (∫ z,f z*g z ∂μ)-k*m-m*k+m*k=(∫ z,f z*g z ∂μ)-m*k
  ring

theorem normalized_trace_variance_bound (N : ℕ) [NeZero N] (γ : Equiv.Perm α)
    (hγ : ∀ i j,γ.SameCycle i j) (c : α→ι) :
    let μ := iidComplexGaussian (GUECoordinates ι N)
    let f := normalizedPermTrace N γ c
    let m := ∫ z,f z ∂μ
    (∫ z,‖f z-m‖^2 ∂μ) ≤ (Fintype.card (FullPairing (α⊕α)):ℝ)/(N:ℝ)^2 := by
  classical
  dsimp
  let μ := iidComplexGaussian (GUECoordinates ι N)
  let f := normalizedPermTrace N γ c
  let m := ∫ z,f z ∂μ
  let d := c∘γ.symm
  let σ := Equiv.sumCongr γ γ⁻¹
  have hn : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  have hnR : (1:ℝ)≤N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hi : 0≤(∫ z,‖f z-m‖^2 ∂μ) := integral_nonneg (fun _=>sq_nonneg _)
  have hc := (centered_trace_square N γ c).2
  rw [normalizedPermTrace_covariance] at hc
  calc
    _ = ‖Complex.ofReal (∫ z,‖f z-m‖^2 ∂μ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg hi]
    _ = ‖((N:ℂ)⁻¹)^2*∑ P : FullPairing (α⊕α),if CrossesSum P then traceTerm N σ (Sum.elim c d) P else 0‖ :=
      congrArg norm hc
    _ ≤ ∑ P : FullPairing (α⊕α), ((N:ℝ)^2)⁻¹ := by
      rw [mul_sum]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro P _
      by_cases h : CrossesSum P
      · rw [if_pos h]
        unfold traceTerm
        by_cases hcolor : colorRespect P (Sum.elim c d)
        · rw [if_pos hcolor]
          have he := crossPairing_cycle_bound P γ γ⁻¹ hγ (fun i j=>(hγ i j).inv) h
          change Nat.card (PairCycleVertex P σ)≤P.val.parts.card at he
          rw [show ((N:ℂ)⁻¹)^2*((N:ℂ)^Nat.card (PairCycleVertex P σ)*((N:ℂ)⁻¹)^P.val.parts.card)=
            (N:ℂ)^Nat.card (PairCycleVertex P σ)*((N:ℂ)⁻¹)^(P.val.parts.card+2)
            by rw [pow_add]; ring]
          rw [pow_inverse_normalize _ hn (by omega),norm_pow,norm_inv,Complex.norm_natCast,← inv_pow]
          apply pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hnR)
          omega
        · simp [hcolor]
      · simp [h]
    _ = _ := by simp [div_eq_mul_inv]

end TruthMines.Core.Probability.GaussianWick
