/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Refinement
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Algebra.Basic

/-! # Actual free cumulants and the multiplicative moment–cumulant formula -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability
variable {α : Type*} [LinearOrder α] {s : Finset α}

open IncidenceAlgebra

private noncomputable def mobiusTransform {X : Type*} [PartialOrder X] [OrderBot X]
    [LocallyFiniteOrder X] [DecidableEq X] (g : X→ℂ) (P : X) : ℂ :=
  ∑ Q∈Iic P, mu ℂ Q P*g Q

private theorem mobiusTransform_moment {X : Type*} [PartialOrder X] [OrderBot X]
    [LocallyFiniteOrder X] [DecidableEq X] [DecidableLE X] (g : X→ℂ) (P : X) :
    g P=∑ Q∈Iic P, mobiusTransform g Q := by
  let row : IncidenceAlgebra ℂ X := ⟨fun x y => if x≤y then g y else 0,fun _ _ h => if_neg h⟩
  have he : (row*mu ℂ)*zeta ℂ=row := by rw [mul_assoc,mu_mul_zeta,mul_one]
  have h := congrArg (fun (f : IncidenceAlgebra ℂ X) => f (⊥:X) P) he
  have hr (Q : X) : row ⊥ Q=g Q := if_pos bot_le
  rw [hr] at h
  simp only [mul_apply,Icc_bot] at h
  have hrow (Q : X) : (∑ x∈Iic Q, row ⊥ x*mu ℂ x Q)=mobiusTransform g Q := by
    simp_rw [hr,mul_comm (g _)]
    rfl
  rw [sum_congr rfl (fun Q hQ => by rw [zeta_of_le (mem_Iic.mp hQ),mul_one,hrow])] at h
  exact h.symm

variable {A : Type*} [Ring A] [Algebra ℂ A]

def wordProd (s : Finset α) (x : α→A) : A :=
  (s.sort.map x).prod

def momentPart (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s) : ℂ :=
  ∏ B∈P.val.parts, φ (wordProd B x)

def cumulantPart (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s) : ℂ :=
  ∑ Q∈Iic P, IncidenceAlgebra.mu ℂ Q P * momentPart φ x Q

def freeCum (φ : A→ₗ[ℂ] ℂ) (x : α→A) (s : Finset α) : ℂ :=
  cumulantPart φ x (⊤ : NCPartition s)

theorem momentPart_sum (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s) :
    momentPart φ x P=∑ Q∈Iic P,cumulantPart φ x Q :=
  mobiusTransform_moment _ P

theorem top_parts_nonempty (s : Finset α) (hs : s.Nonempty) :
    (⊤ : Finpartition s).parts={s} := by
  have hsub := Finpartition.parts_top_subset s
  obtain ⟨B,hB⟩ := (⊤ : Finpartition s).parts_nonempty hs.ne_empty
  have he := mem_singleton.mp (hsub hB)
  apply Finset.Subset.antisymm hsub
  intro C hC
  have hCB : C=B := (mem_singleton.mp hC).trans he.symm
  rw [hCB]
  exact hB

theorem momentPart_top (φ : A→ₗ[ℂ] ℂ) (x : α→A) (s : Finset α) (hs : s.Nonempty) :
    momentPart φ x (⊤ : NCPartition s)=φ (wordProd s x) := by
  unfold momentPart
  change (∏ B∈(⊤ : Finpartition s).parts,φ (wordProd B x))=_
  rw [top_parts_nonempty s hs,Finset.prod_singleton]

theorem proper_part_card_lt (P : NCPartition s) (hP : P≠⊤)
    (B : Finset α) (hB : B∈P.val.parts) : B.card<s.card := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨P.val.subset hB,?_⟩
  intro he
  have hs : s.Nonempty := he ▸ P.val.nonempty_of_mem_parts hB
  apply hP
  apply Subtype.ext
  apply Finpartition.ext
  change P.val.parts=(⊤ : Finpartition s).parts
  rw [top_parts_nonempty s hs]
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨he ▸ hB,?_⟩
  intro C hC
  obtain ⟨a,ha⟩ := P.val.nonempty_of_mem_parts hC
  exact P.val.eq_of_mem_parts hC (he ▸ hB) ha (P.val.subset hC ha)

theorem cumulantPart_factor (φ : A→ₗ[ℂ] ℂ) (x : α→A) (P : NCPartition s) :
    cumulantPart φ x P=∏ B∈P.val.parts,freeCum φ x B := by
  classical
  suffices H : ∀ n : ℕ, ∀ s : Finset α, s.card=n → ∀ P : NCPartition s,
      cumulantPart φ x P=∏ B∈P.val.parts,freeCum φ x B from H s.card s rfl P
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hn
    let m (P : NCPartition s) := (Iic P).card
    have hwf : WellFounded (fun P Q : NCPartition s => m P<m Q) := (measure m).wf
    intro P
    induction P using hwf.induction with
    | h P ihP =>
      by_cases hp : P=⊤
      · subst P
        by_cases hs : s.Nonempty
        · change cumulantPart φ x (⊤ : NCPartition s)=∏ B∈(⊤ : Finpartition s).parts,freeCum φ x B
          rw [top_parts_nonempty s hs,Finset.prod_singleton]
          rfl
        · have h0 : s=∅ := not_nonempty_iff_eq_empty.mp hs
          subst s
          have hparts (R : Finpartition (∅:Finset α)) : R.parts=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro B hB
            exact R.ne_empty hB (Finset.subset_empty.mp (R.subset hB))
          have hU : ∀ Q : NCPartition (∅:Finset α), Q=(⊤ : NCPartition (∅:Finset α)) := by
            intro Q
            apply Subtype.ext
            apply Finpartition.ext
            exact (hparts Q.val).trans (hparts ⊤).symm
          have hpartsTop : (⊤ : Finpartition (∅:Finset α)).parts=∅ := hparts ⊤
          have hm := momentPart_sum φ x (⊤ : NCPartition (∅:Finset α))
          have hI : Iic (⊤ : NCPartition (∅:Finset α))={⊤} := by
            ext Q; simp [hU]
          rw [hI,Finset.sum_singleton] at hm
          unfold momentPart at hm
          change (∏ B∈(⊤ : Finpartition (∅:Finset α)).parts,φ (wordProd B x))=_ at hm
          rw [hpartsTop,Finset.prod_empty] at hm
          change cumulantPart φ x (⊤ : NCPartition (∅:Finset α))=∏ B∈(⊤ : Finpartition (∅:Finset α)).parts,freeCum φ x B
          rw [hpartsTop,Finset.prod_empty]
          exact hm.symm
      · have houter : momentPart φ x P=∑ Q∈Iic P, ∏ C∈Q.val.parts,freeCum φ x C := by
          rw [sum_refinement_product]
          unfold momentPart
          rw [← Finset.prod_attach]
          apply Finset.prod_congr rfl
          intro B _
          have hcard := proper_part_card_lt P hp B.val B.property
          have hm := momentPart_sum φ x (⊤ : NCPartition B.val)
          rw [momentPart_top φ x B.val (P.val.nonempty_of_mem_parts B.property),Iic_top] at hm
          rw [hm]
          exact Finset.sum_congr rfl (fun R _ => ih B.val.card (hcard.trans_le hn.le) B.val rfl R)
        have hm := momentPart_sum φ x P
        have he : ∑ Q∈(Iic P).erase P,cumulantPart φ x Q =
            ∑ Q∈(Iic P).erase P,∏ C∈Q.val.parts,freeCum φ x C := by
          apply Finset.sum_congr rfl
          intro Q hQ
          have hlt : Q<P := lt_of_le_of_ne (mem_Iic.mp (mem_erase.mp hQ).2) (mem_erase.mp hQ).1
          apply ihP Q
          apply card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun Y hY => mem_Iic.mpr ((mem_Iic.mp hY).trans hlt.le),?_⟩
          intro h
          have hmem : P∈Iic Q := h.symm ▸ mem_Iic.mpr le_rfl
          exact hlt.not_ge (mem_Iic.mp hmem)
        rw [← Finset.sum_erase_add _ _ (mem_Iic.mpr le_rfl)] at hm houter
        rw [he] at hm
        exact add_left_cancel (hm.symm.trans houter)

end TruthMines.Core.Probability.FreeProbability
