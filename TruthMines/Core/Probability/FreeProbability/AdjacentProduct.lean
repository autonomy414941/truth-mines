/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.Singleton
public import TruthMines.Core.Probability.FreeProbability.AdjacentContraction

/-! # Cumulants with two adjacent factors multiplied

Identifying neighboring entries is left adjoint to expanding their
common block in the refinement order. Applying actual moment–cumulant
inversion to that relation gives the exact product-as-argument formula,
the adjacent-pair case of Nica–Speicher Theorem 11.12.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability

variable {α : Type*} [LinearOrder α] {s : Finset α}
variable {A : Type*} [Ring A] [Algebra ℂ A]

def expandedBlock (i j : α) (B : Finset α) : Finset α :=
  if i∈B then insert j B else B

theorem expandedBlock_erase {i j : α} {B : Finset α} (hj : j∉B) :
    (expandedBlock i j B).erase j=B := by
  unfold expandedBlock
  split_ifs
  · simp [erase_insert,hj]
  · exact erase_eq_of_notMem hj

theorem expand_part_eq_block {i j : α} (Q : NCPartition (s.erase j)) (hij : adjacentIn s i j)
    {B : Finset α} (hB : B∈Q.val.parts) {a : α} (ha : a∈B) :
    (expand Q.val i j).part a=expandedBlock i j B := by
  have haE := Q.val.subset hB ha
  have haS := (mem_erase.mp haE).2
  have hane := (mem_erase.mp haE).1
  have hqa := Q.val.part_eq_of_mem hB ha
  have hchar (x : α) : x∈(expand Q.val i j).part a ↔ x∈s ∧ retractAt i j x∈B := by
    constructor
    · intro hx
      have hxS := (expand Q.val i j).part_subset a hx
      have he := ((expand Q.val i j).mem_part_iff_part_eq_part hxS haS).1 hx
      have hh := (expand_part_eq_iff Q.val i hxS haS).1 he
      have hra : retractAt i j a=a := by simp [retractAt,hane]
      rw [hra,hqa] at hh
      exact ⟨hxS,(Q.val.part_eq_iff_mem hB).1 hh⟩
    · rintro ⟨hxS,hx⟩
      apply ((expand Q.val i j).mem_part_iff_part_eq_part hxS haS).2
      apply (expand_part_eq_iff Q.val i hxS haS).2
      rw [Q.val.part_eq_of_mem hB hx]
      simp [retractAt,hane,hqa]
  ext x
  rw [hchar]
  have hjB : j∉B := fun h => (mem_erase.mp (Q.val.subset hB h)).1 rfl
  have hsub : B⊆s := fun y hy => (mem_erase.mp (Q.val.subset hB hy)).2
  by_cases he : x=j
  · subst x
    by_cases hi : i∈B
    · simp [expandedBlock,hi,retractAt,hij.2.1]
    · simp [expandedBlock,hi,retractAt,hjB]
  · by_cases hi : i∈B
    · simp [expandedBlock,hi,retractAt,he]
      exact fun h => hsub h
    · simp [expandedBlock,hi,retractAt,he]
      exact fun h => hsub h

theorem expand_parts_eq_image {i j : α} (Q : NCPartition (s.erase j)) (hij : adjacentIn s i j) :
    (expandNC Q hij).val.parts=Q.val.parts.image (expandedBlock i j) := by
  ext C
  rw [mem_image]
  constructor
  · intro hC
    obtain ⟨a,ha⟩ := (expandNC Q hij).val.nonempty_of_mem_parts hC
    have haS := (expandNC Q hij).val.subset hC ha
    have hpa : (expand Q.val i j).part a=C :=
      (expandNC Q hij).val.part_eq_of_mem hC ha
    have hr : retractAt i j a∈s.erase j := retractAt_mem hij haS
    have hra : (expand Q.val i j).part (retractAt i j a)=C := by
      by_cases he : a=j
      · have hh := (expand_part_eq_iff Q.val i hij.1 haS).2
          (show Q.val.part (retractAt i j i)=Q.val.part (retractAt i j a) by
            simp [retractAt,he,hij.2.2.1.ne])
        simpa [retractAt,he] using hh.trans hpa
      · simpa [retractAt,he] using hpa
    let B := Q.val.part (retractAt i j a)
    have hB : B∈Q.val.parts := Q.val.part_mem.mpr hr
    have hh := expand_part_eq_block Q hij hB (Q.val.mem_part hr)
    exact ⟨B,hB,hh.symm.trans hra⟩
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨a,ha⟩ := Q.val.nonempty_of_mem_parts hB
    have haS := (mem_erase.mp (Q.val.subset hB ha)).2
    rw [← expand_part_eq_block Q hij hB ha]
    exact (expandNC Q hij).val.part_mem.mpr haS

theorem momentPart_expand {i j : α} (φ : A→ₗ[ℂ] ℂ) (x : α→A)
    (Q : NCPartition (s.erase j)) (hij : adjacentIn s i j) :
    momentPart φ x (expandNC Q hij)=
      momentPart φ (Function.update x i (x i*x j)) Q := by
  unfold momentPart
  rw [expand_parts_eq_image Q hij,Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro B hB
    have hjB : j∉B := fun h => (mem_erase.mp (Q.val.subset hB h)).1 rfl
    have hsub : B⊆s := fun a ha => (mem_erase.mp (Q.val.subset hB ha)).2
    by_cases hi : i∈B
    · rw [expandedBlock,if_pos hi]
      have hadj : adjacentIn (insert j B) i j := by
        refine ⟨mem_insert_of_mem hi,mem_insert_self _ _,hij.2.2.1,?_⟩
        intro a ha
        rcases mem_insert.mp ha with e|e
        · exact Or.inr (e ▸ le_rfl)
        · exact hij.2.2.2 _ (hsub e)
      rw [wordProd_adjacent_merge x hadj,erase_insert hjB]
    · rw [expandedBlock,if_neg hi]
      congr 1
      apply wordProd_congr
      intro a ha
      symm
      exact Function.update_of_ne (fun e : a=i => hi (e ▸ ha)) _ _
  · intro B hB C hC he
    have hB' : j∉B := fun h => (mem_erase.mp (Q.val.subset hB h)).1 rfl
    have hC' : j∉C := fun h => (mem_erase.mp (Q.val.subset hC h)).1 rfl
    have hh := congrArg (Finset.erase · j) he
    rwa [expandedBlock_erase hB',expandedBlock_erase hC'] at hh

/-- The adjacent-product formula on every noncrossing partition.
The sum is over actual partitions whose contraction equals the chosen
partition of the smaller ordered set. -/
theorem cumulantPart_adjacent_product {i j : α} (φ : A→ₗ[ℂ] ℂ) (x : α→A)
    (Q : NCPartition (s.erase j)) (hij : adjacentIn s i j) :
    cumulantPart φ (Function.update x i (x i*x j)) Q=
      ∑ P∈(univ : Finset (NCPartition s)).filter (fun P => collapseNC P hij=Q),
        cumulantPart φ x P := by
  classical
  let F (R : NCPartition (s.erase j)) :=
    ∑ P∈(univ : Finset (NCPartition s)).filter (fun P => collapseNC P hij=R),
      cumulantPart φ x P
  let g : NCPartition (s.erase j)→ℂ := momentPart φ (Function.update x i (x i*x j))
  have hF (R : NCPartition (s.erase j)) : g R=∑ S∈Iic R,F S := by
    change momentPart φ (Function.update x i (x i*x j)) R=_
    rw [← momentPart_expand φ x R hij,momentPart_sum]
    have he : Iic (expandNC R hij)=
        (univ : Finset (NCPartition s)).filter (fun P => collapseNC P hij≤R) := by
      ext P
      simp only [mem_Iic,mem_filter,mem_univ,true_and,collapseNC_le_iff]
    rw [he,Finset.sum_filter]
    simp only [F,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro P _
    rw [Finset.sum_ite_eq]
    simp only [mem_Iic]
  have hh := IncidenceAlgebra.moebius_inversion_bot F g hF Q
  exact hh.symm

/-- The ordinary free cumulant of a word with an adjacent product as
an argument is the sum over noncrossing partitions joined by that
identification. -/
theorem freeCum_adjacent_product {i j : α} (φ : A→ₗ[ℂ] ℂ) (x : α→A)
    (hij : adjacentIn s i j) :
    freeCum φ (Function.update x i (x i*x j)) (s.erase j)=
      ∑ P∈(univ : Finset (NCPartition s)).filter
        (fun P => collapseNC P hij=(⊤ : NCPartition (s.erase j))),cumulantPart φ x P :=
  cumulantPart_adjacent_product φ x ⊤ hij

end TruthMines.Core.Probability.FreeProbability
