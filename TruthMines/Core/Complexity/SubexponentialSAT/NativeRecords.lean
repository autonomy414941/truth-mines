module

public import TruthMines.Core.Complexity.SubexponentialSAT.DenseState
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterOccurrenceScan

/-! Exact semantic link between the scanned occurrence table and each
native clause, including empty clauses and repeated literals. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Sparsification Finset
open FiniteStackTM2.Structured RegisterOccurrenceSearch

variable {S A : Type} [DecidableEq S] [DecidableEq A]

noncomputable def Labeling.indexedClause {φ : CNF} {d : ℕ} (L : Labeling φ d) (j : Fin φ.length) :
    Finset (Fin (2*d)) := (L.clause j).map (signedIndex d).toEmbedding

theorem Labeling.indexedClause_width {φ : CNF} {d : ℕ} (L : Labeling φ d) (j : Fin φ.length) :
    (L.indexedClause j).card≤φ[j.val].length := by
  rw [Labeling.indexedClause,card_map]
  exact L.clause_width j

theorem Labeling.indexedClause_mem {φ : CNF} {d : ℕ} (L : Labeling φ d) (j : Fin φ.length)
    (x : Fin (2*d)) :
    x ∈ L.indexedClause j ↔ ∃ i : Occurrence φ, (occurrence φ i).1.clause=j.val ∧
      2*(L.label i).val+(occurrence φ i).2.pos.toNat=x.val := by
  unfold Labeling.indexedClause Labeling.clause
  simp only [mem_map,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨y,⟨i,hi,rfl⟩,he⟩
    exact ⟨i,hi,congrArg Fin.val he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨(L.label i,(occurrence φ i).2.pos),⟨i,hi,rfl⟩,Fin.ext he⟩

structure NativeRecords (a : RegisterOccurrenceSearch.Arrays A) (M : Registers S A)
    (φ : CNF) (d : ℕ) (L : Labeling φ d) : Prop where
  count : (M.array (a 0)).length=(occurrenceRecords φ).length
  label : ∀ i : Occurrence φ, valueAt a M 0 i.val=(L.label i).val
  polarity : ∀ i : Occurrence φ, valueAt a M 1 i.val=(occurrence φ i).2.pos.toNat
  clause : ∀ i : Occurrence φ, valueAt a M 2 i.val=(occurrence φ i).1.clause

omit [DecidableEq S] [DecidableEq A] in
theorem NativeRecords.congr {a : RegisterOccurrenceSearch.Arrays A} {M N : Registers S A}
    {φ : CNF} {d : ℕ} {L : Labeling φ d} (h : NativeRecords a M φ d L)
    (he : ∀ x, N.array x=M.array x) : NativeRecords a N φ d L := by
  constructor
  · simpa [he] using h.count
  · intro i; simpa [valueAt,he] using h.label i
  · intro i; simpa [valueAt,he] using h.polarity i
  · intro i; simpa [valueAt,he] using h.clause i

omit [DecidableEq S] [DecidableEq A] in
theorem NativeRecords.congr_sources {a : RegisterOccurrenceSearch.Arrays A} {M N : Registers S A}
    {φ : CNF} {d : ℕ} {L : Labeling φ d} (h : NativeRecords a M φ d L)
    (he : ∀ j : Fin 3, N.array (a j)=M.array (a j)) : NativeRecords a N φ d L := by
  constructor
  · simpa [he] using h.count
  · intro i; simpa [valueAt,he] using h.label i
  · intro i; simpa [valueAt,he] using h.polarity i
  · intro i; simpa [valueAt,he] using h.clause i

omit [DecidableEq S] [DecidableEq A] in
theorem NativeRecords.found_iff {a : RegisterOccurrenceSearch.Arrays A} {M : Registers S A}
    {φ : CNF} {d : ℕ} {L : Labeling φ d} (h : NativeRecords a M φ d L)
    (j : Fin φ.length) (x : Fin (2*d)) :
    foundPrefix a M j.val (x.val+1) (M.array (a 0)).length ↔ x∈L.indexedClause j := by
  rw [Labeling.indexedClause_mem,foundPrefix,h.count]
  constructor
  · rintro ⟨i,hi,hcl,hd⟩
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · exact (h.clause ⟨i,hi⟩).symm.trans hcl
    · rw [signedDigit,h.label ⟨i,hi⟩,h.polarity ⟨i,hi⟩] at hd
      omega
  · rintro ⟨i,hi,he⟩
    refine ⟨i.val,i.isLt,(h.clause i).trans hi,?_⟩
    rw [signedDigit,h.label i,h.polarity i,he]

end TruthMines.Core.Complexity.SubexponentialSAT
