module

public import TruthMines.Core.Complexity.SubexponentialSAT.ParserOutput

/-! Size and index bounds on the actual parser and dense-name arrays.
The unary cell encodings have polynomial length in the original
input, regardless of the magnitude of native variable names. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

omit [DecidableEq S] [DecidableEq A] in
theorem ParserOutput.denseLayout {a : RegisterParser.Arrays A} {M : Registers S A} {φ : CNF}
    (h : ParserOutput a M φ) (da : RegisterDense.Arrays A)
    (h0 : da 0=a 0) (h1 : da 1=a 1) (h2 : da 2=a 2)
    (hl : (M.array (da 3)).length=(occurrenceRecords φ).length)
    (hv : ∀ x∈M.array (da 3),x≤(occurrenceRecords φ).length)
    (B : ℕ) (hB : ((M.array (a 0)).length+8)^2≤B) :
    RegisterDense.Layout da M B := by
  let P := (M.array (a 0)).length
  have hp (i : Fin 4) : (M.array (da i)).length≤P := by
    fin_cases i
    · change (M.array (da 0)).length≤P; simp [P,h0]
    · change (M.array (da 1)).length≤P; rw [h1,h.starts,List.length_map]; exact h.occurrences_le
    · change (M.array (da 2)).length≤P; rw [h2,h.lengths,List.length_map]; exact h.occurrences_le
    · change (M.array (da 3)).length≤P; rw [hl]; exact h.occurrences_le
  have hval0 : ∀ x∈M.array (da 0),x≤P+7 := by
    intro x hx
    rw [h0,h.raw] at hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    cases t <;> simp [tokenCode]
  have hval1 : ∀ x∈M.array (da 1),x≤P+7 := by
    intro x hx
    rw [h1,h.starts] at hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hh := (h.spans p hp).1
    change p.1.start+p.1.length≤P at hh
    omega
  have hval2 : ∀ x∈M.array (da 2),x≤P+7 := by
    intro x hx
    rw [h2,h.lengths] at hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    have hh := (h.spans p hp).1
    change p.1.start+p.1.length≤P at hh
    omega
  have hval (i : Fin 4) : ∀ x∈M.array (da i),x≤P+7 := by
    fin_cases i
    · exact hval0
    · exact hval1
    · exact hval2
    · intro x hx; exact (hv x hx).trans (h.occurrences_le.trans (by omega))
  constructor
  · intro i
    have hs := (encodeCells_length_le_of_all_le _ (P+7) (hval i)).trans (Nat.mul_le_mul_left _ (hp i))
    exact hs.trans (by change (P+8)^2≤B at hB; nlinarith)
  · intro i
    exact (hp i).trans (by change (P+8)^2≤B at hB; nlinarith)
  · intro i x hx
    exact (hval i x hx).trans (by change (P+8)^2≤B at hB; nlinarith)
  · simp [h1,h2,h.starts,h.lengths]
  · simp [hl,h1,h.starts]
  · intro i hi
    have hl' : i<(occurrenceRecords φ).length := by simpa [h1,h.starts] using hi
    have hm := h.spans (occurrenceRecords φ)[i] (List.getElem_mem hl')
    simpa [RegisterDense.startAt,RegisterDense.lengthAt,h1,h2,h0,h.starts,h.lengths,
      List.getElem?_eq_getElem hl'] using hm.1

omit [DecidableEq S] [DecidableEq A] in
/-- Dense-label initialization requires no information about the
native numeric variables beyond the parser's occurrence table. -/
theorem densePrefix_zero (a : RegisterDense.Arrays A) (M : Registers S A)
    (h : M.array (a 3)=List.replicate (M.array (a 1)).length 0) :
    RegisterDense.DensePrefix a M 0 0 := by
  constructor
  · omega
  · intro x hx; rw [h] at hx; have := List.eq_of_mem_replicate hx; omega
  · intro i hi; omega
  · intro i hi; omega
  · intro v hv; omega

omit [DecidableEq S] [DecidableEq A] in
theorem NativeRecords.occurrenceLayout {a : RegisterOccurrenceSearch.Arrays A} {M : Registers S A}
    {φ : CNF} {d : ℕ} {L : Labeling φ d}
    (h : NativeRecords a M φ d L) (h1 : (M.array (a 1)).length=(M.array (a 0)).length)
    (h2 : (M.array (a 2)).length=(M.array (a 0)).length)
    (P B : ℕ) (hP : (occurrenceRecords φ).length≤P) (hd : d≤P)
    (hc : ∀ i : Occurrence φ,(occurrence φ i).1.clause≤P)
    (hB : (P+8)^2≤B) : RegisterOccurrenceSearch.Layout a M B := by
  have hlen (j : Fin 3) : (M.array (a j)).length=(occurrenceRecords φ).length := by
    fin_cases j
    · exact h.count
    · exact h1.trans h.count
    · exact h2.trans h.count
  have hv (j : Fin 3) : ∀ x∈M.array (a j),x≤P+1 := by
    intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    let i' : Occurrence φ := ⟨i,by rw [← hlen j]; exact hi⟩
    have hh : RegisterOccurrenceSearch.valueAt a M j i=x := by
      simp [RegisterOccurrenceSearch.valueAt,List.getElem?_eq_getElem hi,he]
    fin_cases j
    · have he := h.label i'
      change RegisterOccurrenceSearch.valueAt a M 0 i=x at hh
      rw [hh] at he
      have := (L.label i').isLt
      omega
    · have he := h.polarity i'
      change RegisterOccurrenceSearch.valueAt a M 1 i=x at hh
      rw [hh] at he
      rw [he]
      cases (occurrence φ i').2.pos <;> simp
    · have he := h.clause i'
      change RegisterOccurrenceSearch.valueAt a M 2 i=x at hh
      rw [hh] at he
      exact he ▸ (hc i').trans (by omega)
  refine ⟨fun j => (hlen j).trans h.count.symm,?_,?_,?_,?_⟩
  · rw [h.count]; exact hP.trans (by nlinarith)
  · intro j
    have hs := (encodeCells_length_le_of_all_le _ (P+1) (hv j)).trans
      (Nat.mul_le_mul_left _ ((hlen j).trans_le hP))
    exact hs.trans (by nlinarith)
  · intro j x hx; exact (hv j x hx).trans (by nlinarith)
  · intro i hi
    let i' : Occurrence φ := ⟨i,by rwa [h.count] at hi⟩
    have he1 := h.label i'
    have he2 := h.polarity i'
    have hlt := (L.label i').isLt
    unfold RegisterOccurrenceSearch.signedDigit
    change 2*RegisterOccurrenceSearch.valueAt a M 0 i+RegisterOccurrenceSearch.valueAt a M 1 i+1≤B
    rw [show RegisterOccurrenceSearch.valueAt a M 0 i=(L.label i').val from he1,
      show RegisterOccurrenceSearch.valueAt a M 1 i=(occurrence φ i').2.pos.toNat from he2]
    cases (occurrence φ i').2.pos <;> simp <;> nlinarith

end TruthMines.Core.Complexity.SubexponentialSAT
