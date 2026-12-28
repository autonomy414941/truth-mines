module

public import TruthMines.Core.Complexity.SubexponentialSAT.NativeRecords
public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterParser

/-! The actual parser output certifies both the full native formula
and the occurrence array geometry used for dense renaming. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

theorem RegisterParser.SpanBound.run (k : ℕ) (s : SpanScan) (codes : List ℕ)
    (h : RegisterParser.SpanBound s) : RegisterParser.SpanBound (s.run k codes) := by
  induction codes generalizing s with
  | nil => exact h
  | cons c cs ih => exact ih (s.step k c) (RegisterParser.SpanBound.step k s c h)

structure ParserOutput (a : RegisterParser.Arrays A) (M : Registers S A) (φ : CNF) : Prop where
  raw : M.array (a 0)=(encodeCNF φ).map tokenCode
  starts : M.array (a 1)=(occurrenceRecords φ).map (fun p => p.1.start)
  lengths : M.array (a 2)=(occurrenceRecords φ).map (fun p => p.1.length)
  signs : M.array (a 3)=(occurrenceRecords φ).map (fun p => p.2.pos.toNat)
  clauses : M.array (a 4)=(occurrenceRecords φ).map (fun p => p.1.clause)
  occurrences_le : (occurrenceRecords φ).length≤(M.array (a 0)).length
  clause_le : φ.length≤(M.array (a 0)).length
  spans : ∀ p∈occurrenceRecords φ, p.1.start+p.1.length≤(M.array (a 0)).length ∧
    p.1.clause≤(M.array (a 0)).length

omit [DecidableEq S] [DecidableEq A] in
theorem ParserOutput.congr {a : RegisterParser.Arrays A} {M N : Registers S A} {φ : CNF}
    (h : ParserOutput a M φ) (he : ∀ i : Fin 5, N.array (a i)=M.array (a i)) :
    ParserOutput a N φ :=
  ⟨(he 0).trans h.raw,(he 1).trans h.starts,(he 2).trans h.lengths,
    (he 3).trans h.signs,(he 4).trans h.clauses,by simpa [he] using h.occurrences_le,
    by simpa [he] using h.clause_le,by simpa [he] using h.spans⟩

omit [DecidableEq S] [DecidableEq A] in
/-- The native occurrence records use the same reverse order as the
actual parser's constant-cost prepends. -/
theorem parserOutput_native (r : RegisterParser.Roles S) (a : RegisterParser.Arrays A) (k : ℕ)
    (codes : List ℕ) (M : Registers S A)
    (h : RegisterParser.Represents r a k codes (SpanScan.initial.run k codes) M)
    (ha : (SpanScan.initial.run k codes).accepts=true) :
    ∃ φ : CNF, (∀ c∈φ,c.length≤k) ∧ ParserOutput a M φ ∧
      M.scalar (r 7)=φ.length ∧ M.scalar (r 9)=(occurrenceRecords φ).length := by
  obtain ⟨φ,hcodes,hw⟩ := accepted_codes_native k codes ha
  subst codes
  let s := SpanScan.initial.run k ((encodeCNF φ).map tokenCode)
  obtain ⟨_,hrev,hidx⟩ := scan_native_initial k φ hw
  have he : s.records=(occurrenceRecords φ).map Prod.fst := by
    have hh := congrArg List.reverse hrev
    simpa [s,occurrenceRecords,List.map_reverse] using hh
  have hp : ∀ p∈occurrenceRecords φ,p.1.pos=p.2.pos := by
    intro p hp
    exact (formulaSpans_read φ [] [] 0 p (by simpa [occurrenceRecords] using hp)).2
  have hsign : s.records.map (fun p => p.pos.toNat)=(occurrenceRecords φ).map (fun p => p.2.pos.toNat) := by
    rw [he,List.map_map]
    exact List.map_congr_left (fun p hp' => congrArg Bool.toNat (hp p hp'))
  have hB := RegisterParser.SpanBound.run k SpanScan.initial ((encodeCNF φ).map tokenCode) RegisterParser.SpanBound.initial
  have hG := SpanGeometry.run k SpanScan.initial ((encodeCNF φ).map tokenCode) SpanGeometry.initial
  have hsi : s.index=((encodeCNF φ).map tokenCode).length := by
    simp [s,SpanScan.index_run,SpanScan.initial]
  have hn : (occurrenceRecords φ).length≤s.index := by
    have hlen := congrArg List.length he
    simp only [List.length_map] at hlen
    rw [← hlen]
    exact hB.records
  refine ⟨φ,hw,⟨h.raw,?_,?_,h.polarities.trans hsign,?_,?_,?_,?_⟩,h.clauseIndex.trans hidx,?_⟩
  · rw [h.starts,show (SpanScan.initial.run k ((encodeCNF φ).map tokenCode)).records = _ from he,List.map_map]; rfl
  · rw [h.lengths,show (SpanScan.initial.run k ((encodeCNF φ).map tokenCode)).records = _ from he,List.map_map]; rfl
  · rw [h.clauses,show (SpanScan.initial.run k ((encodeCNF φ).map tokenCode)).records = _ from he,List.map_map]; rfl
  · rw [h.raw,← hsi]; exact hn
  · rw [h.raw,← hsi,← hidx]; exact hG.clauseBound
  · intro p hp'
    have hh := hG.recordBound p.1 (by rw [show (SpanScan.initial.run k ((encodeCNF φ).map tokenCode)).records =
      (occurrenceRecords φ).map Prod.fst from he]; exact List.mem_map.mpr ⟨p,hp',rfl⟩)
    rw [h.raw,← hsi]
    exact hh
  · rw [h.recordCount,show (SpanScan.initial.run k ((encodeCNF φ).map tokenCode)).records =
      (occurrenceRecords φ).map Prod.fst from he,List.length_map]

omit [DecidableEq S] [DecidableEq A] in
/-- Transfer the parser's exact records to the dense-label layout.
The label slot is separate and may be allocated at its final size. -/
theorem ParserOutput.nativeLayout {a : RegisterParser.Arrays A} {M : Registers S A} {φ : CNF}
    (h : ParserOutput a M φ) (da : RegisterDense.Arrays A)
    (h0 : da 0=a 0) (h1 : da 1=a 1) (h2 : da 2=a 2) : NativeLayout da M φ :=
  ⟨h0.symm ▸ h.raw,h1.symm ▸ h.starts,h2.symm ▸ h.lengths⟩

omit [DecidableEq S] [DecidableEq A] in
theorem ParserOutput.nativeRecords {a : RegisterParser.Arrays A} {M : Registers S A} {φ : CNF}
    (h : ParserOutput a M φ) (da : RegisterDense.Arrays A)
    (h0 : da 0=a 0) (h1 : da 1=a 1) (h2 : da 2=a 2)
    (d : ℕ) (hp : RegisterDense.DensePrefix da M (occurrenceRecords φ).length d)
    (hl : (M.array (da 3)).length=(occurrenceRecords φ).length)
    (fa : RegisterOccurrenceSearch.Arrays A) (hf0 : fa 0=da 3) (hf1 : fa 1=a 3) (hf2 : fa 2=a 4) :
    NativeRecords fa M φ d ((h.nativeLayout da h0 h1 h2).labeling hp) := by
  constructor
  · simpa [hf0] using hl
  · intro i; simp [RegisterOccurrenceSearch.valueAt,RegisterDense.labelAt,hf0,NativeLayout.labeling]
  · intro i
    simp [RegisterOccurrenceSearch.valueAt,hf1,h.signs,occurrence]
  · intro i
    simp [RegisterOccurrenceSearch.valueAt,hf2,h.clauses,occurrence]

end TruthMines.Core.Complexity.SubexponentialSAT
