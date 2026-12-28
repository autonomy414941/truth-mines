module

public import TruthMines.Core.Complexity.SubexponentialSAT.SpanLayout

/-! Geometric bounds of all scanned name spans and exact clause
occurrence fibers, including clauses with zero literals. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin

structure SpanGeometry (s : SpanScan) : Prop where
  current : s.start+s.length ≤ s.index
  recordBound : ∀ p ∈ s.records, p.start+p.length ≤ s.index ∧ p.clause ≤ s.index
  clauseBound : s.clauseIndex ≤ s.index

theorem SpanGeometry.initial : SpanGeometry SpanScan.initial := by
  refine ⟨by decide,by simp [SpanScan.initial],by decide⟩

theorem SpanGeometry.step (k : ℕ) (s : SpanScan) (t : ℕ) (h : SpanGeometry s) :
    SpanGeometry (s.step k t) := by
  obtain ⟨hh,hr,hc⟩ := h
  rcases t with _|_|_|_|_|t
  · refine ⟨by simp [SpanScan.step,SpanScan.bit]; omega,?_ ,by simp [SpanScan.step,SpanScan.bit]; omega⟩
    intro p hp
    have hv := hr p hp
    simp [SpanScan.step,SpanScan.bit]; omega
  · refine ⟨by simp [SpanScan.step,SpanScan.bit]; omega,?_ ,by simp [SpanScan.step,SpanScan.bit]; omega⟩
    intro p hp
    have hv := hr p hp
    simp [SpanScan.step,SpanScan.bit]; omega
  · refine ⟨by simp [SpanScan.step,SpanScan.literal],?_ ,by simp [SpanScan.step,SpanScan.literal]; omega⟩
    intro p hp
    simp [SpanScan.step,SpanScan.literal] at hp ⊢
    rcases hp with rfl|hp
    · simp; omega
    · obtain ⟨hl,hc'⟩ := hr p hp; omega
  · refine ⟨by simp [SpanScan.step,SpanScan.literal],?_ ,by simp [SpanScan.step,SpanScan.literal]; omega⟩
    intro p hp
    simp [SpanScan.step,SpanScan.literal] at hp ⊢
    rcases hp with rfl|hp
    · simp; omega
    · obtain ⟨hl,hc'⟩ := hr p hp; omega
  · refine ⟨by simp [SpanScan.step,SpanScan.delimiter],?_ ,by simp [SpanScan.step,SpanScan.delimiter]; omega⟩
    intro p hp
    have hv := hr p hp
    simp [SpanScan.step,SpanScan.delimiter]; omega
  · refine ⟨by simp [SpanScan.step]; omega,?_ ,by simp [SpanScan.step]; omega⟩
    intro p hp
    have hv := hr p hp
    simp [SpanScan.step]; omega

theorem SpanGeometry.run (k : ℕ) (s : SpanScan) (codes : List ℕ) (h : SpanGeometry s) :
    SpanGeometry (s.run k codes) := by
  induction codes generalizing s with
  | nil => exact h
  | cons t ts ih => exact ih (s.step k t) (h.step k s t)

theorem SpanScan.index_run (k : ℕ) (s : SpanScan) (codes : List ℕ) :
    (s.run k codes).index = s.index+codes.length := by
  induction codes generalizing s with
  | nil => cases s; rfl
  | cons t ts ih =>
    change (SpanScan.run k (s.step k t) ts).index = _
    rw [ih]
    have hstep : (s.step k t).index = s.index+1 := by rcases t with _|_|_|_|_|t <;> rfl
    rw [hstep]
    simp; omega

theorem clauseSpans_clause (c : Clause) (i j : ℕ)
    (p : LiteralSpan × Lit) (hp : p ∈ clauseSpans c i j) : p.1.clause = j := by
  induction c generalizing i with
  | nil => simp [clauseSpans] at hp
  | cons l ls ih =>
    simp only [clauseSpans,List.mem_cons] at hp
    rcases hp with rfl|hp
    · rfl
    · exact ih _ hp

theorem formulaSpans_clause_bounds (φ : CNF) (i j : ℕ)
    (p : LiteralSpan × Lit) (hp : p ∈ formulaSpans φ i j) :
    j ≤ p.1.clause ∧ p.1.clause < j+φ.length := by
  induction φ generalizing i j with
  | nil => simp [formulaSpans] at hp
  | cons c cs ih =>
    simp only [formulaSpans,List.mem_append] at hp
    rcases hp with hp|hp
    · have he := clauseSpans_clause c i j p hp
      simp [he]
    · have hh := ih _ (j+1) hp
      simp only [List.length_cons]
      omega

private theorem clauseSpans_filter_self (c : Clause) (i j : ℕ) :
    (clauseSpans c i j).filter (fun p => p.1.clause = j) = clauseSpans c i j := by
  apply List.filter_eq_self.mpr
  exact fun p hp => by simpa using clauseSpans_clause c i j p hp

private theorem clauseSpans_filter_other (c : Clause) (i j k : ℕ) (hk : j ≠ k) :
    (clauseSpans c i j).filter (fun p => p.1.clause = k) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  have hh := clauseSpans_clause c i j p hp
  simp [hh,hk]

/-- The exact native literal occurrences of any specified clause. -/
theorem formulaSpans_filter_clause (φ : CNF) (i j k : ℕ) (hk : k < φ.length) :
    ((formulaSpans φ i j).filter (fun p => p.1.clause = j+k)).map Prod.snd = φ[k] := by
  induction φ generalizing i j k with
  | nil => simp at hk
  | cons c cs ih =>
    cases k with
    | zero =>
      have htail : (formulaSpans cs (i+((encodeClause c).map tokenCode).length) (j+1)).filter
          (fun p => p.1.clause = j) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have hh := (formulaSpans_clause_bounds cs _ _ p hp).1
        simp [show p.1.clause ≠ j by omega]
      rw [formulaSpans,List.filter_append,Nat.add_zero,clauseSpans_filter_self,htail,List.append_nil,clauseSpans_lits]
      rfl
    | succ k =>
      have hk' : k < cs.length := by simpa using hk
      have hneq : j ≠ j+(k+1) := by omega
      have he : j+(k+1) = (j+1)+k := by omega
      rw [formulaSpans,List.filter_append,clauseSpans_filter_other _ _ _ _ hneq,List.nil_append,he,ih _ _ _ hk']
      rfl

end TruthMines.Core.Complexity.SubexponentialSAT
