module

public import TruthMines.Core.Complexity.SubexponentialSAT.TokenSpans

/-! Exact layout of every literal-name span in a native CNF word.
The scanner identifies the true encoded names and clause occurrences;
the large natural-number labels enter only this mathematical proof. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Computability

def litCodes (l : Lit) : List ℕ := (encodeLit l).map tokenCode

theorem litCodes_eq (l : Lit) :
    litCodes l = (encodeNat l.var).map Bool.toNat ++ [if l.pos then 2 else 3] := by
  simp [litCodes,encodeLit,List.map_map,Function.comp_def,bitTok,tokenCode]
  cases l.pos <;> rfl

@[simp] theorem litCodes_length (l : Lit) : (litCodes l).length = (encodeNat l.var).length+1 := by
  rw [litCodes_eq]; simp

def clauseSpans : Clause → ℕ → ℕ → List (LiteralSpan × Lit)
  | [],_,_ => []
  | l::ls,i,j =>
      (⟨i,(encodeNat l.var).length,l.pos,j⟩,l)::clauseSpans ls (i+(litCodes l).length) j

def formulaSpans : CNF → ℕ → ℕ → List (LiteralSpan × Lit)
  | [],_,_ => []
  | c::cs,i,j => clauseSpans c i j ++ formulaSpans cs (i+((encodeClause c).map tokenCode).length) (j+1)

@[simp] theorem clauseSpans_lits (c : Clause) (i j : ℕ) :
    (clauseSpans c i j).map Prod.snd = c := by
  induction c generalizing i with
  | nil => rfl
  | cons l ls ih => simp [clauseSpans,ih]

@[simp] theorem formulaSpans_lits (φ : CNF) (i j : ℕ) :
    (formulaSpans φ i j).map Prod.snd = φ.flatMap id := by
  induction φ generalizing i j with
  | nil => rfl
  | cons c cs ih => simp [formulaSpans,ih]

private theorem codes_clause_lits (c : Clause) :
    (c.flatMap encodeLit).map tokenCode = c.flatMap litCodes := by
  rw [List.map_flatMap]
  rfl

theorem clauseSpans_read (c : Clause) (pre suffix : List ℕ) (j : ℕ)
    (p : LiteralSpan × Lit) (hp : p ∈ clauseSpans c pre.length j) :
    FiniteStackTM2.Structured.RegisterSlice.span
      (pre++c.flatMap litCodes++suffix) p.1.start p.1.length =
      (encodeNat p.2.var).map Bool.toNat ∧ p.1.pos = p.2.pos ∧ p.1.clause = j := by
  induction c generalizing pre with
  | nil => simp [clauseSpans] at hp
  | cons l ls ih =>
    simp only [clauseSpans,List.mem_cons] at hp
    rcases hp with rfl|hp
    · simp [FiniteStackTM2.Structured.RegisterSlice.span,litCodes_eq,List.flatMap_cons,
        List.append_assoc]
    · have hp' : p ∈ clauseSpans ls (pre++litCodes l).length j := by simpa using hp
      simpa [List.flatMap_cons,List.append_assoc] using ih (pre++litCodes l) hp'

theorem formulaSpans_read (φ : CNF) (pre suffix : List ℕ) (j : ℕ)
    (p : LiteralSpan × Lit) (hp : p ∈ formulaSpans φ pre.length j) :
    FiniteStackTM2.Structured.RegisterSlice.span
      (pre++(encodeCNF φ).map tokenCode++suffix) p.1.start p.1.length =
      (encodeNat p.2.var).map Bool.toNat ∧ p.1.pos = p.2.pos := by
  induction φ generalizing pre j with
  | nil => simp [formulaSpans] at hp
  | cons c cs ih =>
    simp only [formulaSpans,List.mem_append] at hp
    rcases hp with hp|hp
    · have hh := clauseSpans_read c pre ([4]++(encodeCNF cs).map tokenCode++suffix) j p hp
      simpa [encodeCNF,encodeClause,List.flatMap_cons,List.map_append,codes_clause_lits,tokenCode,
        List.append_assoc] using And.intro hh.1 hh.2.1
    · have hp' : p ∈ formulaSpans cs (pre++(encodeClause c).map tokenCode).length (j+1) := by
        simpa using hp
      simpa [encodeCNF,List.flatMap_cons,List.map_append,List.append_assoc] using
        ih (pre++(encodeClause c).map tokenCode) (j+1) hp'

private theorem scan_bits (k : ℕ) (s : SpanScan) (bs : List Bool) :
    SpanScan.run k s (bs.map Bool.toNat) =
      ⟨s.index+bs.length,s.start,s.length+bs.length,bs.getLast?.getD s.lastBit,
        s.clauseSize,s.clauseIndex,s.records,s.valid⟩ := by
  induction bs generalizing s with
  | nil => cases s; rfl
  | cons b bs ih =>
    cases b <;> cases bs with
    | nil => cases s; rfl
    | cons c cs =>
      change SpanScan.run k (SpanScan.step k s _) _ = _
      rw [ih]
      simp [SpanScan.step,SpanScan.bit,List.getLast?_cons_cons,List.length_cons,Nat.add_comm,Nat.add_left_comm]
      cases hh : (c::cs).getLast? <;> simp_all

private theorem scan_one_lit (k : ℕ) (s : SpanScan) (l : Lit)
    (hs : s.start = s.index) (hl : s.length = 0) (hb : s.lastBit = true) :
    SpanScan.run k s (litCodes l) =
      ⟨s.index+(litCodes l).length,s.index+(litCodes l).length,0,true,s.clauseSize+1,
        s.clauseIndex,⟨s.index,(encodeNat l.var).length,l.pos,s.clauseIndex⟩::s.records,s.valid⟩ := by
  have hcanon := isCanonBits_encodeNat l.var
  rw [isCanonBits_eq_getLastD] at hcanon
  rw [litCodes_eq,SpanScan.run_append,scan_bits]
  cases hlpos : l.pos <;>
    simp [SpanScan.run,SpanScan.step,SpanScan.literal,hs,hl,hb,hcanon,Nat.add_assoc]

private theorem scan_clause_lits (k : ℕ) (s : SpanScan) (c : Clause)
    (hs : s.start = s.index) (hl : s.length = 0) (hb : s.lastBit = true) :
    SpanScan.run k s (c.flatMap litCodes) =
      ⟨s.index+(c.flatMap litCodes).length,s.index+(c.flatMap litCodes).length,0,true,
        s.clauseSize+c.length,s.clauseIndex,
        ((clauseSpans c s.index s.clauseIndex).map Prod.fst).reverse++s.records,s.valid⟩ := by
  induction c generalizing s with
  | nil => cases s; simp_all [SpanScan.run,clauseSpans]
  | cons l ls ih =>
    rw [List.flatMap_cons,SpanScan.run_append,scan_one_lit k s l hs hl hb,ih]
    · simp [clauseSpans,List.reverse_cons,List.map_cons,List.append_assoc,Nat.add_assoc,
        Nat.add_comm,Nat.add_left_comm]
    · rfl
    · rfl
    · rfl

private theorem scan_clause (k : ℕ) (s : SpanScan) (c : Clause)
    (hs : s.start = s.index) (hl : s.length = 0) (hb : s.lastBit = true)
    (hc : s.clauseSize = 0) (hw : c.length ≤ k) :
    SpanScan.run k s ((encodeClause c).map tokenCode) =
      ⟨s.index+((encodeClause c).map tokenCode).length,
        s.index+((encodeClause c).map tokenCode).length,0,true,0,s.clauseIndex+1,
        ((clauseSpans c s.index s.clauseIndex).map Prod.fst).reverse++s.records,s.valid⟩ := by
  simp only [encodeClause,List.map_append,List.map_singleton,codes_clause_lits,tokenCode]
  rw [SpanScan.run_append,scan_clause_lits k s c hs hl hb]
  simp [SpanScan.run,SpanScan.step,SpanScan.delimiter,hc,hw,Nat.add_assoc]

theorem scan_native (k : ℕ) (s : SpanScan) (φ : CNF)
    (hs : s.start = s.index) (hl : s.length = 0) (hb : s.lastBit = true)
    (hc : s.clauseSize = 0) (hw : ∀ c ∈ φ, c.length ≤ k) :
    SpanScan.run k s ((encodeCNF φ).map tokenCode) =
      ⟨s.index+((encodeCNF φ).map tokenCode).length,
        s.index+((encodeCNF φ).map tokenCode).length,0,true,0,s.clauseIndex+φ.length,
        ((formulaSpans φ s.index s.clauseIndex).map Prod.fst).reverse++s.records,s.valid⟩ := by
  induction φ generalizing s with
  | nil => cases s; simp_all [encodeCNF,SpanScan.run,formulaSpans]
  | cons c cs ih =>
    rw [show encodeCNF (c::cs) = encodeClause c ++ encodeCNF cs by rfl,List.map_append]
    rw [SpanScan.run_append,scan_clause k s c hs hl hb hc (hw c List.mem_cons_self),ih]
    · simp [formulaSpans,List.reverse_append,List.map_append,List.append_assoc,
        Nat.add_comm,Nat.add_left_comm]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact fun c hc => hw c (List.mem_cons_of_mem _ hc)

/-- Native width-bounded encodings are accepted and all their
occurrences are represented, with the precise clause count. -/
theorem scan_native_initial (k : ℕ) (φ : CNF) (hw : ∀ c ∈ φ, c.length ≤ k) :
    let s := SpanScan.run k SpanScan.initial ((encodeCNF φ).map tokenCode)
    s.accepts = true ∧ s.records.reverse = (formulaSpans φ 0 0).map Prod.fst ∧
      s.clauseIndex = φ.length := by
  rw [scan_native k SpanScan.initial φ rfl rfl rfl rfl hw]
  simp [SpanScan.initial,SpanScan.accepts]

end TruthMines.Core.Complexity.SubexponentialSAT
