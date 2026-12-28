module

public import TruthMines.Core.Complexity.SubexponentialSAT.SpanLayout
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.StraightExecution
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterDispatch
import Mathlib.Tactic.IntervalCases

/-! Actual bounded-register execution of the CNF span parser. The
literal-name span consists of two indices in the original token
array; the numerical value of a binary name is never computed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.RegisterParser

open FiniteStackTM2.Structured

variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Index, remaining tokens, token dispatch register, name start,
name length, last bit, current clause size, completed clauses,
validity, occurrence count, width limit, comparison and scratch. -/
abbrev Roles (S : Type) := Fin 13 ↪ S

/-- Original codes, starts, lengths, polarities and clause numbers. -/
abbrev Arrays (A : Type) := Fin 5 ↪ A

omit [DecidableEq S] in
theorem role_ne (r : Roles S) {i j : Fin 13} (h : i ≠ j) : r i ≠ r j :=
  fun he => h (r.injective he)

omit [DecidableEq A] in
private theorem arr_ne (a : Arrays A) {i j : Fin 5} (h : i ≠ j) : a i ≠ a j :=
  fun he => h (a.injective he)

omit [DecidableEq A] in
private theorem set_role_ne (M : Registers S A) (r : Roles S) {i j : Fin 13}
    (h : i ≠ j) (v : ℕ) : (M.setScalar (r j) v).scalar (r i) = M.scalar (r i) :=
  Registers.scalar_set_ne _ (role_ne r h) _

omit [DecidableEq S] in
private theorem set_arr_ne (M : Registers S A) (a : Arrays A) {i j : Fin 5}
    (h : i ≠ j) (v : List ℕ) : (M.setArray (a j) v).array (a i) = M.array (a i) :=
  Registers.array_set_ne _ (arr_ne a h) _

attribute [local simp] set_role_ne set_arr_ne

def seqs : List (RegCmd S A) → RegCmd S A
  | [] => .skip
  | p::ps => .seq p (seqs ps)

def resetName (r : Roles S) : RegCmd S A :=
  seqs [.copy (r 0) (r 3) (role_ne r (by decide)),.inc (r 3),.clear (r 4),
    setConstant (r 5) 1]

def bitBranch (r : Roles S) (b : Bool) : RegCmd S A :=
  seqs [.inc (r 4),setConstant (r 5) b.toNat]

def literalBranch (r : Roles S) (a : Arrays A) (pos : Bool) : RegCmd S A :=
  seqs [.ifNonzero (r 5) .skip (.clear (r 8)),setConstant (r 2) pos.toNat,
    .cons (a 1) (r 3),.cons (a 2) (r 4),.cons (a 3) (r 2),.cons (a 4) (r 7),
    .inc (r 6),.inc (r 9),resetName r]

def delimiterSuffix (r : Roles S) : RegCmd S A :=
  seqs [.clear (r 6),.inc (r 7),resetName r,.inc (r 0),.dec (r 1)]

def delimiterBranch (r : Roles S) : RegCmd S A :=
  .seq (.ifNonzero (r 4) (.clear (r 8)) .skip)
    (.seq (markGE (r 10) (r 6) (r 11) (r 12) (role_ne r (by decide)))
      (.seq (.ifNonzero (r 11) .skip (.clear (r 8))) (delimiterSuffix r)))

def finishStep (r : Roles S) (p : RegCmd S A) : RegCmd S A :=
  .seq p (.seq (.inc (r 0)) (.dec (r 1)))

def parseBranches (r : Roles S) (a : Arrays A) : List (RegCmd S A) :=
  [finishStep r (bitBranch r false),finishStep r (bitBranch r true),
    finishStep r (literalBranch r a true),finishStep r (literalBranch r a false),
    delimiterBranch r]

def parseStep (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .seq (.get (a 0) (r 0) (r 2) (role_ne r (by decide)))
    (dispatch (r 2) (finishStep r (.clear (r 8))) (parseBranches r a))

def parseLoop (r : Roles S) (a : Arrays A) : RegCmd S A :=
  .whileNonzero (r 1) (parseStep r a)

/-- Exact logical state, including the four arrays of literal
occurrences and the immutable token array. -/
structure Represents (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A) : Prop where
  index : M.scalar (r 0) = s.index
  remaining : M.scalar (r 1) = codes.length-s.index
  token : M.scalar (r 2) ≤ 7
  start : M.scalar (r 3) = s.start
  length : M.scalar (r 4) = s.length
  last : M.scalar (r 5) = s.lastBit.toNat
  clauseSize : M.scalar (r 6) = s.clauseSize
  clauseIndex : M.scalar (r 7) = s.clauseIndex
  valid : M.scalar (r 8) = s.valid.toNat
  recordCount : M.scalar (r 9) = s.records.length
  width : M.scalar (r 10) = k
  comparison : M.scalar (r 11) ≤ 1
  scratch : M.scalar (r 12) = 0
  raw : M.array (a 0) = codes
  starts : M.array (a 1) = s.records.map LiteralSpan.start
  lengths : M.array (a 2) = s.records.map LiteralSpan.length
  polarities : M.array (a 3) = s.records.map (fun l => l.pos.toNat)
  clauses : M.array (a 4) = s.records.map LiteralSpan.clause

/-- The scan stores only indices and lengths in the input-size range. -/
structure SpanBound (s : SpanScan) : Prop where
  start : s.start ≤ s.index
  length : s.length ≤ s.index
  clauseSize : s.clauseSize ≤ s.index
  clauseIndex : s.clauseIndex ≤ s.index
  records : s.records.length ≤ s.index

theorem SpanBound.initial : SpanBound SpanScan.initial := by constructor <;> decide

theorem SpanBound.step (k : ℕ) (s : SpanScan) (t : ℕ) (h : SpanBound s) :
    SpanBound (s.step k t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  rcases t with _|_|_|_|_|t <;>
    constructor <;> simp [SpanScan.step,SpanScan.bit,SpanScan.literal,SpanScan.delimiter] <;> omega

theorem step_index (k : ℕ) (s : SpanScan) (t : ℕ) :
    (s.step k t).index = s.index+1 := by
  rcases t with _|_|_|_|_|t <;> rfl

private theorem bit_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) (b : Bool) :
    ∃ N t, t ≤ 20 ∧ RegExec (finishStep r (bitBranch r b)) M N t ∧
      Represents r a k codes (s.bit b) N := by
  suffices h : ∃ N t, (finishStep r (bitBranch r b)).evalStraight M = some (N,t) ∧
      t ≤ 20 ∧ Represents r a k codes (s.bit b) N by
    obtain ⟨N,t,he,ht,hN⟩ := h
    exact ⟨N,t,ht,RegCmd.evalStraight_correct he,hN⟩
  have hrem : codes.length-s.index-1 = codes.length-(s.index+1) := by omega
  cases b <;>
    simp [finishStep,bitBranch,seqs,RegCmd.evalStraight,setConstant,incMany,hs.length,hs.last,
      hs.index,hs.remaining]
  all_goals cases s.lastBit <;> simp_all
  all_goals constructor <;> simp [SpanScan.bit,hs.start,hs.clauseSize,hs.clauseIndex,hs.valid,hs.recordCount,hs.width,hs.comparison,hs.scratch,
    hs.raw,hs.starts,hs.lengths,hs.polarities,hs.clauses,hs.token]

private theorem literal_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) (hb : SpanBound s) (pos : Bool) :
    ∃ N t, t ≤ 100*(s.index+3) ∧ RegExec (finishStep r (literalBranch r a pos)) M N t ∧
      Represents r a k codes (s.literal pos) N := by
  suffices h : ∃ N t, (finishStep r (literalBranch r a pos)).evalStraight M = some (N,t) ∧
      t ≤ 100*(s.index+3) ∧ Represents r a k codes (s.literal pos) N by
    obtain ⟨N,t,he,ht,hN⟩ := h
    exact ⟨N,t,ht,RegCmd.evalStraight_correct he,hN⟩
  have hrem : codes.length-s.index-1 = codes.length-(s.index+1) := by omega
  have hstart := hb.start
  have hlen := hb.length
  have hclause := hb.clauseIndex
  have htoken := hs.token
  cases hlast : s.lastBit <;> cases pos <;>
    simp [finishStep,literalBranch,seqs,RegCmd.evalStraight,setConstant,incMany,resetName,
      hs.length,hs.last,hlast,hs.index,hs.start,hs.valid,hs.clauseIndex,hs.clauseSize,
      hs.recordCount,hs.remaining]
  all_goals try constructor
  all_goals try omega
  all_goals try (cases s.valid <;> simp_all <;> omega)
  all_goals try (constructor <;> simp [SpanScan.literal,hlast,hs.clauseIndex,hs.valid,hs.width,hs.comparison,hs.scratch,
    hs.raw,hs.starts,hs.lengths,hs.polarities,hs.clauses,hrem])

private theorem invalid_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) :
    ∃ N t, t ≤ 10 ∧ RegExec (finishStep r (.clear (r 8))) M N t ∧
      Represents r a k codes {s with index := s.index+1,valid := false} N := by
  suffices h : ∃ N t, (finishStep r (.clear (r 8))).evalStraight M = some (N,t) ∧
      t ≤ 10 ∧ Represents r a k codes {s with index := s.index+1,valid := false} N by
    obtain ⟨N,t,he,ht,hN⟩ := h
    exact ⟨N,t,ht,RegCmd.evalStraight_correct he,hN⟩
  have hrem : codes.length-s.index-1 = codes.length-(s.index+1) := by omega
  simp [finishStep,RegCmd.evalStraight,hs.valid,hs.index,hs.remaining]
  constructor
  · cases s.valid <;> decide
  · constructor <;> simp [hs.start,hs.length,hs.last,hs.clauseSize,hs.clauseIndex,hs.recordCount,
      hs.width,hs.comparison,hs.scratch,hs.raw,hs.starts,hs.lengths,hs.polarities,hs.clauses,hrem,hs.token]

private theorem delimiter_suffix_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) (hb : SpanBound s) :
    ∃ N t, t ≤ 30*(s.index+3) ∧ RegExec (delimiterSuffix r) M N t ∧
      Represents r a k codes
        ⟨s.index+1,s.index+1,0,true,0,s.clauseIndex+1,s.records,s.valid⟩ N := by
  suffices h : ∃ N t, (delimiterSuffix r).evalStraight M = some (N,t) ∧
      t ≤ 30*(s.index+3) ∧ Represents r a k codes
        ⟨s.index+1,s.index+1,0,true,0,s.clauseIndex+1,s.records,s.valid⟩ N by
    obtain ⟨N,t,he,ht,hN⟩ := h
    exact ⟨N,t,ht,RegCmd.evalStraight_correct he,hN⟩
  have hrem : codes.length-s.index-1 = codes.length-(s.index+1) := by omega
  have hstart := hb.start
  have hlen := hb.length
  have hclause := hb.clauseSize
  have hlast : s.lastBit.toNat ≤ 1 := by cases s.lastBit <;> decide
  simp [delimiterSuffix,seqs,RegCmd.evalStraight,resetName,setConstant,incMany,hs.index,
    hs.start,hs.length,hs.last,hs.clauseSize,hs.clauseIndex,hs.remaining]
  constructor
  · omega
  · constructor <;> simp [hs.recordCount,hs.valid,hs.width,hs.comparison,hs.scratch,hs.token,hrem,
      hs.raw,hs.starts,hs.lengths,hs.polarities,hs.clauses]

private theorem delimiter_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) (hb : SpanBound s) :
    ∃ N t, t ≤ 100*(s.index+k+3) ∧ RegExec (delimiterBranch r) M N t ∧
      Represents r a k codes (s.delimiter k) N := by
  let P := M.setScalar (r 8) (if s.length = 0 then s.valid.toNat else 0)
  have h₁ : ∃ t ≤ 4, RegExec (.ifNonzero (r 4) (.clear (r 8)) .skip) M P t := by
    by_cases hz : s.length = 0
    · have hzero : M.scalar (r 4) = 0 := hs.length.trans hz
      have hP : P = M := by dsimp [P]; rw [ite_eq_left hz,← hs.valid,Registers.setScalar_self]
      rw [hP]
      exact ⟨2,by decide,RegExec.ifFalse hzero (RegExec.skip M)⟩
    · have hpos : 0 < M.scalar (r 4) := by rw [hs.length]; omega
      have hh := RegExec.clear M (r 8)
      have hvalid : M.scalar (r 8) ≤ 1 := by rw [hs.valid]; cases s.valid <;> decide
      exact ⟨1+(2*M.scalar (r 8)+1),by omega,by simpa [P,hz] using
        (RegExec.ifTrue (q := (.skip : RegCmd S A)) hpos hh)⟩
  obtain ⟨n,hn,h₁⟩ := h₁
  have hpK : P.scalar (r 10) = k := by simp [P,hs.width]
  have hpC : P.scalar (r 6) = s.clauseSize := by simp [P,hs.clauseSize]
  have hpT : P.scalar (r 12) = 0 := by simp [P,hs.scratch]
  obtain ⟨m,hm,h₂⟩ := markGE_exec P (r 10) (r 6) (r 11) (r 12)
    (role_ne r (by decide)) (role_ne r (by decide)) (role_ne r (by decide)) hpT
  rw [hpK,hpC] at h₂ hm
  let Q := P.setScalar (r 11) (if s.clauseSize ≤ k then 1 else 0)
  have hqf : Q.scalar (r 11) = (if s.clauseSize ≤ k then 1 else 0) := by simp [Q]
  have hqv : Q.scalar (r 8) = (if s.length = 0 then s.valid.toNat else 0) := by simp [Q,P]
  let valid := s.valid && decide (s.length = 0) && decide (s.clauseSize ≤ k)
  let U := Q.setScalar (r 8) valid.toNat
  have h₃ : ∃ t ≤ 4, RegExec (.ifNonzero (r 11) .skip (.clear (r 8))) Q U t := by
    by_cases hw : s.clauseSize ≤ k
    · have hpos : 0 < Q.scalar (r 11) := by simp [hqf,hw]
      have hval : Q.scalar (r 8) = valid.toNat := by rw [hqv]; by_cases hz : s.length = 0 <;> simp [valid,hw,hz]
      have hU : U = Q := by dsimp [U]; rw [← hval,Registers.setScalar_self]
      rw [hU]
      exact ⟨2,by decide,RegExec.ifTrue hpos (RegExec.skip Q)⟩
    · have hzero : Q.scalar (r 11) = 0 := by simp [hqf,hw]
      have hvb : Q.scalar (r 8) ≤ 1 := by rw [hqv]; split <;> [cases s.valid <;> decide; omega]
      exact ⟨1+(2*Q.scalar (r 8)+1),by omega,by simpa [U,valid,hw] using
        (RegExec.ifFalse (p := (.skip : RegCmd S A)) hzero (RegExec.clear Q (r 8)))⟩
  obtain ⟨u,hu,h₃⟩ := h₃
  let z : SpanScan := {s with valid := valid}
  have hRep : Represents r a k codes z U := by
    constructor <;> simp [U,Q,P,z,hs.index,hs.remaining,hs.start,hs.length,hs.last,
      hs.clauseSize,hs.clauseIndex,hs.recordCount,hs.width,hs.scratch,hs.raw,hs.starts,
      hs.lengths,hs.polarities,hs.clauses,hs.token]
    split <;> omega
  have hzBound : SpanBound z := ⟨hb.start,hb.length,hb.clauseSize,hb.clauseIndex,hb.records⟩
  obtain ⟨N,t,ht,h₄,hN⟩ := delimiter_suffix_exec r a k codes z U hRep hzBound
  change t ≤ 30*(s.index+3) at ht
  have hpc : P.scalar (r 11) = M.scalar (r 11) := by simp [P]
  rw [hpc] at hm
  have hcomp := hs.comparison
  have hcs := hb.clauseSize
  refine ⟨N,_,by omega,RegExec.seq h₁ (RegExec.seq h₂ (RegExec.seq h₃ h₄)),hN⟩

omit [DecidableEq A] in
private theorem Represents.setToken {r : Roles S} {a : Arrays A} {k : ℕ}
    {codes : List ℕ} {s : SpanScan} {M : Registers S A}
    (h : Represents r a k codes s M) (v : ℕ) (hv : v ≤ 7) :
    Represents r a k codes s (M.setScalar (r 2) v) := by
  constructor <;> simp [h.index,h.remaining,h.start,h.length,h.last,h.clauseSize,h.clauseIndex,
    h.valid,h.recordCount,h.width,h.comparison,h.scratch,h.raw,h.starts,h.lengths,h.polarities,h.clauses,hv]

private theorem branch_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) (hb : SpanBound s) (v : ℕ) :
    ∃ N t, t ≤ 100*(s.index+k+3) ∧
      RegExec ((parseBranches r a)[v]?.getD (finishStep r (.clear (r 8)))) M N t ∧
      Represents r a k codes (s.step k v) N := by
  rcases v with _|_|_|_|_|v
  · obtain ⟨N,t,ht,he,hN⟩ := bit_exec r a k codes s M hs false
    exact ⟨N,t,by omega,he,hN⟩
  · obtain ⟨N,t,ht,he,hN⟩ := bit_exec r a k codes s M hs true
    exact ⟨N,t,by omega,he,hN⟩
  · obtain ⟨N,t,ht,he,hN⟩ := literal_exec r a k codes s M hs hb true
    exact ⟨N,t,by omega,he,hN⟩
  · obtain ⟨N,t,ht,he,hN⟩ := literal_exec r a k codes s M hs hb false
    exact ⟨N,t,by omega,he,hN⟩
  · exact delimiter_exec r a k codes s M hs hb
  · obtain ⟨N,t,ht,he,hN⟩ := invalid_exec r a k codes s M hs
    exact ⟨N,t,by omega,he,hN⟩

/-- Actual single token scan, including an indexed read and finite
dispatch. -/
theorem parseStep_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (hcodes : ∀ t ∈ codes, t ≤ 7)
    (s : SpanScan) (M : Registers S A) (hs : Represents r a k codes s M)
    (hbound : SpanBound s) (hi : s.index < codes.length) :
    ∃ N t, t ≤ 500*(codes.length+k+10) ∧ RegExec (parseStep r a) M N t ∧
      Represents r a k codes (s.step k codes[s.index]) N := by
  let v := codes[s.index]
  have hv : v ≤ 7 := hcodes _ (List.getElem_mem hi)
  have hraw : M.scalar (r 0) < (M.array (a 0)).length := by rw [hs.index,hs.raw]; exact hi
  have hvalue : (M.array (a 0))[M.scalar (r 0)] = v := by simp [hs.index,hs.raw,v]
  have h₁ := getAt_exec M (a 0) (r 0) (r 2) (role_ne r (by decide)) hraw
  rw [hvalue,hs.index,hs.raw] at h₁
  let P := M.setScalar (r 2) v
  let U := P.setScalar (r 2) (v-(parseBranches r a).length)
  have hP := hs.setToken v hv
  have hU : Represents r a k codes s U :=
    hP.setToken _ ((Nat.sub_le _ _).trans hv)
  obtain ⟨N,t,ht,h₂,hN⟩ := branch_exec r a k codes s U hU hbound v
  obtain ⟨u,hu,h₃⟩ := dispatch_exec (r 2) (finishStep r (.clear (r 8)))
    (parseBranches r a) P N v t (by simp [P]) h₂
  have hh := RegExec.seq h₁ h₃
  have hlen := encodeCells_length_le_of_all_le codes 7 hcodes
  have htok := hs.token
  simp [parseBranches] at hu
  refine ⟨N,_,by omega,hh,hN⟩

/-- The complete forward scan is an actual register loop with
quadratic symbol-step complexity in the token length (for fixed k).
The mathematical decoder is not used during this execution. -/
theorem parseLoop_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (hcodes : ∀ t ∈ codes, t ≤ 7)
    (s : SpanScan) (M : Registers S A) (hs : Represents r a k codes s M)
    (hbound : SpanBound s) (hi : s.index ≤ codes.length) :
    ∃ N t, t ≤ 501*(codes.length+k+10)*(codes.length-s.index+1) ∧
      RegExec (parseLoop r a) M N t ∧
      Represents r a k codes (s.run k (codes.drop s.index)) N := by
  generalize hn : codes.length-s.index = n
  induction n generalizing s M with
  | zero =>
    have hr : M.scalar (r 1) = 0 := hs.remaining.trans hn
    have hd : codes.drop s.index = [] := by
      apply List.drop_eq_nil_of_le
      omega
    refine ⟨M,1,by simp; omega,RegExec.whileFalse hr,?_⟩
    simpa [hd,SpanScan.run] using hs
  | succ n ih =>
    have hlt : s.index < codes.length := by omega
    let v := codes[s.index]
    let q := s.step k v
    obtain ⟨N,t,ht,h₁,hN⟩ := parseStep_exec r a k codes hcodes s M hs hbound hlt
    have hidx : q.index = s.index+1 := step_index k s v
    have hq : q.index ≤ codes.length := by omega
    have hn' : codes.length-q.index = n := by omega
    obtain ⟨P,u,hu,h₂,hP⟩ := ih q N hN (SpanBound.step k s v hbound) hq hn'
    have hr : 0 < M.scalar (r 1) := by rw [hs.remaining,hn]; omega
    refine ⟨P,1+t+u,?_,RegExec.whileTrue hr h₁ h₂,?_⟩
    · have htb : 1+t ≤ 501*(codes.length+k+10) := by omega
      rw [Nat.mul_succ]
      omega
    · have hd : codes.drop s.index = v::codes.drop q.index := by
        rw [hidx,List.drop_eq_getElem_cons hlt]
      rw [hd]
      exact hP

/-- The final validity bit also enforces the absence of an unterminated
name or clause. -/
def finishValidation (r : Roles S) : RegCmd S A :=
  .seq (.ifNonzero (r 4) (.clear (r 8)) .skip)
    (.ifNonzero (r 6) (.clear (r 8)) .skip)

theorem finishValidation_exec (r : Roles S) (a : Arrays A) (k : ℕ)
    (codes : List ℕ) (s : SpanScan) (M : Registers S A)
    (hs : Represents r a k codes s M) :
    ∃ N t, t ≤ 8 ∧ RegExec (finishValidation r) M N t ∧
      N.scalar (r 8) = s.accepts.toNat ∧ (∀ a : A, N.array a = M.array a) := by
  suffices h : ∃ N t, (finishValidation r).evalStraight M = some (N,t) ∧
      t ≤ 8 ∧ N.scalar (r 8) = s.accepts.toNat ∧ (∀ a : A, N.array a = M.array a) by
    obtain ⟨N,t,he,ht,hN,ha⟩ := h
    exact ⟨N,t,ht,RegCmd.evalStraight_correct he,hN,ha⟩
  by_cases hl : 0 < s.length <;> by_cases hc : 0 < s.clauseSize <;> cases hv : s.valid <;>
    simp [finishValidation,RegCmd.evalStraight,hs.length,hs.clauseSize,hs.valid,hl,hc,hv,
      SpanScan.accepts,Nat.eq_zero_of_not_pos,Nat.ne_of_gt]

end RegisterParser
end TruthMines.Core.Complexity.SubexponentialSAT
