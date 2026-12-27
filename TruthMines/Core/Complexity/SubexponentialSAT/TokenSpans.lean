module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterTokens
public import TruthMines.Core.Complexity.FiniteStackTM2.Structured.RegisterSlice

/-! A span parser for canonical CNF tokens. Its variable identifiers
are positions and lengths in the input word, not potentially enormous
unary integers. A separate mathematical decoder is used only to
establish exact agreement with the native Cook--Levin encoding. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open CookLevin Computability

structure LiteralSpan where
  start : ℕ
  length : ℕ
  pos : Bool
  clause : ℕ
  deriving DecidableEq

structure SpanScan where
  index : ℕ
  start : ℕ
  length : ℕ
  lastBit : Bool
  clauseSize : ℕ
  clauseIndex : ℕ
  records : List LiteralSpan
  valid : Bool

def SpanScan.initial : SpanScan := ⟨0,0,0,true,0,0,[],true⟩

def SpanScan.bit (s : SpanScan) (b : Bool) : SpanScan :=
  {s with index := s.index+1, length := s.length+1, lastBit := b}

def SpanScan.literal (s : SpanScan) (pos : Bool) : SpanScan :=
  ⟨s.index+1,s.index+1,0,true,s.clauseSize+1,s.clauseIndex,
    ⟨s.start,s.length,pos,s.clauseIndex⟩::s.records,s.valid && s.lastBit⟩

def SpanScan.delimiter (s : SpanScan) (k : ℕ) : SpanScan :=
  ⟨s.index+1,s.index+1,0,true,0,s.clauseIndex+1,s.records,
    s.valid && decide (s.length = 0) && decide (s.clauseSize ≤ k)⟩

def SpanScan.step (k : ℕ) (s : SpanScan) : ℕ → SpanScan
  | 0 => s.bit false
  | 1 => s.bit true
  | 2 => s.literal true
  | 3 => s.literal false
  | 4 => s.delimiter k
  | _ => {s with index := s.index+1, valid := false}

def SpanScan.run (k : ℕ) (s : SpanScan) (codes : List ℕ) : SpanScan :=
  codes.foldl (SpanScan.step k) s

def SpanScan.accepts (s : SpanScan) : Bool :=
  s.valid && decide (s.length = 0) && decide (s.clauseSize = 0)

theorem SpanScan.run_append (k : ℕ) (s : SpanScan) (u v : List ℕ) :
    run k s (u++v) = run k (run k s u) v := by simp [run,List.foldl_append]

theorem SpanScan.run_valid_false (k : ℕ) (s : SpanScan) (h : s.valid = false)
    (codes : List ℕ) : (run k s codes).valid = false := by
  induction codes generalizing s with
  | nil => exact h
  | cons a as ih =>
    apply ih
    rcases a with _|_|_|_|_|a <;> simp [step,bit,literal,delimiter,h]

/-- Reference decoder retaining native variable indices only in the
proof. It is not the implemented scan algorithm. -/
def decodeBounded (k : ℕ) (bits : List Bool) (clause : Clause) (form : CNF) :
    List ℕ → Option CNF
  | [] => if bits.isEmpty && clause.isEmpty then some form.reverse else none
  | 0::cs => decodeBounded k (false::bits) clause form cs
  | 1::cs => decodeBounded k (true::bits) clause form cs
  | 2::cs => if isCanonBits bits.reverse then
      decodeBounded k [] (⟨decodeNat bits.reverse,true⟩::clause) form cs else none
  | 3::cs => if isCanonBits bits.reverse then
      decodeBounded k [] (⟨decodeNat bits.reverse,false⟩::clause) form cs else none
  | 4::cs => if bits.isEmpty && decide (clause.length ≤ k) then
      decodeBounded k [] [] (clause.reverse::form) cs else none
  | _ => none

private theorem canon_reverse_cons (b : Bool) (bits : List Bool) :
    isCanonBits (b::bits).reverse = b := by
  rw [isCanonBits_eq_getLastD,List.reverse_cons]
  simp

/-- The bounded-state parser accepts exactly when the mathematical
decoder succeeds. All indices and record storage are irrelevant to
this syntax check. -/
theorem SpanScan.accepts_iff_decode (k : ℕ) (s : SpanScan)
    (bits : List Bool) (clause : Clause) (form : CNF) (codes : List ℕ)
    (hv : s.valid = true) (hl : s.length = bits.length)
    (hb : s.lastBit = isCanonBits bits.reverse) (hc : s.clauseSize = clause.length) :
    (run k s codes).accepts = true ↔ (decodeBounded k bits clause form codes).isSome = true := by
  induction codes generalizing s bits clause form with
  | nil =>
    simp [run,accepts,hv,hl,hc,decodeBounded]
  | cons a cs ih =>
    change (run k (step k s a) cs).accepts = true ↔ _
    rcases a with _|_|_|_|_|a
    · rw [decodeBounded]
      exact ih (s.bit false) (false::bits) clause form (by simpa [bit] using hv)
        (by simp [bit,hl]) (canon_reverse_cons false bits).symm hc
    · rw [decodeBounded]
      exact ih (s.bit true) (true::bits) clause form (by simpa [bit] using hv)
        (by simp [bit,hl]) (canon_reverse_cons true bits).symm hc
    · change (run k (s.literal true) cs).accepts = true ↔
        (if isCanonBits bits.reverse then
          decodeBounded k [] (⟨decodeNat bits.reverse,true⟩::clause) form cs else none).isSome = true
      cases he : isCanonBits bits.reverse
      · have hfalse : (s.literal true).valid = false := by simp [literal,hb,he]
        have hh := run_valid_false k (s.literal true) hfalse cs
        simp [accepts,hh]
      · simpa using ih (s.literal true) [] (⟨decodeNat bits.reverse,true⟩::clause) form
          (by simp [literal,hv,hb,he]) (by simp [literal]) (by simp [literal,isCanonBits])
          (by simp [literal,hc])
    · change (run k (s.literal false) cs).accepts = true ↔
        (if isCanonBits bits.reverse then
          decodeBounded k [] (⟨decodeNat bits.reverse,false⟩::clause) form cs else none).isSome = true
      cases he : isCanonBits bits.reverse
      · have hfalse : (s.literal false).valid = false := by simp [literal,hb,he]
        have hh := run_valid_false k (s.literal false) hfalse cs
        simp [accepts,hh]
      · simpa using ih (s.literal false) [] (⟨decodeNat bits.reverse,false⟩::clause) form
          (by simp [literal,hv,hb,he]) (by simp [literal]) (by simp [literal,isCanonBits])
          (by simp [literal,hc])
    · change (run k (s.delimiter k) cs).accepts = true ↔
        (if bits.isEmpty && decide (clause.length ≤ k) then
          decodeBounded k [] [] (clause.reverse::form) cs else none).isSome = true
      cases he : (bits.isEmpty && decide (clause.length ≤ k))
      · have hfalse : (s.delimiter k).valid = false := by
          simpa [delimiter,hv,hl,hc] using he
        have hh := run_valid_false k (s.delimiter k) hfalse cs
        simp [accepts,hh]
      · have htrue : (s.delimiter k).valid = true := by
          simpa [delimiter,hv,hl,hc] using he
        simpa using ih (s.delimiter k) [] [] (clause.reverse::form)
          htrue (by simp [delimiter]) (by simp [delimiter,isCanonBits]) (by simp [delimiter])
    · have hfalse : (step k s (a+5)).valid = false := rfl
      have hh := run_valid_false k (step k s (a+5)) hfalse cs
      change (run k (step k s (a+5)) cs).accepts = true ↔ (none : Option CNF).isSome = true
      simp [accepts,hh]

/-- Any accepted code word is genuinely the native encoding of a
width-bounded CNF. No malformed or over-width code word survives. -/
theorem decodeBounded_sound (k : ℕ) (bits : List Bool) (clause : Clause) (form : CNF)
    (hf : ∀ c ∈ form, c.length ≤ k) (codes : List ℕ) (φ : CNF)
    (h : decodeBounded k bits clause form codes = some φ) :
    ∃ ts : List CNFToken, ts.map tokenCode = codes ∧
      decodeCNFGo bits clause form ts = some φ ∧ ∀ c ∈ φ, c.length ≤ k := by
  induction codes generalizing bits clause form with
  | nil =>
    simp only [decodeBounded] at h
    split at h
    · rename_i hg
      have he := Option.some.inj h
      refine ⟨[],rfl,?_ ,?_⟩
      · simpa [decodeCNFGo,hg] using h
      · simpa [← he] using hf
    · contradiction
  | cons a cs ih =>
    rcases a with _|_|_|_|_|a
    · obtain ⟨ts,ht,hd,hw⟩ := ih (false::bits) clause form hf h
      exact ⟨.bit0::ts,by simp [tokenCode,ht],hd,hw⟩
    · obtain ⟨ts,ht,hd,hw⟩ := ih (true::bits) clause form hf h
      exact ⟨.bit1::ts,by simp [tokenCode,ht],hd,hw⟩
    · change (if isCanonBits bits.reverse then decodeBounded k [] (⟨decodeNat bits.reverse,true⟩::clause) form cs else none) = some φ at h
      split at h
      · rename_i he
        obtain ⟨ts,ht,hd,hw⟩ := ih [] (⟨decodeNat bits.reverse,true⟩::clause) form hf h
        exact ⟨.litPos::ts,by simp [tokenCode,ht],by simpa [decodeCNFGo,he] using hd,hw⟩
      · contradiction
    · change (if isCanonBits bits.reverse then decodeBounded k [] (⟨decodeNat bits.reverse,false⟩::clause) form cs else none) = some φ at h
      split at h
      · rename_i he
        obtain ⟨ts,ht,hd,hw⟩ := ih [] (⟨decodeNat bits.reverse,false⟩::clause) form hf h
        exact ⟨.litNeg::ts,by simp [tokenCode,ht],by simpa [decodeCNFGo,he] using hd,hw⟩
      · contradiction
    · change (if bits.isEmpty && decide (clause.length ≤ k) then decodeBounded k [] [] (clause.reverse::form) cs else none) = some φ at h
      split at h
      · rename_i he
        have hgood : bits = [] ∧ clause.length ≤ k := by simpa using he
        obtain ⟨hb,hc⟩ := hgood
        obtain ⟨ts,ht,hd,hw⟩ := ih [] [] (clause.reverse::form)
          (by intro c hc'; rcases List.mem_cons.mp hc' with rfl|hc'; simpa using hc; exact hf c hc') h
        exact ⟨.endClause::ts,by simp [tokenCode,ht],by simpa [decodeCNFGo,hb] using hd,hw⟩
      · contradiction
    · simp [decodeBounded] at h

theorem accepted_codes_native (k : ℕ) (codes : List ℕ)
    (h : (SpanScan.run k SpanScan.initial codes).accepts = true) :
    ∃ φ : CNF, (encodeCNF φ).map tokenCode = codes ∧ ∀ c ∈ φ, c.length ≤ k := by
  have hh := (SpanScan.accepts_iff_decode k SpanScan.initial [] [] [] codes
    rfl rfl rfl rfl).mp h
  cases he : decodeBounded k [] [] [] codes with
  | none => simp [he] at hh
  | some φ =>
    obtain ⟨ts,ht,hd,hw⟩ := decodeBounded_sound k [] [] [] (by simp) codes φ he
    have he' := encodeCNFTokens_of_decodeCNFTokens hd
    exact ⟨φ,by rw [he',ht],hw⟩

end TruthMines.Core.Complexity.SubexponentialSAT
