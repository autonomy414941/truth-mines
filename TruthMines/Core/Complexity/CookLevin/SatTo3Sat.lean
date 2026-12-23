module

public import TruthMines.Core.Complexity.CookLevin.CNF
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit

/-! # Polynomial-time `SAT → ThreeSAT` reduction

Constructs a genuine single-pass streaming `FinStackTM2` transforming token streams produced by
`decodeTokensFinStackTM2` (`List (Option CNFToken)`) into exact 3-CNF token streams
(`List CNFToken`), composes it with `decodeTokensFinStackTM2` and `encodeTokensFinStackTM2` via
`compComputableInPolyTime`, and proves `sat_reducible_threeSat : PolyTimeReducible SAT ThreeSAT`.

For any canonically encoded formula with no empty clauses, the machine outputs
`encodeCNF (toExactThreeCNF φ)`. On malformed token streams, dangling bits, non-canonical
variable indices, or empty clauses, it outputs `encodeCNF unsat3CNF`. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Turing Computability StateTransition
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### Token helpers and length bounds -/

/-- Convert a Boolean digit to its CNF token. -/
def bitTok (b : Bool) : CNFToken := if b then .bit1 else .bit0

/-- Convert a literal polarity to its CNF token. -/
def polTok (p : Bool) : CNFToken := if p then .litPos else .litNeg

lemma encodeLit_eq_tokens (l : Lit) :
    encodeLit l = (encodeNat l.var).map bitTok ++ [polTok l.pos] := rfl

lemma encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ n := by
  have hpos : ∀ p : PosNum, (encodePosNum p).length ≤ (p : ℕ) := by
    intro p; induction p with
    | one => simp [encodePosNum]
    | bit0 m ih =>
        have hm : 1 ≤ (m : ℕ) := Nat.succ_le_of_lt (PosNum.cast_pos m)
        simp only [encodePosNum, List.length_cons, PosNum.cast_bit0]; omega
    | bit1 m ih =>
        simp only [encodePosNum, List.length_cons, PosNum.cast_bit1]; omega
  change (encodeNum (n : Num)).length ≤ n
  cases h : (n : Num) with
  | zero => simp [encodeNum]
  | pos p =>
      have hn : n = (p : ℕ) := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      rw [hn]; exact hpos p

lemma encodeLit_aux_length_le (z : ℕ) (p : Bool) : (encodeLit (auxLit z p)).length ≤ z + 2 := by
  have := encodeNat_length_le z
  rw [encodeLit_eq_tokens, auxLit, encodeNat_mul_two_add_one]
  simp; omega

lemma isCanonBits_reverse_eq_headD (rb : List Bool) :
    isCanonBits rb.reverse = rb.head?.getD true := by
  have hlast : ∀ l : List Bool, (h : l ≠ []) → isCanonBits l = l.getLast h := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons b rest ih =>
        intro _
        cases rest with
        | nil => rfl
        | cons b' rs =>
            simp only [isCanonBits, List.getLast_cons (List.cons_ne_nil b' rs)]
            exact ih (List.cons_ne_nil b' rs)
  cases rb with
  | nil => rfl
  | cons b rest =>
      rw [List.reverse_cons]
      have hne : rest.reverse ++ [b] ≠ [] := by simp
      rw [hlast _ hne, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl

/-! ### Pure streaming specification -/

/-- Advance the pure 3-SAT stream state on a single literal `l`. -/
def sat3StepLit (z : ℕ) (buf : List Lit) (acc : List CNFToken) (l : Lit) :
    ℕ × List Lit × List CNFToken :=
  let l' := liftLit l
  match buf with
  | [] => (z, [l'], acc)
  | [x1] => (z, [x1, l'], acc)
  | [x1, x2] => (z, [x1, x2, l'], acc)
  | [x1, x2, x3] =>
      (z + 1, [auxLit z false, x3, l'], acc ++ encodeClause [x1, x2, auxLit z true])
  | _ => (z, buf, acc)

/-- Advance the pure 3-SAT stream state on `.endClause`. Returns `none` on empty clause. -/
def sat3StepEnd (z : ℕ) (buf : List Lit) (acc : List CNFToken) :
    Option (ℕ × List CNFToken) :=
  match buf with
  | [] => none
  | [x1] =>
      let a := auxLit z true; let na := auxLit z false
      let b := auxLit (z + 1) true; let nb := auxLit (z + 1) false
      some (z + 2, acc ++
        encodeClause [x1, a, b] ++ encodeClause [x1, a, nb] ++
        encodeClause [x1, na, b] ++ encodeClause [x1, na, nb])
  | [x1, x2] =>
      let a := auxLit z true; let na := auxLit z false
      some (z + 1, acc ++ encodeClause [x1, x2, a] ++ encodeClause [x1, x2, na])
  | [x1, x2, x3] =>
      some (z, acc ++ encodeClause [x1, x2, x3])
  | _ => none

/-- Pure streaming `SAT → exact 3-SAT` transducer over `List (Option CNFToken)`. -/
def sat3Stream (z : ℕ) (rb : List Bool) (lastBit : Bool) (buf : List Lit)
    (acc : List CNFToken) : List (Option CNFToken) → List CNFToken
  | [] =>
      if rb.isEmpty && buf.isEmpty then acc else encodeCNF unsat3CNF
  | none :: _ => encodeCNF unsat3CNF
  | some .bit0 :: rest => sat3Stream z (false :: rb) false buf acc rest
  | some .bit1 :: rest => sat3Stream z (true :: rb) true buf acc rest
  | some .litPos :: rest =>
      if lastBit then
        let l : Lit := ⟨decodeNat rb.reverse, true⟩
        let (z', buf', acc') := sat3StepLit z buf acc l
        sat3Stream z' [] true buf' acc' rest
      else encodeCNF unsat3CNF
  | some .litNeg :: rest =>
      if lastBit then
        let l : Lit := ⟨decodeNat rb.reverse, false⟩
        let (z', buf', acc') := sat3StepLit z buf acc l
        sat3Stream z' [] true buf' acc' rest
      else encodeCNF unsat3CNF
  | some .endClause :: rest =>
      if rb.isEmpty then
        match sat3StepEnd z buf acc with
        | some (z', acc') => sat3Stream z' [] true [] acc' rest
        | none => encodeCNF unsat3CNF
      else encodeCNF unsat3CNF

/-- Top-level pure token transformation for the `SAT → ThreeSAT` reduction. -/
def sat3Tokens (opts : List (Option CNFToken)) : List CNFToken :=
  sat3Stream 0 [] true [] [] opts

private lemma sat3Stream_bits (bs : List Bool) (z : ℕ) (rb : List Bool) (lastBit : Bool)
    (buf : List Lit) (acc : List CNFToken) (rest : List (Option CNFToken)) :
    sat3Stream z rb lastBit buf acc (bs.map (fun b => some (bitTok b)) ++ rest) =
      sat3Stream z (bs.reverse ++ rb) (bs.getLast?.getD lastBit) buf acc rest := by
  induction bs generalizing rb lastBit with
  | nil => simp
  | cons b tl ih =>
      simp only [List.map_cons, List.cons_append]
      cases b
      · change sat3Stream z (false :: rb) false buf acc (tl.map (fun b => some (bitTok b)) ++ rest) = _
        rw [ih]
        cases tl with
        | nil => simp [List.reverse_cons]
        | cons hd t => simp [List.reverse_cons, List.append_assoc, List.getLast?_eq_some_getLast (List.cons_ne_nil hd t)]
      · change sat3Stream z (true :: rb) true buf acc (tl.map (fun b => some (bitTok b)) ++ rest) = _
        rw [ih]
        cases tl with
        | nil => simp [List.reverse_cons]
        | cons hd t => simp [List.reverse_cons, List.append_assoc, List.getLast?_eq_some_getLast (List.cons_ne_nil hd t)]

private lemma sat3Stream_encodeLit (l : Lit) (z : ℕ) (buf : List Lit)
    (acc : List CNFToken) (rest : List (Option CNFToken)) :
    sat3Stream z [] true buf acc ((encodeLit l).map some ++ rest) =
      let (z', buf', acc') := sat3StepLit z buf acc l
      sat3Stream z' [] true buf' acc' rest := by
  rw [encodeLit_eq_tokens, List.map_append, List.append_assoc, List.map_map]
  have hcomp : (some ∘ bitTok) = (fun b => some (bitTok b)) := rfl
  rw [hcomp, sat3Stream_bits]
  simp only [List.append_nil]
  have hlast : (encodeNat l.var).getLast?.getD true = true := by
    have hc := isCanonBits_encodeNat l.var
    have := isCanonBits_reverse_eq_headD (encodeNat l.var).reverse
    rw [List.reverse_reverse] at this
    rw [this] at hc
    simpa [List.head?_reverse] using hc
  simp only [hlast]
  cases l with | mk lv lp => cases lp <;> simp [polTok, sat3Stream]

private lemma sat3Stream_splitTail (z : ℕ) (x₁ x₂ x₃ : Lit) (ls : List Lit)
    (acc : List CNFToken) (rest : List (Option CNFToken)) :
    sat3Stream z [] true [x₁, x₂, x₃] acc
        ((ls.flatMap encodeLit ++ [CNFToken.endClause]).map some ++ rest) =
      let (z', cs) := splitClause.splitClauseTail z x₁ x₂ x₃ ls
      sat3Stream z' [] true [] (acc ++ encodeCNF cs) rest := by
  induction ls generalizing z x₁ x₂ x₃ acc with
  | nil =>
      simp only [List.flatMap_nil, List.nil_append, List.map_cons, List.map_nil,
        List.singleton_append, sat3Stream, List.isEmpty_nil, ↓reduceIte,
        sat3StepEnd, splitClause.splitClauseTail, encodeCNF, encodeClause, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
  | cons l rs ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.map_append]
      rw [sat3Stream_encodeLit]
      dsimp only [sat3StepLit]
      rw [show (rs.flatMap encodeLit).map some ++ (List.map some [CNFToken.endClause] ++ rest) =
          (rs.flatMap encodeLit ++ [CNFToken.endClause]).map some ++ rest by simp [List.append_assoc]]
      rw [ih (z + 1) (auxLit z false) x₃ (liftLit l) (acc ++ encodeClause [x₁, x₂, auxLit z true])]
      simp [splitClause.splitClauseTail, encodeCNF, List.append_assoc]

private lemma sat3Stream_encodeClause_nonempty (c : Clause) (hc : c ≠ []) (z : ℕ)
    (acc : List CNFToken) (rest : List (Option CNFToken)) :
    sat3Stream z [] true [] acc ((encodeClause c).map some ++ rest) =
      let (z', cs) := splitClause z c
      sat3Stream z' [] true [] (acc ++ encodeCNF cs) rest := by
  unfold encodeClause
  match c with
  | [] => exact absurd rfl hc
  | [l₁] =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
        List.append_assoc]
      rw [sat3Stream_encodeLit]
      simp [sat3StepLit, sat3Stream, sat3StepEnd, splitClause, encodeCNF, List.append_assoc]
  | [l₁, l₂] =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
        List.append_assoc]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      rw [sat3Stream_encodeLit]
      simp [sat3StepLit, sat3Stream, sat3StepEnd, splitClause, encodeCNF, List.append_assoc]
  | [l₁, l₂, l₃] =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
        List.append_assoc]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      rw [sat3Stream_encodeLit]
      simp [sat3StepLit, sat3Stream, sat3StepEnd, splitClause, encodeCNF]
  | l₁ :: l₂ :: l₃ :: l₄ :: rs =>
      simp only [List.flatMap_cons, List.append_assoc, List.map_append]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      rw [sat3Stream_encodeLit]; dsimp only [sat3StepLit]
      have htail := sat3Stream_splitTail z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rs) acc rest
      simp only [List.flatMap_cons, List.append_assoc, List.map_append] at htail
      simpa [splitClause] using htail

private lemma sat3Stream_encodeCNF_nonempty (φ : CNF) (hne : ∀ c ∈ φ, c ≠ [])
    (z : ℕ) (acc : List CNFToken) :
    sat3Stream z [] true [] acc ((encodeCNF φ).map some) =
      acc ++ encodeCNF (toExactThreeCNFGo z φ).2 := by
  induction φ generalizing z acc with
  | nil => simp [sat3Stream, toExactThreeCNFGo, encodeCNF]
  | cons c rs ih =>
      simp only [encodeCNF, List.flatMap_cons, List.map_append]
      rw [sat3Stream_encodeClause_nonempty c (hne c (by simp))]
      dsimp only [toExactThreeCNFGo]
      have hih := ih (fun d hd => hne d (List.mem_cons_of_mem _ hd)) (splitClause z c).1 (acc ++ encodeCNF (splitClause z c).2)
      rw [show (rs.flatMap encodeClause).map some = (encodeCNF rs).map some from rfl, hih]
      simp [encodeCNF, List.append_assoc]

lemma sat3Stream_bad_of_none (opts : List (Option CNFToken)) (h : none ∈ opts) :
    ∀ (z : ℕ) (rb : List Bool) (lastBit : Bool) (buf : List Lit) (acc : List CNFToken),
      sat3Stream z rb lastBit buf acc opts = encodeCNF unsat3CNF := by
  induction opts with
  | nil => simp at h
  | cons o rest ih =>
      intro z rb lastBit buf acc
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · cases o with
        | none => rfl
        | some t =>
            cases t with
            | bit0 => exact ih h _ _ _ _ _
            | bit1 => exact ih h _ _ _ _ _
            | litPos =>
                simp only [sat3Stream]; split_ifs
                · exact ih h _ _ _ _ _
                · rfl
            | litNeg =>
                simp only [sat3Stream]; split_ifs
                · exact ih h _ _ _ _ _
                · rfl
            | endClause =>
                simp only [sat3Stream]; split_ifs
                · cases hst : sat3StepEnd z buf acc with
                  | none => rfl
                  | some p => exact ih h _ _ _ _ _
                · rfl

lemma sat3Stream_spec (s : List Bool) :
    match decodeCNFBits s with
    | some φ =>
        if ∀ c ∈ φ, c ≠ [] then sat3Tokens (decodeTokensOpt s) = encodeCNF (toExactThreeCNF φ)
        else sat3Tokens (decodeTokensOpt s) = encodeCNF unsat3CNF
    | none => sat3Tokens (decodeTokensOpt s) = encodeCNF unsat3CNF := by
  by_cases hnone : none ∈ decodeTokensOpt s
  · have hdt_none : decodeTokens s = none := by
      cases hdt : decodeTokens s with
      | none => rfl
      | some ts =>
          have hmap := decodeTokensOpt_eq_map_some_iff.mpr hdt
          rw [hmap] at hnone; simp at hnone
    simp [decodeCNFBits, hdt_none, sat3Tokens, sat3Stream_bad_of_none _ hnone]
  · have hex_ts : ∃ ts : List CNFToken, decodeTokensOpt s = ts.map some := by
      have : ∀ l : List (Option CNFToken), none ∉ l → ∃ ts : List CNFToken, l = ts.map some := by
        intro l; induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons o rs ih =>
            intro h
            cases o with
            | none => exact absurd (by simp) h
            | some t =>
                rcases ih (fun hm => h (List.mem_cons_of_mem _ hm)) with ⟨ts, hts⟩
                exact ⟨t :: ts, by simp [hts]⟩
      exact this _ hnone
    rcases hex_ts with ⟨ts, hts_eq⟩
    have hdt_some : decodeTokens s = some ts := decodeTokensOpt_eq_map_some_iff.mp hts_eq
    unfold decodeCNFBits
    rw [hdt_some]
    dsimp only
    cases hφ : decodeCNFTokens ts with
    | some φ =>
        have hts_enc : ts = encodeCNF φ := (encodeCNFTokens_of_decodeCNFTokens hφ).symm
        subst hts_enc
        by_cases hne : ∀ c ∈ φ, c ≠ []
        · dsimp only
          rw [ite_eq_left hne]
          simpa [sat3Tokens, hts_eq, toExactThreeCNF] using
            sat3Stream_encodeCNF_nonempty φ hne 0 []
        · simp only [hne, ↓reduceIte]
          push Not at hne
          rcases hne with ⟨c₀, hc₀_mem, rfl⟩
          have hbad : ∀ (ψ : CNF) (z : ℕ) (acc : List CNFToken),
              [] ∈ ψ → sat3Stream z [] true [] acc ((encodeCNF ψ).map some) = encodeCNF unsat3CNF := by
            intro ψ; induction ψ with
            | nil => intro _ _ h; simp at h
            | cons c rs ih =>
                intro z acc hmem
                simp only [encodeCNF, List.flatMap_cons, List.map_append]
                by_cases hc : c = []
                · subst hc; simp [encodeClause, sat3Stream, sat3StepEnd, encodeCNF]
                · rw [sat3Stream_encodeClause_nonempty c hc]
                  have hrs : [] ∈ rs := by
                    simp only [List.mem_cons] at hmem
                    exact hmem.resolve_left (fun h => hc h.symm)
                  exact ih _ _ hrs
          simpa [sat3Tokens, hts_eq] using hbad φ 0 [] hc₀_mem
    | none =>
        have hbad_go : ∀ (ts0 : List CNFToken) (rb : List Bool) (rc : Clause) (rf : CNF)
            (z : ℕ) (buf : List Lit) (acc : List CNFToken),
            decodeCNFGo rb rc rf ts0 = none →
            buf.length ≤ 3 →
            (buf.isEmpty ↔ rc.isEmpty) →
            sat3Stream z rb (rb.head?.getD true) buf acc (ts0.map some) = encodeCNF unsat3CNF := by
          intro ts0; induction ts0 with
          | nil =>
              intro rb rc rf z buf acc h _ heq
              simp only [decodeCNFGo] at h
              split_ifs at h with hc
              have hbf : (rb.isEmpty && buf.isEmpty) = false := by
                cases hr : rb.isEmpty <;> cases hb : buf.isEmpty <;> simp_all
              simp [sat3Stream, hbf]
          | cons t rest ih =>
              intro rb rc rf z buf acc h hlen heq
              cases t with
              | bit0 =>
                  simpa [decodeCNFGo, sat3Stream] using ih (false :: rb) rc rf z buf acc h hlen heq
              | bit1 =>
                  simpa [decodeCNFGo, sat3Stream] using ih (true :: rb) rc rf z buf acc h hlen heq
              | litPos =>
                  simp only [decodeCNFGo] at h
                  rw [isCanonBits_reverse_eq_headD rb] at h
                  by_cases hlb : rb.head?.getD true = true
                  · simp only [hlb, ↓reduceIte] at h
                    rw [sat3Stream.eq_def]; simp only [hlb, ↓reduceIte]
                    have hne_buf : (sat3StepLit z buf acc ⟨decodeNat rb.reverse, true⟩).2.1.isEmpty = false := by
                      match buf with
                      | [] | [_] | [_, _] | [_, _, _] => rfl
                      | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
                    have hle_buf : (sat3StepLit z buf acc ⟨decodeNat rb.reverse, true⟩).2.1.length ≤ 3 := by
                      match buf with
                      | [] | [_] | [_, _] | [_, _, _] => simp [sat3StepLit]
                      | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
                    exact ih [] _ rf _ _ _ h hle_buf (by rw [hne_buf]; simp)
                  · simp [sat3Stream, hlb]
              | litNeg =>
                  simp only [decodeCNFGo] at h
                  rw [isCanonBits_reverse_eq_headD rb] at h
                  by_cases hlb : rb.head?.getD true = true
                  · simp only [hlb, ↓reduceIte] at h
                    rw [sat3Stream.eq_def]; simp only [hlb, ↓reduceIte]
                    have hne_buf : (sat3StepLit z buf acc ⟨decodeNat rb.reverse, false⟩).2.1.isEmpty = false := by
                      match buf with
                      | [] | [_] | [_, _] | [_, _, _] => rfl
                      | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
                    have hle_buf : (sat3StepLit z buf acc ⟨decodeNat rb.reverse, false⟩).2.1.length ≤ 3 := by
                      match buf with
                      | [] | [_] | [_, _] | [_, _, _] => simp [sat3StepLit]
                      | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hlen; omega
                    exact ih [] _ rf _ _ _ h hle_buf (by rw [hne_buf]; simp)
                  · simp [sat3Stream, hlb]
              | endClause =>
                  simp only [decodeCNFGo] at h
                  unfold sat3Stream
                  by_cases hrb : rb.isEmpty = true
                  · simp only [hrb, ↓reduceIte] at h ⊢
                    cases hst : sat3StepEnd z buf acc with
                    | none => rfl
                    | some p => exact ih [] [] _ p.1 [] p.2 h (by simp) (by simp)
                  · simp [hrb]
        simpa [sat3Tokens, hts_eq] using hbad_go ts [] [] [] 0 [] [] (by unfold decodeCNFTokens at hφ; exact hφ) (by simp) (by simp)

/-! ### Streaming `FinTM2` implementation -/

inductive Sat3Stk : Type
  | inp | vbuf | cur | b1 | b2 | b3 | z | z2 | zTmp | tmp | outRev | out
  deriving DecidableEq

instance : Fintype Sat3Stk :=
  Fintype.ofList [.inp, .vbuf, .cur, .b1, .b2, .b3, .z, .z2, .zTmp, .tmp, .outRev, .out]
    (by intro k; cases k <;> simp)

abbrev sat3Γ : Sat3Stk → Type
  | .inp => Option CNFToken
  | .z | .z2 | .zTmp => Bool
  | _ => CNFToken

inductive Sat3Op : Type
  | copyZToZ2 | incZ | incZ2
  | emitB1 | emitB2 | emitB3
  | emitZPos | emitZNeg | emitZ2Pos | emitZ2Neg | emitEnd
  | clrZ2 | clrB1 | clrB2 | clrB3
  | storeAuxNegB1 | moveB3B2 | moveCurB1 | moveCurB2 | moveCurB3
  deriving DecidableEq

def sat3OpList : List Sat3Op :=
  [.copyZToZ2, .incZ, .incZ2,
   .emitB1, .emitB2, .emitB3,
   .emitZPos, .emitZNeg, .emitZ2Pos, .emitZ2Neg, .emitEnd,
   .clrZ2, .clrB1, .clrB2, .clrB3,
   .storeAuxNegB1, .moveB3B2, .moveCurB1, .moveCurB2, .moveCurB3]

inductive Sat3ProgId : Type
  | store1 | store2 | store3 | end3 | end2 | end1 | shift4
  deriving DecidableEq

def sat3ProgSeq : Sat3ProgId → List Sat3Op
  | .store1 => [.moveCurB1]
  | .store2 => [.moveCurB2]
  | .store3 => [.moveCurB3]
  | .end3 => [.emitB1, .emitB2, .emitB3, .emitEnd, .clrB1, .clrB2, .clrB3]
  | .end2 => [.emitB1, .emitB2, .emitZPos, .emitEnd, .emitB1, .emitB2, .emitZNeg, .emitEnd,
      .incZ, .clrB1, .clrB2]
  | .end1 => [.copyZToZ2, .incZ2,
      .emitB1, .emitZPos, .emitZ2Pos, .emitEnd,
      .emitB1, .emitZPos, .emitZ2Neg, .emitEnd,
      .emitB1, .emitZNeg, .emitZ2Pos, .emitEnd,
      .emitB1, .emitZNeg, .emitZ2Neg, .emitEnd,
      .clrZ2, .incZ, .incZ, .clrB1]
  | .shift4 => [.emitB1, .emitB2, .emitZPos, .emitEnd,
      .clrB1, .clrB2, .storeAuxNegB1, .moveB3B2, .moveCurB3, .incZ]

structure Sat3State where
  opt : Option (Option CNFToken)
  t : Option CNFToken
  b : Option Bool
  cnt : Fin 4
  inVar : Bool
  lastBit : Bool
  auxZ2 : Bool
  auxPos : Bool
  prog : Sat3ProgId
  pc : Fin 25
  deriving DecidableEq

def sat3Init : Sat3State :=
  ⟨none, none, none, 0, false, true, false, false, .store1, 0⟩

instance : Fintype Sat3ProgId :=
  Fintype.ofList [.store1, .store2, .store3, .end3, .end2, .end1, .shift4] (by
    intro x; cases x <;> simp)

instance : Fintype Sat3State :=
  Fintype.ofEquiv
    (Option (Option CNFToken) × Option CNFToken × Option Bool × Fin 4 ×
      Bool × Bool × Bool × Bool × Sat3ProgId × Fin 25)
    { toFun := fun ⟨o, t, b, c, iv, lb, az, ap, pr, pc⟩ => ⟨o, t, b, c, iv, lb, az, ap, pr, pc⟩
      invFun := fun s => (s.opt, s.t, s.b, s.cnt, s.inVar, s.lastBit, s.auxZ2, s.auxPos, s.prog, s.pc)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

inductive Sat3Lbl : Type
  | read | litRev | litDispatch | dispatch
  | copyZ1 | copyZ2 | incZ | incZRes | incZ2 | incZ2Res
  | emitB1a | emitB1b | emitB2a | emitB2b | emitB3a | emitB3b
  | aux1 | aux2 | aux3 | aux4
  | sAux1 | sAux2 | sAux3 | sAux4
  | mvB3B2a | mvB3B2b | mvCB1a | mvCB1b | mvCB2a | mvCB2b | mvCB3a | mvCB3b
  | clrZ2 | clrB1 | clrB2 | clrB3
  | eofClrZ | revOut
  | errInp | errV | errC | errB1 | errB2 | errB3 | errZ | errZ2 | errZT | errT | errOR | errO
  | halt
  deriving DecidableEq

instance : Fintype Sat3Lbl :=
  Fintype.ofList
    [.read, .litRev, .litDispatch, .dispatch,
     .copyZ1, .copyZ2, .incZ, .incZRes, .incZ2, .incZ2Res,
     .emitB1a, .emitB1b, .emitB2a, .emitB2b, .emitB3a, .emitB3b,
     .aux1, .aux2, .aux3, .aux4,
     .sAux1, .sAux2, .sAux3, .sAux4,
     .mvB3B2a, .mvB3B2b, .mvCB1a, .mvCB1b, .mvCB2a, .mvCB2b, .mvCB3a, .mvCB3b,
     .clrZ2, .clrB1, .clrB2, .clrB3,
     .eofClrZ, .revOut,
     .errInp, .errV, .errC, .errB1, .errB2, .errB3, .errZ, .errZ2, .errZT, .errT, .errOR, .errO,
     .halt]
    (by intro x; cases x <;> simp)

def sat3OpLbl : Sat3Op → Sat3Lbl
  | .copyZToZ2 => .copyZ1
  | .incZ => .incZ
  | .incZ2 => .incZ2
  | .emitB1 => .emitB1a
  | .emitB2 => .emitB2a
  | .emitB3 => .emitB3a
  | .emitZPos | .emitZNeg | .emitZ2Pos | .emitZ2Neg => .aux1
  | .emitEnd => .dispatch
  | .clrZ2 => .clrZ2
  | .clrB1 => .clrB1
  | .clrB2 => .clrB2
  | .clrB3 => .clrB3
  | .storeAuxNegB1 => .sAux1
  | .moveB3B2 => .mvB3B2a
  | .moveCurB1 => .mvCB1a
  | .moveCurB2 => .mvCB2a
  | .moveCurB3 => .mvCB3a

def sat3OpUpd (op : Sat3Op) (v : Sat3State) : Sat3State :=
  let v' := { v with pc := ⟨min (v.pc.val + 1) 24, by omega⟩ }
  match op with
  | .emitZPos => { v' with auxZ2 := false, auxPos := true }
  | .emitZNeg => { v' with auxZ2 := false, auxPos := false }
  | .emitZ2Pos => { v' with auxZ2 := true, auxPos := true }
  | .emitZ2Neg => { v' with auxZ2 := true, auxPos := false }
  | _ => v'

def sat3DispatchAux : List Sat3Op → Turing.TM2.Stmt sat3Γ Sat3Lbl Sat3State
  | [] => .load (fun v => { v with pc := 0 }) (.goto fun _ => .read)
  | .emitEnd :: rest =>
      .branch (fun v => (sat3ProgSeq v.prog)[v.pc.val]? == some .emitEnd)
        (.push .outRev (fun _ => .endClause)
          (.load (fun v => { v with pc := ⟨min (v.pc.val + 1) 24, by omega⟩ })
            (.goto fun _ => .dispatch)))
        (sat3DispatchAux rest)
  | op :: rest =>
      .branch (fun v => (sat3ProgSeq v.prog)[v.pc.val]? == some op)
        (.load (sat3OpUpd op) (.goto fun _ => sat3OpLbl op))
        (sat3DispatchAux rest)

def sat3Prog : Sat3Lbl → Turing.TM2.Stmt sat3Γ Sat3Lbl Sat3State
  | .read =>
      .pop .inp (fun v o => { v with opt := o })
        (.branch (fun v => v.opt.isSome)
          (.branch (fun v => v.opt == some (some .bit0))
            (.branch (fun v => v.inVar)
              (.push .vbuf (fun _ => .bit0)
                (.load (fun v => { v with opt := none, lastBit := false }) (.goto fun _ => .read)))
              (.push .vbuf (fun _ => .bit0)
                (.push .vbuf (fun _ => .bit0)
                  (.load (fun v => { v with opt := none, inVar := true, lastBit := false })
                    (.goto fun _ => .read)))))
            (.branch (fun v => v.opt == some (some .bit1))
              (.branch (fun v => v.inVar)
                (.push .vbuf (fun _ => .bit1)
                  (.load (fun v => { v with opt := none, lastBit := true }) (.goto fun _ => .read)))
                (.push .vbuf (fun _ => .bit0)
                  (.push .vbuf (fun _ => .bit1)
                    (.load (fun v => { v with opt := none, inVar := true, lastBit := true })
                      (.goto fun _ => .read)))))
              (.branch (fun v => v.opt == some (some .litPos))
                (.branch (fun v => v.lastBit)
                  (.push .cur (fun _ => .litPos)
                    (.load (fun v => { v with opt := none, inVar := false, lastBit := true })
                      (.goto fun _ => .litRev)))
                  (.load (fun v => { v with opt := none }) (.goto fun _ => .errInp)))
                (.branch (fun v => v.opt == some (some .litNeg))
                  (.branch (fun v => v.lastBit)
                    (.push .cur (fun _ => .litNeg)
                      (.load (fun v => { v with opt := none, inVar := false, lastBit := true })
                        (.goto fun _ => .litRev)))
                    (.load (fun v => { v with opt := none }) (.goto fun _ => .errInp)))
                  (.branch (fun v => v.opt == some (some .endClause))
                    (.branch (fun v => !v.inVar && v.cnt != 0)
                      (.load (fun v =>
                        let pr := match v.cnt.val with
                          | 1 => .end1
                          | 2 => .end2
                          | _ => .end3
                        { v with opt := none, cnt := 0, prog := pr, pc := 0 })
                        (.goto fun _ => .dispatch))
                      (.load (fun v => { v with opt := none }) (.goto fun _ => .errInp)))
                    (.load (fun v => { v with opt := none }) (.goto fun _ => .errInp)))))))
          (.branch (fun v => !v.inVar && v.cnt == 0)
            (.load (fun _ => sat3Init) (.goto fun _ => .eofClrZ))
            (.load (fun v => { v with opt := none }) (.goto fun _ => .errInp))))
  | .litRev =>
      revTransferStmt .vbuf .cur id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .litRev .litDispatch
  | .litDispatch =>
      .load (fun v =>
        match v.cnt.val with
        | 0 => { v with cnt := 1, prog := .store1, pc := 0 }
        | 1 => { v with cnt := 2, prog := .store2, pc := 0 }
        | 2 => { v with cnt := 3, prog := .store3, pc := 0 }
        | _ => { v with cnt := 3, prog := .shift4, pc := 0 })
        (.goto fun _ => .dispatch)
  | .dispatch => sat3DispatchAux sat3OpList
  | .copyZ1 =>
      revTransferStmt .z .zTmp id false (fun v => v.b) (fun v o => { v with b := o }) .copyZ1 .copyZ2
  | .copyZ2 =>
      dupRevTransferStmt .zTmp .z .z2 id false id false
        (fun v => v.b) (fun v o => { v with b := o }) .copyZ2 .dispatch
  | .incZ =>
      binIncUnbLoopStmt .z .zTmp (Equiv.refl Bool) (Equiv.refl Bool)
        (fun v => v.b) (fun v o => { v with b := o }) .incZ .incZRes
  | .incZRes =>
      revTransferStmt .zTmp .z (fun x => (Equiv.refl Bool).symm ((Equiv.refl Bool) x))
        ((Equiv.refl Bool).symm false) (fun v => v.b.map (Equiv.refl Bool).symm)
        (fun v o => { v with b := o.map (Equiv.refl Bool) }) .incZRes .dispatch
  | .incZ2 =>
      binIncUnbLoopStmt .z2 .zTmp (Equiv.refl Bool) (Equiv.refl Bool)
        (fun v => v.b) (fun v o => { v with b := o }) .incZ2 .incZ2Res
  | .incZ2Res =>
      revTransferStmt .zTmp .z2 (fun x => (Equiv.refl Bool).symm ((Equiv.refl Bool) x))
        ((Equiv.refl Bool).symm false) (fun v => v.b.map (Equiv.refl Bool).symm)
        (fun v o => { v with b := o.map (Equiv.refl Bool) }) .incZ2Res .dispatch
  | .emitB1a =>
      dupRevTransferStmt .b1 .tmp .outRev id .bit0 id .bit0
        (fun v => v.t) (fun v o => { v with t := o }) .emitB1a .emitB1b
  | .emitB1b =>
      revTransferStmt .tmp .b1 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .emitB1b .dispatch
  | .emitB2a =>
      dupRevTransferStmt .b2 .tmp .outRev id .bit0 id .bit0
        (fun v => v.t) (fun v o => { v with t := o }) .emitB2a .emitB2b
  | .emitB2b =>
      revTransferStmt .tmp .b2 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .emitB2b .dispatch
  | .emitB3a =>
      dupRevTransferStmt .b3 .tmp .outRev id .bit0 id .bit0
        (fun v => v.t) (fun v o => { v with t := o }) .emitB3a .emitB3b
  | .emitB3b =>
      revTransferStmt .tmp .b3 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .emitB3b .dispatch
  | .aux1 =>
      .push .outRev (fun _ => .bit1) (.goto fun _ => .aux2)
  | .aux2 =>
      .branch (fun v => v.auxZ2)
        (dupRevTransferStmt .z2 .zTmp .outRev id false bitTok .bit0
          (fun v => v.b) (fun v o => { v with b := o }) .aux2 .aux3)
        (dupRevTransferStmt .z .zTmp .outRev id false bitTok .bit0
          (fun v => v.b) (fun v o => { v with b := o }) .aux2 .aux3)
  | .aux3 =>
      .push .outRev (fun v => polTok v.auxPos) (.goto fun _ => .aux4)
  | .aux4 =>
      .branch (fun v => v.auxZ2)
        (revTransferStmt .zTmp .z2 id false (fun v => v.b) (fun v o => { v with b := o }) .aux4 .dispatch)
        (revTransferStmt .zTmp .z id false (fun v => v.b) (fun v o => { v with b := o }) .aux4 .dispatch)
  | .sAux1 =>
      revTransferStmt .z .zTmp id false (fun v => v.b) (fun v o => { v with b := o }) .sAux1 .sAux2
  | .sAux2 =>
      .push .b1 (fun _ => .litNeg) (.goto fun _ => .sAux3)
  | .sAux3 =>
      dupRevTransferStmt .zTmp .z .b1 id false bitTok .bit0
        (fun v => v.b) (fun v o => { v with b := o }) .sAux3 .sAux4
  | .sAux4 =>
      .push .b1 (fun _ => .bit1) (.goto fun _ => .dispatch)
  | .mvB3B2a =>
      revTransferStmt .b3 .tmp id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvB3B2a .mvB3B2b
  | .mvB3B2b =>
      revTransferStmt .tmp .b2 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvB3B2b .dispatch
  | .mvCB1a =>
      revTransferStmt .cur .tmp id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB1a .mvCB1b
  | .mvCB1b =>
      revTransferStmt .tmp .b1 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB1b .dispatch
  | .mvCB2a =>
      revTransferStmt .cur .tmp id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB2a .mvCB2b
  | .mvCB2b =>
      revTransferStmt .tmp .b2 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB2b .dispatch
  | .mvCB3a =>
      revTransferStmt .cur .tmp id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB3a .mvCB3b
  | .mvCB3b =>
      revTransferStmt .tmp .b3 id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .mvCB3b .dispatch
  | .clrZ2 =>
      clearStackStmt .z2 (fun v => v.b) (fun v o => { v with b := o }) .clrZ2 .dispatch
  | .clrB1 =>
      clearStackStmt .b1 (fun v => v.t) (fun v o => { v with t := o }) .clrB1 .dispatch
  | .clrB2 =>
      clearStackStmt .b2 (fun v => v.t) (fun v o => { v with t := o }) .clrB2 .dispatch
  | .clrB3 =>
      clearStackStmt .b3 (fun v => v.t) (fun v o => { v with t := o }) .clrB3 .dispatch
  | .eofClrZ =>
      clearStackStmt .z (fun v => v.b) (fun v o => { v with b := o }) .eofClrZ .revOut
  | .revOut =>
      revTransferStmt .outRev .out id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .revOut .halt
  | .errInp => clearStackStmt .inp (fun v => v.opt) (fun v o => { v with opt := o }) .errInp .errV
  | .errV => clearStackStmt .vbuf (fun v => v.t) (fun v o => { v with t := o }) .errV .errC
  | .errC => clearStackStmt .cur (fun v => v.t) (fun v o => { v with t := o }) .errC .errB1
  | .errB1 => clearStackStmt .b1 (fun v => v.t) (fun v o => { v with t := o }) .errB1 .errB2
  | .errB2 => clearStackStmt .b2 (fun v => v.t) (fun v o => { v with t := o }) .errB2 .errB3
  | .errB3 => clearStackStmt .b3 (fun v => v.t) (fun v o => { v with t := o }) .errB3 .errZ
  | .errZ => clearStackStmt .z (fun v => v.b) (fun v o => { v with b := o }) .errZ .errZ2
  | .errZ2 => clearStackStmt .z2 (fun v => v.b) (fun v o => { v with b := o }) .errZ2 .errZT
  | .errZT => clearStackStmt .zTmp (fun v => v.b) (fun v o => { v with b := o }) .errZT .errT
  | .errT => clearStackStmt .tmp (fun v => v.t) (fun v o => { v with t := o }) .errT .errOR
  | .errOR => clearStackStmt .outRev (fun v => v.t) (fun v o => { v with t := o }) .errOR .errO
  | .errO =>
      .pop .out (fun v o => { v with t := o })
        (.branch (fun v => v.t.isSome)
          (.load (fun v => { v with t := none }) (.goto fun _ => .errO))
          (.load (fun _ => sat3Init) (pushConstStmt .out (encodeCNF unsat3CNF).reverse .halt)))
  | .halt => .load (fun _ => sat3Init) .halt

/-- Finite TM2 implementing `sat3Tokens`. -/
abbrev sat3FinTM2 : FinTM2 where
  K := Sat3Stk
  k₀ := .inp
  k₁ := .out
  Γ := sat3Γ
  Λ := Sat3Lbl
  main := .read
  σ := Sat3State
  initialState := sat3Init
  m := sat3Prog

/-! ### Step-by-step evaluation lemmas -/

private lemma step1 {M : Sat3Lbl → Turing.TM2.Stmt sat3Γ Sat3Lbl Sat3State}
    {c₁ c₂ : Turing.TM2.Cfg sat3Γ Sat3Lbl Sat3State}
    (h : Turing.TM2.step M c₁ = some c₂) :
    (flip bind (Turing.TM2.step M))^[1] (some c₁) = some c₂ := by
  rw [Function.iterate_one]; dsimp only [flip, Option.bind]; exact h

private lemma sat3_step_dispatch (v : Sat3State) (S : ∀ k, List (sat3Γ k)) (op : Sat3Op)
    (heq : (sat3ProgSeq v.prog)[v.pc.val]? = some op) :
    Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ =
      some (if op = .emitEnd then
        ⟨some .dispatch, { v with pc := ⟨min (v.pc.val + 1) 24, by omega⟩ },
          Function.update S .outRev (.endClause :: S .outRev)⟩
      else ⟨some (sat3OpLbl op), sat3OpUpd op v, S⟩) := by
  change some (Turing.TM2.stepAux (sat3DispatchAux sat3OpList) v S) = _
  have hmem : op ∈ sat3OpList := by cases op <;> simp [sat3OpList]
  congr 1
  cases op <;> simp [sat3DispatchAux, sat3OpList, Turing.TM2.stepAux, heq, sat3OpUpd, sat3OpLbl]

private lemma sat3_step_dispatch_none (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (heq : (sat3ProgSeq v.prog)[v.pc.val]? = none) :
    Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ =
      some ⟨some .read, { v with pc := 0 }, S⟩ := by
  change some (Turing.TM2.stepAux (sat3DispatchAux sat3OpList) v S) = _
  simp [sat3DispatchAux, sat3OpList, Turing.TM2.stepAux, heq]

private lemma sat3_err_evals (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (hopt : v.opt = none) (ht : v.t = none) (hb : v.b = none) :
    ∃ n : ℕ,
      n ≤ (S .inp).length + (S .vbuf).length + (S .cur).length + (S .b1).length +
        (S .b2).length + (S .b3).length + (S .z).length + (S .z2).length +
        (S .zTmp).length + (S .tmp).length + (S .outRev).length + (S .out).length + 14 ∧
      (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .errInp, v, S⟩) =
        some (haltList sat3FinTM2 ((encodeCNF unsat3CNF).map (Equiv.refl CNFToken).invFun)) := by
  have c1 := clearStack_evals sat3Prog .inp (fun u => u.opt) (fun u o => { u with opt := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errInp .errV rfl (S .inp) v S hopt rfl
  let S1 := Function.update S .inp []
  have c2 := clearStack_evals sat3Prog .vbuf (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errV .errC rfl (S .vbuf) v S1 ht (by simp [S1])
  let S2 := Function.update S1 .vbuf []
  have c3 := clearStack_evals sat3Prog .cur (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errC .errB1 rfl (S .cur) v S2 ht (by simp [S2, S1])
  let S3 := Function.update S2 .cur []
  have c4 := clearStack_evals sat3Prog .b1 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errB1 .errB2 rfl (S .b1) v S3 ht (by simp [S3, S2, S1])
  let S4 := Function.update S3 .b1 []
  have c5 := clearStack_evals sat3Prog .b2 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errB2 .errB3 rfl (S .b2) v S4 ht (by simp [S4, S3, S2, S1])
  let S5 := Function.update S4 .b2 []
  have c6 := clearStack_evals sat3Prog .b3 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errB3 .errZ rfl (S .b3) v S5 ht (by simp [S5, S4, S3, S2, S1])
  let S6 := Function.update S5 .b3 []
  have c7 := clearStack_evals sat3Prog .z (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errZ .errZ2 rfl (S .z) v S6 hb (by simp [S6, S5, S4, S3, S2, S1])
  let S7 := Function.update S6 .z []
  have c8 := clearStack_evals sat3Prog .z2 (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errZ2 .errZT rfl (S .z2) v S7 hb (by simp [S7, S6, S5, S4, S3, S2, S1])
  let S8 := Function.update S7 .z2 []
  have c9 := clearStack_evals sat3Prog .zTmp (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errZT .errT rfl (S .zTmp) v S8 hb (by simp [S8, S7, S6, S5, S4, S3, S2, S1])
  let S9 := Function.update S8 .zTmp []
  have c10 := clearStack_evals sat3Prog .tmp (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errT .errOR rfl (S .tmp) v S9 ht (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1])
  let S10 := Function.update S9 .tmp []
  have c11 := clearStack_evals sat3Prog .outRev (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .errOR .errO rfl (S .outRev) v S10 ht (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
  let S11 := Function.update S10 .outRev []
  have hclrO : ∀ (xs : List CNFToken) (St : ∀ k, List (sat3Γ k)),
      St .out = xs → (∀ k, k ≠ .out → St k = []) →
      (flip bind (Turing.TM2.step sat3Prog))^[xs.length + 1] (some ⟨some .errO, v, St⟩) =
        some ⟨some .halt, sat3Init, Function.update St .out (encodeCNF unsat3CNF)⟩ := by
    intro xs; induction xs with
    | nil =>
        intro St hO _
        rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
        change some (Turing.TM2.stepAux (sat3Prog .errO) v St) = _
        simp only [sat3Prog, Turing.TM2.stepAux, hO, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        rw [stepAux_pushConstStmt]
        simp only [List.reverse_reverse]
        congr 2; funext k; by_cases hk : k = .out <;> simp [Function.update, hk]
    | cons x rest ih =>
        intro St hO hother
        rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
          Function.iterate_succ_apply, flip_bind_some]
        let St' := Function.update St .out rest
        have hst : Turing.TM2.step sat3Prog ⟨some .errO, v, St⟩ = some ⟨some .errO, v, St'⟩ := by
          change some (Turing.TM2.stepAux (sat3Prog .errO) v St) = _
          simp only [sat3Prog, Turing.TM2.stepAux, hO, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond]
          congr 2; cases v; simp_all
        rw [hst, ih St' (by simp [St']) (fun k hk => by simp [St', hk, hother k hk])]
        congr 2; funext k; by_cases hk : k = .out <;> simp [St', Function.update, hk]
  have h11_other : ∀ k, k ≠ .out → S11 k = [] := by
    intro k hk; cases k <;> simp_all [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have h11_out : S11 .out = S .out := by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have c12 := hclrO (S .out) S11 h11_out h11_other
  have hend : Function.update S11 .out (encodeCNF unsat3CNF) =
      (haltList sat3FinTM2 ((encodeCNF unsat3CNF).map (Equiv.refl CNFToken).invFun)).stk := by
    funext k; cases k <;> simp [haltList, sat3FinTM2, Function.update, h11_other, List.map_id]
  rw [hend] at c12
  have hhalt : (flip bind (Turing.TM2.step sat3Prog))^[1]
      (some ⟨some .halt, sat3Init,
        (haltList sat3FinTM2 ((encodeCNF unsat3CNF).map (Equiv.refl CNFToken).invFun)).stk⟩) =
      some (haltList sat3FinTM2 ((encodeCNF unsat3CNF).map (Equiv.refl CNFToken).invFun)) := by
    rw [Function.iterate_one]; rfl
  have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
    (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
    (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
      c1 c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) hhalt
  exact ⟨_, by omega, hrun⟩

/-! ### Helper micro-routine lemmas (emit, copy, storeAux, inc, clear, move) -/

private lemma sat3_emitB1_evals (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (ht : v.t = none) (hT : S .tmp = []) (xs : List CNFToken) (hB : S .b1 = xs) :
    (flip bind (Turing.TM2.step sat3Prog))^[2 * xs.length + 2]
        (some ⟨some .emitB1a, v, S⟩) =
      some ⟨some .dispatch, v, Function.update S .outRev (xs.reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals sat3Prog .b1 .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id .bit0 id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB1a .emitB1b rfl xs v S ht hB
  rw [hT, List.append_nil, List.map_id] at h1
  let S1 := Function.update (Function.update (Function.update S .b1 []) .tmp xs.reverse)
    .outRev (xs.reverse ++ S .outRev)
  have h2 := revTransfer_evals sat3Prog .tmp .b1 (by intro h; cases h)
    id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB1b .dispatch rfl xs.reverse v S1 ht (by simp [S1])
  have hS1_b : S1 .b1 = [] := by simp [S1]
  rw [hS1_b, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show xs.length + 1 + (xs.length + 1) = 2 * xs.length + 2 by omega] at hrun
  convert hrun using 3
  funext k; cases k <;> simp [S1, Function.update, hB, hT]

private lemma sat3_emitB2_evals (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (ht : v.t = none) (hT : S .tmp = []) (xs : List CNFToken) (hB : S .b2 = xs) :
    (flip bind (Turing.TM2.step sat3Prog))^[2 * xs.length + 2]
        (some ⟨some .emitB2a, v, S⟩) =
      some ⟨some .dispatch, v, Function.update S .outRev (xs.reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals sat3Prog .b2 .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id .bit0 id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB2a .emitB2b rfl xs v S ht hB
  rw [hT, List.append_nil, List.map_id] at h1
  let S1 := Function.update (Function.update (Function.update S .b2 []) .tmp xs.reverse)
    .outRev (xs.reverse ++ S .outRev)
  have h2 := revTransfer_evals sat3Prog .tmp .b2 (by intro h; cases h)
    id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB2b .dispatch rfl xs.reverse v S1 ht (by simp [S1])
  have hS1_b : S1 .b2 = [] := by simp [S1]
  rw [hS1_b, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show xs.length + 1 + (xs.length + 1) = 2 * xs.length + 2 by omega] at hrun
  convert hrun using 3
  funext k; cases k <;> simp [S1, Function.update, hB, hT]

private lemma sat3_emitB3_evals (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (ht : v.t = none) (hT : S .tmp = []) (xs : List CNFToken) (hB : S .b3 = xs) :
    (flip bind (Turing.TM2.step sat3Prog))^[2 * xs.length + 2]
        (some ⟨some .emitB3a, v, S⟩) =
      some ⟨some .dispatch, v, Function.update S .outRev (xs.reverse ++ S .outRev)⟩ := by
  have h1 := dupRevTransfer_evals sat3Prog .b3 .tmp .outRev
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    id .bit0 id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB3a .emitB3b rfl xs v S ht hB
  rw [hT, List.append_nil, List.map_id] at h1
  let S1 := Function.update (Function.update (Function.update S .b3 []) .tmp xs.reverse)
    .outRev (xs.reverse ++ S .outRev)
  have h2 := revTransfer_evals sat3Prog .tmp .b3 (by intro h; cases h)
    id .bit0 (fun u => u.t) (fun u o => { u with t := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .emitB3b .dispatch rfl xs.reverse v S1 ht (by simp [S1])
  have hS1_b : S1 .b3 = [] := by simp [S1]
  rw [hS1_b, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at h2
  have hrun := iterate_step_trans _ h1 h2
  rw [show xs.length + 1 + (xs.length + 1) = 2 * xs.length + 2 by omega] at hrun
  convert hrun using 3
  funext k; cases k <;> simp [S1, Function.update, hB, hT]

private lemma sat3_emitAux_evals (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (hb : v.b = none) (hZT : S .zTmp = []) (zv : ℕ)
    (hZ : if v.auxZ2 then S .z2 = encodeNat zv else S .z = encodeNat zv) :
    (flip bind (Turing.TM2.step sat3Prog))^[2 * (encodeNat zv).length + 4]
        (some ⟨some .aux1, v, S⟩) =
      some ⟨some .dispatch, v,
        Function.update S .outRev ((encodeLit (auxLit zv v.auxPos)).reverse ++ S .outRev)⟩ := by
  have hs1 : Turing.TM2.step sat3Prog ⟨some .aux1, v, S⟩ =
      some ⟨some .aux2, v, Function.update S .outRev (.bit1 :: S .outRev)⟩ := rfl
  let S1 := Function.update S .outRev (.bit1 :: S .outRev)
  cases hz2 : v.auxZ2 with
  | false =>
      simp only [hz2, Bool.false_eq_true, ↓reduceIte] at hZ
      have hM2 : ∀ (St : ∀ k, List (sat3Γ k)) (u : Sat3State), u.auxZ2 = false →
          Turing.TM2.step sat3Prog ⟨some .aux2, u, St⟩ =
            Turing.TM2.step (fun _ => dupRevTransferStmt .z .zTmp .outRev id false bitTok .bit0
              (fun w => w.b) (fun w o => { w with b := o }) .aux2 .aux3) ⟨some .aux2, u, St⟩ := by
        intro St u hu; simp [Turing.TM2.step, sat3Prog, Turing.TM2.stepAux, hu]
      have hdup : ∀ (xs : List Bool) (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
          u.auxZ2 = false → u.b = none → St .z = xs →
          (flip bind (Turing.TM2.step sat3Prog))^[xs.length + 1] (some ⟨some .aux2, u, St⟩) =
            some ⟨some .aux3, u,
              Function.update (Function.update (Function.update St .z []) .zTmp (xs.reverse ++ St .zTmp))
                .outRev ((xs.map bitTok).reverse ++ St .outRev)⟩ := by
        intro xs; induction xs with
        | nil =>
            intro u St huz hub hsz
            rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
            change Turing.TM2.step sat3Prog ⟨some .aux2, u, St⟩ = _
            rw [hM2 St u huz]
            change some (Turing.TM2.stepAux _ u St) = _
            simp only [dupRevTransferStmt, Turing.TM2.stepAux, hsz, List.head?_nil, List.tail_nil,
              Option.isSome_none, cond]
            congr 2
            · cases u; simp_all
            · funext k; cases k <;> simp [Function.update]
        | cons x rest ih =>
            intro u St huz hub hsz
            rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
              Function.iterate_succ_apply, flip_bind_some]
            rw [hM2 St u huz]
            let St' := Function.update (Function.update (Function.update St .z rest) .zTmp (x :: St .zTmp))
              .outRev (bitTok x :: St .outRev)
            have hst : Turing.TM2.step (fun _ => dupRevTransferStmt .z .zTmp .outRev id false bitTok .bit0
                (fun w => w.b) (fun w o => { w with b := o }) Sat3Lbl.aux2 Sat3Lbl.aux3) ⟨some Sat3Lbl.aux2, u, St⟩ =
                some ⟨some Sat3Lbl.aux2, u, St'⟩ := by
              change some (Turing.TM2.stepAux _ u St) = _
              simp only [dupRevTransferStmt, Turing.TM2.stepAux, hsz, List.head?_cons, List.tail_cons,
                Option.isSome_some, cond, Option.elim_some, id_eq]
              congr 2
              · cases u; simp_all
            rw [hst, ih u St' huz hub (by simp [St'])]
            congr 2; funext k; cases k <;> simp [St', Function.update, List.reverse_cons, List.append_assoc]
      have h2 := hdup (encodeNat zv) v S1 hz2 hb (by simp [S1, hZ])
      let S2 := Function.update (Function.update (Function.update S1 .z []) .zTmp (encodeNat zv).reverse)
        .outRev (((encodeNat zv).map bitTok).reverse ++ .bit1 :: S .outRev)
      have h2' : (flip bind (Turing.TM2.step sat3Prog))^[(encodeNat zv).length + 1]
          (some ⟨some .aux2, v, S1⟩) = some ⟨some .aux3, v, S2⟩ := by
        simpa [S1, S2, hZT] using h2
      let S3 := Function.update S2 .outRev (polTok v.auxPos :: S2 .outRev)
      have hs3 : Turing.TM2.step sat3Prog ⟨some .aux3, v, S2⟩ = some ⟨some .aux4, v, S3⟩ := rfl
      have hM4 : ∀ (St : ∀ k, List (sat3Γ k)) (u : Sat3State), u.auxZ2 = false →
          Turing.TM2.step sat3Prog ⟨some .aux4, u, St⟩ =
            Turing.TM2.step (fun _ => revTransferStmt .zTmp .z id false
              (fun w => w.b) (fun w o => { w with b := o }) .aux4 .dispatch) ⟨some .aux4, u, St⟩ := by
        intro St u hu; simp [Turing.TM2.step, sat3Prog, Turing.TM2.stepAux, hu]
      have hrev : ∀ (xs : List Bool) (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
          u.auxZ2 = false → u.b = none → St .zTmp = xs →
          (flip bind (Turing.TM2.step sat3Prog))^[xs.length + 1] (some ⟨some .aux4, u, St⟩) =
            some ⟨some .dispatch, u,
              Function.update (Function.update St .zTmp []) .z (xs.reverse ++ St .z)⟩ := by
        intro xs; induction xs with
        | nil =>
            intro u St huz hub hszt
            rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
            change Turing.TM2.step sat3Prog ⟨some .aux4, u, St⟩ = _
            rw [hM4 St u huz]
            change some (Turing.TM2.stepAux _ u St) = _
            simp only [revTransferStmt, Turing.TM2.stepAux, hszt, List.head?_nil, List.tail_nil,
              Option.map_none, Option.isSome_none, cond]
            congr 2
            · cases u; simp_all
            · funext k; cases k <;> simp [Function.update]
        | cons x rest ih =>
            intro u St huz hub hszt
            rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
              Function.iterate_succ_apply, flip_bind_some]
            rw [hM4 St u huz]
            let St' := Function.update (Function.update St .zTmp rest) .z (x :: St .z)
            have hst : Turing.TM2.step (fun _ => revTransferStmt .zTmp .z id false
                (fun w => w.b) (fun w o => { w with b := o }) Sat3Lbl.aux4 Sat3Lbl.dispatch) ⟨some Sat3Lbl.aux4, u, St⟩ =
                some ⟨some Sat3Lbl.aux4, u, St'⟩ := by
              change some (Turing.TM2.stepAux _ u St) = _
              simp only [revTransferStmt, Turing.TM2.stepAux, hszt, List.head?_cons, List.tail_cons,
                Option.map_some, Option.isSome_some, cond, Option.getD_some, id_eq]
              congr 2
              · cases u; simp_all
            rw [hst, ih u St' huz hub (by simp [St'])]
            congr 2; funext k; cases k <;> simp [St', Function.update, List.reverse_cons, List.append_assoc]
      have h4 := hrev (encodeNat zv).reverse v S3 hz2 hb (by simp [S3, S2])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (step1 hs1) h2') (step1 hs3)) h4
      rw [show 1 + ((encodeNat zv).length + 1) + 1 + ((encodeNat zv).reverse.length + 1) =
          2 * (encodeNat zv).length + 4 by simp; omega] at hrun
      rw [hrun]; congr 2; funext k
      cases k <;> simp [S3, S2, S1, Function.update, hZ, hZT, encodeLit_eq_tokens, auxLit, bitTok,
        encodeNat_mul_two_add_one, List.reverse_append, List.append_assoc]
  | true =>
      simp only [hz2, ↓reduceIte] at hZ
      have hM2 : ∀ (St : ∀ k, List (sat3Γ k)) (u : Sat3State), u.auxZ2 = true →
          Turing.TM2.step sat3Prog ⟨some .aux2, u, St⟩ =
            Turing.TM2.step (fun _ => dupRevTransferStmt .z2 .zTmp .outRev id false bitTok .bit0
              (fun w => w.b) (fun w o => { w with b := o }) .aux2 .aux3) ⟨some .aux2, u, St⟩ := by
        intro St u hu; simp [Turing.TM2.step, sat3Prog, Turing.TM2.stepAux, hu]
      have hdup : ∀ (xs : List Bool) (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
          u.auxZ2 = true → u.b = none → St .z2 = xs →
          (flip bind (Turing.TM2.step sat3Prog))^[xs.length + 1] (some ⟨some .aux2, u, St⟩) =
            some ⟨some .aux3, u,
              Function.update (Function.update (Function.update St .z2 []) .zTmp (xs.reverse ++ St .zTmp))
                .outRev ((xs.map bitTok).reverse ++ St .outRev)⟩ := by
        intro xs; induction xs with
        | nil =>
            intro u St huz hub hsz
            rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
            change Turing.TM2.step sat3Prog ⟨some .aux2, u, St⟩ = _
            rw [hM2 St u huz]
            change some (Turing.TM2.stepAux _ u St) = _
            simp only [dupRevTransferStmt, Turing.TM2.stepAux, hsz, List.head?_nil, List.tail_nil,
              Option.isSome_none, cond]
            congr 2
            · cases u; simp_all
            · funext k; cases k <;> simp [Function.update]
        | cons x rest ih =>
            intro u St huz hub hsz
            rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
              Function.iterate_succ_apply, flip_bind_some]
            rw [hM2 St u huz]
            let St' := Function.update (Function.update (Function.update St .z2 rest) .zTmp (x :: St .zTmp))
              .outRev (bitTok x :: St .outRev)
            have hst : Turing.TM2.step (fun _ => dupRevTransferStmt .z2 .zTmp .outRev id false bitTok .bit0
                (fun w => w.b) (fun w o => { w with b := o }) Sat3Lbl.aux2 Sat3Lbl.aux3) ⟨some Sat3Lbl.aux2, u, St⟩ =
                some ⟨some Sat3Lbl.aux2, u, St'⟩ := by
              change some (Turing.TM2.stepAux _ u St) = _
              simp only [dupRevTransferStmt, Turing.TM2.stepAux, hsz, List.head?_cons, List.tail_cons,
                Option.isSome_some, cond, Option.elim_some, id_eq]
              congr 2
              · cases u; simp_all
            rw [hst, ih u St' huz hub (by simp [St'])]
            congr 2; funext k; cases k <;> simp [St', Function.update, List.reverse_cons, List.append_assoc]
      have h2 := hdup (encodeNat zv) v S1 hz2 hb (by simp [S1, hZ])
      let S2 := Function.update (Function.update (Function.update S1 .z2 []) .zTmp (encodeNat zv).reverse)
        .outRev (((encodeNat zv).map bitTok).reverse ++ .bit1 :: S .outRev)
      have h2' : (flip bind (Turing.TM2.step sat3Prog))^[(encodeNat zv).length + 1]
          (some ⟨some .aux2, v, S1⟩) = some ⟨some .aux3, v, S2⟩ := by
        simpa [S1, S2, hZT] using h2
      let S3 := Function.update S2 .outRev (polTok v.auxPos :: S2 .outRev)
      have hs3 : Turing.TM2.step sat3Prog ⟨some .aux3, v, S2⟩ = some ⟨some .aux4, v, S3⟩ := rfl
      have hM4 : ∀ (St : ∀ k, List (sat3Γ k)) (u : Sat3State), u.auxZ2 = true →
          Turing.TM2.step sat3Prog ⟨some .aux4, u, St⟩ =
            Turing.TM2.step (fun _ => revTransferStmt .zTmp .z2 id false
              (fun w => w.b) (fun w o => { w with b := o }) .aux4 .dispatch) ⟨some .aux4, u, St⟩ := by
        intro St u hu; simp [Turing.TM2.step, sat3Prog, Turing.TM2.stepAux, hu]
      have hrev : ∀ (xs : List Bool) (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
          u.auxZ2 = true → u.b = none → St .zTmp = xs →
          (flip bind (Turing.TM2.step sat3Prog))^[xs.length + 1] (some ⟨some .aux4, u, St⟩) =
            some ⟨some .dispatch, u,
              Function.update (Function.update St .zTmp []) .z2 (xs.reverse ++ St .z2)⟩ := by
        intro xs; induction xs with
        | nil =>
            intro u St huz hub hszt
            rw [List.length_nil, Nat.zero_add, Function.iterate_one]; dsimp only [flip, Option.bind]
            change Turing.TM2.step sat3Prog ⟨some .aux4, u, St⟩ = _
            rw [hM4 St u huz]
            change some (Turing.TM2.stepAux _ u St) = _
            simp only [revTransferStmt, Turing.TM2.stepAux, hszt, List.head?_nil, List.tail_nil,
              Option.map_none, Option.isSome_none, cond]
            congr 2
            · cases u; simp_all
            · funext k; cases k <;> simp [Function.update]
        | cons x rest ih =>
            intro u St huz hub hszt
            rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
              Function.iterate_succ_apply, flip_bind_some]
            rw [hM4 St u huz]
            let St' := Function.update (Function.update St .zTmp rest) .z2 (x :: St .z2)
            have hst : Turing.TM2.step (fun _ => revTransferStmt .zTmp .z2 id false
                (fun w => w.b) (fun w o => { w with b := o }) Sat3Lbl.aux4 Sat3Lbl.dispatch) ⟨some Sat3Lbl.aux4, u, St⟩ =
                some ⟨some Sat3Lbl.aux4, u, St'⟩ := by
              change some (Turing.TM2.stepAux _ u St) = _
              simp only [revTransferStmt, Turing.TM2.stepAux, hszt, List.head?_cons, List.tail_cons,
                Option.map_some, Option.isSome_some, cond, Option.getD_some, id_eq]
              congr 2
              · cases u; simp_all
            rw [hst, ih u St' huz hub (by simp [St'])]
            congr 2; funext k; cases k <;> simp [St', Function.update, List.reverse_cons, List.append_assoc]
      have h4 := hrev (encodeNat zv).reverse v S3 hz2 hb (by simp [S3, S2])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (step1 hs1) h2') (step1 hs3)) h4
      rw [show 1 + ((encodeNat zv).length + 1) + 1 + ((encodeNat zv).reverse.length + 1) =
          2 * (encodeNat zv).length + 4 by simp; omega] at hrun
      rw [hrun]; congr 2; funext k
      cases k <;> simp [S3, S2, S1, Function.update, hZ, hZT, encodeLit_eq_tokens, auxLit, bitTok,
        encodeNat_mul_two_add_one, List.reverse_append, List.append_assoc]

/-! ### Top-level reduction `SAT ≤ₚ ThreeSAT` -/

private lemma sat3_step_prog_evals (pid : Sat3ProgId) (zv : ℕ) (b1 b2 b3 cur : List CNFToken)
    (v : Sat3State) (S : ∀ k, List (sat3Γ k))
    (ht : v.t = none) (hb : v.b = none) (hprog : v.prog = pid) (hpc : v.pc = 0)
    (hZ : S .z = encodeNat zv) (hZ2 : S .z2 = []) (hZT : S .zTmp = []) (hT : S .tmp = [])
    (hB1 : S .b1 = b1) (hB2 : S .b2 = b2) (hB3 : S .b3 = b3) (hCur : S .cur = cur) :
    match pid with
    | .store1 =>
        ∃ n, n ≤ 2 * cur.length + 5 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0 },
              Function.update (Function.update S .cur []) .b1 (cur ++ b1)⟩
    | .store2 =>
        ∃ n, n ≤ 2 * cur.length + 5 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0 },
              Function.update (Function.update S .cur []) .b2 (cur ++ b2)⟩
    | .store3 =>
        ∃ n, n ≤ 2 * cur.length + 5 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0 },
              Function.update (Function.update S .cur []) .b3 (cur ++ b3)⟩
    | .end3 =>
        ∃ n, n ≤ 3 * (b1.length + b2.length + b3.length) + 20 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0 },
              Function.update (Function.update (Function.update (Function.update S .b1 []) .b2 []) .b3 [])
                .outRev ((b1 ++ b2 ++ b3 ++ [CNFToken.endClause]).reverse ++ S .outRev)⟩
    | .end2 =>
        ∃ n, n ≤ 6 * (b1.length + b2.length) + 8 * (encodeNat zv).length + 45 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0, auxZ2 := false, auxPos := false },
              Function.update (Function.update (Function.update S .b1 []) .b2 [])
                .outRev ((b1 ++ b2 ++ encodeLit (auxLit zv true) ++ [CNFToken.endClause] ++
                  b1 ++ b2 ++ encodeLit (auxLit zv false) ++ [CNFToken.endClause]).reverse ++ S .outRev)
                |> (fun St => Function.update St .z (encodeNat (zv + 1)))⟩
    | .end1 =>
        ∃ n, n ≤ 10 * b1.length + 25 * (encodeNat zv).length + 90 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0, auxZ2 := true, auxPos := false },
              Function.update (Function.update (Function.update S .b1 []) .z (encodeNat (zv + 2)))
                .outRev ((
                  b1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause] ++
                  b1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause] ++
                  b1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause] ++
                  b1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause]).reverse ++
                  S .outRev)⟩
    | .shift4 =>
        ∃ n, n ≤ 3 * b1.length + 3 * b2.length + 2 * b3.length + 2 * cur.length +
            8 * (encodeNat zv).length + 50 ∧
          (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .dispatch, v, S⟩) =
            some ⟨some .read, { v with pc := 0, auxZ2 := false, auxPos := true },
              Function.update
                (Function.update
                  (Function.update
                    (Function.update
                      (Function.update
                        (Function.update S .cur [])
                        .b1 (encodeLit (auxLit zv false)))
                      .b2 b3)
                    .b3 cur)
                  .z (encodeNat (zv + 1)))
                .outRev ((b1 ++ b2 ++ encodeLit (auxLit zv true) ++ [CNFToken.endClause]).reverse ++ S .outRev)⟩ := by
  have hlen_succ : (encodeNat (zv + 1)).length ≤ (encodeNat zv).length + 1 := by
    rw [← binIncUnbounded_encodeNat]
    have : ∀ xs : List Bool, (binIncUnbounded xs).length ≤ xs.length + 1 := by
      intro xs; induction xs with
      | nil => simp [binIncUnbounded]
      | cons x rest ih =>
          cases x with
          | false => simp [binIncUnbounded]
          | true => simp [binIncUnbounded]; omega
    exact this (encodeNat zv)
  have hmvCB1 : ∀ (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
      u.t = none → St .cur = cur → St .tmp = [] →
      (flip bind (Turing.TM2.step sat3Prog))^[2 * cur.length + 2] (some ⟨some .mvCB1a, u, St⟩) =
        some ⟨some .dispatch, u, Function.update (Function.update St .cur []) .b1 (cur ++ St .b1)⟩ := by
    intro u St hut hC hTm
    have r1 := revTransfer_evals sat3Prog .cur .tmp (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB1a .mvCB1b rfl cur u St hut hC
    rw [hTm, List.append_nil, List.map_id] at r1
    let St1 := Function.update (Function.update St .cur []) .tmp cur.reverse
    have r2 := revTransfer_evals sat3Prog .tmp .b1 (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB1b .dispatch rfl cur.reverse u St1 hut (by simp [St1])
    rw [List.map_id, List.reverse_reverse, List.length_reverse] at r2
    have hrun := iterate_step_trans _ r1 r2
    rw [show cur.length + 1 + (cur.length + 1) = 2 * cur.length + 2 by omega] at hrun
    rw [hrun]; congr 2; funext k; cases k <;> simp [St1, Function.update, hTm]
  have hmvCB2 : ∀ (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
      u.t = none → St .cur = cur → St .tmp = [] →
      (flip bind (Turing.TM2.step sat3Prog))^[2 * cur.length + 2] (some ⟨some .mvCB2a, u, St⟩) =
        some ⟨some .dispatch, u, Function.update (Function.update St .cur []) .b2 (cur ++ St .b2)⟩ := by
    intro u St hut hC hTm
    have r1 := revTransfer_evals sat3Prog .cur .tmp (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB2a .mvCB2b rfl cur u St hut hC
    rw [hTm, List.append_nil, List.map_id] at r1
    let St1 := Function.update (Function.update St .cur []) .tmp cur.reverse
    have r2 := revTransfer_evals sat3Prog .tmp .b2 (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB2b .dispatch rfl cur.reverse u St1 hut (by simp [St1])
    rw [List.map_id, List.reverse_reverse, List.length_reverse] at r2
    have hrun := iterate_step_trans _ r1 r2
    rw [show cur.length + 1 + (cur.length + 1) = 2 * cur.length + 2 by omega] at hrun
    rw [hrun]; congr 2; funext k; cases k <;> simp [St1, Function.update, hTm]
  have hmvCB3 : ∀ (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
      u.t = none → St .cur = cur → St .tmp = [] →
      (flip bind (Turing.TM2.step sat3Prog))^[2 * cur.length + 2] (some ⟨some .mvCB3a, u, St⟩) =
        some ⟨some .dispatch, u, Function.update (Function.update St .cur []) .b3 (cur ++ St .b3)⟩ := by
    intro u St hut hC hTm
    have r1 := revTransfer_evals sat3Prog .cur .tmp (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB3a .mvCB3b rfl cur u St hut hC
    rw [hTm, List.append_nil, List.map_id] at r1
    let St1 := Function.update (Function.update St .cur []) .tmp cur.reverse
    have r2 := revTransfer_evals sat3Prog .tmp .b3 (by intro h; cases h)
      id .bit0 (fun w => w.t) (fun w o => { w with t := o })
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .mvCB3b .dispatch rfl cur.reverse u St1 hut (by simp [St1])
    rw [List.map_id, List.reverse_reverse, List.length_reverse] at r2
    have hrun := iterate_step_trans _ r1 r2
    rw [show cur.length + 1 + (cur.length + 1) = 2 * cur.length + 2 by omega] at hrun
    rw [hrun]; congr 2; funext k; cases k <;> simp [St1, Function.update, hTm]
  have hd_ne : ∀ (u : Sat3State) (St : ∀ k, List (sat3Γ k)) (op : Sat3Op),
      (sat3ProgSeq u.prog)[u.pc.val]? = some op → op ≠ .emitEnd →
      Turing.TM2.step sat3Prog ⟨some .dispatch, u, St⟩ =
        some ⟨some (sat3OpLbl op), sat3OpUpd op u, St⟩ := by
    intro u St op heq hne
    simpa [hne] using sat3_step_dispatch u St op heq
  have hd_end : ∀ (u : Sat3State) (St : ∀ k, List (sat3Γ k)),
      (sat3ProgSeq u.prog)[u.pc.val]? = some .emitEnd →
      Turing.TM2.step sat3Prog ⟨some .dispatch, u, St⟩ =
        some ⟨some .dispatch, { u with pc := ⟨min (u.pc.val + 1) 24, by omega⟩ },
          Function.update St .outRev (.endClause :: St .outRev)⟩ := by
    intro u St heq
    simpa using sat3_step_dispatch u St .emitEnd heq
  cases pid with
  | store1 =>
      have d0 := sat3_step_dispatch v S .moveCurB1 (by simp [hprog, hpc, sat3ProgSeq])
      let v1 := sat3OpUpd .moveCurB1 v
      have m1 := hmvCB1 v1 S ht hCur hT
      have d1 := sat3_step_dispatch_none v1 (Function.update (Function.update S .cur []) .b1 (cur ++ S .b1)) (by simp [v1, sat3OpUpd, hprog, hpc, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (step1 d0) m1) (step1 d1)
      refine ⟨1 + (2 * cur.length + 2) + 1, by omega, ?_⟩
      simpa [v1, sat3OpUpd, hpc, hB1] using hrun
  | store2 =>
      have d0 := sat3_step_dispatch v S .moveCurB2 (by simp [hprog, hpc, sat3ProgSeq])
      let v1 := sat3OpUpd .moveCurB2 v
      have m1 := hmvCB2 v1 S ht hCur hT
      have d1 := sat3_step_dispatch_none v1 (Function.update (Function.update S .cur []) .b2 (cur ++ S .b2)) (by simp [v1, sat3OpUpd, hprog, hpc, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (step1 d0) m1) (step1 d1)
      refine ⟨1 + (2 * cur.length + 2) + 1, by omega, ?_⟩
      simpa [v1, sat3OpUpd, hpc, hB2] using hrun
  | store3 =>
      have d0 := sat3_step_dispatch v S .moveCurB3 (by simp [hprog, hpc, sat3ProgSeq])
      let v1 := sat3OpUpd .moveCurB3 v
      have m1 := hmvCB3 v1 S ht hCur hT
      have d1 := sat3_step_dispatch_none v1 (Function.update (Function.update S .cur []) .b3 (cur ++ S .b3)) (by simp [v1, sat3OpUpd, hprog, hpc, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (step1 d0) m1) (step1 d1)
      refine ⟨1 + (2 * cur.length + 2) + 1, by omega, ?_⟩
      simpa [v1, sat3OpUpd, hpc, hB3] using hrun
  | end3 =>
      let v1 : Sat3State := { v with pc := 1 }
      have d0' : Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ = some ⟨some .emitB1a, v1, S⟩ := by
        simpa [v1, sat3OpUpd, sat3OpLbl, hpc] using hd_ne v S .emitB1 (by simp [hprog, hpc, sat3ProgSeq]) (by decide)
      have e1 := sat3_emitB1_evals v1 S ht hT b1 hB1
      let S1 := Function.update S .outRev (b1.reverse ++ S .outRev)
      let v2 : Sat3State := { v with pc := 2 }
      have d1' : Turing.TM2.step sat3Prog ⟨some .dispatch, v1, S1⟩ = some ⟨some .emitB2a, v2, S1⟩ := by
        simpa [v1, v2, sat3OpUpd, sat3OpLbl] using hd_ne v1 S1 .emitB2 (by simp [v1, hprog, sat3ProgSeq]) (by decide)
      have e2 := sat3_emitB2_evals v2 S1 ht (by simp [S1, hT]) b2 (by simp [S1, hB2])
      let S2 := Function.update S1 .outRev (b2.reverse ++ S1 .outRev)
      let v3 : Sat3State := { v with pc := 3 }
      have d2' : Turing.TM2.step sat3Prog ⟨some .dispatch, v2, S2⟩ = some ⟨some .emitB3a, v3, S2⟩ := by
        simpa [v2, v3, sat3OpUpd, sat3OpLbl] using hd_ne v2 S2 .emitB3 (by simp [v2, hprog, sat3ProgSeq]) (by decide)
      have e3 := sat3_emitB3_evals v3 S2 ht (by simp [S2, S1, hT]) b3 (by simp [S2, S1, hB3])
      let S3 := Function.update S2 .outRev (b3.reverse ++ S2 .outRev)
      let v4 : Sat3State := { v with pc := 4 }
      let S4 := Function.update S3 .outRev (.endClause :: S3 .outRev)
      have d3' : Turing.TM2.step sat3Prog ⟨some .dispatch, v3, S3⟩ = some ⟨some .dispatch, v4, S4⟩ := by
        simpa [v3, v4, S4] using hd_end v3 S3 (by simp [v3, hprog, sat3ProgSeq])
      let v5 : Sat3State := { v with pc := 5 }
      have d4' : Turing.TM2.step sat3Prog ⟨some .dispatch, v4, S4⟩ = some ⟨some .clrB1, v5, S4⟩ := by
        simpa [v4, v5, sat3OpUpd, sat3OpLbl] using hd_ne v4 S4 .clrB1 (by simp [v4, hprog, sat3ProgSeq]) (by decide)
      have c1 := clearStack_evals sat3Prog .b1 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB1 .dispatch rfl b1 v5 S4 ht (by simp [S4, S3, S2, S1, hB1])
      let S5 := Function.update S4 .b1 []
      let v6 : Sat3State := { v with pc := 6 }
      have d5' : Turing.TM2.step sat3Prog ⟨some .dispatch, v5, S5⟩ = some ⟨some .clrB2, v6, S5⟩ := by
        simpa [v5, v6, sat3OpUpd, sat3OpLbl] using hd_ne v5 S5 .clrB2 (by simp [v5, hprog, sat3ProgSeq]) (by decide)
      have c2 := clearStack_evals sat3Prog .b2 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB2 .dispatch rfl b2 v6 S5 ht (by simp [S5, S4, S3, S2, S1, hB2])
      let S6 := Function.update S5 .b2 []
      let v7 : Sat3State := { v with pc := 7 }
      have d6' : Turing.TM2.step sat3Prog ⟨some .dispatch, v6, S6⟩ = some ⟨some .clrB3, v7, S6⟩ := by
        simpa [v6, v7, sat3OpUpd, sat3OpLbl] using hd_ne v6 S6 .clrB3 (by simp [v6, hprog, sat3ProgSeq]) (by decide)
      have c3 := clearStack_evals sat3Prog .b3 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB3 .dispatch rfl b3 v7 S6 ht (by simp [S6, S5, S4, S3, S2, S1, hB3])
      let S7 := Function.update S6 .b3 []
      have d7 := sat3_step_dispatch_none v7 S7 (by simp [v7, hprog, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
          (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _
              (step1 d0') e1) (step1 d1')) e2) (step1 d2')) e3) (step1 d3'))
            (step1 d4')) c1) (step1 d5')) c2) (step1 d6')) c3) (step1 d7)
      refine ⟨_, ?_, by
        rw [hrun]; congr 2
        funext k; cases k <;> simp [S7, S6, S5, S4, S3, S2, S1, Function.update, List.reverse_append, List.append_assoc]⟩
      omega
  | end2 =>
      let v1 : Sat3State := { v with pc := 1 }
      have d0' : Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ = some ⟨some .emitB1a, v1, S⟩ := by
        simpa [v1, sat3OpUpd, sat3OpLbl, hpc] using hd_ne v S .emitB1 (by simp [hprog, hpc, sat3ProgSeq]) (by decide)
      have e1 := sat3_emitB1_evals v1 S ht hT b1 hB1
      let S1 := Function.update S .outRev (b1.reverse ++ S .outRev)
      let v2 : Sat3State := { v with pc := 2 }
      have d1' : Turing.TM2.step sat3Prog ⟨some .dispatch, v1, S1⟩ = some ⟨some .emitB2a, v2, S1⟩ := by
        simpa [v1, v2, sat3OpUpd, sat3OpLbl] using hd_ne v1 S1 .emitB2 (by simp [v1, hprog, sat3ProgSeq]) (by decide)
      have e2 := sat3_emitB2_evals v2 S1 ht (by simp [S1, hT]) b2 (by simp [S1, hB2])
      let S2 := Function.update S1 .outRev (b2.reverse ++ S1 .outRev)
      let v3 : Sat3State := { v with pc := 3, auxZ2 := false, auxPos := true }
      have d2' : Turing.TM2.step sat3Prog ⟨some .dispatch, v2, S2⟩ = some ⟨some .aux1, v3, S2⟩ := by
        simpa [v2, v3, sat3OpUpd, sat3OpLbl] using hd_ne v2 S2 .emitZPos (by simp [v2, hprog, sat3ProgSeq]) (by decide)
      have a1 := sat3_emitAux_evals v3 S2 hb (by simp [S2, S1, hZT]) zv (by simp [v3, S2, S1, hZ])
      let S3 := Function.update S2 .outRev ((encodeLit (auxLit zv true)).reverse ++ S2 .outRev)
      let v4 : Sat3State := { v3 with pc := 4 }
      let S4 := Function.update S3 .outRev (.endClause :: S3 .outRev)
      have d3' : Turing.TM2.step sat3Prog ⟨some .dispatch, v3, S3⟩ = some ⟨some .dispatch, v4, S4⟩ := by
        simpa [v3, v4, S4] using hd_end v3 S3 (by simp [v3, hprog, sat3ProgSeq])
      let v5 : Sat3State := { v3 with pc := 5 }
      have d4' : Turing.TM2.step sat3Prog ⟨some .dispatch, v4, S4⟩ = some ⟨some .emitB1a, v5, S4⟩ := by
        simpa [v4, v5, v3, sat3OpUpd, sat3OpLbl] using hd_ne v4 S4 .emitB1 (by simp [v4, v3, hprog, sat3ProgSeq]) (by decide)
      have e3 := sat3_emitB1_evals v5 S4 ht (by simp [S4, S3, S2, S1, hT]) b1 (by simp [S4, S3, S2, S1, hB1])
      let S5 := Function.update S4 .outRev (b1.reverse ++ S4 .outRev)
      let v6 : Sat3State := { v3 with pc := 6 }
      have d5' : Turing.TM2.step sat3Prog ⟨some .dispatch, v5, S5⟩ = some ⟨some .emitB2a, v6, S5⟩ := by
        simpa [v5, v6, v3, sat3OpUpd, sat3OpLbl] using hd_ne v5 S5 .emitB2 (by simp [v5, v3, hprog, sat3ProgSeq]) (by decide)
      have e4 := sat3_emitB2_evals v6 S5 ht (by simp [S5, S4, S3, S2, S1, hT]) b2 (by simp [S5, S4, S3, S2, S1, hB2])
      let S6 := Function.update S5 .outRev (b2.reverse ++ S5 .outRev)
      let v7 : Sat3State := { v with pc := 7, auxZ2 := false, auxPos := false }
      have d6' : Turing.TM2.step sat3Prog ⟨some .dispatch, v6, S6⟩ = some ⟨some .aux1, v7, S6⟩ := by
        simpa [v6, v7, v3, sat3OpUpd, sat3OpLbl] using hd_ne v6 S6 .emitZNeg (by simp [v6, v3, hprog, sat3ProgSeq]) (by decide)
      have a2 := sat3_emitAux_evals v7 S6 hb (by simp [S6, S5, S4, S3, S2, S1, hZT]) zv (by simp [v7, S6, S5, S4, S3, S2, S1, hZ])
      let S7 := Function.update S6 .outRev ((encodeLit (auxLit zv false)).reverse ++ S6 .outRev)
      let v8 : Sat3State := { v7 with pc := 8 }
      let S8 := Function.update S7 .outRev (.endClause :: S7 .outRev)
      have d7' : Turing.TM2.step sat3Prog ⟨some .dispatch, v7, S7⟩ = some ⟨some .dispatch, v8, S8⟩ := by
        simpa [v7, v8, S8] using hd_end v7 S7 (by simp [v7, hprog, sat3ProgSeq])
      let v9 : Sat3State := { v7 with pc := 9 }
      have d8' : Turing.TM2.step sat3Prog ⟨some .dispatch, v8, S8⟩ = some ⟨some .incZ, v9, S8⟩ := by
        simpa [v8, v9, v7, sat3OpUpd, sat3OpLbl] using hd_ne v8 S8 .incZ (by simp [v8, v7, hprog, sat3ProgSeq]) (by decide)
      rcases binIncUnb_evals sat3Prog .z .zTmp (by intro h; cases h) (Equiv.refl Bool) (Equiv.refl Bool)
        (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .incZ .incZRes .dispatch rfl rfl (encodeNat zv) v9 S8 hb (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hZ])
        (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hZT]) with ⟨ni, hni, hi⟩
      rw [binIncUnbounded_encodeNat] at hi
      let S9 := Function.update S8 .z (encodeNat (zv + 1))
      have hi' : (flip bind (Turing.TM2.step sat3Prog))^[ni] (some ⟨some .incZ, v9, S8⟩) =
          some ⟨some .dispatch, v9, S9⟩ := by
        rw [hi]; congr 2; funext k; cases k <;> simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update]
      let v10 : Sat3State := { v7 with pc := 10 }
      have d9' : Turing.TM2.step sat3Prog ⟨some .dispatch, v9, S9⟩ = some ⟨some .clrB1, v10, S9⟩ := by
        simpa [v9, v10, v7, sat3OpUpd, sat3OpLbl] using hd_ne v9 S9 .clrB1 (by simp [v9, v7, hprog, sat3ProgSeq]) (by decide)
      have c1 := clearStack_evals sat3Prog .b1 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB1 .dispatch rfl b1 v10 S9 ht
        (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hB1])
      let S10 := Function.update S9 .b1 []
      let v11 : Sat3State := { v7 with pc := 11 }
      have d10' : Turing.TM2.step sat3Prog ⟨some .dispatch, v10, S10⟩ = some ⟨some .clrB2, v11, S10⟩ := by
        simpa [v10, v11, v7, sat3OpUpd, sat3OpLbl] using hd_ne v10 S10 .clrB2 (by simp [v10, v7, hprog, sat3ProgSeq]) (by decide)
      have c2 := clearStack_evals sat3Prog .b2 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB2 .dispatch rfl b2 v11 S10 ht
        (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hB2])
      let S11 := Function.update S10 .b2 []
      have d11 := sat3_step_dispatch_none v11 S11 (by simp [v11, v7, hprog, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
          (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
              (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _
                  (step1 d0') e1) (step1 d1')) e2) (step1 d2')) a1) (step1 d3')) (step1 d4')) e3)
                (step1 d5')) e4) (step1 d6')) a2) (step1 d7')) (step1 d8')) hi') (step1 d9')) c1)
                (step1 d10')) c2) (step1 d11)
      refine ⟨_, ?_, by
        rw [hrun]; congr 2
        funext k; cases k <;> simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
            Function.update, List.reverse_append, List.append_assoc]⟩
      omega
  | end1 =>
      -- copyZToZ2, incZ2, 4 clauses, clrZ2, incZ, incZ, clrB1
      let v1 : Sat3State := { v with pc := 1 }
      have d0 : Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ = some ⟨some .copyZ1, v1, S⟩ := by
        simpa [v1, sat3OpUpd, sat3OpLbl, hpc] using hd_ne v S .copyZToZ2 (by simp [hprog, hpc, sat3ProgSeq]) (by decide)
      have cz1 := revTransfer_evals sat3Prog .z .zTmp (by intro h; cases h)
        id false (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .copyZ1 .copyZ2 rfl (encodeNat zv) v1 S hb hZ
      rw [hZT, List.append_nil, List.map_id] at cz1
      let Sz1 := Function.update (Function.update S .z []) .zTmp (encodeNat zv).reverse
      have cz2 := dupRevTransfer_evals sat3Prog .zTmp .z .z2
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        id false id false (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .copyZ2 .dispatch rfl (encodeNat zv).reverse v1 Sz1 hb (by simp [Sz1])
      rw [List.length_reverse] at cz2
      let S1 := Function.update S .z2 (encodeNat zv)
      have cz2' : (flip bind (Turing.TM2.step sat3Prog))^[(encodeNat zv).length + 1]
          (some ⟨some .copyZ2, v1, Sz1⟩) = some ⟨some .dispatch, v1, S1⟩ := by
        rw [cz2]; congr 2; funext k; cases k <;> simp [Sz1, S1, Function.update, hZ, hZ2, hZT]
      let v2 : Sat3State := { v with pc := 2 }
      have d1 : Turing.TM2.step sat3Prog ⟨some .dispatch, v1, S1⟩ = some ⟨some .incZ2, v2, S1⟩ := by
        simpa [v1, v2, sat3OpUpd, sat3OpLbl] using hd_ne v1 S1 .incZ2 (by simp [v1, hprog, sat3ProgSeq]) (by decide)
      rcases binIncUnb_evals sat3Prog .z2 .zTmp (by intro h; cases h) (Equiv.refl Bool) (Equiv.refl Bool)
        (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .incZ2 .incZ2Res .dispatch rfl rfl (encodeNat zv) v2 S1 hb (by simp [S1]) (by simp [S1, hZT])
        with ⟨ni0, hni0, hi0⟩
      rw [binIncUnbounded_encodeNat] at hi0
      let S2 := Function.update S1 .z2 (encodeNat (zv + 1))
      have hi0' : (flip bind (Turing.TM2.step sat3Prog))^[ni0] (some ⟨some .incZ2, v2, S1⟩) =
          some ⟨some .dispatch, v2, S2⟩ := by
        rw [hi0]; congr 2; funext k; cases k <;> simp [S2, S1, Function.update]
      -- Helper for emitting one clause `[b1, auxLit zv p1, auxLit (zv+1) p2, .endClause]`
      have hemit4 : ∀ (pc0 : ℕ) (hpc0 : pc0 + 4 ≤ 22) (p1 p2 : Bool) (St : ∀ k, List (sat3Γ k))
          (az ap : Bool),
          St .b1 = b1 → St .tmp = [] → St .z = encodeNat zv → St .z2 = encodeNat (zv + 1) → St .zTmp = [] →
          (sat3ProgSeq .end1)[pc0]? = some .emitB1 →
          (sat3ProgSeq .end1)[pc0 + 1]? = some (if p1 then .emitZPos else .emitZNeg) →
          (sat3ProgSeq .end1)[pc0 + 2]? = some (if p2 then .emitZ2Pos else .emitZ2Neg) →
          (sat3ProgSeq .end1)[pc0 + 3]? = some .emitEnd →
          ∃ nc, nc ≤ 2 * b1.length + 2 * (encodeNat zv).length + 2 * (encodeNat (zv + 1)).length + 14 ∧
            (flip bind (Turing.TM2.step sat3Prog))^[nc]
                (some ⟨some .dispatch, { v with pc := ⟨pc0, by omega⟩, auxZ2 := az, auxPos := ap }, St⟩) =
              some ⟨some .dispatch, { v with pc := ⟨pc0 + 4, by omega⟩, auxZ2 := true, auxPos := p2 },
                Function.update St .outRev
                  ((b1 ++ encodeLit (auxLit zv p1) ++ encodeLit (auxLit (zv + 1) p2) ++ [CNFToken.endClause]).reverse ++
                    St .outRev)⟩ := by
        intro pc0 hpc0 p1 p2 St az ap hsB hsT hsZ hsZ2 hsZT hp0 hp1 hp2 hp3
        let u0 : Sat3State := { v with pc := ⟨pc0, by omega⟩, auxZ2 := az, auxPos := ap }
        let u1 : Sat3State := { u0 with pc := ⟨pc0 + 1, by omega⟩ }
        let u2 : Sat3State := { u0 with pc := ⟨pc0 + 2, by omega⟩, auxZ2 := false, auxPos := p1 }
        let u3 : Sat3State := { u0 with pc := ⟨pc0 + 3, by omega⟩, auxZ2 := true, auxPos := p2 }
        let u4 : Sat3State := { u0 with pc := ⟨pc0 + 4, by omega⟩, auxZ2 := true, auxPos := p2 }
        have q0 : Turing.TM2.step sat3Prog ⟨some .dispatch, u0, St⟩ = some ⟨some .emitB1a, u1, St⟩ := by
          simpa [u0, u1, sat3OpUpd, sat3OpLbl, Nat.min_eq_left (by omega : pc0 + 1 ≤ 24)] using
            hd_ne u0 St .emitB1 (by simpa [u0, hprog] using hp0) (by decide)
        have r1 := sat3_emitB1_evals u1 St ht hsT b1 hsB
        let St1 := Function.update St .outRev (b1.reverse ++ St .outRev)
        have q1 : Turing.TM2.step sat3Prog ⟨some .dispatch, u1, St1⟩ = some ⟨some .aux1, u2, St1⟩ := by
          have hp1' : (sat3ProgSeq u1.prog)[u1.pc.val]? = some (if p1 then .emitZPos else .emitZNeg) := by
            change (sat3ProgSeq v.prog)[pc0 + 1]? = _; rw [hprog]; exact hp1
          cases p1 <;> simpa [u1, u2, sat3OpUpd, sat3OpLbl, Nat.min_eq_left (by omega : pc0 + 2 ≤ 24)] using
            hd_ne u1 St1 _ hp1' (by decide)
        have r2 := sat3_emitAux_evals u2 St1 hb (by simp [St1, hsZT]) zv (by simp [u2, St1, hsZ])
        let St2 := Function.update St1 .outRev ((encodeLit (auxLit zv p1)).reverse ++ St1 .outRev)
        have q2 : Turing.TM2.step sat3Prog ⟨some .dispatch, u2, St2⟩ = some ⟨some .aux1, u3, St2⟩ := by
          have hp2' : (sat3ProgSeq u2.prog)[u2.pc.val]? = some (if p2 then .emitZ2Pos else .emitZ2Neg) := by
            change (sat3ProgSeq v.prog)[pc0 + 2]? = _; rw [hprog]; exact hp2
          cases p2 <;> simpa [u2, u3, sat3OpUpd, sat3OpLbl, Nat.min_eq_left (by omega : pc0 + 3 ≤ 24)] using
            hd_ne u2 St2 _ hp2' (by decide)
        have r3 := sat3_emitAux_evals u3 St2 hb (by simp [St2, St1, hsZT]) (zv + 1) (by simp [u3, St2, St1, hsZ2])
        let St3 := Function.update St2 .outRev ((encodeLit (auxLit (zv + 1) p2)).reverse ++ St2 .outRev)
        let St4 := Function.update St3 .outRev (.endClause :: St3 .outRev)
        have q3 : Turing.TM2.step sat3Prog ⟨some .dispatch, u3, St3⟩ = some ⟨some .dispatch, u4, St4⟩ := by
          have hp3' : (sat3ProgSeq u3.prog)[u3.pc.val]? = some .emitEnd := by
            change (sat3ProgSeq v.prog)[pc0 + 3]? = _; rw [hprog]; exact hp3
          simpa [u3, u4, St4, Nat.min_eq_left (by omega : pc0 + 4 ≤ 24)] using hd_end u3 St3 hp3'
        have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
          (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (step1 q0) r1) (step1 q1)) r2) (step1 q2)) r3) (step1 q3)
        refine ⟨_, ?_, by
          rw [hrun]; congr 2
          funext k; cases k <;> simp [St4, St3, St2, St1, Function.update, List.reverse_append, List.append_assoc]⟩
        omega
      rcases hemit4 2 (by omega) true true S2 v.auxZ2 v.auxPos
        (by simp [S2, S1, hB1]) (by simp [S2, S1, hT]) (by simp [S2, S1, hZ]) (by simp [S2]) (by simp [S2, S1, hZT])
        (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq])
        with ⟨nc1, hnc1, hc1⟩
      let S3 := Function.update S2 .outRev
        ((b1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause]).reverse ++ S2 .outRev)
      rcases hemit4 6 (by omega) true false S3 true true
        (by simp [S3, S2, S1, hB1]) (by simp [S3, S2, S1, hT]) (by simp [S3, S2, S1, hZ]) (by simp [S3, S2]) (by simp [S3, S2, S1, hZT])
        (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq])
        with ⟨nc2, hnc2, hc2⟩
      let S4 := Function.update S3 .outRev
        ((b1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause]).reverse ++ S3 .outRev)
      rcases hemit4 10 (by omega) false true S4 true false
        (by simp [S4, S3, S2, S1, hB1]) (by simp [S4, S3, S2, S1, hT]) (by simp [S4, S3, S2, S1, hZ]) (by simp [S4, S3, S2]) (by simp [S4, S3, S2, S1, hZT])
        (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq])
        with ⟨nc3, hnc3, hc3⟩
      let S5 := Function.update S4 .outRev
        ((b1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause]).reverse ++ S4 .outRev)
      rcases hemit4 14 (by omega) false false S5 true true
        (by simp [S5, S4, S3, S2, S1, hB1]) (by simp [S5, S4, S3, S2, S1, hT]) (by simp [S5, S4, S3, S2, S1, hZ]) (by simp [S5, S4, S3, S2]) (by simp [S5, S4, S3, S2, S1, hZT])
        (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq]) (by simp [sat3ProgSeq])
        with ⟨nc4, hnc4, hc4⟩
      let S6 := Function.update S5 .outRev
        ((b1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause]).reverse ++ S5 .outRev)
      let v18 : Sat3State := { v with pc := 18, auxZ2 := true, auxPos := false }
      let v19 : Sat3State := { v18 with pc := 19 }
      have d18 : Turing.TM2.step sat3Prog ⟨some .dispatch, v18, S6⟩ = some ⟨some .clrZ2, v19, S6⟩ := by
        simpa [v18, v19, sat3OpUpd, sat3OpLbl] using hd_ne v18 S6 .clrZ2 (by simp [v18, hprog, sat3ProgSeq]) (by decide)
      have cz := clearStack_evals sat3Prog .z2 (fun u => u.b) (fun u o => { u with b := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrZ2 .dispatch rfl (encodeNat (zv + 1)) v19 S6 hb
        (by simp [S6, S5, S4, S3, S2])
      let S7 := Function.update S6 .z2 []
      let v20 : Sat3State := { v18 with pc := 20 }
      have d19 : Turing.TM2.step sat3Prog ⟨some .dispatch, v19, S7⟩ = some ⟨some .incZ, v20, S7⟩ := by
        simpa [v19, v20, v18, sat3OpUpd, sat3OpLbl] using hd_ne v19 S7 .incZ (by simp [v19, v18, hprog, sat3ProgSeq]) (by decide)
      rcases binIncUnb_evals sat3Prog .z .zTmp (by intro h; cases h) (Equiv.refl Bool) (Equiv.refl Bool)
        (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .incZ .incZRes .dispatch rfl rfl (encodeNat zv) v20 S7 hb
        (by simp [S7, S6, S5, S4, S3, S2, S1, hZ]) (by simp [S7, S6, S5, S4, S3, S2, S1, hZT])
        with ⟨ni1, hni1, hi1⟩
      rw [binIncUnbounded_encodeNat] at hi1
      let S8 := Function.update S7 .z (encodeNat (zv + 1))
      have hi1' : (flip bind (Turing.TM2.step sat3Prog))^[ni1] (some ⟨some .incZ, v20, S7⟩) =
          some ⟨some .dispatch, v20, S8⟩ := by
        rw [hi1]; congr 2; funext k; cases k <;> simp [S8, S7, S6, S5, S4, S3, S2, S1, Function.update]
      let v21 : Sat3State := { v18 with pc := 21 }
      have d20 : Turing.TM2.step sat3Prog ⟨some .dispatch, v20, S8⟩ = some ⟨some .incZ, v21, S8⟩ := by
        simpa [v20, v21, v18, sat3OpUpd, sat3OpLbl] using hd_ne v20 S8 .incZ (by simp [v20, v18, hprog, sat3ProgSeq]) (by decide)
      rcases binIncUnb_evals sat3Prog .z .zTmp (by intro h; cases h) (Equiv.refl Bool) (Equiv.refl Bool)
        (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .incZ .incZRes .dispatch rfl rfl (encodeNat (zv + 1)) v21 S8 hb
        (by simp [S8]) (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hZT])
        with ⟨ni2, hni2, hi2⟩
      rw [binIncUnbounded_encodeNat] at hi2
      let S9 := Function.update S8 .z (encodeNat (zv + 2))
      have hi2' : (flip bind (Turing.TM2.step sat3Prog))^[ni2] (some ⟨some .incZ, v21, S8⟩) =
          some ⟨some .dispatch, v21, S9⟩ := by
        rw [hi2]; congr 2; funext k; cases k <;> simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update]
      let v22 : Sat3State := { v18 with pc := 22 }
      have d21 : Turing.TM2.step sat3Prog ⟨some .dispatch, v21, S9⟩ = some ⟨some .clrB1, v22, S9⟩ := by
        simpa [v21, v22, v18, sat3OpUpd, sat3OpLbl] using hd_ne v21 S9 .clrB1 (by simp [v21, v18, hprog, sat3ProgSeq]) (by decide)
      have cb1 := clearStack_evals sat3Prog .b1 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB1 .dispatch rfl b1 v22 S9 ht
        (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hB1])
      let S10 := Function.update S9 .b1 []
      have d22 := sat3_step_dispatch_none v22 S10 (by simp [v22, v18, hprog, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
          (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
              (iterate_step_trans _ (iterate_step_trans _
                (step1 d0) cz1) cz2') (step1 d1)) hi0') hc1) hc2) hc3) hc4)
              (step1 d18)) cz) (step1 d19)) hi1') (step1 d20)) hi2') (step1 d21)) cb1) (step1 d22)
      refine ⟨_, ?_, by
        rw [hrun]; congr 2
        funext k; cases k <;> simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
            Function.update, List.reverse_append, List.append_assoc, hZ2]⟩
      omega
  | shift4 =>
      let v1 : Sat3State := { v with pc := 1 }
      have d0 : Turing.TM2.step sat3Prog ⟨some .dispatch, v, S⟩ = some ⟨some .emitB1a, v1, S⟩ := by
        simpa [v1, sat3OpUpd, sat3OpLbl, hpc] using hd_ne v S .emitB1 (by simp [hprog, hpc, sat3ProgSeq]) (by decide)
      have e1 := sat3_emitB1_evals v1 S ht hT b1 hB1
      let S1 := Function.update S .outRev (b1.reverse ++ S .outRev)
      let v2 : Sat3State := { v with pc := 2 }
      have d1 : Turing.TM2.step sat3Prog ⟨some .dispatch, v1, S1⟩ = some ⟨some .emitB2a, v2, S1⟩ := by
        simpa [v1, v2, sat3OpUpd, sat3OpLbl] using hd_ne v1 S1 .emitB2 (by simp [v1, hprog, sat3ProgSeq]) (by decide)
      have e2 := sat3_emitB2_evals v2 S1 ht (by simp [S1, hT]) b2 (by simp [S1, hB2])
      let S2 := Function.update S1 .outRev (b2.reverse ++ S1 .outRev)
      let v3 : Sat3State := { v with pc := 3, auxZ2 := false, auxPos := true }
      have d2 : Turing.TM2.step sat3Prog ⟨some .dispatch, v2, S2⟩ = some ⟨some .aux1, v3, S2⟩ := by
        simpa [v2, v3, sat3OpUpd, sat3OpLbl] using hd_ne v2 S2 .emitZPos (by simp [v2, hprog, sat3ProgSeq]) (by decide)
      have a1 := sat3_emitAux_evals v3 S2 hb (by simp [S2, S1, hZT]) zv (by simp [v3, S2, S1, hZ])
      let S3 := Function.update S2 .outRev ((encodeLit (auxLit zv true)).reverse ++ S2 .outRev)
      let v4 : Sat3State := { v3 with pc := 4 }
      let S4 := Function.update S3 .outRev (.endClause :: S3 .outRev)
      have d3 : Turing.TM2.step sat3Prog ⟨some .dispatch, v3, S3⟩ = some ⟨some .dispatch, v4, S4⟩ := by
        simpa [v3, v4, S4] using hd_end v3 S3 (by simp [v3, hprog, sat3ProgSeq])
      let v5 : Sat3State := { v3 with pc := 5 }
      have d4 : Turing.TM2.step sat3Prog ⟨some .dispatch, v4, S4⟩ = some ⟨some .clrB1, v5, S4⟩ := by
        simpa [v4, v5, v3, sat3OpUpd, sat3OpLbl] using hd_ne v4 S4 .clrB1 (by simp [v4, v3, hprog, sat3ProgSeq]) (by decide)
      have cb1 := clearStack_evals sat3Prog .b1 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB1 .dispatch rfl b1 v5 S4 ht
        (by simp [S4, S3, S2, S1, hB1])
      let S5 := Function.update S4 .b1 []
      let v6 : Sat3State := { v3 with pc := 6 }
      have d5 : Turing.TM2.step sat3Prog ⟨some .dispatch, v5, S5⟩ = some ⟨some .clrB2, v6, S5⟩ := by
        simpa [v5, v6, v3, sat3OpUpd, sat3OpLbl] using hd_ne v5 S5 .clrB2 (by simp [v5, v3, hprog, sat3ProgSeq]) (by decide)
      have cb2 := clearStack_evals sat3Prog .b2 (fun u => u.t) (fun u o => { u with t := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clrB2 .dispatch rfl b2 v6 S5 ht
        (by simp [S5, S4, S3, S2, S1, hB2])
      let S6 := Function.update S5 .b2 []
      let v7 : Sat3State := { v3 with pc := 7 }
      have d6 : Turing.TM2.step sat3Prog ⟨some .dispatch, v6, S6⟩ = some ⟨some .sAux1, v7, S6⟩ := by
        simpa [v6, v7, v3, sat3OpUpd, sat3OpLbl] using hd_ne v6 S6 .storeAuxNegB1 (by simp [v6, v3, hprog, sat3ProgSeq]) (by decide)
      have sa1 := revTransfer_evals sat3Prog .z .zTmp (by intro h; cases h)
        id false (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .sAux1 .sAux2 rfl (encodeNat zv) v7 S6 hb (by simp [S6, S5, S4, S3, S2, S1, hZ])
      rw [show S6 .zTmp = [] by simp [S6, S5, S4, S3, S2, S1, hZT], List.append_nil, List.map_id] at sa1
      let Ssa1 := Function.update (Function.update S6 .z []) .zTmp (encodeNat zv).reverse
      let Ssa2 := Function.update Ssa1 .b1 [.litNeg]
      have sa2 : Turing.TM2.step sat3Prog ⟨some .sAux2, v7, Ssa1⟩ = some ⟨some .sAux3, v7, Ssa2⟩ := by
        change some (Turing.TM2.stepAux (sat3Prog .sAux2) v7 Ssa1) = _
        simp [sat3Prog, Turing.TM2.stepAux, Ssa2, Ssa1, S6, S5, S4, S3, S2, S1]
      have sa3 := dupRevTransfer_evals sat3Prog .zTmp .z .b1
        (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
        id false bitTok .bit0 (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .sAux3 .sAux4 rfl (encodeNat zv).reverse v7 Ssa2 hb (by simp [Ssa2, Ssa1])
      rw [List.length_reverse] at sa3
      let Ssa3 := Function.update (Function.update (Function.update Ssa2 .zTmp []) .z (encodeNat zv))
        .b1 ((encodeNat zv).map bitTok ++ [.litNeg])
      have sa3' : (flip bind (Turing.TM2.step sat3Prog))^[(encodeNat zv).length + 1]
          (some ⟨some .sAux3, v7, Ssa2⟩) = some ⟨some .sAux4, v7, Ssa3⟩ := by
        rw [sa3]; congr 2; funext k; cases k <;> simp [Ssa3, Ssa2, Ssa1, Function.update, List.map_reverse]
      let S7 := Function.update S6 .b1 (encodeLit (auxLit zv false))
      have sa4 : Turing.TM2.step sat3Prog ⟨some .sAux4, v7, Ssa3⟩ = some ⟨some .dispatch, v7, S7⟩ := by
        change some (Turing.TM2.stepAux (sat3Prog .sAux4) v7 Ssa3) = _
        simp only [sat3Prog, Turing.TM2.stepAux]
        congr 2; funext k
        cases k <;> simp [Ssa3, Ssa2, Ssa1, S7, S6, S5, S4, S3, S2, S1, Function.update,
          hZ, hZT, encodeLit_eq_tokens, auxLit, encodeNat_mul_two_add_one, bitTok, polTok]
      let v8 : Sat3State := { v3 with pc := 8 }
      have d7 : Turing.TM2.step sat3Prog ⟨some .dispatch, v7, S7⟩ = some ⟨some .mvB3B2a, v8, S7⟩ := by
        simpa [v7, v8, v3, sat3OpUpd, sat3OpLbl] using hd_ne v7 S7 .moveB3B2 (by simp [v7, v3, hprog, sat3ProgSeq]) (by decide)
      have mb1 := revTransfer_evals sat3Prog .b3 .tmp (by intro h; cases h)
        id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .mvB3B2a .mvB3B2b rfl b3 v8 S7 ht (by simp [S7, S6, S5, S4, S3, S2, S1, hB3])
      rw [show S7 .tmp = [] by simp [S7, S6, S5, S4, S3, S2, S1, hT], List.append_nil, List.map_id] at mb1
      let Smb := Function.update (Function.update S7 .b3 []) .tmp b3.reverse
      have mb2 := revTransfer_evals sat3Prog .tmp .b2 (by intro h; cases h)
        id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .mvB3B2b .dispatch rfl b3.reverse v8 Smb ht (by simp [Smb])
      rw [List.length_reverse] at mb2
      let S8 := Function.update (Function.update S7 .b3 []) .b2 b3
      have mb2' : (flip bind (Turing.TM2.step sat3Prog))^[b3.length + 1]
          (some ⟨some .mvB3B2b, v8, Smb⟩) = some ⟨some .dispatch, v8, S8⟩ := by
        rw [mb2]; congr 2; funext k; cases k <;> simp [S8, Smb, S7, S6, S5, S4, S3, S2, S1, Function.update, hT]
      let v9 : Sat3State := { v3 with pc := 9 }
      have d8 : Turing.TM2.step sat3Prog ⟨some .dispatch, v8, S8⟩ = some ⟨some .mvCB3a, v9, S8⟩ := by
        simpa [v8, v9, v3, sat3OpUpd, sat3OpLbl] using hd_ne v8 S8 .moveCurB3 (by simp [v8, v3, hprog, sat3ProgSeq]) (by decide)
      have mc1 := revTransfer_evals sat3Prog .cur .tmp (by intro h; cases h)
        id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .mvCB3a .mvCB3b rfl cur v9 S8 ht (by simp [S8, S7, S6, S5, S4, S3, S2, S1, hCur])
      rw [show S8 .tmp = [] by simp [S8, S7, S6, S5, S4, S3, S2, S1, hT], List.append_nil, List.map_id] at mc1
      let Smc := Function.update (Function.update S8 .cur []) .tmp cur.reverse
      have mc2 := revTransfer_evals sat3Prog .tmp .b3 (by intro h; cases h)
        id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .mvCB3b .dispatch rfl cur.reverse v9 Smc ht (by simp [Smc])
      rw [List.length_reverse] at mc2
      let S9 := Function.update (Function.update S8 .cur []) .b3 cur
      have mc2' : (flip bind (Turing.TM2.step sat3Prog))^[cur.length + 1]
          (some ⟨some .mvCB3b, v9, Smc⟩) = some ⟨some .dispatch, v9, S9⟩ := by
        rw [mc2]; congr 2; funext k; cases k <;> simp [S9, Smc, S8, S7, S6, S5, S4, S3, S2, S1, Function.update, hT]
      let v10 : Sat3State := { v3 with pc := 10 }
      have d9 : Turing.TM2.step sat3Prog ⟨some .dispatch, v9, S9⟩ = some ⟨some .incZ, v10, S9⟩ := by
        simpa [v9, v10, v3, sat3OpUpd, sat3OpLbl] using hd_ne v9 S9 .incZ (by simp [v9, v3, hprog, sat3ProgSeq]) (by decide)
      rcases binIncUnb_evals sat3Prog .z .zTmp (by intro h; cases h) (Equiv.refl Bool) (Equiv.refl Bool)
        (fun u => u.b) (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .incZ .incZRes .dispatch rfl rfl (encodeNat zv) v10 S9 hb
        (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hZ])
        (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hZT])
        with ⟨ni, hni, hi⟩
      rw [binIncUnbounded_encodeNat] at hi
      let S10 := Function.update S9 .z (encodeNat (zv + 1))
      have hi' : (flip bind (Turing.TM2.step sat3Prog))^[ni] (some ⟨some .incZ, v10, S9⟩) =
          some ⟨some .dispatch, v10, S10⟩ := by
        rw [hi]; congr 2; funext k; cases k <;> simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update]
      have d10 := sat3_step_dispatch_none v10 S10 (by simp [v10, v3, hprog, sat3ProgSeq])
      have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
          (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
            (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
              (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                  (iterate_step_trans _
                    (step1 d0) e1) (step1 d1)) e2) (step1 d2)) a1) (step1 d3)) (step1 d4)) cb1)
                    (step1 d5)) cb2) (step1 d6)) sa1) (step1 sa2)) sa3') (step1 sa4))
                    (step1 d7)) mb1) mb2') (step1 d8)) mc1) mc2') (step1 d9)) hi') (step1 d10)
      refine ⟨_, ?_, by
        rw [hrun]; congr 2
        funext k; cases k <;> simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
            Function.update, List.reverse_append, List.append_assoc]⟩
      omega

private lemma encodeLit_lift_eq_vbuf (rb : List Bool) (p : Bool) (hlb : rb.head?.getD true = true) :
    (if rb.isEmpty then [] else rb.map bitTok ++ [.bit0]).reverse ++ [polTok p] =
      encodeLit (liftLit ⟨decodeNat rb.reverse, p⟩) := by
  rw [encodeLit_eq_tokens, liftLit]
  cases rb with
  | nil => rfl
  | cons b rest =>
      have hc : isCanonBits (b :: rest).reverse = true := by
        rw [isCanonBits_reverse_eq_headD]; exact hlb
      have henc : encodeNat (decodeNat (b :: rest).reverse) = (b :: rest).reverse :=
        encodeNat_decodeNat_of_isCanon hc
      have hne : decodeNat (b :: rest).reverse ≠ 0 := by
        intro h0
        rw [h0] at henc
        have : (b :: rest).reverse = [] := henc.symm
        simp at this
      rw [encodeNat_mul_two, ite_eq_right hne, henc]
      simp [List.map_reverse, bitTok, List.reverse_append, List.append_assoc]

private lemma encodeLit_lift_length_le (rb : List Bool) (p : Bool) (hlb : rb.head?.getD true = true) :
    (encodeLit (liftLit ⟨decodeNat rb.reverse, p⟩)).length ≤ rb.length + 2 := by
  rw [← encodeLit_lift_eq_vbuf rb p hlb]
  cases rb <;> simp

private lemma sat3_eof_evals (zv : ℕ) (acc : List CNFToken) (v : Sat3State)
    (S : ∀ k, List (sat3Γ k))
    (hb : v.b = none) (ht : v.t = none)
    (hInp : S .inp = []) (hV : S .vbuf = []) (hCur : S .cur = [])
    (hZ : S .z = encodeNat zv) (hZ2 : S .z2 = []) (hZT : S .zTmp = []) (hT : S .tmp = [])
    (hB1 : S .b1 = []) (hB2 : S .b2 = []) (hB3 : S .b3 = [])
    (hOR : S .outRev = acc.reverse) (hO : S .out = []) :
    (flip bind (Turing.TM2.step sat3Prog))^[((encodeNat zv).length + 1) + (acc.length + 1) + 1]
        (some ⟨some .eofClrZ, v, S⟩) =
      some (haltList sat3FinTM2 (acc.map (Equiv.refl CNFToken).invFun)) := by
  have c1 := clearStack_evals sat3Prog .z (fun u => u.b) (fun u o => { u with b := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .eofClrZ .revOut rfl (encodeNat zv) v S hb hZ
  let S1 := Function.update S .z []
  have c2 := revTransfer_evals sat3Prog .outRev .out (by intro h; cases h)
    id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .revOut .halt rfl acc.reverse v S1 ht (by simp [S1, hOR])
  rw [List.length_reverse, List.map_id, List.reverse_reverse,
    show S1 .out = [] by simp [S1, hO], List.append_nil] at c2
  let S2 := Function.update (Function.update S1 .outRev []) .out acc
  have c3 : Turing.TM2.step sat3Prog ⟨some .halt, v, S2⟩ = some ⟨none, sat3Init, S2⟩ := rfl
  have hrun := iterate_step_trans _ (iterate_step_trans _ c1 c2) (step1 c3)
  rw [hrun]; congr 2
  funext k; cases k <;> simp [S2, S1, Function.update,
    hInp, hV, hCur, hZ2, hZT, hT, hB1, hB2, hB3]

private lemma sat3_read_evals (Zmax Lmax : ℕ) :
    ∀ (opts : List (Option CNFToken)) (zv : ℕ) (rb : List Bool) (buf : List Lit)
      (acc : List CNFToken) (v : Sat3State) (S : ∀ k, List (sat3Γ k)),
      v.opt = none → v.t = none → v.b = none →
      v.inVar = !rb.isEmpty → v.lastBit = rb.head?.getD true → v.cnt.val = buf.length →
      buf.length ≤ 3 →
      zv + 2 * opts.length ≤ Zmax →
      rb.length + opts.length ≤ Lmax →
      (∀ l ∈ buf, (encodeLit l).length ≤ Lmax + Zmax + 2) →
      S .inp = opts →
      S .vbuf = (if rb.isEmpty then [] else rb.map bitTok ++ [.bit0]) →
      S .cur = [] → S .z = encodeNat zv → S .z2 = [] → S .zTmp = [] → S .tmp = [] →
      S .b1 = (buf[0]?.map encodeLit).getD [] →
      S .b2 = (buf[1]?.map encodeLit).getD [] →
      S .b3 = (buf[2]?.map encodeLit).getD [] →
      S .outRev = acc.reverse → S .out = [] →
      ∃ n : ℕ,
        n ≤ acc.length + opts.length * (52 * (Lmax + Zmax + 2) + 124) + 5 * (Lmax + Zmax + 2) + 20 ∧
        (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .read, v, S⟩) =
          some (haltList sat3FinTM2
            ((sat3Stream zv rb (rb.head?.getD true) buf acc opts).map (Equiv.refl CNFToken).invFun)) := by
  intro opts
  induction opts with
  | nil =>
      intro zv rb buf acc v S hopt ht hb hiv hlb hcnt hblen hzmax hlmax hbuf
        hInp hV hCur hZ hZ2 hZT hT hB1 hB2 hB3 hOR hO
      set B := Lmax + Zmax + 2
      have hlenZ : (encodeNat zv).length ≤ B := by
        have := encodeNat_length_le zv; omega
      have hlenB1 : (S .b1).length ≤ B := by
        rw [hB1]; cases h0 : buf[0]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h0)
      have hlenB2 : (S .b2).length ≤ B := by
        rw [hB2]; cases h1 : buf[1]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h1)
      have hlenB3 : (S .b3).length ≤ B := by
        rw [hB3]; cases h2 : buf[2]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h2)
      have hlenV : (S .vbuf).length ≤ rb.length + 1 := by
        rw [hV]; cases rb <;> simp
      by_cases hgood : (rb.isEmpty && buf.isEmpty) = true
      · simp only [Bool.and_eq_true, List.isEmpty_iff_length_eq_zero] at hgood
        have hrb0 : rb = [] := List.eq_nil_of_length_eq_zero hgood.1
        have hbuf0 : buf = [] := List.eq_nil_of_length_eq_zero hgood.2
        have hstep : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ =
            some ⟨some .eofClrZ, sat3Init, S⟩ := by
          change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
          have hcnt0 : v.cnt == 0 := by
            rw [beq_iff_eq]; exact Fin.ext (by omega)
          simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, hrb0, hcnt0]
        have heof := sat3_eof_evals zv acc sat3Init S rfl rfl hInp
          (by simpa [hrb0] using hV) hCur hZ hZ2 hZT hT
          (by simpa [hbuf0] using hB1) (by simpa [hbuf0] using hB2) (by simpa [hbuf0] using hB3) hOR hO
        have hrun := iterate_step_trans _ (step1 hstep) heof
        have hzl : (encodeNat zv).length ≤ zv := encodeNat_length_le zv
        have hzv_le : zv ≤ Zmax := by simp at hzmax; exact hzmax
        refine ⟨1 + (((encodeNat zv).length + 1) + (acc.length + 1) + 1), by omega, ?_⟩
        rw [sat3Stream, hrb0, hbuf0]
        dsimp only
        exact hrun
      · have hgoodF : (rb.isEmpty && buf.isEmpty) = false := Bool.eq_false_iff.mpr hgood
        have hcondF : (!v.inVar && v.cnt == 0) = false := by
          rw [hiv, Bool.not_not]
          have hcz : (v.cnt == 0) = buf.isEmpty := by
            cases hbe : buf.isEmpty
            · rw [List.isEmpty_eq_false_iff] at hbe
              have hne : v.cnt.val ≠ 0 := by rw [hcnt]; exact List.length_pos_of_ne_nil hbe |>.ne'
              simp [Fin.ext_iff, hne]
            · rw [List.isEmpty_iff_length_eq_zero] at hbe
              simp [beq_iff_eq, Fin.ext_iff, hcnt, hbe]
          rw [hcz]; exact hgoodF
        let v1 : Sat3State := { v with opt := none }
        have hstep : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ =
            some ⟨some .errInp, v1, S⟩ := by
          change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
          simp [sat3Prog, Turing.TM2.stepAux, hInp, hcondF, v1]
        rcases sat3_err_evals v1 S rfl ht hb with ⟨ne, hne, he⟩
        have hrun := iterate_step_trans _ (step1 hstep) he
        refine ⟨1 + ne, ?_, ?_⟩
        · rw [hInp, hCur, hZ, hZ2, hZT, hT, hOR, hO] at hne
          simp only [List.length_nil, List.length_reverse] at hne
          omega
        · rw [sat3Stream, hgoodF]
          dsimp only
          exact hrun
  | cons o rest ih =>
      intro zv rb buf acc v S hopt ht hb hiv hlb hcnt hblen hzmax hlmax hbuf
        hInp hV hCur hZ hZ2 hZT hT hB1 hB2 hB3 hOR hO
      set B := Lmax + Zmax + 2
      have hlenZ : (encodeNat zv).length ≤ B := by
        have := encodeNat_length_le zv; omega
      have hlenB1 : (S .b1).length ≤ B := by
        rw [hB1]; cases h0 : buf[0]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h0)
      have hlenB2 : (S .b2).length ≤ B := by
        rw [hB2]; cases h1 : buf[1]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h1)
      have hlenB3 : (S .b3).length ≤ B := by
        rw [hB3]; cases h2 : buf[2]? with
        | none => simp
        | some l => exact hbuf l (List.mem_of_getElem? h2)
      have hlenV : (S .vbuf).length ≤ rb.length + 1 := by
        rw [hV]; cases rb <;> simp
      have herr_step : ∀ (v1 : Sat3State) (S1 : ∀ k, List (sat3Γ k)),
          v1.opt = none → v1.t = none → v1.b = none →
          S1 .inp = rest → (S1 .vbuf).length ≤ rb.length + 1 →
          (S1 .cur).length ≤ rb.length + 2 →
          (S1 .b1).length ≤ B → (S1 .b2).length ≤ B → (S1 .b3).length ≤ B →
          S1 .z = encodeNat zv → S1 .z2 = [] → S1 .zTmp = [] → S1 .tmp = [] →
          S1 .outRev = acc.reverse → S1 .out = [] →
          Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ →
          ∃ n : ℕ,
            n ≤ acc.length + (o :: rest).length * (52 * B + 124) + 5 * B + 20 ∧
            (flip bind (Turing.TM2.step sat3Prog))^[n] (some ⟨some .read, v, S⟩) =
              some (haltList sat3FinTM2 ((encodeCNF unsat3CNF).map (Equiv.refl CNFToken).invFun)) := by
        intro v1 S1 ho1 ht1 hb1 hi1 hv1 hc1 hb1' hb2' hb3' hz1 hz2' hzt1 ht1' hor1 ho1' hs1
        rcases sat3_err_evals v1 S1 ho1 ht1 hb1 with ⟨ne, hne, he⟩
        have hrun := iterate_step_trans _ (step1 hs1) he
        refine ⟨_, ?_, hrun⟩
        rw [hi1, hz1, hz2', hzt1, ht1', hor1, ho1'] at hne
        simp only [List.length_nil, List.length_reverse, List.length_cons] at hne ⊢
        have hmul : (rest.length + 1) * (52 * B + 124) ≥ rest.length + 52 * B + 124 := by nlinarith
        omega
      cases o with
      | none =>
          let S1 := Function.update S .inp rest
          let v1 : Sat3State := { v with opt := none }
          have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
            simp [sat3Prog, Turing.TM2.stepAux, hInp, v1, S1]
          rw [sat3Stream]; exact herr_step v1 S1 rfl ht hb (by simp [S1])
            (by simp [S1, hlenV]) (by simp [S1, hCur]) (by simp [S1, hlenB1])
            (by simp [S1, hlenB2]) (by simp [S1, hlenB3]) (by simp [S1, hZ])
            (by simp [S1, hZ2]) (by simp [S1, hZT]) (by simp [S1, hT])
            (by simp [S1, hOR]) (by simp [S1, hO]) hs1
      | some tok =>
          cases tok with
          | bit0 =>
              let S1 := Function.update (Function.update S .inp rest) .vbuf
                (if rb.isEmpty then [.bit0, .bit0] else .bit0 :: S .vbuf)
              let v1 : Sat3State := { v with opt := none, inVar := true, lastBit := false }
              have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .read, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                cases rb <;> simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, hV, v1, S1]
              have hv1 : S1 .vbuf = (false :: rb).map bitTok ++ [.bit0] := by
                cases rb <;> simp [S1, hV, bitTok]
              rcases ih zv (false :: rb) buf acc v1 S1 rfl ht hb rfl rfl hcnt hblen
                (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons] at hlmax ⊢; omega) hbuf
                (by simp [S1]) (by simpa using hv1)
                (by simp [S1, hCur]) (by simp [S1, hZ]) (by simp [S1, hZ2])
                (by simp [S1, hZT]) (by simp [S1, hT])
                (by simp [S1, hB1]) (by simp [S1, hB2]) (by simp [S1, hB3])
                (by simp [S1, hOR]) (by simp [S1, hO]) with ⟨n, hn, hrun⟩
              refine ⟨1 + n, ?_, ?_⟩
              · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
              · exact iterate_step_trans _ (step1 hs1) hrun
          | bit1 =>
              let S1 := Function.update (Function.update S .inp rest) .vbuf
                (if rb.isEmpty then [.bit1, .bit0] else .bit1 :: S .vbuf)
              let v1 : Sat3State := { v with opt := none, inVar := true, lastBit := true }
              have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .read, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                cases rb <;> simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, hV, v1, S1]
              have hv1 : S1 .vbuf = (true :: rb).map bitTok ++ [.bit0] := by
                cases rb <;> simp [S1, hV, bitTok]
              rcases ih zv (true :: rb) buf acc v1 S1 rfl ht hb rfl rfl hcnt hblen
                (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons] at hlmax ⊢; omega) hbuf
                (by simp [S1]) (by simpa using hv1)
                (by simp [S1, hCur]) (by simp [S1, hZ]) (by simp [S1, hZ2])
                (by simp [S1, hZT]) (by simp [S1, hT])
                (by simp [S1, hB1]) (by simp [S1, hB2]) (by simp [S1, hB3])
                (by simp [S1, hOR]) (by simp [S1, hO]) with ⟨n, hn, hrun⟩
              refine ⟨1 + n, ?_, ?_⟩
              · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
              · exact iterate_step_trans _ (step1 hs1) hrun
          | litPos =>
              by_cases hlbT : rb.head?.getD true = true
              · let l : Lit := ⟨decodeNat rb.reverse, true⟩
                let l' : Lit := liftLit l
                have hl_eq := encodeLit_lift_eq_vbuf rb true hlbT
                have hl_le : (encodeLit l').length ≤ rb.length + 2 :=
                  encodeLit_lift_length_le rb true hlbT
                let S1 := Function.update (Function.update S .inp rest) .cur [.litPos]
                let v1 : Sat3State := { v with opt := none, inVar := false, lastBit := true }
                have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .litRev, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                  simp [sat3Prog, Turing.TM2.stepAux, hInp, hlb, hlbT, hCur, v1, S1]
                let vbufList := if rb.isEmpty then [] else rb.map bitTok ++ [.bit0]
                have hrev := revTransfer_evals sat3Prog .vbuf .cur (by intro h; cases h)
                  id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                  .litRev .litDispatch rfl vbufList v1 S1 ht (by simp [S1, hV, vbufList])
                rw [List.map_id, show S1 .cur = [.litPos] by simp [S1]] at hrev
                have hrev_eq : vbufList.reverse ++ [.litPos] = encodeLit l' := hl_eq
                rw [hrev_eq] at hrev
                let S2 := Function.update (Function.update S1 .vbuf []) .cur (encodeLit l')
                have hvb_len : vbufList.length ≤ rb.length + 1 := by
                  cases rb <;> simp [vbufList]
                match buf with
                | [] =>
                    let v2 : Sat3State := { v1 with cnt := 1, prog := .store1, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store1 zv [] [] [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b1 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp at hx; subst hx; omega
                    rcases ih zv [] [l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simp [S3]) (by simpa [S3, S2, S1] using hB2)
                      (by simpa [S3, S2, S1] using hB3)
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1] =>
                    let v2 : Sat3State := { v1 with cnt := 2, prog := .store2, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store2 zv (encodeLit x1) [] [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b2 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([x1, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · exact hbuf _ (by simp)
                      · omega
                    rcases ih zv [] [x1, l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simpa [S3, S2, S1] using hB1) (by simp [S3])
                      (by simpa [S3, S2, S1] using hB3)
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1, x2] =>
                    let v2 : Sat3State := { v1 with cnt := 3, prog := .store3, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store3 zv (encodeLit x1) (encodeLit x2) [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b3 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([x1, x2, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hbuf _ (by simp)
                      · exact hbuf _ (by simp)
                      · omega
                    rcases ih zv [] [x1, x2, l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simpa [S3, S2, S1] using hB1) (by simpa [S3, S2, S1] using hB2)
                      (by simp [S3])
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1, x2, x3] =>
                    let v2 : Sat3State := { v1 with cnt := 3, prog := .shift4, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .shift4 zv (encodeLit x1) (encodeLit x2) (encodeLit x3)
                      (encodeLit l') v2 S2 ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let acc' := acc ++ encodeClause [x1, x2, auxLit zv true]
                    let S3 := Function.update (Function.update (Function.update (Function.update
                      (Function.update (Function.update S2 .cur [])
                        .b1 (encodeLit (auxLit zv false)))
                        .b2 (encodeLit x3))
                        .b3 (encodeLit l'))
                        .z (encodeNat (zv + 1)))
                        .outRev ((encodeLit x1 ++ encodeLit x2 ++ encodeLit (auxLit zv true) ++ [CNFToken.endClause]).reverse ++ S2 .outRev)
                    have haux_le : ∀ p : Bool, (encodeLit (auxLit zv p)).length ≤ B := fun p => by
                      have := encodeLit_aux_length_le zv p; omega
                    have hbuf' : ∀ x ∈ ([auxLit zv false, x3, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact haux_le false
                      · exact hbuf _ (by simp)
                      · omega
                    have hor' : S3 .outRev = acc'.reverse := by
                      simp [S3, S2, S1, hOR, acc', encodeClause, List.reverse_append, List.append_assoc]
                    rcases ih (zv + 1) [] [auxLit zv false, x3, l'] acc'
                      { v2 with pc := 0, auxZ2 := false, auxPos := true } S3
                      rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simp [S3]) (by simp [S3]) (by simp [S3])
                      hor' (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hacc'_len : acc'.length ≤ acc.length + 3 * B + 1 := by
                      have h1 := hbuf x1 (by simp)
                      have h2 := hbuf x2 (by simp)
                      have h3 := haux_le true
                      simp [acc', encodeClause]; omega
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · have hb1l : (encodeLit x1).length ≤ B := hbuf x1 (by simp)
                      have hb2l : (encodeLit x2).length ≤ B := hbuf x2 (by simp)
                      have hb3l : (encodeLit x3).length ≤ B := hbuf x3 (by simp)
                      have hz_le : (encodeNat zv).length ≤ B := by
                        have := haux_le false; simp only [encodeLit, auxLit] at this; omega
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hblen; omega
              · have hlbF : rb.head?.getD true = false := Bool.eq_false_iff.mpr hlbT
                let S1 := Function.update S .inp rest
                let v1 : Sat3State := { v with opt := none }
                have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                  simp [sat3Prog, Turing.TM2.stepAux, hInp, hlb, hlbF, v1, S1]
                rw [sat3Stream, hlbF]; exact herr_step v1 S1 rfl ht hb (by simp [S1])
                  (by simp [S1, hlenV]) (by simp [S1, hCur]) (by simp [S1, hlenB1])
                  (by simp [S1, hlenB2]) (by simp [S1, hlenB3]) (by simp [S1, hZ])
                  (by simp [S1, hZ2]) (by simp [S1, hZT]) (by simp [S1, hT])
                  (by simp [S1, hOR]) (by simp [S1, hO]) hs1
          | litNeg =>
              by_cases hlbT : rb.head?.getD true = true
              · let l : Lit := ⟨decodeNat rb.reverse, false⟩
                let l' : Lit := liftLit l
                have hl_eq := encodeLit_lift_eq_vbuf rb false hlbT
                have hl_le : (encodeLit l').length ≤ rb.length + 2 :=
                  encodeLit_lift_length_le rb false hlbT
                let S1 := Function.update (Function.update S .inp rest) .cur [.litNeg]
                let v1 : Sat3State := { v with opt := none, inVar := false, lastBit := true }
                have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .litRev, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                  simp [sat3Prog, Turing.TM2.stepAux, hInp, hlb, hlbT, hCur, v1, S1]
                let vbufList := if rb.isEmpty then [] else rb.map bitTok ++ [.bit0]
                have hrev := revTransfer_evals sat3Prog .vbuf .cur (by intro h; cases h)
                  id .bit0 (fun u => u.t) (fun u o => { u with t := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                  .litRev .litDispatch rfl vbufList v1 S1 ht (by simp [S1, hV, vbufList])
                rw [List.map_id, show S1 .cur = [.litNeg] by simp [S1]] at hrev
                have hrev_eq : vbufList.reverse ++ [.litNeg] = encodeLit l' := hl_eq
                rw [hrev_eq] at hrev
                let S2 := Function.update (Function.update S1 .vbuf []) .cur (encodeLit l')
                have hvb_len : vbufList.length ≤ rb.length + 1 := by
                  cases rb <;> simp [vbufList]
                match buf with
                | [] =>
                    let v2 : Sat3State := { v1 with cnt := 1, prog := .store1, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store1 zv [] [] [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b1 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp at hx; subst hx; omega
                    rcases ih zv [] [l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simp [S3]) (by simpa [S3, S2, S1] using hB2)
                      (by simpa [S3, S2, S1] using hB3)
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1] =>
                    let v2 : Sat3State := { v1 with cnt := 2, prog := .store2, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store2 zv (encodeLit x1) [] [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b2 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([x1, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl
                      · exact hbuf _ (by simp)
                      · omega
                    rcases ih zv [] [x1, l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simpa [S3, S2, S1] using hB1) (by simp [S3])
                      (by simpa [S3, S2, S1] using hB3)
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1, x2] =>
                    let v2 : Sat3State := { v1 with cnt := 3, prog := .store3, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .store3 zv (encodeLit x1) (encodeLit x2) [] (encodeLit l') v2 S2
                      ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let S3 := Function.update (Function.update S2 .cur []) .b3 (encodeLit l')
                    have hbuf' : ∀ x ∈ ([x1, x2, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact hbuf _ (by simp)
                      · exact hbuf _ (by simp)
                      · omega
                    rcases ih zv [] [x1, x2, l'] acc { v2 with pc := 0 } S3 rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3, S2, S1, hZ]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simpa [S3, S2, S1] using hB1) (by simpa [S3, S2, S1] using hB2)
                      (by simp [S3])
                      (by simp [S3, S2, S1, hOR]) (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · simp only [List.length_cons, Nat.add_one_mul] at hn ⊢
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | [x1, x2, x3] =>
                    let v2 : Sat3State := { v1 with cnt := 3, prog := .shift4, pc := 0 }
                    have hld : Turing.TM2.step sat3Prog ⟨some .litDispatch, v1, S2⟩ =
                        some ⟨some .dispatch, v2, S2⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .litDispatch) v1 S2) = _
                      simp [sat3Prog, Turing.TM2.stepAux, v1, v2, hcnt]
                    have hp := sat3_step_prog_evals .shift4 zv (encodeLit x1) (encodeLit x2) (encodeLit x3)
                      (encodeLit l') v2 S2 ht hb rfl rfl (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2])
                      (by simp [S2, S1, hZT]) (by simp [S2, S1, hT])
                      (by simpa [S2, S1] using hB1) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) (by simp [S2])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let acc' := acc ++ encodeClause [x1, x2, auxLit zv true]
                    let S3 := Function.update (Function.update (Function.update (Function.update
                      (Function.update (Function.update S2 .cur [])
                        .b1 (encodeLit (auxLit zv false)))
                        .b2 (encodeLit x3))
                        .b3 (encodeLit l'))
                        .z (encodeNat (zv + 1)))
                        .outRev ((encodeLit x1 ++ encodeLit x2 ++ encodeLit (auxLit zv true) ++ [CNFToken.endClause]).reverse ++ S2 .outRev)
                    have haux_le : ∀ p : Bool, (encodeLit (auxLit zv p)).length ≤ B := fun p => by
                      have := encodeLit_aux_length_le zv p; omega
                    have hbuf' : ∀ x ∈ ([auxLit zv false, x3, l'] : List Lit), (encodeLit x).length ≤ B := by
                      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact haux_le false
                      · exact hbuf _ (by simp)
                      · omega
                    have hor' : S3 .outRev = acc'.reverse := by
                      simp [S3, S2, S1, hOR, acc', encodeClause, List.reverse_append, List.append_assoc]
                    rcases ih (zv + 1) [] [auxLit zv false, x3, l'] acc'
                      { v2 with pc := 0, auxZ2 := false, auxPos := true } S3
                      rfl ht hb rfl rfl rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) hbuf'
                      (by simp [S3, S2, S1]) (by simp [S3, S2, S1]) (by simp [S3])
                      (by simp [S3]) (by simp [S3, S2, S1, hZ2])
                      (by simp [S3, S2, S1, hZT]) (by simp [S3, S2, S1, hT])
                      (by simp [S3]) (by simp [S3]) (by simp [S3])
                      hor' (by simp [S3, S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hacc'_len : acc'.length ≤ acc.length + 3 * B + 1 := by
                      have h1 := hbuf x1 (by simp)
                      have h2 := hbuf x2 (by simp)
                      have h3 := haux_le true
                      simp [acc', encodeClause]; omega
                    have hrun := iterate_step_trans _ (iterate_step_trans _
                      (iterate_step_trans _ (step1 hs1) hrev) (step1 hld))
                      (iterate_step_trans _ (by simpa [S3] using hp_run) hrest)
                    refine ⟨((1 + (vbufList.length + 1)) + 1) + (np + n), ?_, ?_⟩
                    · have hb1l : (encodeLit x1).length ≤ B := hbuf x1 (by simp)
                      have hb2l : (encodeLit x2).length ≤ B := hbuf x2 (by simp)
                      have hb3l : (encodeLit x3).length ≤ B := hbuf x3 (by simp)
                      have hz_le : (encodeNat zv).length ≤ B := by
                        have := haux_le false; simp only [encodeLit, auxLit] at this; omega
                      have hv1 : vbufList.length ≤ B := by
                        have := hvb_len; have : rb.length ≤ B := by omega
                        omega
                      have hl_le : (encodeLit l').length ≤ B := by omega
                      simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
                    · rw [sat3Stream, hlbT]; simp only [sat3StepLit]
                      exact hrun
                | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hblen; omega
              · have hlbF : rb.head?.getD true = false := Bool.eq_false_iff.mpr hlbT
                let S1 := Function.update S .inp rest
                let v1 : Sat3State := { v with opt := none }
                have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                  simp [sat3Prog, Turing.TM2.stepAux, hInp, hlb, hlbF, v1, S1]
                rw [sat3Stream, hlbF]; exact herr_step v1 S1 rfl ht hb (by simp [S1])
                  (by simp [S1, hlenV]) (by simp [S1, hCur]) (by simp [S1, hlenB1])
                  (by simp [S1, hlenB2]) (by simp [S1, hlenB3]) (by simp [S1, hZ])
                  (by simp [S1, hZ2]) (by simp [S1, hZT]) (by simp [S1, hT])
                  (by simp [S1, hOR]) (by simp [S1, hO]) hs1
          | endClause =>
              by_cases hrbE : rb.isEmpty = true
              · have hrb : rb = [] := List.isEmpty_iff.mp hrbE
                subst hrb
                let S1 := Function.update S .inp rest
                match buf with
                | [] =>
                    let v1 : Sat3State := { v with opt := none }
                    have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                      simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, Fin.ext_iff, hcnt, v1, S1]
                    rw [sat3Stream]; simp only [sat3StepEnd]; exact herr_step v1 S1 rfl ht hb (by simp [S1])
                      (by simp [S1, hV]) (by simp [S1, hCur]) (by simp [S1, hlenB1])
                      (by simp [S1, hlenB2]) (by simp [S1, hlenB3]) (by simp [S1, hZ])
                      (by simp [S1, hZ2]) (by simp [S1, hZT]) (by simp [S1, hT])
                      (by simp [S1, hOR]) (by simp [S1, hO]) hs1
                | [x1] =>
                    let v1 : Sat3State := { v with opt := none, cnt := 0, prog := .end1, pc := 0 }
                    have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .dispatch, v1, S1⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                      simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, Fin.ext_iff, hcnt, v1, S1]
                    have hp := sat3_step_prog_evals .end1 zv (encodeLit x1) [] [] [] v1 S1
                      ht hb rfl rfl (by simp [S1, hZ]) (by simp [S1, hZ2])
                      (by simp [S1, hZT]) (by simp [S1, hT])
                      (by simpa [S1] using hB1) (by simpa [S1] using hB2)
                      (by simpa [S1] using hB3) (by simp [S1, hCur])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let acc' := acc ++
                      encodeClause [x1, auxLit zv true, auxLit (zv + 1) true] ++
                      encodeClause [x1, auxLit zv true, auxLit (zv + 1) false] ++
                      encodeClause [x1, auxLit zv false, auxLit (zv + 1) true] ++
                      encodeClause [x1, auxLit zv false, auxLit (zv + 1) false]
                    let S2 := Function.update (Function.update (Function.update S1 .b1 []) .z (encodeNat (zv + 2)))
                      .outRev ((
                        encodeLit x1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause] ++
                        encodeLit x1 ++ encodeLit (auxLit zv true) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause] ++
                        encodeLit x1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) true) ++ [CNFToken.endClause] ++
                        encodeLit x1 ++ encodeLit (auxLit zv false) ++ encodeLit (auxLit (zv + 1) false) ++ [CNFToken.endClause]).reverse ++
                        S1 .outRev)
                    have hor' : S2 .outRev = acc'.reverse := by
                      simp [S2, S1, hOR, acc', encodeClause, List.reverse_append, List.append_assoc]
                    rcases ih (zv + 2) [] [] acc' { v1 with pc := 0, auxZ2 := true, auxPos := false } S2
                      rfl ht hb hiv hlb rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) (by simp)
                      (by simp [S2, S1]) (by simp [S2, S1, hV]) (by simp [S2, S1, hCur])
                      (by simp [S2]) (by simp [S2, S1, hZ2]) (by simp [S2, S1, hZT])
                      (by simp [S2, S1, hT]) (by simp [S2]) (by simpa [S2, S1] using hB2)
                      (by simpa [S2, S1] using hB3) hor' (by simp [S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hacc'_len : acc'.length ≤ acc.length + 12 * B + 4 := by
                      have hb1l := hbuf x1 (by simp)
                      have ha0t := encodeLit_aux_length_le zv true
                      have ha0f := encodeLit_aux_length_le zv false
                      have ha1t := encodeLit_aux_length_le (zv + 1) true
                      have ha1f := encodeLit_aux_length_le (zv + 1) false
                      simp only [List.length_cons] at hzmax
                      simp only [acc', encodeClause, List.length_append, List.flatMap_cons,
                        List.flatMap_nil, List.append_nil, List.length_singleton]
                      omega
                    have hrun := iterate_step_trans _ (step1 hs1) (iterate_step_trans _ (by simpa [S2] using hp_run) hrest)
                    refine ⟨1 + (np + n), ?_, ?_⟩
                    · have hb1l : (encodeLit x1).length ≤ B := hbuf x1 (by simp)
                      have hz_le : (encodeNat zv).length ≤ B := by
                        have := encodeLit_aux_length_le zv false
                        simp only [encodeLit, auxLit] at this
                        simp only [List.length_cons] at hzmax; omega
                      simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
                    · rw [sat3Stream]; simp only [sat3StepEnd]
                      exact hrun
                | [x1, x2] =>
                    let v1 : Sat3State := { v with opt := none, cnt := 0, prog := .end2, pc := 0 }
                    have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .dispatch, v1, S1⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                      simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, Fin.ext_iff, hcnt, v1, S1]
                    have hp := sat3_step_prog_evals .end2 zv (encodeLit x1) (encodeLit x2) [] [] v1 S1
                      ht hb rfl rfl (by simp [S1, hZ]) (by simp [S1, hZ2])
                      (by simp [S1, hZT]) (by simp [S1, hT])
                      (by simpa [S1] using hB1) (by simpa [S1] using hB2)
                      (by simpa [S1] using hB3) (by simp [S1, hCur])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let acc' := acc ++
                      encodeClause [x1, x2, auxLit zv true] ++
                      encodeClause [x1, x2, auxLit zv false]
                    let S2 := Function.update (Function.update (Function.update (Function.update S1 .b1 []) .b2 [])
                      .outRev ((encodeLit x1 ++ encodeLit x2 ++ encodeLit (auxLit zv true) ++ [CNFToken.endClause] ++
                        encodeLit x1 ++ encodeLit x2 ++ encodeLit (auxLit zv false) ++ [CNFToken.endClause]).reverse ++ S1 .outRev))
                      .z (encodeNat (zv + 1))
                    have hor' : S2 .outRev = acc'.reverse := by
                      simp [S2, S1, hOR, acc', encodeClause, List.reverse_append, List.append_assoc]
                    rcases ih (zv + 1) [] [] acc' { v1 with pc := 0, auxZ2 := false, auxPos := false } S2
                      rfl ht hb hiv hlb rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) (by simp)
                      (by simp [S2, S1]) (by simp [S2, S1, hV]) (by simp [S2, S1, hCur])
                      (by simp [S2]) (by simp [S2, S1, hZ2]) (by simp [S2, S1, hZT])
                      (by simp [S2, S1, hT]) (by simp [S2]) (by simp [S2])
                      (by simpa [S2, S1] using hB3) hor' (by simp [S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hacc'_len : acc'.length ≤ acc.length + 12 * B + 4 := by
                      have hb1l := hbuf x1 (by simp)
                      have hb2l := hbuf x2 (by simp)
                      have ha0t := encodeLit_aux_length_le zv true
                      have ha0f := encodeLit_aux_length_le zv false
                      simp [acc', encodeClause]; omega
                    have hrun := iterate_step_trans _ (step1 hs1) (iterate_step_trans _ (by simpa [S2] using hp_run) hrest)
                    refine ⟨1 + (np + n), ?_, ?_⟩
                    · have hb1l : (encodeLit x1).length ≤ B := hbuf x1 (by simp)
                      have hb2l : (encodeLit x2).length ≤ B := hbuf x2 (by simp)
                      have hz_le : (encodeNat zv).length ≤ B := by
                        have := encodeLit_aux_length_le zv false
                        simp only [encodeLit, auxLit] at this
                        simp only [List.length_cons] at hzmax; omega
                      simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
                    · rw [sat3Stream]; simp only [sat3StepEnd]
                      exact hrun
                | [x1, x2, x3] =>
                    let v1 : Sat3State := { v with opt := none, cnt := 0, prog := .end3, pc := 0 }
                    have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .dispatch, v1, S1⟩ := by
                      change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                      simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, Fin.ext_iff, hcnt, v1, S1]
                    have hp := sat3_step_prog_evals .end3 zv (encodeLit x1) (encodeLit x2) (encodeLit x3) [] v1 S1
                      ht hb rfl rfl (by simp [S1, hZ]) (by simp [S1, hZ2])
                      (by simp [S1, hZT]) (by simp [S1, hT])
                      (by simpa [S1] using hB1) (by simpa [S1] using hB2)
                      (by simpa [S1] using hB3) (by simp [S1, hCur])
                    rcases hp with ⟨np, hnp, hp_run⟩
                    let acc' := acc ++ encodeClause [x1, x2, x3]
                    let S2 := Function.update (Function.update (Function.update (Function.update S1 .b1 []) .b2 []) .b3 [])
                      .outRev ((encodeLit x1 ++ encodeLit x2 ++ encodeLit x3 ++ [CNFToken.endClause]).reverse ++ S1 .outRev)
                    have hor' : S2 .outRev = acc'.reverse := by
                      simp [S2, S1, hOR, acc', encodeClause, List.reverse_append, List.append_assoc]
                    rcases ih zv [] [] acc' { v1 with pc := 0 } S2
                      rfl ht hb hiv hlb rfl (by simp)
                      (by simp only [List.length_cons] at hzmax ⊢; omega) (by simp only [List.length_cons, List.length_nil] at hlmax ⊢; omega) (by simp)
                      (by simp [S2, S1]) (by simp [S2, S1, hV]) (by simp [S2, S1, hCur])
                      (by simp [S2, S1, hZ]) (by simp [S2, S1, hZ2]) (by simp [S2, S1, hZT])
                      (by simp [S2, S1, hT]) (by simp [S2]) (by simp [S2]) (by simp [S2])
                      hor' (by simp [S2, S1, hO])
                      with ⟨n, hn, hrest⟩
                    have hacc'_len : acc'.length ≤ acc.length + 12 * B + 4 := by
                      have hb1l := hbuf x1 (by simp)
                      have hb2l := hbuf x2 (by simp)
                      have hb3l := hbuf x3 (by simp)
                      simp [acc', encodeClause]; omega
                    have hrun := iterate_step_trans _ (step1 hs1) (iterate_step_trans _ (by simpa [S2] using hp_run) hrest)
                    refine ⟨1 + (np + n), ?_, ?_⟩
                    · have hb1l : (encodeLit x1).length ≤ B := hbuf x1 (by simp)
                      have hb2l : (encodeLit x2).length ≤ B := hbuf x2 (by simp)
                      have hb3l : (encodeLit x3).length ≤ B := hbuf x3 (by simp)
                      simp only [List.length_cons, Nat.add_one_mul] at hn ⊢; omega
                    · rw [sat3Stream]; simp only [sat3StepEnd]
                      exact hrun
                | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons] at hblen; omega
              · have hrbF : rb.isEmpty = false := Bool.eq_false_iff.mpr hrbE
                let S1 := Function.update S .inp rest
                let v1 : Sat3State := { v with opt := none }
                have hs1 : Turing.TM2.step sat3Prog ⟨some .read, v, S⟩ = some ⟨some .errInp, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (sat3Prog .read) v S) = _
                  simp [sat3Prog, Turing.TM2.stepAux, hInp, hiv, hrbF, v1, S1]
                rw [sat3Stream, hrbF]
                exact herr_step v1 S1 rfl ht hb (by simp [S1])
                  (by simp [S1, hlenV]) (by simp [S1, hCur]) (by simp [S1, hlenB1])
                  (by simp [S1, hlenB2]) (by simp [S1, hlenB3]) (by simp [S1, hZ])
                  (by simp [S1, hZ2]) (by simp [S1, hZT]) (by simp [S1, hT])
                  (by simp [S1, hOR]) (by simp [S1, hO]) hs1

/-- Polynomial-time `FinStackTM2` computing `sat3Tokens`. -/
private noncomputable def sat3FinStackTM2 :
    FinStackTM2ComputableInPolyTime
      (id : List (Option CNFToken) → List (Option CNFToken))
      (id : List CNFToken → List CNFToken)
      sat3Tokens where
  toTM2 :=
    { tm := sat3FinTM2
      inputAlphabet := Equiv.refl (Option CNFToken)
      outputAlphabet := Equiv.refl CNFToken
      time := Polynomial.C 160 * Polynomial.X ^ 2 + Polynomial.C 250 * Polynomial.X + Polynomial.C 30
      outputsFun := fun opts => by
        let c₀ := initList sat3FinTM2 (opts.map (Equiv.refl (Option CNFToken)).invFun)
        have hS0 : ∀ k, k ≠ .inp → c₀.stk k = [] := fun k hk => by
          simp [c₀, initList, Turing.initList, hk]
        have h := sat3_read_evals (2 * opts.length) opts.length opts 0 [] [] [] sat3Init c₀.stk
          rfl rfl rfl rfl rfl rfl (by simp) (by simp) (by simp) (by simp)
          (by simp [c₀, initList, Turing.initList, sat3FinTM2])
          (by simp [hS0]) (by simp [hS0]) (by rw [hS0 _ (by decide)]; rfl) (by simp [hS0])
          (by simp [hS0]) (by simp [hS0]) (by simp [hS0]) (by simp [hS0]) (by simp [hS0])
          (by simp [hS0]) (by simp [hS0])
        have hspec := Classical.choose_spec h
        have hbound : Classical.choose h ≤
            Polynomial.eval (id opts).length
              (Polynomial.C 160 * Polynomial.X ^ 2 + Polynomial.C 250 * Polynomial.X + Polynomial.C 30) := by
          have hn := hspec.1
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, List.length_nil, Nat.zero_add, id_eq] at hn ⊢
          nlinarith
        exact ⟨⟨Classical.choose h, hspec.2⟩, hbound⟩ }
  stkAlphabetFin k := by
    cases k <;> simp only [sat3Γ] <;> infer_instance

/-- Polynomial-time many-one reduction from `SAT` to `ThreeSAT`. -/
theorem sat_reducible_threeSat : PolyTimeReducible SAT ThreeSAT := by
  let f1 := decodeTokensFinStackTM2.toTM2
  let f2 := sat3FinStackTM2.toTM2
  let f3 := encodeTokensFinStackTM2.toTM2
  refine ⟨fun s => encodeTokens (sat3Tokens (decodeTokensOpt s)), ?_,
    ⟨compComputableInPolyTime (compComputableInPolyTime f1 f2) f3⟩⟩
  intro s
  have hspec := sat3Stream_spec s
  cases hdec : decodeCNFBits s with
  | none =>
      simp only [hdec] at hspec
      dsimp only
      rw [hspec]
      have hL : ¬ (s ∈ SAT) := by
        rintro ⟨φ, hφ, _⟩; rw [hdec] at hφ; cases hφ
      have hR : ¬ (encodeTokens (encodeCNF unsat3CNF) ∈ ThreeSAT) := by
        rintro ⟨φ, hφ, _, hsat⟩
        rw [show encodeTokens (encodeCNF unsat3CNF) = encodeCNFBits unsat3CNF from rfl,
          decodeCNFBits_encodeCNFBits] at hφ
        cases hφ; exact unsat3CNF_not_satisfiable hsat
      exact iff_of_false hL hR
  | some φ =>
      simp only [hdec] at hspec
      by_cases hne : ∀ c ∈ φ, c ≠ []
      · rw [ite_eq_left hne] at hspec
        dsimp only
        rw [hspec]
        change (∃ ψ, decodeCNFBits s = some ψ ∧ ψ.Satisfiable) ↔
          (∃ ψ, decodeCNFBits (encodeCNFBits (toExactThreeCNF φ)) = some ψ ∧ ψ.IsExactThreeCNF ∧ ψ.Satisfiable)
        simp only [hdec, decodeCNFBits_encodeCNFBits, Option.some.injEq, exists_eq_left']
        exact ⟨fun hs => ⟨toExactThreeCNF_exact3 φ, (toExactThreeCNF_satisfiable_iff φ).mp hs⟩,
          fun ⟨_, hs⟩ => (toExactThreeCNF_satisfiable_iff φ).mpr hs⟩
      · simp only [hne, ↓reduceIte] at hspec
        dsimp only
        rw [hspec]
        push Not at hne
        rcases hne with ⟨c, hc_mem, hc_empty⟩
        subst hc_empty
        have hL : ¬ (s ∈ SAT) := by
          rintro ⟨ψ, hψ, α, hα⟩
          rw [hdec] at hψ; cases hψ
          have := List.all_eq_true.mp hα [] hc_mem
          simp [Clause.eval] at this
        have hR : ¬ (encodeTokens (encodeCNF unsat3CNF) ∈ ThreeSAT) := by
          rintro ⟨ψ, hψ, _, hsat⟩
          rw [show encodeTokens (encodeCNF unsat3CNF) = encodeCNFBits unsat3CNF from rfl,
            decodeCNFBits_encodeCNFBits] at hψ
          cases hψ; exact unsat3CNF_not_satisfiable hsat
        exact iff_of_false hL hR

end TruthMines.Core.Complexity.CookLevin
