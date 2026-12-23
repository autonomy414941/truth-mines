module

public import TruthMines.Core.Complexity.CookLevin.TM2Kit
public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.CNF

@[expose] public section

/-!
# Polynomial-Time Verifiers for `SAT` and `ThreeSAT`

This module constructs a genuine `FinTM2` verifier `satVerFinTM2 (exact3 : Bool)` deciding
Boolean satisfiability (and exact 3-CNF satisfiability when `exact3 = true`) from a canonical
formula bitstring `s` and a sparse literal-occurrence witness `w` (one bit per literal
occurrence, so `w.length ≤ s.length`).

The verifier runs in three phases on `pairBoolEncoding.encode (s, w)`:
1. Split into `(s, w)` and decode 3-bit chunks of `s` into `CNFToken`s (rejecting incomplete or
   invalid chunks).
2. Pass 1: validate canonical CNF syntax (`decodeCNFTokens ts = some φ`), enforce
   `φ.IsExactThreeCNF` when `exact3 = true`, match `w.length` to the number of literal occurrences,
   and check that every clause has a satisfied literal while copying `(ts, w)` for pass 2.
3. Pass 2: verify pairwise consistency over all literal occurrences `(i, j)` with `i < j`
   (matching canonical variable bitstrings imply equal witness bits).

Main theorems: `sat_mem_NP` and `threeSat_mem_NP`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability Turing TruthMines.Core.Complexity.FiniteStackTM2

/-! ### Pure literal-occurrence helpers and soundness/completeness -/

/-- Flatten a CNF formula into its sequence of literal occurrences. -/
def cnfLits (φ : CNF) : List Lit :=
  φ.flatMap id

/-- Number of literal occurrences in a CNF formula. -/
def cnfNumLits (φ : CNF) : ℕ :=
  (cnfLits φ).length

/-- Extract `(variableBits, polarity)` pairs from a token list, ignoring `.endClause`. -/
def tokLitsGo (revBits : List Bool) : List CNFToken → List (List Bool × Bool)
  | [] => []
  | .bit0 :: rest => tokLitsGo (false :: revBits) rest
  | .bit1 :: rest => tokLitsGo (true :: revBits) rest
  | .litPos :: rest => (revBits.reverse, true) :: tokLitsGo [] rest
  | .litNeg :: rest => (revBits.reverse, false) :: tokLitsGo [] rest
  | .endClause :: rest => tokLitsGo [] rest

/-- Extract literal occurrence records from a CNF token list. -/
def tokLits (ts : List CNFToken) : List (List Bool × Bool) :=
  tokLitsGo [] ts

lemma tokLitsGo_bits (bs revBits : List Bool) (rest : List CNFToken) :
    tokLitsGo revBits (bs.map (fun b => if b then .bit1 else .bit0) ++ rest) =
      tokLitsGo (bs.reverse ++ revBits) rest := by
  induction bs generalizing revBits with
  | nil => simp
  | cons b tl ih =>
      cases b <;> simp [tokLitsGo, ih, List.reverse_cons, List.append_assoc]

lemma tokLitsGo_encodeLit (l : Lit) (rest : List CNFToken) :
    tokLitsGo [] (encodeLit l ++ rest) = (encodeNat l.var, l.pos) :: tokLitsGo [] rest := by
  unfold encodeLit
  rw [List.append_assoc, tokLitsGo_bits]
  cases l.pos <;> simp [tokLitsGo]

lemma tokLitsGo_encodeClause (c : Clause) (rest : List CNFToken) :
    tokLitsGo [] (encodeClause c ++ rest) =
      c.map (fun l => (encodeNat l.var, l.pos)) ++ tokLitsGo [] rest := by
  unfold encodeClause
  rw [List.append_assoc]
  induction c with
  | nil => simp [tokLitsGo]
  | cons l rs ih =>
      simp only [List.flatMap_cons, List.append_assoc, tokLitsGo_encodeLit, List.cons_append]
      congr 1

lemma tokLits_encodeCNF (φ : CNF) :
    tokLits (encodeCNF φ) = (cnfLits φ).map (fun l => (encodeNat l.var, l.pos)) := by
  unfold tokLits cnfLits encodeCNF
  induction φ with
  | nil => rfl
  | cons c rs ih =>
      simp [List.flatMap_cons, tokLitsGo_encodeClause, ih]

lemma cnfNumLits_le_encodeCNF_length (φ : CNF) :
    cnfNumLits φ ≤ (encodeCNF φ).length := by
  unfold cnfNumLits cnfLits encodeCNF
  induction φ with
  | nil => simp
  | cons c rs ih =>
      have hc : c.length ≤ (encodeClause c).length := by
        unfold encodeClause
        rw [List.length_append]
        have hfl : c.length ≤ (c.flatMap encodeLit).length := by
          induction c with
          | nil => simp
          | cons l tl ihc =>
              simp only [List.length_cons, List.flatMap_cons, List.length_append]
              have hl : 1 ≤ (encodeLit l).length := by
                unfold encodeLit; rw [List.length_append]; simp
              omega
        omega
      simp only [List.flatMap_cons, List.length_append, id_eq]
      omega

lemma cnfNumLits_le_encodeCNFBits_length (φ : CNF) :
    cnfNumLits φ ≤ (encodeCNFBits φ).length := by
  have h1 := cnfNumLits_le_encodeCNF_length φ
  have h2 : (encodeCNF φ).length ≤ (encodeCNFBits φ).length := by
    unfold encodeCNFBits encodeTokens
    induction encodeCNF φ with
    | nil => simp
    | cons t tl ih =>
        have ht : t.toBits.length = 3 := by cases t <;> rfl
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ht]; omega
  omega

/-- Increment a length counter capped at `3` (`none` encodes `≥ 4`). -/
def incCap3 : Option (Fin 4) → Option (Fin 4)
  | some 0 => some 1
  | some 1 => some 2
  | some 2 => some 3
  | _ => none

/-- Pure pass-1 checker matching the TM2 transition function. -/
def pass1Go (exact3 : Bool) (inVar lastBit clauseSat : Bool) (clLen : Option (Fin 4)) :
    List CNFToken → List Bool → Bool
  | [], [] => !inVar && (clLen == some 0)
  | [], _ :: _ => false
  | .bit0 :: rest, w => pass1Go exact3 true false clauseSat clLen rest w
  | .bit1 :: rest, w => pass1Go exact3 true true clauseSat clLen rest w
  | .litPos :: rest, b :: w =>
      if !lastBit then false
      else pass1Go exact3 false true (clauseSat || b) (incCap3 clLen) rest w
  | .litNeg :: rest, b :: w =>
      if !lastBit then false
      else pass1Go exact3 false true (clauseSat || !b) (incCap3 clLen) rest w
  | .litPos :: _, [] => false
  | .litNeg :: _, [] => false
  | .endClause :: rest, w =>
      if !inVar && clauseSat && (!exact3 || (clLen == some 3)) then
        pass1Go exact3 false true false (some 0) rest w
      else false

/-- Pure pass-1 entry point. -/
def pass1Check (exact3 : Bool) (ts : List CNFToken) (w : List Bool) : Bool :=
  pass1Go exact3 false true false (some 0) ts w

/-- Check that `(v1, b1)` agrees with every entry in `ls` (paired with `ws`) having variable `v1`. -/
def checkOneVar (v1 : List Bool) (b1 : Bool) : List (List Bool × Bool) → List Bool → Bool
  | [], [] => true
  | (v2, _) :: ls, b2 :: ws =>
      (if v1 == v2 then b1 == b2 else true) && checkOneVar v1 b1 ls ws
  | _, _ => false

/-- Check pairwise consistency of witness bits across all literal occurrences. -/
def pairConsistent : List (List Bool × Bool) → List Bool → Bool
  | [], [] => true
  | (v1, _) :: ls, b1 :: ws => checkOneVar v1 b1 ls ws && pairConsistent ls ws
  | _, _ => false

/-- Complete pure specification of the `SAT` / `ThreeSAT` verifier. -/
def satVerFn (exact3 : Bool) (p : List Bool × List Bool) : Bool :=
  match decodeTokens p.1 with
  | none => false
  | some ts => pass1Check exact3 ts p.2 && pairConsistent (tokLits ts) p.2

private lemma isCanonBits_iff_getLast {bs : List Bool} :
    isCanonBits bs = true ↔ (match bs.getLast? with | none => true | some b => b) = true := by
  induction bs with
  | nil => simp [isCanonBits]
  | cons b tl ih =>
      cases tl with
      | nil => cases b <;> simp [isCanonBits]
      | cons b' tl' =>
          simp only [isCanonBits, List.getLast?_cons_cons] at ih ⊢
          exact ih

private lemma pass1Go_bits (exact3 : Bool) (bs : List Bool)
    (inVar lastBit clauseSat : Bool) (clLen : Option (Fin 4))
    (rest : List CNFToken) (w : List Bool) :
    pass1Go exact3 inVar lastBit clauseSat clLen
        (bs.map (fun b => if b then .bit1 else .bit0) ++ rest) w =
      match bs.getLast? with
      | none => pass1Go exact3 inVar lastBit clauseSat clLen rest w
      | some b => pass1Go exact3 true b clauseSat clLen rest w := by
  induction bs generalizing inVar lastBit with
  | nil => simp
  | cons b tl ih =>
      cases tl with
      | nil => cases b <;> simp [pass1Go]
      | cons b' tl' =>
          cases b <;> (simp only [List.map_cons, List.cons_append, Bool.false_eq_true, ↓reduceIte,
            pass1Go, List.getLast?_cons_cons]; exact ih _ _)

private lemma pass1Go_encodeLit (exact3 clauseSat : Bool) (clLen : Option (Fin 4))
    (l : Lit) (rest : List CNFToken) (b : Bool) (w : List Bool) :
    pass1Go exact3 false true clauseSat clLen (encodeLit l ++ rest) (b :: w) =
      pass1Go exact3 false true (clauseSat || (b == l.pos)) (incCap3 clLen) rest w := by
  unfold encodeLit
  rw [List.append_assoc, pass1Go_bits]
  have hcanon : (match (encodeNat l.var).getLast? with | none => true | some x => x) = true :=
    isCanonBits_iff_getLast.mp (isCanonBits_encodeNat l.var)
  cases hlast : (encodeNat l.var).getLast? with
  | none => cases l.pos <;> simp [pass1Go]
  | some x =>
      rw [hlast] at hcanon; subst hcanon
      cases l.pos <;> simp [pass1Go]

private lemma incCap3_iter_eq_three (n : ℕ) :
    Nat.iterate incCap3 n (some 0) = some 3 ↔ n = 3 := by
  match n with
  | 0 => simp
  | 1 => simp [incCap3]
  | 2 => simp [incCap3]
  | 3 => simp [incCap3]
  | k + 4 =>
      have hnone : ∀ m : ℕ, Nat.iterate incCap3 (m + 4) (some 0) = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ih =>
            rw [show m + 1 + 4 = (m + 4) + 1 by omega, Function.iterate_succ_apply', ih]; rfl
      simp [hnone k]

lemma pass1Go_sound_aux (exact3 : Bool) :
    ∀ (ts : List CNFToken) (w : List Bool) (revBits : List Bool) (revClause : Clause)
      (revForm : CNF) (inVar lastBit clauseSat : Bool) (clLen : Option (Fin 4)),
      pass1Go exact3 inVar lastBit clauseSat clLen ts w = true →
      inVar = (!revBits.isEmpty) →
      lastBit = (match revBits.head? with | none => true | some b => b) →
      clLen = (match revClause.length with | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | _ => none) →
      (∃ φ, decodeCNFGo revBits revClause revForm ts = some φ) ∧
      ((exact3 = true → ∀ c ∈ revForm, c.length = 3) →
      ∀ (φ : CNF), decodeCNFGo revBits revClause revForm ts = some φ →
        (exact3 = true → φ.IsExactThreeCNF) ∧
        w.length + revClause.length = cnfNumLits (φ.drop revForm.length)) := by
  intro ts
  induction ts with
  | nil =>
      intro w revBits revClause revForm inVar lastBit clauseSat clLen h hinv _ hlen
      cases w with
      | cons _ _ => simp [pass1Go] at h
      | nil =>
          simp only [pass1Go, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
          have hrb : revBits = [] := by
            rw [hinv] at h; cases revBits <;> simp at h ⊢
          have hrc : revClause = [] := by
            rw [hlen] at h
            cases revClause with
            | nil => rfl
            | cons _ tl =>
                cases tl with
                | nil => simp at h
                | cons _ tl2 =>
                    cases tl2 with
                    | nil => simp at h
                    | cons _ tl3 => cases tl3 <;> simp at h
          subst hrb hrc
          refine ⟨⟨revForm.reverse, by simp [decodeCNFGo]⟩, ?_⟩
          intro hrf φ hφ
          simp [decodeCNFGo] at hφ; subst hφ
          constructor
          · intro he3 c hc
            exact hrf he3 c (List.mem_reverse.mp hc)
          · have hdrop : revForm.reverse.drop revForm.length = [] :=
              List.drop_eq_nil_of_le (by simp)
            simp [hdrop, cnfNumLits, cnfLits]
  | cons t rest ih =>
      intro w revBits revClause revForm inVar lastBit clauseSat clLen h hinv hlb hlen
      cases t with
      | bit0 =>
          have := ih w (false :: revBits) revClause revForm true false clauseSat clLen
            h (by simp) rfl hlen
          refine ⟨this.1, ?_⟩
          intro hrf φ hφ
          exact this.2 hrf φ (by simpa [decodeCNFGo] using hφ)
      | bit1 =>
          have := ih w (true :: revBits) revClause revForm true true clauseSat clLen
            h (by simp) rfl hlen
          refine ⟨this.1, ?_⟩
          intro hrf φ hφ
          exact this.2 hrf φ (by simpa [decodeCNFGo] using hφ)
      | litPos =>
          cases w with
          | nil => simp [pass1Go] at h
          | cons b wt =>
              simp only [pass1Go] at h
              by_cases hlbT : lastBit = true
              · simp only [hlbT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                have hcanon : isCanonBits revBits.reverse = true := by
                  rw [isCanonBits_iff_getLast, List.getLast?_reverse]
                  exact hlb.symm.trans hlbT
                have hlen' : incCap3 clLen =
                    (match (⟨decodeNat revBits.reverse, true⟩ :: revClause).length with
                     | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | _ => none) := by
                  rw [hlen]; simp only [List.length_cons]
                  match revClause.length with
                  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl
                have hrec := ih wt [] (⟨decodeNat revBits.reverse, true⟩ :: revClause) revForm
                  false true (clauseSat || b) (incCap3 clLen) h (by simp) rfl hlen'
                refine ⟨by rcases hrec.1 with ⟨φ, hφ⟩; exact ⟨φ, by simp [decodeCNFGo, hcanon, hφ]⟩, ?_⟩
                intro hrf φ hφ
                simp only [decodeCNFGo, hcanon, ↓reduceIte] at hφ
                rcases hrec.2 hrf φ hφ with ⟨he3, hwl⟩
                refine ⟨he3, ?_⟩
                simp only [List.length_cons] at hwl ⊢; omega
              · simp [hlbT] at h
      | litNeg =>
          cases w with
          | nil => simp [pass1Go] at h
          | cons b wt =>
              simp only [pass1Go] at h
              by_cases hlbT : lastBit = true
              · simp only [hlbT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                have hcanon : isCanonBits revBits.reverse = true := by
                  rw [isCanonBits_iff_getLast, List.getLast?_reverse]
                  exact hlb.symm.trans hlbT
                have hlen' : incCap3 clLen =
                    (match (⟨decodeNat revBits.reverse, false⟩ :: revClause).length with
                     | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3 | _ => none) := by
                  rw [hlen]; simp only [List.length_cons]
                  match revClause.length with
                  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => rfl
                have hrec := ih wt [] (⟨decodeNat revBits.reverse, false⟩ :: revClause) revForm
                  false true (clauseSat || !b) (incCap3 clLen) h (by simp) rfl hlen'
                refine ⟨by rcases hrec.1 with ⟨φ, hφ⟩; exact ⟨φ, by simp [decodeCNFGo, hcanon, hφ]⟩, ?_⟩
                intro hrf φ hφ
                simp only [decodeCNFGo, hcanon, ↓reduceIte] at hφ
                rcases hrec.2 hrf φ hφ with ⟨he3, hwl⟩
                refine ⟨he3, ?_⟩
                simp only [List.length_cons] at hwl ⊢; omega
              · simp [hlbT] at h
      | endClause =>
          simp only [pass1Go] at h
          split_ifs at h with hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hcond
          have hrb : revBits = [] := by
            rw [hinv] at hcond; cases revBits <;> simp at hcond ⊢
          subst hrb
          have hlen3 : exact3 = true → revClause.length = 3 := by
            intro he3
            have := hcond.2.resolve_left (by simp [he3])
            rw [hlen] at this
            match hl : revClause.length with
            | 0 => simp [hl] at this
            | 1 => simp [hl] at this
            | 2 => simp [hl] at this
            | 3 => rfl
            | _ + 4 => simp [hl] at this
          have hrec := ih w [] [] (revClause.reverse :: revForm) false true false (some 0)
            h (by simp) rfl rfl
          refine ⟨by rcases hrec.1 with ⟨φ, hφ⟩; exact ⟨φ, by simp [decodeCNFGo, hφ]⟩, ?_⟩
          intro hrf φ hφ
          simp only [decodeCNFGo, List.isEmpty_nil, ↓reduceIte] at hφ
          have hrf' : exact3 = true → ∀ c ∈ revClause.reverse :: revForm, c.length = 3 := by
            intro he3 c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · simpa using hlen3 he3
            · exact hrf he3 c hc
          rcases hrec.2 hrf' φ hφ with ⟨he3, hwl⟩
          refine ⟨he3, ?_⟩
          simp only [List.length_nil, Nat.add_zero, List.length_cons] at hwl
          -- `φ` starts with `revForm.reverse ++ [revClause.reverse]`
          have hdrop_eq : ∀ (rF : CNF) (rc : Clause) (rT : List CNFToken) (ψ : CNF),
              decodeCNFGo [] [] (rc :: rF) rT = some ψ →
              cnfNumLits (ψ.drop rF.length) = rc.length + cnfNumLits (ψ.drop (rF.length + 1)) := by
            have hprefix : ∀ (rT : List CNFToken) (rb : List Bool) (rC : Clause) (rF : CNF) (ψ : CNF),
                decodeCNFGo rb rC rF rT = some ψ → rF.reverse <+: ψ := by
              intro rT; induction rT with
              | nil =>
                  intro rb rC rF ψ hψ
                  simp only [decodeCNFGo] at hψ
                  split_ifs at hψ
                  simp at hψ; subst hψ; exact List.prefix_rfl
              | cons tk rt ihr =>
                  intro rb rC rF ψ hψ
                  cases tk with
                  | bit0 => exact ihr _ _ _ _ (by simpa [decodeCNFGo] using hψ)
                  | bit1 => exact ihr _ _ _ _ (by simpa [decodeCNFGo] using hψ)
                  | litPos =>
                      simp only [decodeCNFGo] at hψ; split_ifs at hψ
                      exact ihr _ _ _ _ hψ
                  | litNeg =>
                      simp only [decodeCNFGo] at hψ; split_ifs at hψ
                      exact ihr _ _ _ _ hψ
                  | endClause =>
                      simp only [decodeCNFGo] at hψ; split_ifs at hψ
                      have hpre := ihr _ _ _ _ hψ
                      simp only [List.reverse_cons] at hpre
                      exact (List.prefix_append _ _).trans hpre
            intro rF rc rT ψ hψ
            have hpre := hprefix rT [] [] (rc :: rF) ψ hψ
            rcases hpre with ⟨suf, hsuf⟩
            rw [← hsuf]
            have h1 : (rF.reverse ++ (rc :: suf)).drop rF.length = rc :: suf := by
              rw [List.drop_append]; simp
            have h2 : (rF.reverse ++ (rc :: suf)).drop (rF.length + 1) = suf := by
              rw [← List.drop_drop, h1]; rfl
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at *
            rw [h1, h2]
            simp [cnfNumLits, cnfLits, List.flatMap_cons]
          have hde := hdrop_eq revForm revClause.reverse rest φ hφ
          rw [List.length_reverse] at hde
          omega

/-- Every literal occurrence in `c` paired with its witness bit satisfies `b == l.pos` for at least
one occurrence if `pass1Go` accepts the clause. -/
private lemma pass1Go_decode_clause_sat (exact3 : Bool) :
    ∀ (φ : CNF) (ws : List Bool),
      pass1Go exact3 false true false (some 0) (encodeCNF φ) ws = true →
      ws.length = cnfNumLits φ ∧
      (exact3 = true → φ.IsExactThreeCNF) ∧
      ∀ (α : ℕ → Bool),
        (∀ p ∈ List.zip (tokLits (encodeCNF φ)) ws,
          match p with
          | ((vb, _), b) => α (decodeNat vb) = b) →
        φ.eval α = true := by
  intro φ
  induction φ with
  | nil =>
      intro ws h
      cases ws with
      | nil => simp [cnfNumLits, cnfLits, CNF.IsExactThreeCNF, CNF.eval]
      | cons _ _ => simp [encodeCNF, pass1Go] at h
  | cons c rs ih =>
      intro ws h
      have hlen_all : ws.length = c.length + cnfNumLits rs := by
        have haux := (pass1Go_sound_aux exact3 (encodeCNF (c :: rs)) ws [] [] [] false true false
          (some 0) h rfl rfl rfl).2 (by intro _ _ hc; cases hc) (c :: rs)
          (decodeCNFTokens_encodeCNF (c :: rs))
        simpa [cnfNumLits, cnfLits] using haux.2
      let wc := ws.take c.length
      let wr := ws.drop c.length
      have hws_eq : ws = wc ++ wr := (List.take_append_drop c.length ws).symm
      have hwc_len : wc.length = c.length := List.length_take_of_le (by omega)
      have hcl : ∀ (c0 : Clause) (rest : List CNFToken) (w0 w1 : List Bool)
          (cs : Bool) (cl : Option (Fin 4)),
          w0.length = c0.length →
          pass1Go exact3 false true cs cl (encodeClause c0 ++ rest) (w0 ++ w1) =
            if (cs || (List.zipWith (fun l b => b == l.pos) c0 w0).any id) &&
                (!exact3 || (Nat.iterate incCap3 c0.length cl == some 3)) then
              pass1Go exact3 false true false (some 0) rest w1
            else false := by
        intro c0 rest w0 w1 cs cl hl0
        unfold encodeClause
        rw [List.append_assoc]
        induction c0 generalizing w0 cs cl with
        | nil =>
            cases w0 with
            | nil => simp [pass1Go]
            | cons _ _ => simp at hl0
        | cons l tl ihc =>
            cases w0 with
            | nil => simp at hl0
            | cons b bt =>
                simp only [List.length_cons, Nat.succ.injEq] at hl0
                rw [List.flatMap_cons, List.append_assoc]
                rw [show (b :: bt) ++ w1 = b :: (bt ++ w1) from rfl,
                  pass1Go_encodeLit,
                  ihc bt (cs || (b == l.pos)) (incCap3 cl) hl0]
                simp only [List.zipWith_cons_cons, List.any_cons, id_eq, Bool.or_assoc,
                  Function.iterate_succ_apply, List.length_cons]
                rfl
      have henc_eq : encodeCNF (c :: rs) = encodeClause c ++ encodeCNF rs := List.flatMap_cons
      rw [henc_eq, hws_eq, hcl c (encodeCNF rs) wc wr false (some 0) hwc_len] at h
      simp only [Bool.false_or] at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      rcases ih wr h with ⟨hwr_len, hrs_e3, hrs_sat⟩
      refine ⟨by simpa [cnfNumLits, cnfLits] using hlen_all, ?_, ?_⟩
      · intro he3 d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact (incCap3_iter_eq_three d.length).mp (hcond.2.resolve_left (by simp [he3]))
        · exact hrs_e3 he3 d hd
      · intro α hα
        simp only [CNF.eval, List.all_cons, Bool.and_eq_true]
        have htok_split : tokLits (encodeCNF (c :: rs)) =
            c.map (fun l => (encodeNat l.var, l.pos)) ++ tokLits (encodeCNF rs) := by
          unfold tokLits encodeCNF
          rw [List.flatMap_cons, tokLitsGo_encodeClause]
        have hzip_split : List.zip (tokLits (encodeCNF (c :: rs))) ws =
            List.zip (c.map (fun l => (encodeNat l.var, l.pos))) wc ++
            List.zip (tokLits (encodeCNF rs)) wr := by
          rw [htok_split, hws_eq, List.zip_append (by rw [List.length_map, hwc_len])]
        constructor
        · -- Clause `c` evaluates to `true`
          have hsome : ∃ x ∈ List.zipWith (fun l b => b == l.pos) c wc, x = true := by
            simpa [List.any_eq_true] using hcond.1
          rcases hsome with ⟨_, hx_mem, rfl⟩
          have hex_lit : ∀ (c0 : Clause) (w0 : List Bool),
              w0.length = c0.length →
              true ∈ List.zipWith (fun l b => b == l.pos) c0 w0 →
              ∃ p ∈ List.zip c0 w0, p.2 = p.1.pos := by
            intro c0; induction c0 with
            | nil => intro w0 _ hm; simp at hm
            | cons l tl ihl =>
                intro w0 hl0 hm
                cases w0 with
                | nil => simp at hl0
                | cons b bt =>
                    simp only [List.zipWith_cons_cons, List.mem_cons] at hm
                    rcases hm with heq | hm
                    · exact ⟨(l, b), by simp, by simpa using heq.symm⟩
                    · rcases ihl bt (by simpa using hl0) hm with ⟨p, hp, hpeq⟩
                      exact ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩
          rcases hex_lit c wc hwc_len hx_mem with ⟨⟨l, b⟩, hlb_mem, hbeq⟩
          have hpair_mem : ((encodeNat l.var, l.pos), b) ∈
              List.zip (tokLits (encodeCNF (c :: rs))) ws := by
            rw [hzip_split]
            apply List.mem_append_left
            have hmap : ∀ (c0 : Clause) (w0 : List Bool), (l, b) ∈ List.zip c0 w0 →
                ((encodeNat l.var, l.pos), b) ∈
                  List.zip (c0.map (fun x => (encodeNat x.var, x.pos))) w0 := by
              intro c0; induction c0 with
              | nil => intro w0 h; simp at h
              | cons x xs ihx =>
                  intro w0 h
                  cases w0 with
                  | nil => simp at h
                  | cons y ys =>
                      simp only [List.zip_cons_cons, List.mem_cons] at h
                      rcases h with h1 | h2
                      · cases h1; simp
                      · exact List.mem_cons_of_mem _ (ihx ys h2)
            exact hmap c wc hlb_mem
          have hαl := hα _ hpair_mem
          simp only [decode_encodeNat] at hαl
          have hl_mem : l ∈ c := (List.of_mem_zip hlb_mem).1
          simp only [Clause.eval, List.any_eq_true]
          exact ⟨l, hl_mem, by cases hlp : l.pos <;> simp [Lit.eval, hαl, hlp] at hbeq ⊢ <;> exact hbeq⟩
        · exact hrs_sat α (fun p hp => hα p (by rw [hzip_split]; exact List.mem_append_right _ hp))

private lemma checkOneVar_sound {v1 : List Bool} {b1 : Bool} :
    ∀ {ls : List (List Bool × Bool)} {ws : List Bool},
      checkOneVar v1 b1 ls ws = true →
      ∀ p ∈ List.zip ls ws, p.1.1 = v1 → p.2 = b1 := by
  intro ls
  induction ls with
  | nil => intro ws _ p hp; simp at hp
  | cons x xs ih =>
      intro ws h p hp hv
      cases ws with
      | nil => simp [checkOneVar] at h
      | cons y ys =>
          simp only [checkOneVar, Bool.and_eq_true] at h
          simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · have heq := h.1
            rw [hv] at heq; simp at heq
            exact heq.symm
          · exact ih h.2 p hp hv

private lemma pairConsistent_sound :
    ∀ {ls : List (List Bool × Bool)} {ws : List Bool},
      pairConsistent ls ws = true →
      ∀ p₁ ∈ List.zip ls ws, ∀ p₂ ∈ List.zip ls ws, p₁.1.1 = p₂.1.1 → p₁.2 = p₂.2 := by
  intro ls
  induction ls with
  | nil => intro ws _ p₁ hp₁; simp at hp₁
  | cons x xs ih =>
      intro ws h p₁ hp₁ p₂ hp₂ hv
      cases ws with
      | nil => simp [pairConsistent] at h
      | cons y ys =>
          simp only [pairConsistent, Bool.and_eq_true] at h
          simp only [List.zip_cons_cons, List.mem_cons] at hp₁ hp₂
          rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
          · rfl
          · exact (checkOneVar_sound h.1 p₂ hp₂ hv.symm).symm
          · exact checkOneVar_sound h.1 p₁ hp₁ hv
          · exact ih h.2 p₁ hp₁ p₂ hp₂ hv

/-- Soundness of the pure verifier: acceptance implies `s` encodes a satisfiable formula
(and an exact 3-CNF when `exact3 = true`). -/
lemma satVerFn_sound {exact3 : Bool} {s w : List Bool} (h : satVerFn exact3 (s, w) = true) :
    ∃ φ : CNF, decodeCNFBits s = some φ ∧ (exact3 = true → φ.IsExactThreeCNF) ∧ φ.Satisfiable := by
  unfold satVerFn at h
  cases hdt : decodeTokens s with
  | none => simp [hdt] at h
  | some ts =>
      simp only [hdt, Bool.and_eq_true] at h
      rcases h with ⟨hp1, hp2⟩
      have hdec_ex := (pass1Go_sound_aux exact3 ts w [] [] [] false true false (some 0)
        hp1 rfl rfl rfl).1
      rcases hdec_ex with ⟨φ, hφ⟩
      have hts_eq : ts = encodeCNF φ := (encodeCNFTokens_of_decodeCNFTokens hφ).symm
      rw [hts_eq] at hp1 hp2
      rcases pass1Go_decode_clause_sat exact3 φ w hp1 with ⟨_, he3, hsat⟩
      refine ⟨φ, by rw [decodeCNFBits, hdt]; dsimp; exact hφ, he3, ?_⟩
      let zipLW := List.zip (tokLits (encodeCNF φ)) w
      let α : ℕ → Bool := fun v =>
        match zipLW.find? (fun p => p.1.1 == encodeNat v) with
        | none => false
        | some p => p.2
      refine ⟨α, hsat α ?_⟩
      intro p hp
      rcases p with ⟨⟨vb, pol⟩, b⟩
      have hvb_ex : ∃ v : ℕ, vb = encodeNat v := by
        have hmem := (List.of_mem_zip hp).1
        rw [tokLits_encodeCNF, List.mem_map] at hmem
        rcases hmem with ⟨l, _, hl⟩
        exact ⟨l.var, (congrArg Prod.fst hl).symm⟩
      rcases hvb_ex with ⟨v, rfl⟩
      simp only [decode_encodeNat, α]
      have hfound : ∃ q, zipLW.find? (fun p => p.1.1 == encodeNat v) = some q := by
        by_contra hnone
        have hf : zipLW.find? (fun p => p.1.1 == encodeNat v) = none := by
          cases hq : zipLW.find? (fun p => p.1.1 == encodeNat v) with
          | none => rfl
          | some q => exact absurd ⟨q, hq⟩ hnone
        have hfalse := List.find?_eq_none.mp hf _ (by exact hp)
        simp at hfalse
      rcases hfound with ⟨q, hq⟩
      rw [hq]
      have hq_mem : q ∈ zipLW := List.mem_of_find?_eq_some hq
      have hq_var : q.1.1 = encodeNat v := by simpa using List.find?_some hq
      exact pairConsistent_sound hp2 q hq_mem ((encodeNat v, pol), b) hp hq_var

/-- Completeness of the pure verifier: every satisfiable formula has a witness `w` with
`w.length ≤ s.length` accepted by `satVerFn`. -/
lemma satVerFn_complete {exact3 : Bool} {s : List Bool} {φ : CNF}
    (hdec : decodeCNFBits s = some φ) (he3 : exact3 = true → φ.IsExactThreeCNF)
    (hsat : φ.Satisfiable) :
    ∃ w : List Bool, w.length ≤ s.length ∧ satVerFn exact3 (s, w) = true := by
  have hs_eq : s = encodeCNFBits φ := (encodeCNFBits_of_decodeCNFBits hdec).symm
  subst hs_eq
  rcases hsat with ⟨α, hα⟩
  let w := (cnfLits φ).map (fun l => α l.var)
  refine ⟨w, by simpa [w, cnfNumLits] using cnfNumLits_le_encodeCNFBits_length φ, ?_⟩
  unfold satVerFn
  have hdt : decodeTokens (encodeCNFBits φ) = some (encodeCNF φ) :=
    decodeTokens_encodeTokens (encodeCNF φ)
  simp only [hdt, Bool.and_eq_true]
  constructor
  · -- `pass1Check` accepts `w`
    have hgo : ∀ (ψ : CNF), ψ.eval α = true → (exact3 = true → ψ.IsExactThreeCNF) →
        pass1Go exact3 false true false (some 0) (encodeCNF ψ)
          ((cnfLits ψ).map (fun l => α l.var)) = true := by
      intro ψ; induction ψ with
      | nil => intro _ _; rfl
      | cons c rs ih =>
          intro hψ he3ψ
          simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hψ
          have hcl : ∀ (c0 : Clause) (rest : List CNFToken) (wr : List Bool)
              (cs : Bool) (cl : Option (Fin 4)),
              pass1Go exact3 false true cs cl (encodeClause c0 ++ rest)
                (c0.map (fun l => α l.var) ++ wr) =
                if (cs || c0.eval α) &&
                    (!exact3 || (Nat.iterate incCap3 c0.length cl == some 3)) then
                  pass1Go exact3 false true false (some 0) rest wr
                else false := by
            intro c0 rest wr cs cl
            unfold encodeClause
            rw [List.append_assoc]
            induction c0 generalizing cs cl with
            | nil => simp [pass1Go, Clause.eval]
            | cons l tl ihc =>
                rw [List.flatMap_cons, List.append_assoc, List.map_cons]
                rw [show (α l.var :: tl.map (fun l => α l.var)) ++ wr =
                    α l.var :: (tl.map (fun l => α l.var) ++ wr) from rfl,
                  pass1Go_encodeLit,
                  ihc (cs || (α l.var == l.pos)) (incCap3 cl)]
                cases hlp : l.pos <;> simp [Clause.eval, Lit.eval, Bool.or_assoc, Function.iterate_succ_apply, List.length_cons, hlp]
          have hrest := ih hψ.2 (fun h d hd => he3ψ h d (List.mem_cons_of_mem _ hd))
          unfold encodeCNF cnfLits
          simp only [List.flatMap_cons, List.map_append, id_eq]
          change pass1Go exact3 false true false (some 0)
            (encodeClause c ++ encodeCNF rs)
            (c.map (fun l => α l.var) ++ (cnfLits rs).map (fun l => α l.var)) = true
          rw [hcl c (encodeCNF rs) ((cnfLits rs).map (fun l => α l.var)) false (some 0)]
          have hc3 : !exact3 || (Nat.iterate incCap3 c.length (some 0) == some 3) = true := by
            cases he : exact3 with
            | false => rfl
            | true =>
                simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                exact decide_eq_true ((incCap3_iter_eq_three c.length).mpr (he3ψ he c (by simp)))
          rw [hψ.1]
          have hc3' : (!exact3 || (incCap3^[c.length] (some 0) == some 3)) = true := by
            simpa [beq_iff_eq] using hc3
          simp [hc3', hrest]
    exact hgo φ hα he3
  · -- `pairConsistent` accepts `w`
    rw [tokLits_encodeCNF]
    have hpc : ∀ (ls : List Lit),
        pairConsistent (ls.map (fun l => (encodeNat l.var, l.pos)))
          (ls.map (fun l => α l.var)) = true := by
      intro ls; induction ls with
      | nil => rfl
      | cons l rs ih =>
          have h1 : ∀ (ms : List Lit),
              checkOneVar (encodeNat l.var) (α l.var)
                (ms.map (fun m => (encodeNat m.var, m.pos)))
                (ms.map (fun m => α m.var)) = true := by
            intro ms; induction ms with
            | nil => rfl
            | cons m mt ihm =>
                simp only [List.map_cons, checkOneVar, Bool.and_eq_true, ihm, and_true]
                by_cases hve : encodeNat l.var = encodeNat m.var
                · have := encodeNat_eq_iff_eq.mp hve
                  simp [this]
                · simp [hve]
          simp [pairConsistent, h1 rs, ih]
    exact hpc (cnfLits φ)

/-! ### `FinTM2` implementation of `satVerFn` -/

inductive SatVerStk : Type
  | inp | sRev | s | wRev | w | tsRev | ts | tmpTs | tmpW | var1Rev | var1 | var1Tmp | out
deriving DecidableEq
instance : Fintype SatVerStk :=
  ⟨{.inp, .sRev, .s, .wRev, .w, .tsRev, .ts, .tmpTs, .tmpW, .var1Rev, .var1, .var1Tmp, .out},
    fun k => by cases k <;> simp⟩

abbrev satVerΓ : SatVerStk → Type
  | .inp => Bool ⊕ Bool
  | .sRev | .s | .wRev | .w | .tmpW | .var1Rev | .var1 | .var1Tmp | .out => Bool
  | .tsRev | .ts | .tmpTs => CNFToken

inductive SatVerLbl : Type
  | split | revS | dec0 | dec1 | dec2 | revTs | revW
  | p1 | p1CheckW | revTs2 | revW2
  | p2Outer | p2RevVar | p2Inner | p2CmpBit | p2CmpEnd | p2RestoreVar | p2RevTmpTs | p2RevTmpW | p2ClearVar
  | clr1 | clr2 | clr3 | clr4 | clr5 | clr6 | clr7 | clr8 | clr9 | clr10 | clr11
  | emit | halt
deriving DecidableEq
instance : Fintype SatVerLbl :=
  ⟨{.split, .revS, .dec0, .dec1, .dec2, .revTs, .revW,
    .p1, .p1CheckW, .revTs2, .revW2,
    .p2Outer, .p2RevVar, .p2Inner, .p2CmpBit, .p2CmpEnd, .p2RestoreVar, .p2RevTmpTs, .p2RevTmpW, .p2ClearVar,
    .clr1, .clr2, .clr3, .clr4, .clr5, .clr6, .clr7, .clr8, .clr9, .clr10, .clr11,
    .emit, .halt},
    fun k => by cases k <;> simp⟩

structure SatVerState where
  p : Option (Bool ⊕ Bool)
  b : Option Bool
  t : Option CNFToken
  c0 : Bool
  c1 : Bool
  inVar : Bool
  lastBit : Bool
  clauseSat : Bool
  clLen : Option (Fin 4)
  b1 : Bool
  eqFlag : Bool
  ok : Bool
  res : Bool
deriving DecidableEq

instance : Fintype SatVerState :=
  Fintype.ofEquiv
    (Option (Bool ⊕ Bool) × Option Bool × Option CNFToken ×
      Bool × Bool × Bool × Bool × Bool × Option (Fin 4) × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨p, b, t, c0, c1, iv, lb, cs, cl, b1, ef, ok, res⟩ =>
        ⟨p, b, t, c0, c1, iv, lb, cs, cl, b1, ef, ok, res⟩
      invFun := fun s =>
        ⟨s.p, s.b, s.t, s.c0, s.c1, s.inVar, s.lastBit, s.clauseSat, s.clLen, s.b1, s.eqFlag, s.ok, s.res⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl }

def satVerInit : SatVerState :=
  ⟨none, none, none, false, false, false, true, false, some 0, false, true, true, false⟩

def satVerProg (exact3 : Bool) : SatVerLbl → Turing.TM2.Stmt satVerΓ SatVerLbl SatVerState
  | .split =>
      .pop .inp (fun v o => { v with p := o })
        (.branch (fun v => v.p.isSome)
          (.branch (fun v => match v.p with | some (.inl _) => true | _ => false)
            (.push .sRev (fun v => match v.p with | some (.inl b) => b | _ => false)
              (.load (fun v => { v with p := none }) (.goto fun _ => .split)))
            (.push .wRev (fun v => match v.p with | some (.inr b) => b | _ => false)
              (.load (fun v => { v with p := none }) (.goto fun _ => .split))))
          (.load (fun v => { v with p := none }) (.goto fun _ => .revS)))
  | .revS => revTransferStmt .sRev .s id false (fun v => v.b) (fun v o => { v with b := o }) .revS .dec0
  | .dec0 =>
      .pop .s (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun v => { v with c0 := v.b.getD false, b := none }) (.goto fun _ => .dec1))
          (.load (fun v => { v with b := none }) (.goto fun _ => .revTs)))
  | .dec1 =>
      .pop .s (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun v => { v with c1 := v.b.getD false, b := none }) (.goto fun _ => .dec2))
          (.load (fun v => { v with b := none, res := false }) (.goto fun _ => .clr1)))
  | .dec2 =>
      .pop .s (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun v => { v with t := CNFToken.ofBits v.c0 v.c1 (v.b.getD false), b := none })
            (.branch (fun v => v.t.isSome)
              (.push .tsRev (fun v => v.t.getD .bit0)
                (.load (fun v => { v with t := none }) (.goto fun _ => .dec0)))
              (.load (fun v => { v with t := none, res := false }) (.goto fun _ => .clr1))))
          (.load (fun v => { v with b := none, res := false }) (.goto fun _ => .clr1)))
  | .revTs => revTransferStmt .tsRev .ts id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .revTs .revW
  | .revW => revTransferStmt .wRev .w id false (fun v => v.b) (fun v o => { v with b := o }) .revW .p1
  | .p1 =>
      .pop .ts (fun v o => { v with t := o })
        (.branch (fun v => v.t.isSome)
          (.push .tsRev (fun v => v.t.getD .bit0)
            (.branch (fun v => v.t == some .bit0)
              (.load (fun v => { v with t := none, inVar := true, lastBit := false }) (.goto fun _ => .p1))
              (.branch (fun v => v.t == some .bit1)
                (.load (fun v => { v with t := none, inVar := true, lastBit := true }) (.goto fun _ => .p1))
                (.branch (fun v => v.t == some .endClause)
                  (.branch (fun v => !v.inVar && v.clauseSat && (!exact3 || (v.clLen == some 3)))
                    (.load (fun v => { v with t := none, clauseSat := false, clLen := some 0 }) (.goto fun _ => .p1))
                    (.load (fun v => { v with t := none, res := false }) (.goto fun _ => .clr1)))
                  -- `.litPos` or `.litNeg`
                  (.branch (fun v => v.lastBit)
                    (.pop .w (fun v o => { v with b := o })
                      (.branch (fun v => v.b.isSome)
                        (.push .wRev (fun v => v.b.getD false)
                          (.load (fun v =>
                            let sat := if v.t == some .litPos then v.b.getD false else !(v.b.getD false)
                            { v with
                              t := none, b := none, inVar := false, lastBit := true,
                              clauseSat := v.clauseSat || sat, clLen := incCap3 v.clLen })
                            (.goto fun _ => .p1)))
                        (.load (fun v => { v with t := none, b := none, res := false }) (.goto fun _ => .clr1))))
                    (.load (fun v => { v with t := none, res := false }) (.goto fun _ => .clr1)))))))
          (.branch (fun v => !v.inVar && (v.clLen == some 0))
            (.load (fun v => { v with t := none }) (.goto fun _ => .p1CheckW))
            (.load (fun v => { v with t := none, res := false }) (.goto fun _ => .clr1))))
  | .p1CheckW =>
      .pop .w (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.load (fun v => { v with b := none, res := false }) (.goto fun _ => .clr1))
          (.load (fun v => { v with b := none }) (.goto fun _ => .revTs2)))
  | .revTs2 => revTransferStmt .tsRev .ts id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .revTs2 .revW2
  | .revW2 => revTransferStmt .wRev .w id false (fun v => v.b) (fun v o => { v with b := o }) .revW2 .p2Outer
  | .p2Outer =>
      .pop .ts (fun v o => { v with t := o })
        (.branch (fun v => v.t.isSome)
          (.branch (fun v => v.t == some .bit0)
            (.push .var1Rev (fun _ => false)
              (.load (fun v => { v with t := none }) (.goto fun _ => .p2Outer)))
            (.branch (fun v => v.t == some .bit1)
              (.push .var1Rev (fun _ => true)
                (.load (fun v => { v with t := none }) (.goto fun _ => .p2Outer)))
              (.branch (fun v => v.t == some .endClause)
                (.load (fun v => { v with t := none }) (.goto fun _ => .p2Outer))
                (.pop .w (fun v o => { v with b := o })
                  (.load (fun v => { v with t := none, b1 := v.b.getD false, b := none, eqFlag := true })
                    (.goto fun _ => .p2RevVar))))))
          (.load (fun v => { v with t := none, res := v.ok }) (.goto fun _ => .clr1)))
  | .p2RevVar =>
      revTransferStmt .var1Rev .var1 id false (fun v => v.b) (fun v o => { v with b := o }) .p2RevVar .p2Inner
  | .p2Inner =>
      .pop .ts (fun v o => { v with t := o })
        (.branch (fun v => v.t.isSome)
          (.push .tmpTs (fun v => v.t.getD .bit0)
            (.branch (fun v => v.t == some .bit0)
              (.load (fun v => { v with t := none, c0 := false }) (.goto fun _ => .p2CmpBit))
              (.branch (fun v => v.t == some .bit1)
                (.load (fun v => { v with t := none, c0 := true }) (.goto fun _ => .p2CmpBit))
                (.branch (fun v => v.t == some .endClause)
                  (.load (fun v => { v with t := none }) (.goto fun _ => .p2Inner))
                  (.load (fun v => { v with t := none }) (.goto fun _ => .p2CmpEnd))))))
          (.load (fun v => { v with t := none }) (.goto fun _ => .p2RevTmpTs)))
  | .p2CmpBit =>
      .pop .var1 (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.push .var1Tmp (fun v => v.b.getD false)
            (.load (fun v => { v with eqFlag := v.eqFlag && (v.b.getD false == v.c0), b := none })
              (.goto fun _ => .p2Inner)))
          (.load (fun v => { v with eqFlag := false, b := none }) (.goto fun _ => .p2Inner)))
  | .p2CmpEnd =>
      .pop .var1 (fun v o => { v with b := o })
        (.branch (fun v => v.b.isSome)
          (.push .var1Tmp (fun v => v.b.getD false)
            (.pop .w (fun v o => { v with b := o })
              (.branch (fun v => v.b.isSome)
                (.push .tmpW (fun v => v.b.getD false)
                  (.load (fun v => { v with b := none, eqFlag := true }) (.goto fun _ => .p2RestoreVar)))
                (.load (fun v => { v with b := none, eqFlag := true }) (.goto fun _ => .p2RestoreVar)))))
          (.pop .w (fun v o => { v with b := o })
            (.branch (fun v => v.b.isSome)
              (.push .tmpW (fun v => v.b.getD false)
                (.load (fun v =>
                  { v with ok := v.ok && (!v.eqFlag || (v.b1 == v.b.getD false)), b := none, eqFlag := true })
                  (.goto fun _ => .p2RestoreVar)))
              (.load (fun v => { v with b := none, eqFlag := true }) (.goto fun _ => .p2RestoreVar)))))
  | .p2RestoreVar =>
      revTransferStmt .var1Tmp .var1 id false (fun v => v.b) (fun v o => { v with b := o }) .p2RestoreVar .p2Inner
  | .p2RevTmpTs =>
      revTransferStmt .tmpTs .ts id .bit0 (fun v => v.t) (fun v o => { v with t := o }) .p2RevTmpTs .p2RevTmpW
  | .p2RevTmpW =>
      revTransferStmt .tmpW .w id false (fun v => v.b) (fun v o => { v with b := o }) .p2RevTmpW .p2ClearVar
  | .p2ClearVar =>
      clearStackStmt .var1 (fun v => v.b) (fun v o => { v with b := o }) .p2ClearVar .p2Outer
  | .clr1 => clearStackStmt .sRev (fun v => v.b) (fun v o => { v with b := o }) .clr1 .clr2
  | .clr2 => clearStackStmt .s (fun v => v.b) (fun v o => { v with b := o }) .clr2 .clr3
  | .clr3 => clearStackStmt .wRev (fun v => v.b) (fun v o => { v with b := o }) .clr3 .clr4
  | .clr4 => clearStackStmt .w (fun v => v.b) (fun v o => { v with b := o }) .clr4 .clr5
  | .clr5 => clearStackStmt .tsRev (fun v => v.t) (fun v o => { v with t := o }) .clr5 .clr6
  | .clr6 => clearStackStmt .ts (fun v => v.t) (fun v o => { v with t := o }) .clr6 .clr7
  | .clr7 => clearStackStmt .tmpTs (fun v => v.t) (fun v o => { v with t := o }) .clr7 .clr8
  | .clr8 => clearStackStmt .tmpW (fun v => v.b) (fun v o => { v with b := o }) .clr8 .clr9
  | .clr9 => clearStackStmt .var1Rev (fun v => v.b) (fun v o => { v with b := o }) .clr9 .clr10
  | .clr10 => clearStackStmt .var1 (fun v => v.b) (fun v o => { v with b := o }) .clr10 .clr11
  | .clr11 => clearStackStmt .var1Tmp (fun v => v.b) (fun v o => { v with b := o }) .clr11 .emit
  | .emit => .push .out (fun v => v.res) (.load (fun _ => satVerInit) (.goto fun _ => .halt))
  | .halt => .halt

abbrev satVerFinTM2 (exact3 : Bool) : FinTM2 where
  K := SatVerStk
  k₀ := .inp
  k₁ := .out
  Γ := satVerΓ
  Λ := SatVerLbl
  main := .split
  σ := SatVerState
  initialState := satVerInit
  m := satVerProg exact3

/-! ### Phase evaluation lemmas for `satVerFinTM2` -/

lemma step_to_iter1 {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    (flip bind f)^[1] (some a) = some b := by
  rw [Function.iterate_one]; dsimp only [flip, Option.bind]; exact h

lemma satVer_clr_evals (exact3 : Bool) (v : SatVerState) (S : ∀ k, List (satVerΓ k))
    (hb : v.b = none) (ht : v.t = none)
    (hinp : S .inp = []) (hout : S .out = []) :
    ∃ n : ℕ,
      n ≤ (S .sRev).length + (S .s).length + (S .wRev).length + (S .w).length +
          (S .tsRev).length + (S .ts).length + (S .tmpTs).length + (S .tmpW).length +
          (S .var1Rev).length + (S .var1).length + (S .var1Tmp).length + 13 ∧
      (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .clr1, v, S⟩) =
        some (haltList (satVerFinTM2 exact3) ((encodeBool v.res).map (Equiv.refl Bool).invFun)) := by
  let M := satVerFinTM2 exact3
  have hbset : ∀ (u : SatVerState) (o : Option Bool), ({ u with b := o } : SatVerState).b = o := fun _ _ => rfl
  have hbset2 : ∀ (u : SatVerState) (o₁ o₂ : Option Bool),
      ({ ({ u with b := o₁ } : SatVerState) with b := o₂ } : SatVerState) = { u with b := o₂ } := fun _ _ _ => rfl
  have hbid : ∀ (u : SatVerState), ({ u with b := u.b } : SatVerState) = u := fun _ => rfl
  have htset : ∀ (u : SatVerState) (o : Option CNFToken), ({ u with t := o } : SatVerState).t = o := fun _ _ => rfl
  have htset2 : ∀ (u : SatVerState) (o₁ o₂ : Option CNFToken),
      ({ ({ u with t := o₁ } : SatVerState) with t := o₂ } : SatVerState) = { u with t := o₂ } := fun _ _ _ => rfl
  have htid : ∀ (u : SatVerState), ({ u with t := u.t } : SatVerState) = u := fun _ => rfl
  have c1 := clearStack_evals M.m .sRev (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr1 .clr2 rfl (S .sRev) v S hb rfl
  let S1 := Function.update S .sRev []
  have c2 := clearStack_evals M.m .s (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr2 .clr3 rfl (S .s) v S1 hb (by simp [S1])
  let S2 := Function.update S1 .s []
  have c3 := clearStack_evals M.m .wRev (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr3 .clr4 rfl (S .wRev) v S2 hb (by simp [S2, S1])
  let S3 := Function.update S2 .wRev []
  have c4 := clearStack_evals M.m .w (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr4 .clr5 rfl (S .w) v S3 hb (by simp [S3, S2, S1])
  let S4 := Function.update S3 .w []
  have c5 := clearStack_evals M.m .tsRev (fun u => u.t) (fun u o => { u with t := o }) htset htset2 htid
    .clr5 .clr6 rfl (S .tsRev) v S4 ht (by simp [S4, S3, S2, S1])
  let S5 := Function.update S4 .tsRev []
  have c6 := clearStack_evals M.m .ts (fun u => u.t) (fun u o => { u with t := o }) htset htset2 htid
    .clr6 .clr7 rfl (S .ts) v S5 ht (by simp [S5, S4, S3, S2, S1])
  let S6 := Function.update S5 .ts []
  have c7 := clearStack_evals M.m .tmpTs (fun u => u.t) (fun u o => { u with t := o }) htset htset2 htid
    .clr7 .clr8 rfl (S .tmpTs) v S6 ht (by simp [S6, S5, S4, S3, S2, S1])
  let S7 := Function.update S6 .tmpTs []
  have c8 := clearStack_evals M.m .tmpW (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr8 .clr9 rfl (S .tmpW) v S7 hb (by simp [S7, S6, S5, S4, S3, S2, S1])
  let S8 := Function.update S7 .tmpW []
  have c9 := clearStack_evals M.m .var1Rev (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr9 .clr10 rfl (S .var1Rev) v S8 hb (by simp [S8, S7, S6, S5, S4, S3, S2, S1])
  let S9 := Function.update S8 .var1Rev []
  have c10 := clearStack_evals M.m .var1 (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr10 .clr11 rfl (S .var1) v S9 hb (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1])
  let S10 := Function.update S9 .var1 []
  have c11 := clearStack_evals M.m .var1Tmp (fun u => u.b) (fun u o => { u with b := o }) hbset hbset2 hbid
    .clr11 .emit rfl (S .var1Tmp) v S10 hb (by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1])
  let S11 := Function.update S10 .var1Tmp []
  have hemit : (flip bind (Turing.TM2.step M.m))^[1] (some ⟨some .emit, v, S11⟩) =
      some ⟨some .halt, satVerInit, (haltList M ((encodeBool v.res).map (Equiv.refl Bool).invFun)).stk⟩ := by
    rw [Function.iterate_one]; dsimp only [flip, Option.bind]
    change some (Turing.TM2.stepAux (satVerProg exact3 .emit) v S11) = _
    simp only [satVerProg, Turing.TM2.stepAux]
    congr 2; funext k; cases k <;>
      simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, M, haltList, encodeBool, Function.update, hinp, hout]
  have hhalt : (flip bind (Turing.TM2.step M.m))^[1]
      (some ⟨some .halt, satVerInit, (haltList M ((encodeBool v.res).map (Equiv.refl Bool).invFun)).stk⟩) =
      some (haltList M ((encodeBool v.res).map (Equiv.refl Bool).invFun)) := rfl
  have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
    (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
      (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
        (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ c1 c2) c3) c4)
        c5) c6) c7) c8) c9) c10) c11) hemit) hhalt
  exact ⟨_, by omega, hrun⟩

abbrev fmInl : Bool ⊕ Bool → Option Bool
  | .inl b => some b
  | .inr _ => none

abbrev fmInr : Bool ⊕ Bool → Option Bool
  | .inl _ => none
  | .inr b => some b

lemma satVer_split_evals (exact3 : Bool) :
    ∀ (xs : List (Bool ⊕ Bool)) (v : SatVerState) (S : ∀ k, List (satVerΓ k)),
      v.p = none → S .inp = xs →
      (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[xs.length + 1]
          (some ⟨some .split, v, S⟩) =
        some ⟨some .revS, v,
          Function.update
            (Function.update (Function.update S .inp []) .sRev
              ((xs.filterMap fmInl).reverse ++ S .sRev))
            .wRev ((xs.filterMap fmInr).reverse ++ S .wRev)⟩ := by
  intro xs; induction xs with
  | nil =>
      intro v S hp h0
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      dsimp only [flip, Option.bind]
      change some (Turing.TM2.stepAux (satVerProg exact3 .split) v S) = _
      simp only [satVerProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond]
      congr 2
      · cases v; simp_all
      · funext k; cases k <;> simp [Function.update]
  | cons a rest ih =>
      intro v S hp h0
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases a with
      | inl b =>
          let S' := Function.update (Function.update S .inp rest) .sRev (b :: S .sRev)
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .split, v, S⟩ =
              some ⟨some .split, v, S'⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .split) v S) = _
            simp only [satVerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            congr 2
            · cases v; simp_all
          rw [hstep, ih v S' hp rfl]; congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
      | inr b =>
          let S' := Function.update (Function.update S .inp rest) .wRev (b :: S .wRev)
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .split, v, S⟩ =
              some ⟨some .split, v, S'⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .split) v S) = _
            simp only [satVerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            congr 2
            · cases v; simp_all
          rw [hstep, ih v S' hp rfl]; congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]

lemma satVer_dec_evals (exact3 : Bool) :
    ∀ (s : List Bool) (v : SatVerState) (S : ∀ k, List (satVerΓ k)),
      v.b = none → v.t = none → S .s = s →
      ∃ (n : ℕ) (lbl : SatVerLbl) (v' : SatVerState) (S' : ∀ k, List (satVerΓ k)),
        n ≤ s.length + 1 ∧
        v'.b = none ∧ v'.t = none ∧
        v'.inVar = v.inVar ∧ v'.lastBit = v.lastBit ∧ v'.clauseSat = v.clauseSat ∧
        v'.clLen = v.clLen ∧ v'.ok = v.ok ∧
        (∀ k, k ≠ .s → k ≠ .tsRev → S' k = S k) ∧
        (S' .s).length ≤ s.length ∧
        (S' .tsRev).length ≤ (S .tsRev).length + s.length ∧
        (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .dec0, v, S⟩) =
          some ⟨some lbl, v', S'⟩ ∧
        match decodeTokens s with
        | some ts => lbl = .revTs ∧ S' .tsRev = ts.reverse ++ S .tsRev ∧ S' .s = [] ∧ v'.res = v.res
        | none => lbl = .clr1 ∧ v'.res = false := by
  intro s
  have hmain : ∀ m : ℕ, ∀ s : List Bool, s.length ≤ m →
      ∀ (v : SatVerState) (S : ∀ k, List (satVerΓ k)),
      v.b = none → v.t = none → S .s = s →
      ∃ (n : ℕ) (lbl : SatVerLbl) (v' : SatVerState) (S' : ∀ k, List (satVerΓ k)),
        n ≤ s.length + 1 ∧
        v'.b = none ∧ v'.t = none ∧
        v'.inVar = v.inVar ∧ v'.lastBit = v.lastBit ∧ v'.clauseSat = v.clauseSat ∧
        v'.clLen = v.clLen ∧ v'.ok = v.ok ∧
        (∀ k, k ≠ .s → k ≠ .tsRev → S' k = S k) ∧
        (S' .s).length ≤ s.length ∧
        (S' .tsRev).length ≤ (S .tsRev).length + s.length ∧
        (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .dec0, v, S⟩) =
          some ⟨some lbl, v', S'⟩ ∧
        match decodeTokens s with
        | some ts => lbl = .revTs ∧ S' .tsRev = ts.reverse ++ S .tsRev ∧ S' .s = [] ∧ v'.res = v.res
        | none => lbl = .clr1 ∧ v'.res = false := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro s hlen_m
      match s with
      | [] =>
          intro v S hb ht hs
          refine ⟨1, .revTs, v, S, le_rfl, hb, ht, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, by simp [hs], by simp, ?_, ?_⟩
          · rw [Function.iterate_one]; dsimp only [flip, Option.bind]
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec0) v S) = _
            simp only [satVerProg, Turing.TM2.stepAux, hs, List.head?_nil, List.tail_nil,
              Option.isSome_none, cond]
            congr 2
            · cases v; simp_all
            · funext k; cases k <;> simp [Function.update]
              exact hs
          · simp [decodeTokens, hs]
      | [b₀] =>
          intro v S hb ht hs
          let v1 : SatVerState := { v with c0 := b₀, b := none }
          let S1 := Function.update S .s []
          have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec0, v, S⟩ =
              some ⟨some .dec1, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec0) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hs, v1, S1]
          let v2 : SatVerState := { v1 with b := none, res := false }
          have h2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec1, v1, S1⟩ =
              some ⟨some .clr1, v2, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec1) v1 S1) = _
            simp [satVerProg, Turing.TM2.stepAux, S1, v2]
          have hrun := iterate_step_trans _
            (step_to_iter1 h1)
            (step_to_iter1 h2)
          exact ⟨2, .clr1, v2, S1, by simp, rfl, ht, rfl, rfl, rfl, rfl, rfl,
            fun k hk _ => by simp [S1, hk],
            by simp [S1], by simp [S1], hrun, by simp [decodeTokens, v2]⟩
      | [b₀, b₁] =>
          intro v S hb ht hs
          let v1 : SatVerState := { v with c0 := b₀, b := none }
          let S1 := Function.update S .s [b₁]
          have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec0, v, S⟩ =
              some ⟨some .dec1, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec0) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hs, v1, S1]
          let v2 : SatVerState := { v1 with c1 := b₁, b := none }
          let S2 := Function.update S1 .s []
          have h2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec1, v1, S1⟩ =
              some ⟨some .dec2, v2, S2⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec1) v1 S1) = _
            simp [satVerProg, Turing.TM2.stepAux, S1, v2, S2]
          let v3 : SatVerState := { v2 with b := none, res := false }
          have h3 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec2, v2, S2⟩ =
              some ⟨some .clr1, v3, S2⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec2) v2 S2) = _
            simp [satVerProg, Turing.TM2.stepAux, S2, v3]
          have hrun := iterate_step_trans _ (iterate_step_trans _
            (step_to_iter1 h1)
            (step_to_iter1 h2))
            (step_to_iter1 h3)
          exact ⟨3, .clr1, v3, S2, by simp, rfl, ht, rfl, rfl, rfl, rfl, rfl,
            fun k hk _ => by simp [S2, S1, hk],
            by simp [S2], by simp [S2, S1], hrun, by simp [decodeTokens, v3]⟩
      | b₀ :: b₁ :: b₂ :: rest =>
          intro v S hb ht hs
          let v1 : SatVerState := { v with c0 := b₀, b := none }
          let S1 := Function.update S .s (b₁ :: b₂ :: rest)
          have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec0, v, S⟩ =
              some ⟨some .dec1, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec0) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hs, v1, S1]
          let v2 : SatVerState := { v1 with c1 := b₁, b := none }
          let S2 := Function.update S1 .s (b₂ :: rest)
          have h2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec1, v1, S1⟩ =
              some ⟨some .dec2, v2, S2⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .dec1) v1 S1) = _
            simp [satVerProg, Turing.TM2.stepAux, S1, v2, S2]
          cases htok : CNFToken.ofBits b₀ b₁ b₂ with
          | none =>
              let v3 : SatVerState := { v2 with t := none, res := false }
              let S3 := Function.update S2 .s rest
              have h3 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec2, v2, S2⟩ =
                  some ⟨some .clr1, v3, S3⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .dec2) v2 S2) = _
                simp [satVerProg, Turing.TM2.stepAux, S2, v2, v1, htok, v3, S3]
              have hrun := iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 h1)
                (step_to_iter1 h2))
                (step_to_iter1 h3)
              exact ⟨3, .clr1, v3, S3, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                fun k hk _ => by simp [S3, S2, S1, hk],
                by simp [S3]; omega, by simp [S3, S2, S1], hrun, by simp [decodeTokens, htok, v3]⟩
          | some tok =>
              let v3 : SatVerState := { v2 with t := none }
              let S3 := Function.update (Function.update S2 .s rest) .tsRev (tok :: S .tsRev)
              have h3 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .dec2, v2, S2⟩ =
                  some ⟨some .dec0, v3, S3⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .dec2) v2 S2) = _
                simp [satVerProg, Turing.TM2.stepAux, S2, v2, v1, htok, v3, S3, S1, Function.update]
              have hS3_s : S3 .s = rest := by simp [S3]
              have hS3_ts : S3 .tsRev = tok :: S .tsRev := by simp [S3]
              rcases ih rest.length (by simp at hlen_m; omega) rest le_rfl v3 S3 rfl rfl hS3_s with
                ⟨n, lbl, v', S', hn, hb', ht', hiv', hlb', hcs', hcl', hok', hpres, hsle, htsle, hrest, hspec⟩
              have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 h1)
                (step_to_iter1 h2))
                (step_to_iter1 h3)) hrest
              refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hiv', hlb', hcs', hcl', hok',
                fun k hks hkt => (hpres k hks hkt).trans (by simp [S3, S2, S1, Function.update, hks, hkt]),
                by simp at hsle ⊢; omega,
                by rw [hS3_ts, List.length_cons] at htsle; simp; omega,
                hrun, ?_⟩
              simp only [decodeTokens, htok]
              cases hdt : decodeTokens rest with
              | none => simp [hdt] at hspec; exact hspec
              | some ts =>
                  simp [hdt] at hspec
                  rcases hspec with ⟨rfl, htr, hse, hvr⟩
                  refine ⟨rfl, ?_, hse, hvr⟩
                  rw [hS3_ts] at htr; simpa [List.reverse_cons, List.append_assoc] using htr
  exact hmain s.length s le_rfl

lemma satVer_p1_evals (exact3 : Bool) :
    ∀ (ts : List CNFToken) (w : List Bool) (v : SatVerState) (S : ∀ k, List (satVerΓ k)),
      v.b = none → v.t = none → (v.inVar = false → v.lastBit = true) → S .ts = ts → S .w = w →
      ∃ (n : ℕ) (lbl : SatVerLbl) (v' : SatVerState) (S' : ∀ k, List (satVerΓ k)),
        n ≤ ts.length + 2 ∧
        v'.b = none ∧ v'.t = none ∧ v'.ok = v.ok ∧
        (∀ k, k ≠ .ts → k ≠ .tsRev → k ≠ .w → k ≠ .wRev → S' k = S k) ∧
        (S' .ts).length ≤ ts.length ∧
        (S' .tsRev).length ≤ (S .tsRev).length + ts.length ∧
        (S' .w).length ≤ w.length ∧
        (S' .wRev).length ≤ (S .wRev).length + w.length ∧
        (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .p1, v, S⟩) =
          some ⟨some lbl, v', S'⟩ ∧
        if pass1Go exact3 v.inVar v.lastBit v.clauseSat v.clLen ts w then
          lbl = .revTs2 ∧ S' .ts = [] ∧ S' .w = [] ∧
          S' .tsRev = ts.reverse ++ S .tsRev ∧
          S' .wRev = w.reverse ++ S .wRev ∧ v'.res = v.res
        else
          lbl = .clr1 ∧ v'.res = false := by
  intro ts
  induction ts with
  | nil =>
      intro w v S hb ht _hlb hts hw
      by_cases hcond : (!v.inVar && (v.clLen == some 0)) = true
      · have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
            some ⟨some .p1CheckW, v, S⟩ := by
          change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
          simp only [satVerProg, Turing.TM2.stepAux, hts, List.head?_nil, List.tail_nil,
            Option.isSome_none, hcond, cond]
          congr 2
          · cases v; simp_all
          · funext k; cases k <;> simp [Function.update, hts]
        cases w with
        | nil =>
            have h2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1CheckW, v, S⟩ =
                some ⟨some .revTs2, v, S⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1CheckW) v S) = _
              simp only [satVerProg, Turing.TM2.stepAux, hw, List.head?_nil, List.tail_nil,
                Option.isSome_none, cond]
              congr 2
              · cases v; simp_all
              · funext k; cases k <;> simp [Function.update, hw]
            have hrun := iterate_step_trans _
              (step_to_iter1 h1)
              (step_to_iter1 h2)
            exact ⟨2, .revTs2, v, S, le_rfl, hb, ht, rfl, fun _ _ _ _ _ => rfl,
              by simp [hts], by simp, by simp [hw], by simp, hrun,
              by simp [pass1Go, hcond, hts, hw]⟩
        | cons bw wt =>
            let v' : SatVerState := { v with b := none, res := false }
            let S' := Function.update S .w wt
            have h2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1CheckW, v, S⟩ =
                some ⟨some .clr1, v', S'⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1CheckW) v S) = _
              simp [satVerProg, Turing.TM2.stepAux, hw, v', S']
            have hrun := iterate_step_trans _
              (step_to_iter1 h1)
              (step_to_iter1 h2)
            exact ⟨2, .clr1, v', S', le_rfl, rfl, ht, rfl,
              fun k _ _ hkw _ => by simp [S', hkw],
              by simp [S', hts], by simp [S'], by simp [S'], by simp [S'], hrun,
              by simp [pass1Go, v']⟩
      · have hcf : (!v.inVar && (v.clLen == some 0)) = false := by cases h' : !v.inVar && (v.clLen == some 0) <;> simp_all
        let v' : SatVerState := { v with t := none, res := false }
        have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
            some ⟨some .clr1, v', S⟩ := by
          change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
          simp only [satVerProg, Turing.TM2.stepAux, hts, List.head?_nil, List.tail_nil,
            Option.isSome_none, hcf, cond]
          congr 2; funext k; cases k <;> simp [Function.update, hts]
        have hrun := step_to_iter1 h1
        refine ⟨1, .clr1, v', S, by omega, hb, rfl, rfl, fun _ _ _ _ _ => rfl,
          by simp [hts], by simp, by simp [hw], by simp, hrun, ?_⟩
        cases w <;> simp [pass1Go, hcf, v']
  | cons tok rest ih =>
      intro w v S hb ht hlb hts hw
      cases tok with
      | bit0 =>
          let v1 : SatVerState := { v with t := none, inVar := true, lastBit := false }
          let S1 := Function.update (Function.update S .ts rest) .tsRev (.bit0 :: S .tsRev)
          have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
              some ⟨some .p1, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1, S1]
          rcases ih w v1 S1 hb rfl (by simp [v1]) rfl (by simp [S1, hw]) with
            ⟨n, lbl, v', S', hn, hb', ht', hok', hpres, htsl, htsrl, hwl, hwrl, hrest, hspec⟩
          have hrun := iterate_step_trans _
            (step_to_iter1 h1) hrest
          refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hok',
            fun k h1' h2' h3' h4' => (hpres k h1' h2' h3' h4').trans (by simp [S1, Function.update, h1', h2']),
            by simp; omega, by simp [S1] at htsrl; simp; omega,
            hwl, by simp [S1] at hwrl; exact hwrl, hrun, ?_⟩
          simpa [pass1Go, v1, S1, List.reverse_cons, List.append_assoc] using hspec
      | bit1 =>
          let v1 : SatVerState := { v with t := none, inVar := true, lastBit := true }
          let S1 := Function.update (Function.update S .ts rest) .tsRev (.bit1 :: S .tsRev)
          have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
              some ⟨some .p1, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1, S1]
          rcases ih w v1 S1 hb rfl (by simp [v1]) rfl (by simp [S1, hw]) with
            ⟨n, lbl, v', S', hn, hb', ht', hok', hpres, htsl, htsrl, hwl, hwrl, hrest, hspec⟩
          have hrun := iterate_step_trans _
            (step_to_iter1 h1) hrest
          refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hok',
            fun k h1' h2' h3' h4' => (hpres k h1' h2' h3' h4').trans (by simp [S1, Function.update, h1', h2']),
            by simp; omega, by simp [S1] at htsrl; simp; omega,
            hwl, by simp [S1] at hwrl; exact hwrl, hrun, ?_⟩
          simpa [pass1Go, v1, S1, List.reverse_cons, List.append_assoc] using hspec
      | endClause =>
          let S1 := Function.update (Function.update S .ts rest) .tsRev (.endClause :: S .tsRev)
          by_cases hcond : (!v.inVar && v.clauseSat && (!exact3 || (v.clLen == some 3))) = true
          · let v1 : SatVerState := { v with t := none, clauseSat := false, clLen := some 0 }
            have hv_iv : v.inVar = false := by cases hv : v.inVar <;> simp_all
            have hv_lb : v.lastBit = true := hlb hv_iv
            have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                some ⟨some .p1, v1, S1⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
              simp [satVerProg, Turing.TM2.stepAux, hts, hcond, v1, S1]
            rcases ih w v1 S1 hb rfl (fun _ => by simpa [v1] using hv_lb) rfl (by simp [S1, hw]) with
              ⟨n, lbl, v', S', hn, hb', ht', hok', hpres, htsl, htsrl, hwl, hwrl, hrest, hspec⟩
            have hrun := iterate_step_trans _
              (step_to_iter1 h1) hrest
            refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hok',
              fun k h1' h2' h3' h4' => (hpres k h1' h2' h3' h4').trans (by simp [S1, Function.update, h1', h2']),
              by simp; omega, by simp [S1] at htsrl; simp; omega,
              hwl, by simp [S1] at hwrl; exact hwrl, hrun, ?_⟩
            have hv_cs : v.clauseSat = true := by cases hc : v.clauseSat <;> simp_all
            have hv_e3 : (!exact3 || (v.clLen == some 3)) = true := by cases he : (!exact3 || (v.clLen == some 3)) <;> simp_all
            dsimp only [v1] at hspec
            simp only [hv_iv, hv_lb] at hspec
            simp only [pass1Go, hv_iv, hv_cs, hv_e3, Bool.not_false, Bool.true_and, ↓reduceIte]
            simpa [v1, S1, List.reverse_cons, List.append_assoc] using hspec
          · have hcf : (!v.inVar && v.clauseSat && (!exact3 || (v.clLen == some 3))) = false := by
              cases h' : !v.inVar && v.clauseSat && (!exact3 || (v.clLen == some 3)) <;> simp_all
            let v1 : SatVerState := { v with t := none, res := false }
            have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                some ⟨some .clr1, v1, S1⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
              simp [satVerProg, Turing.TM2.stepAux, hts, hcf, v1, S1]
            have hrun := step_to_iter1 h1
            exact ⟨1, .clr1, v1, S1, by omega, hb, rfl, rfl,
              fun k h1' h2' _ _ => by simp [S1, Function.update, h1', h2'],
              by simp [S1], by simp [S1], by simp [S1, hw], by simp [S1], hrun,
              by simp [pass1Go, hcf, v1]⟩
      | litPos =>
          let S1 := Function.update (Function.update S .ts rest) .tsRev (.litPos :: S .tsRev)
          by_cases hlbT : v.lastBit = true
          · cases w with
            | nil =>
                let v1 : SatVerState := { v with t := none, b := none, res := false }
                have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                    some ⟨some .clr1, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
                  simp [satVerProg, Turing.TM2.stepAux, hts, hw, hlbT, v1, S1]
                have hrun := step_to_iter1 h1
                exact ⟨1, .clr1, v1, S1, by omega, rfl, rfl, rfl,
                  fun k h1' h2' _ _ => by simp [S1, Function.update, h1', h2'],
                  by simp [S1], by simp [S1], by simp [S1, hw], by simp [S1], hrun,
                  by simp [pass1Go, v1]⟩
            | cons bw wt =>
                let v1 : SatVerState := { v with t := none, b := none, inVar := false, lastBit := true, clauseSat := v.clauseSat || bw, clLen := incCap3 v.clLen }
                let S2 := Function.update (Function.update S1 .w wt) .wRev (bw :: S .wRev)
                have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                    some ⟨some .p1, v1, S2⟩ := by
                  change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
                  simp [satVerProg, Turing.TM2.stepAux, hts, hw, hlbT, v1, S2, S1]
                rcases ih wt v1 S2 rfl rfl (by simp [v1]) rfl (by simp [S2]) with
                  ⟨n, lbl, v', S', hn, hb', ht', hok', hpres, htsl, htsrl, hwl, hwrl, hrest, hspec⟩
                have hrun := iterate_step_trans _
                  (step_to_iter1 h1) hrest
                refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hok',
                  fun k h1' h2' h3' h4' => (hpres k h1' h2' h3' h4').trans
                    (by simp [S2, S1, Function.update, h1', h2', h3', h4']),
                  by simp; omega, by simp [S2, S1] at htsrl; simp; omega,
                  by simp; omega, by simp [S2, S1] at hwrl; simp; omega, hrun, ?_⟩
                simp only [pass1Go, hlbT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                dsimp only [v1] at hspec
                by_cases hgo : pass1Go exact3 false true (v.clauseSat || bw) (incCap3 v.clLen) rest wt = true
                · simp only [hgo, ↓reduceIte] at hspec ⊢
                  rcases hspec with ⟨hl, ht', hw', htsr, hwr, hres⟩
                  exact ⟨hl, ht', hw', by simpa [S2, S1, List.reverse_cons, List.append_assoc] using htsr,
                    by simpa [S2, S1, List.reverse_cons, List.append_assoc] using hwr, hres⟩
                · simp only [hgo, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
                  exact hspec
          · have hlbF : v.lastBit = false := by cases h' : v.lastBit <;> simp_all
            let v1 : SatVerState := { v with t := none, res := false }
            have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                some ⟨some .clr1, v1, S1⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
              simp [satVerProg, Turing.TM2.stepAux, hts, hlbF, v1, S1]
            have hrun := step_to_iter1 h1
            refine ⟨1, .clr1, v1, S1, by omega, hb, rfl, rfl,
              fun k h1' h2' _ _ => by simp [S1, Function.update, h1', h2'],
              by simp [S1], by simp [S1], by simp [S1, hw], by simp [S1], hrun, ?_⟩
            cases w <;> simp [pass1Go, hlbF, v1]
      | litNeg =>
          let S1 := Function.update (Function.update S .ts rest) .tsRev (.litNeg :: S .tsRev)
          by_cases hlbT : v.lastBit = true
          · cases w with
            | nil =>
                let v1 : SatVerState := { v with t := none, b := none, res := false }
                have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                    some ⟨some .clr1, v1, S1⟩ := by
                  change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
                  simp [satVerProg, Turing.TM2.stepAux, hts, hw, hlbT, v1, S1]
                have hrun := step_to_iter1 h1
                exact ⟨1, .clr1, v1, S1, by omega, rfl, rfl, rfl,
                  fun k h1' h2' _ _ => by simp [S1, Function.update, h1', h2'],
                  by simp [S1], by simp [S1], by simp [S1, hw], by simp [S1], hrun,
                  by simp [pass1Go, v1]⟩
            | cons bw wt =>
                let v1 : SatVerState := { v with t := none, b := none, inVar := false, lastBit := true, clauseSat := v.clauseSat || !bw, clLen := incCap3 v.clLen }
                let S2 := Function.update (Function.update S1 .w wt) .wRev (bw :: S .wRev)
                have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                    some ⟨some .p1, v1, S2⟩ := by
                  change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
                  simp [satVerProg, Turing.TM2.stepAux, hts, hw, hlbT, v1, S2, S1]
                rcases ih wt v1 S2 rfl rfl (by simp [v1]) rfl (by simp [S2]) with
                  ⟨n, lbl, v', S', hn, hb', ht', hok', hpres, htsl, htsrl, hwl, hwrl, hrest, hspec⟩
                have hrun := iterate_step_trans _
                  (step_to_iter1 h1) hrest
                refine ⟨_, lbl, v', S', by simp; omega, hb', ht', hok',
                  fun k h1' h2' h3' h4' => (hpres k h1' h2' h3' h4').trans
                    (by simp [S2, S1, Function.update, h1', h2', h3', h4']),
                  by simp; omega, by simp [S2, S1] at htsrl; simp; omega,
                  by simp; omega, by simp [S2, S1] at hwrl; simp; omega, hrun, ?_⟩
                simp only [pass1Go, hlbT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                dsimp only [v1] at hspec
                by_cases hgo : pass1Go exact3 false true (v.clauseSat || !bw) (incCap3 v.clLen) rest wt = true
                · simp only [hgo, ↓reduceIte] at hspec ⊢
                  rcases hspec with ⟨hl, ht', hw', htsr, hwr, hres⟩
                  exact ⟨hl, ht', hw', by simpa [S2, S1, List.reverse_cons, List.append_assoc] using htsr,
                    by simpa [S2, S1, List.reverse_cons, List.append_assoc] using hwr, hres⟩
                · simp only [hgo, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
                  exact hspec
          · have hlbF : v.lastBit = false := by cases h' : v.lastBit <;> simp_all
            let v1 : SatVerState := { v with t := none, res := false }
            have h1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p1, v, S⟩ =
                some ⟨some .clr1, v1, S1⟩ := by
              change some (Turing.TM2.stepAux (satVerProg exact3 .p1) v S) = _
              simp [satVerProg, Turing.TM2.stepAux, hts, hlbF, v1, S1]
            have hrun := step_to_iter1 h1
            refine ⟨1, .clr1, v1, S1, by omega, hb, rfl, rfl,
              fun k h1' h2' _ _ => by simp [S1, Function.update, h1', h2'],
              by simp [S1], by simp [S1], by simp [S1, hw], by simp [S1], hrun, ?_⟩
            cases w <;> simp [pass1Go, hlbF, v1]

/-- Token stream has no dangling variable bits before `.endClause` or end of stream. -/
def noDanglingBits (inVar : Bool) : List CNFToken → Bool
  | [] => !inVar
  | .bit0 :: rest => noDanglingBits true rest
  | .bit1 :: rest => noDanglingBits true rest
  | .litPos :: rest => noDanglingBits false rest
  | .litNeg :: rest => noDanglingBits false rest
  | .endClause :: rest => !inVar && noDanglingBits false rest

lemma noDanglingBits_of_decodeCNFGo :
    ∀ (ts : List CNFToken) (rb : List Bool) (rc : Clause) (rf : CNF) (φ : CNF),
      decodeCNFGo rb rc rf ts = some φ → noDanglingBits (!rb.isEmpty) ts = true := by
  intro ts; induction ts with
  | nil =>
      intro rb rc rf φ h
      simp only [decodeCNFGo] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true] at hc
      simp [noDanglingBits, hc.1]
  | cons tok rest ih =>
      intro rb rc rf φ h
      cases tok with
      | bit0 => simpa [noDanglingBits] using ih (false :: rb) rc rf φ (by simpa [decodeCNFGo] using h)
      | bit1 => simpa [noDanglingBits] using ih (true :: rb) rc rf φ (by simpa [decodeCNFGo] using h)
      | litPos =>
          simp only [decodeCNFGo] at h; split_ifs at h
          simpa [noDanglingBits] using ih [] _ rf φ h
      | litNeg =>
          simp only [decodeCNFGo] at h; split_ifs at h
          simpa [noDanglingBits] using ih [] _ rf φ h
      | endClause =>
          simp only [decodeCNFGo] at h; split_ifs at h with hc
          simp only [noDanglingBits, hc]
          simpa using ih [] [] _ φ h

lemma satVer_p2Inner_evals (exact3 : Bool) (v1 : List Bool) :
    ∀ (ts : List CNFToken) (w : List Bool) (pref : List Bool) (v : SatVerState)
      (S : ∀ k, List (satVerΓ k)),
      v.b = none → v.t = none →
      S .ts = ts → S .w = w →
      S .var1 = v1.drop pref.length →
      S .var1Tmp = (v1.take pref.length).reverse →
      v.eqFlag = (pref == v1.take pref.length) →
      noDanglingBits (!pref.isEmpty) ts = true →
      (tokLitsGo pref.reverse ts).length = w.length →
      ∃ (n : ℕ) (c0' : Bool),
        n ≤ ts.length * (v1.length + 4) + 1 ∧
        (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .p2Inner, v, S⟩) =
          some ⟨some .p2RevTmpTs,
            { v with eqFlag := true, c0 := c0', ok := v.ok && checkOneVar v1 v.b1 (tokLitsGo pref.reverse ts) w },
            Function.update (Function.update
              (Function.update (Function.update
                (Function.update (Function.update S .ts []) .w [])
                .tmpTs (ts.reverse ++ S .tmpTs))
              .tmpW (w.reverse ++ S .tmpW))
            .var1 v1) .var1Tmp []⟩ := by
  intro ts
  induction ts with
  | nil =>
      intro w pref v S hb ht hts hw hvar hvt hef hnd hlen
      cases w with
      | cons _ _ => simp [tokLitsGo] at hlen
      | nil =>
          have hpref : pref = [] := by
            cases pref <;> simp_all [noDanglingBits]
          subst hpref
          refine ⟨1, v.c0, by simp, ?_⟩
          rw [Function.iterate_one]; dsimp only [flip, Option.bind]
          change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
          simp only [satVerProg, Turing.TM2.stepAux, hts, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond]
          congr 2
          · cases v; simp_all [tokLitsGo, checkOneVar]
          · have hvt' : S .var1Tmp = [] := by simpa using hvt
            have hvar' : S .var1 = v1 := by simpa using hvar
            funext k; cases k <;> simp [Function.update, hw, hvt', hvar']
  | cons tok rest ih =>
      intro w pref v S hb ht hts hw hvar hvt hef hnd hlen
      cases tok with
      | bit0 =>
          let v1' : SatVerState := { v with t := none, c0 := false }
          let S1 := Function.update (Function.update S .ts rest) .tmpTs (.bit0 :: S .tmpTs)
          have hstep1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Inner, v, S⟩ =
              some ⟨some .p2CmpBit, v1', S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1', S1]
          let pref' := pref ++ [false]
          have hnd' : noDanglingBits (!pref'.isEmpty) rest = true := by
            cases pref <;> simpa [noDanglingBits, pref'] using hnd
          have hlen' : (tokLitsGo pref'.reverse rest).length = w.length := by
            simpa [tokLitsGo, pref', List.reverse_append] using hlen
          have htok_eq : tokLitsGo pref'.reverse rest = tokLitsGo pref.reverse (.bit0 :: rest) := by
            simp [tokLitsGo, pref', List.reverse_append]
          cases hdrop : v1.drop pref.length with
          | cons a tl =>
              have hlt : pref.length < v1.length := by
                have := congrArg List.length hdrop; simp at this; omega
              have htake_eq : v1.take pref'.length = v1.take pref.length ++ [a] := by
                have ha_eq : v1[pref.length]'hlt = a := by
                  have h := List.drop_eq_getElem_cons hlt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
                simp only [pref', List.length_append, List.length_singleton, List.take_add_one,
                  List.getElem?_eq_getElem hlt, Option.toList_some, ha_eq]
              have hdrop_eq : v1.drop pref'.length = tl := by
                simp only [pref', List.length_append, List.length_singleton]
                rw [← List.drop_drop, hdrop]; rfl
              let v2 : SatVerState := { v1' with eqFlag := v.eqFlag && (a == false), b := none }
              let S2 := Function.update (Function.update S1 .var1 tl) .var1Tmp (a :: S .var1Tmp)
              have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpBit, v1', S1⟩ =
                  some ⟨some .p2Inner, v2, S2⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpBit) v1' S1) = _
                have hvar0 : S .var1 = a :: tl := by rw [hvar, hdrop]
                simp [satVerProg, Turing.TM2.stepAux, hvar0, v2, v1', S2, S1, Function.update]
              have hef' : v2.eqFlag = (pref' == v1.take pref'.length) := by
                dsimp only [v2]; rw [hef, htake_eq]
                simp only [pref']
                cases hpe : (pref == v1.take pref.length) with
                | false =>
                    have hne : pref ≠ v1.take pref.length := by simpa using hpe
                    have hne' : pref ++ [false] ≠ v1.take pref.length ++ [a] := by
                      intro heq
                      exact hne (List.append_inj heq (by rw [List.length_take]; omega)).1
                    exact (beq_false_of_ne hne').symm
                | true =>
                    have heq : pref = v1.take pref.length := by simpa using hpe
                    rw [heq]; cases a <;> simp
              rcases ih w pref' v2 S2 rfl rfl rfl (by simp [S2, S1, hw])
                (by simp [S2, hdrop_eq])
                (by simp [S2, S1, hvt, htake_eq, List.reverse_append])
                hef' hnd' hlen' with ⟨n, c0', hn, hrun⟩
              have hall := iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 hstep1)
                (step_to_iter1 hstep2)) hrun
              refine ⟨1 + 1 + n, c0', by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              rw [hall]; congr 2
              · dsimp only [v2, v1']; rw [htok_eq, ← hb, ← ht]
              · funext k; cases k <;> simp [S2, S1, Function.update, List.reverse_cons, List.append_assoc]
          | nil =>
              have hge : v1.length ≤ pref.length := by
                have := congrArg List.length hdrop; simp at this; omega
              let v2 : SatVerState := { v1' with eqFlag := false, b := none }
              have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpBit, v1', S1⟩ =
                  some ⟨some .p2Inner, v2, S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpBit) v1' S1) = _
                have hvar1 : S1 .var1 = [] := by simp [S1, hvar, hdrop]
                simp [satVerProg, Turing.TM2.stepAux, hvar1, v2, v1']
              have htk1 : v1.take pref.length = v1 := List.take_of_length_le hge
              have htk2 : v1.take pref'.length = v1 := List.take_of_length_le (by simp [pref']; omega)
              have hef' : v2.eqFlag = (pref' == v1.take pref'.length) := by
                rw [htk2]; simp only [v2, pref']
                have : pref ++ [false] ≠ v1 := by
                  intro h; have := congrArg List.length h; simp at this; omega
                simp [this]
              rcases ih w pref' v2 S1 rfl rfl rfl (by simp [S1, hw])
                (by simp [S1, hvar, hdrop, List.drop_eq_nil_of_le (show v1.length ≤ pref'.length by simp [pref']; omega)])
                (by simp [S1, hvt, htk1, htk2])
                hef' hnd' hlen' with ⟨n, c0', hn, hrun⟩
              have hall := iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 hstep1)
                (step_to_iter1 hstep2)) hrun
              refine ⟨1 + 1 + n, c0', by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              rw [hall]; congr 2
              · dsimp only [v2, v1']; rw [htok_eq, ← hb, ← ht]
              · funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      | bit1 =>
          let v1' : SatVerState := { v with t := none, c0 := true }
          let S1 := Function.update (Function.update S .ts rest) .tmpTs (.bit1 :: S .tmpTs)
          have hstep1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Inner, v, S⟩ =
              some ⟨some .p2CmpBit, v1', S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1', S1]
          let pref' := pref ++ [true]
          have hnd' : noDanglingBits (!pref'.isEmpty) rest = true := by
            cases pref <;> simpa [noDanglingBits, pref'] using hnd
          have hlen' : (tokLitsGo pref'.reverse rest).length = w.length := by
            simpa [tokLitsGo, pref', List.reverse_append] using hlen
          have htok_eq : tokLitsGo pref'.reverse rest = tokLitsGo pref.reverse (.bit1 :: rest) := by
            simp [tokLitsGo, pref', List.reverse_append]
          cases hdrop : v1.drop pref.length with
          | cons a tl =>
              have hlt : pref.length < v1.length := by
                have := congrArg List.length hdrop; simp at this; omega
              have htake_eq : v1.take pref'.length = v1.take pref.length ++ [a] := by
                have ha_eq : v1[pref.length]'hlt = a := by
                  have h := List.drop_eq_getElem_cons hlt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
                simp only [pref', List.length_append, List.length_singleton, List.take_add_one,
                  List.getElem?_eq_getElem hlt, Option.toList_some, ha_eq]
              have hdrop_eq : v1.drop pref'.length = tl := by
                simp only [pref', List.length_append, List.length_singleton]
                rw [← List.drop_drop, hdrop]; rfl
              let v2 : SatVerState := { v1' with eqFlag := v.eqFlag && (a == true), b := none }
              let S2 := Function.update (Function.update S1 .var1 tl) .var1Tmp (a :: S .var1Tmp)
              have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpBit, v1', S1⟩ =
                  some ⟨some .p2Inner, v2, S2⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpBit) v1' S1) = _
                have hvar0 : S .var1 = a :: tl := by rw [hvar, hdrop]
                simp [satVerProg, Turing.TM2.stepAux, hvar0, v2, v1', S2, S1, Function.update]
              have hef' : v2.eqFlag = (pref' == v1.take pref'.length) := by
                dsimp only [v2]; rw [hef, htake_eq]
                simp only [pref']
                cases hpe : (pref == v1.take pref.length) with
                | false =>
                    have hne : pref ≠ v1.take pref.length := by simpa using hpe
                    have hne' : pref ++ [true] ≠ v1.take pref.length ++ [a] := by
                      intro heq
                      exact hne (List.append_inj heq (by rw [List.length_take]; omega)).1
                    exact (beq_false_of_ne hne').symm
                | true =>
                    have heq : pref = v1.take pref.length := by simpa using hpe
                    rw [heq]; cases a <;> simp
              rcases ih w pref' v2 S2 rfl rfl rfl (by simp [S2, S1, hw])
                (by simp [S2, hdrop_eq])
                (by simp [S2, S1, hvt, htake_eq, List.reverse_append])
                hef' hnd' hlen' with ⟨n, c0', hn, hrun⟩
              have hall := iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 hstep1)
                (step_to_iter1 hstep2)) hrun
              refine ⟨1 + 1 + n, c0', by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              rw [hall]; congr 2
              · dsimp only [v2, v1']; rw [htok_eq, ← hb, ← ht]
              · funext k; cases k <;> simp [S2, S1, Function.update, List.reverse_cons, List.append_assoc]
          | nil =>
              have hge : v1.length ≤ pref.length := by
                have := congrArg List.length hdrop; simp at this; omega
              let v2 : SatVerState := { v1' with eqFlag := false, b := none }
              have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpBit, v1', S1⟩ =
                  some ⟨some .p2Inner, v2, S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpBit) v1' S1) = _
                have hvar1 : S1 .var1 = [] := by simp [S1, hvar, hdrop]
                simp [satVerProg, Turing.TM2.stepAux, hvar1, v2, v1']
              have htk1 : v1.take pref.length = v1 := List.take_of_length_le hge
              have htk2 : v1.take pref'.length = v1 := List.take_of_length_le (by simp [pref']; omega)
              have hef' : v2.eqFlag = (pref' == v1.take pref'.length) := by
                rw [htk2]; simp only [v2, pref']
                have : pref ++ [true] ≠ v1 := by
                  intro h; have := congrArg List.length h; simp at this; omega
                simp [this]
              rcases ih w pref' v2 S1 rfl rfl rfl (by simp [S1, hw])
                (by simp [S1, hvar, hdrop, List.drop_eq_nil_of_le (show v1.length ≤ pref'.length by simp [pref']; omega)])
                (by simp [S1, hvt, htk1, htk2])
                hef' hnd' hlen' with ⟨n, c0', hn, hrun⟩
              have hall := iterate_step_trans _ (iterate_step_trans _
                (step_to_iter1 hstep1)
                (step_to_iter1 hstep2)) hrun
              refine ⟨1 + 1 + n, c0', by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
              rw [hall]; congr 2
              · dsimp only [v2, v1']; rw [htok_eq, ← hb, ← ht]
              · funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      | endClause =>
          simp only [noDanglingBits, Bool.and_eq_true, Bool.not_eq_true'] at hnd
          have hpref : pref = [] := by cases pref <;> simp_all
          subst hpref
          let v1' : SatVerState := { v with t := none }
          let S1 := Function.update (Function.update S .ts rest) .tmpTs (.endClause :: S .tmpTs)
          have hstep1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Inner, v, S⟩ =
              some ⟨some .p2Inner, v1', S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1', S1]
          rcases ih w [] v1' S1 hb rfl rfl (by simp [S1, hw]) (by simp [S1, hvar])
            (by simp [S1, hvt]) (by simpa [v1'] using hef) hnd.2 (by simpa [tokLitsGo] using hlen)
            with ⟨n, c0', hn, hrun⟩
          have hall := iterate_step_trans _
            (step_to_iter1 hstep1) hrun
          refine ⟨1 + n, c0', by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
          rw [hall]; congr 2
          · dsimp only [v1']; simp [tokLitsGo, ← ht]
          · funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      | litPos =>
          cases w with
          | nil => simp [tokLitsGo] at hlen
          | cons bw wt =>
              let v1' : SatVerState := { v with t := none }
              let S1 := Function.update (Function.update S .ts rest) .tmpTs (.litPos :: S .tmpTs)
              have hstep1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Inner, v, S⟩ =
                  some ⟨some .p2CmpEnd, v1', S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
                simp [satVerProg, Turing.TM2.stepAux, hts, v1', S1]
              have hnd' : noDanglingBits false rest = true := by simpa [noDanglingBits] using hnd
              have hlen' : (tokLitsGo [] rest).length = wt.length := by
                simp [tokLitsGo] at hlen; exact hlen
              cases hdrop : v1.drop pref.length with
              | cons a tl =>
                  have hlt : pref.length < v1.length := by
                    have := congrArg List.length hdrop; simp at this; omega
                  have htake_eq : v1.take (pref.length + 1) = v1.take pref.length ++ [a] := by
                    have ha_eq : v1[pref.length]'hlt = a := by
                      have h := List.drop_eq_getElem_cons hlt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
                    simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, ha_eq]
                  have hne_var : v1 ≠ pref := by intro h; subst h; omega
                  let v2 : SatVerState := { v1' with b := none, eqFlag := true }
                  let S2 := Function.update (Function.update
                    (Function.update (Function.update S1 .var1 tl) .var1Tmp (a :: S .var1Tmp))
                    .w wt) .tmpW (bw :: S .tmpW)
                  have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpEnd, v1', S1⟩ =
                      some ⟨some .p2RestoreVar, v2, S2⟩ := by
                    change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpEnd) v1' S1) = _
                    have hvar0 : S .var1 = a :: tl := by rw [hvar, hdrop]
                    simp [satVerProg, Turing.TM2.stepAux, hvar0, hw, v2, v1', S2, S1, Function.update]
                  have hrev := revTransfer_evals (satVerFinTM2 exact3).m .var1Tmp .var1 (by intro h; cases h)
                    id false (fun u => u.b) (fun u o => { u with b := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                    .p2RestoreVar .p2Inner rfl (a :: S .var1Tmp) v2 S2 rfl (by simp [S2])
                  have hS2_rest : ((a :: S .var1Tmp).map id).reverse ++ S2 .var1 = v1 := by
                    have h1 : (a :: S .var1Tmp).reverse = v1.take (pref.length + 1) := by
                      simp [hvt, htake_eq]
                    have h2 : S2 .var1 = v1.drop (pref.length + 1) := by
                      simp only [S2, Function.update, List.drop_add_one_eq_tail_drop]
                      simp [hdrop]
                    simp [h1, h2, List.take_append_drop]
                  rw [List.length_cons, hS2_rest] at hrev
                  have hvt_len : (S .var1Tmp).length ≤ v1.length := by
                    rw [hvt, List.length_reverse, List.length_take]; omega
                  let S3 := Function.update (Function.update S2 .var1Tmp []) .var1 v1
                  rcases ih wt [] v2 S3 rfl rfl (by simp [S3, S2, S1]) (by simp [S3, S2])
                    (by simp [S3]) (by simp [S3]) rfl hnd' hlen' with ⟨n, c0', hn, hrun⟩
                  have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                    (step_to_iter1 hstep1)
                    (step_to_iter1 hstep2))
                    (show (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[(S .var1Tmp).length + 1 + 1] _ =
                      some ⟨some .p2Inner, v2, S3⟩ by exact hrev)) hrun
                  have hlen_lt : (S .var1Tmp).length + 1 ≤ v1.length := by
                    rw [hvt, List.length_reverse, List.length_take]; omega
                  refine ⟨1 + 1 + ((S .var1Tmp).length + 1 + 1) + n, c0',
                    by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
                  rw [hall]; congr 2
                  · dsimp only [v2, v1']; simp [tokLitsGo, checkOneVar, hne_var, ← hb, ← ht]
                  · funext k; cases k <;> simp [S3, S2, S1, Function.update, List.reverse_cons, List.append_assoc]
              | nil =>
                  have hge : v1.length ≤ pref.length := by
                    have := congrArg List.length hdrop; simp at this; omega
                  have htk : v1.take pref.length = v1 := List.take_of_length_le hge
                  have hef_eq : v.eqFlag = (v1 == pref) := by
                    rw [hef, htk, Bool.eq_iff_iff]
                    simp only [beq_iff_eq]
                    exact ⟨Eq.symm, Eq.symm⟩
                  let v2 : SatVerState := { v1' with ok := v.ok && (!v.eqFlag || (v.b1 == bw)), b := none, eqFlag := true }
                  let S2 := Function.update (Function.update S1 .w wt) .tmpW (bw :: S .tmpW)
                  have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpEnd, v1', S1⟩ =
                      some ⟨some .p2RestoreVar, v2, S2⟩ := by
                    change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpEnd) v1' S1) = _
                    have hvar0 : S .var1 = [] := by rw [hvar, hdrop]
                    simp [satVerProg, Turing.TM2.stepAux, hvar0, hw, v2, v1', S2, S1]
                    funext k; cases k <;> simp [Function.update, hvar0]
                  have hrev := revTransfer_evals (satVerFinTM2 exact3).m .var1Tmp .var1 (by intro h; cases h)
                    id false (fun u => u.b) (fun u o => { u with b := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                    .p2RestoreVar .p2Inner rfl (v1.reverse) v2 S2 rfl (by simp [S2, S1, hvt, htk])
                  have hS2_v1 : S2 .var1 = [] := by simp [S2, S1, hvar, hdrop]
                  rw [hS2_v1, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrev
                  let S3 := Function.update (Function.update S2 .var1Tmp []) .var1 v1
                  rcases ih wt [] v2 S3 rfl rfl (by simp [S3, S2, S1]) (by simp [S3, S2])
                    (by simp [S3]) (by simp [S3]) rfl hnd' hlen' with ⟨n, c0', hn, hrun⟩
                  have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                    (step_to_iter1 hstep1)
                    (step_to_iter1 hstep2))
                    hrev) hrun
                  refine ⟨1 + 1 + (v1.length + 1) + n, c0',
                    by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
                  rw [hall]; congr 2
                  · dsimp only [v2, v1']
                    simp only [tokLitsGo, List.reverse_reverse, checkOneVar, Bool.and_assoc, hef_eq, ← hb, ← ht]
                    cases (v1 == pref) <;> simp
                  · funext k; cases k <;> simp [S3, S2, S1, Function.update, List.reverse_cons, List.append_assoc]
      | litNeg =>
          cases w with
          | nil => simp [tokLitsGo] at hlen
          | cons bw wt =>
              let v1' : SatVerState := { v with t := none }
              let S1 := Function.update (Function.update S .ts rest) .tmpTs (.litNeg :: S .tmpTs)
              have hstep1 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Inner, v, S⟩ =
                  some ⟨some .p2CmpEnd, v1', S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2Inner) v S) = _
                simp [satVerProg, Turing.TM2.stepAux, hts, v1', S1]
              have hnd' : noDanglingBits false rest = true := by simpa [noDanglingBits] using hnd
              have hlen' : (tokLitsGo [] rest).length = wt.length := by
                simp [tokLitsGo] at hlen; exact hlen
              cases hdrop : v1.drop pref.length with
              | cons a tl =>
                  have hlt : pref.length < v1.length := by
                    have := congrArg List.length hdrop; simp at this; omega
                  have htake_eq : v1.take (pref.length + 1) = v1.take pref.length ++ [a] := by
                    have ha_eq : v1[pref.length]'hlt = a := by
                      have h := List.drop_eq_getElem_cons hlt; rw [hdrop] at h; exact (List.cons.inj h).1.symm
                    simp only [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, ha_eq]
                  have hne_var : v1 ≠ pref := by intro h; subst h; omega
                  let v2 : SatVerState := { v1' with b := none, eqFlag := true }
                  let S2 := Function.update (Function.update
                    (Function.update (Function.update S1 .var1 tl) .var1Tmp (a :: S .var1Tmp))
                    .w wt) .tmpW (bw :: S .tmpW)
                  have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpEnd, v1', S1⟩ =
                      some ⟨some .p2RestoreVar, v2, S2⟩ := by
                    change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpEnd) v1' S1) = _
                    have hvar0 : S .var1 = a :: tl := by rw [hvar, hdrop]
                    simp [satVerProg, Turing.TM2.stepAux, hvar0, hw, v2, v1', S2, S1, Function.update]
                  have hrev := revTransfer_evals (satVerFinTM2 exact3).m .var1Tmp .var1 (by intro h; cases h)
                    id false (fun u => u.b) (fun u o => { u with b := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                    .p2RestoreVar .p2Inner rfl (a :: S .var1Tmp) v2 S2 rfl (by simp [S2])
                  have hS2_rest : ((a :: S .var1Tmp).map id).reverse ++ S2 .var1 = v1 := by
                    have h1 : (a :: S .var1Tmp).reverse = v1.take (pref.length + 1) := by
                      simp [hvt, htake_eq]
                    have h2 : S2 .var1 = v1.drop (pref.length + 1) := by
                      simp only [S2, Function.update, List.drop_add_one_eq_tail_drop]
                      simp [hdrop]
                    simp [h1, h2, List.take_append_drop]
                  rw [List.length_cons, hS2_rest] at hrev
                  let S3 := Function.update (Function.update S2 .var1Tmp []) .var1 v1
                  rcases ih wt [] v2 S3 rfl rfl (by simp [S3, S2, S1]) (by simp [S3, S2])
                    (by simp [S3]) (by simp [S3]) rfl hnd' hlen' with ⟨n, c0', hn, hrun⟩
                  have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                    (step_to_iter1 hstep1)
                    (step_to_iter1 hstep2))
                    (show (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[(S .var1Tmp).length + 1 + 1] _ =
                      some ⟨some .p2Inner, v2, S3⟩ by exact hrev)) hrun
                  have hlen_lt : (S .var1Tmp).length + 1 ≤ v1.length := by
                    rw [hvt, List.length_reverse, List.length_take]; omega
                  refine ⟨1 + 1 + ((S .var1Tmp).length + 1 + 1) + n, c0',
                    by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
                  rw [hall]; congr 2
                  · dsimp only [v2, v1']; simp [tokLitsGo, checkOneVar, hne_var, ← hb, ← ht]
                  · funext k; cases k <;> simp [S3, S2, S1, Function.update, List.reverse_cons, List.append_assoc]
              | nil =>
                  have hge : v1.length ≤ pref.length := by
                    have := congrArg List.length hdrop; simp at this; omega
                  have htk : v1.take pref.length = v1 := List.take_of_length_le hge
                  have hef_eq : v.eqFlag = (v1 == pref) := by
                    rw [hef, htk, Bool.eq_iff_iff]
                    simp only [beq_iff_eq]
                    exact ⟨Eq.symm, Eq.symm⟩
                  let v2 : SatVerState := { v1' with ok := v.ok && (!v.eqFlag || (v.b1 == bw)), b := none, eqFlag := true }
                  let S2 := Function.update (Function.update S1 .w wt) .tmpW (bw :: S .tmpW)
                  have hstep2 : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2CmpEnd, v1', S1⟩ =
                      some ⟨some .p2RestoreVar, v2, S2⟩ := by
                    change some (Turing.TM2.stepAux (satVerProg exact3 .p2CmpEnd) v1' S1) = _
                    have hvar0 : S .var1 = [] := by rw [hvar, hdrop]
                    simp [satVerProg, Turing.TM2.stepAux, hvar0, hw, v2, v1', S2, S1]
                    funext k; cases k <;> simp [Function.update, hvar0]
                  have hrev := revTransfer_evals (satVerFinTM2 exact3).m .var1Tmp .var1 (by intro h; cases h)
                    id false (fun u => u.b) (fun u o => { u with b := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                    .p2RestoreVar .p2Inner rfl (v1.reverse) v2 S2 rfl (by simp [S2, S1, hvt, htk])
                  have hS2_v1 : S2 .var1 = [] := by simp [S2, S1, hvar, hdrop]
                  rw [hS2_v1, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrev
                  let S3 := Function.update (Function.update S2 .var1Tmp []) .var1 v1
                  rcases ih wt [] v2 S3 rfl rfl (by simp [S3, S2, S1]) (by simp [S3, S2])
                    (by simp [S3]) (by simp [S3]) rfl hnd' hlen' with ⟨n, c0', hn, hrun⟩
                  have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                    (step_to_iter1 hstep1)
                    (step_to_iter1 hstep2))
                    hrev) hrun
                  refine ⟨1 + 1 + (v1.length + 1) + n, c0',
                    by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_⟩
                  rw [hall]; congr 2
                  · dsimp only [v2, v1']
                    simp only [tokLitsGo, List.reverse_reverse, checkOneVar, Bool.and_assoc, hef_eq, ← hb, ← ht]
                    cases (v1 == pref) <;> simp
                  · funext k; cases k <;> simp [S3, S2, S1, Function.update, List.reverse_cons, List.append_assoc]

lemma satVer_p2Outer_evals (exact3 : Bool) :
    ∀ (ts : List CNFToken) (w : List Bool) (pref : List Bool) (v : SatVerState)
      (S : ∀ k, List (satVerΓ k)),
      v.b = none → v.t = none →
      S .ts = ts → S .w = w → S .var1Rev = pref.reverse →
      S .var1 = [] → S .var1Tmp = [] → S .tmpTs = [] → S .tmpW = [] →
      noDanglingBits (!pref.isEmpty) ts = true →
      (tokLitsGo pref.reverse ts).length = w.length →
      ∃ (n : ℕ) (v' : SatVerState) (S' : ∀ k, List (satVerΓ k)),
        n ≤ (ts.length + pref.length) * (ts.length + pref.length + 1) * (ts.length + pref.length + 10) + ts.length + 10 ∧
        v'.b = none ∧ v'.t = none ∧
        v'.res = (v.ok && pairConsistent (tokLitsGo pref.reverse ts) w) ∧
        S' .inp = S .inp ∧ S' .out = S .out ∧
        S' .sRev = S .sRev ∧ S' .s = S .s ∧ S' .wRev = S .wRev ∧ S' .tsRev = S .tsRev ∧
        S' .ts = [] ∧ S' .w = [] ∧ S' .tmpTs = [] ∧ S' .tmpW = [] ∧
        S' .var1Rev = [] ∧ S' .var1 = [] ∧ S' .var1Tmp = [] ∧
        (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n] (some ⟨some .p2Outer, v, S⟩) =
          some ⟨some .clr1, v', S'⟩ := by
  intro ts
  induction ts with
  | nil =>
      intro w pref v S hb ht hts hw hvr hv1 hvt htt htw hnd hlen
      cases w with
      | cons _ _ => simp [tokLitsGo] at hlen
      | nil =>
          have hpref : pref = [] := by cases pref <;> simp_all [noDanglingBits]
          subst hpref
          let v' : SatVerState := { v with t := none, res := v.ok }
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
              some ⟨some .clr1, v', S⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v']
          exact ⟨1, v', S, by omega, hb, rfl, by simp [v', tokLitsGo, pairConsistent],
            rfl, rfl, rfl, rfl, rfl, rfl, hts, hw, htt, htw, hvr, hv1, hvt,
            step_to_iter1 hstep⟩
  | cons tok rest ih =>
      intro w pref v S hb ht hts hw hvr hv1 hvt htt htw hnd hlen
      cases tok with
      | bit0 =>
          let v1 : SatVerState := { v with t := none }
          let S1 := Function.update (Function.update S .ts rest) .var1Rev (false :: S .var1Rev)
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
              some ⟨some .p2Outer, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1, S1]
          let pref' := pref ++ [false]
          have hlen_eq : rest.length + pref'.length = (CNFToken.bit0 :: rest).length + pref.length := by
            simp [pref']; omega
          rcases ih w pref' v1 S1 hb rfl rfl (by simp [S1, hw])
            (by simp [S1, hvr, pref', List.reverse_append])
            (by simp [S1, hv1]) (by simp [S1, hvt]) (by simp [S1, htt]) (by simp [S1, htw])
            (by cases pref <;> simpa [noDanglingBits, pref'] using hnd)
            (by simpa [tokLitsGo, pref', List.reverse_append] using hlen)
            with ⟨n, v', S', hn, hb', ht', hres, hrest⟩
          have hall := iterate_step_trans _
            (step_to_iter1 hstep) hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hlen_eq] at hn
          refine ⟨n + 1, v', S', ?_, hb', ht', by simpa [v1, tokLitsGo, pref', List.reverse_append] using hres,
            by simpa [S1] using hrest.1, by simpa [S1] using hrest.2.1,
            by simpa [S1] using hrest.2.2.1, by simpa [S1] using hrest.2.2.2.1,
            by simpa [S1] using hrest.2.2.2.2.1, by simpa [S1] using hrest.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [Nat.add_comm n 1]; exact hall⟩
          clear hstep hrest hb' ht' hres
          simp only [List.length_cons] at hn ⊢
          omega
      | bit1 =>
          let v1 : SatVerState := { v with t := none }
          let S1 := Function.update (Function.update S .ts rest) .var1Rev (true :: S .var1Rev)
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
              some ⟨some .p2Outer, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1, S1]
          let pref' := pref ++ [true]
          have hlen_eq : rest.length + pref'.length = (CNFToken.bit1 :: rest).length + pref.length := by
            simp [pref']; omega
          rcases ih w pref' v1 S1 hb rfl rfl (by simp [S1, hw])
            (by simp [S1, hvr, pref', List.reverse_append])
            (by simp [S1, hv1]) (by simp [S1, hvt]) (by simp [S1, htt]) (by simp [S1, htw])
            (by cases pref <;> simpa [noDanglingBits, pref'] using hnd)
            (by simpa [tokLitsGo, pref', List.reverse_append] using hlen)
            with ⟨n, v', S', hn, hb', ht', hres, hrest⟩
          have hall := iterate_step_trans _
            (step_to_iter1 hstep) hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hlen_eq] at hn
          refine ⟨n + 1, v', S', ?_, hb', ht', by simpa [v1, tokLitsGo, pref', List.reverse_append] using hres,
            by simpa [S1] using hrest.1, by simpa [S1] using hrest.2.1,
            by simpa [S1] using hrest.2.2.1, by simpa [S1] using hrest.2.2.2.1,
            by simpa [S1] using hrest.2.2.2.2.1, by simpa [S1] using hrest.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [Nat.add_comm n 1]; exact hall⟩
          clear hstep hrest hb' ht' hres
          simp only [List.length_cons] at hn ⊢
          omega
      | endClause =>
          simp only [noDanglingBits, Bool.and_eq_true, Bool.not_eq_true'] at hnd
          have hpref : pref = [] := by cases pref <;> simp_all
          subst hpref
          let v1 : SatVerState := { v with t := none }
          let S1 := Function.update S .ts rest
          have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
              some ⟨some .p2Outer, v1, S1⟩ := by
            change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
            simp [satVerProg, Turing.TM2.stepAux, hts, v1, S1]
          rcases ih w [] v1 S1 hb rfl rfl (by simp [S1, hw]) (by simp [S1, hvr])
            (by simp [S1, hv1]) (by simp [S1, hvt]) (by simp [S1, htt]) (by simp [S1, htw])
            hnd.2 (by simpa [tokLitsGo] using hlen)
            with ⟨n, v', S', hn, hb', ht', hres, hrest⟩
          have hall := iterate_step_trans _
            (step_to_iter1 hstep) hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
          refine ⟨n + 1, v', S', ?_, hb', ht', by simpa [v1, tokLitsGo] using hres,
            by simpa [S1] using hrest.1, by simpa [S1] using hrest.2.1,
            by simpa [S1] using hrest.2.2.1, by simpa [S1] using hrest.2.2.2.1,
            by simpa [S1] using hrest.2.2.2.2.1, by simpa [S1] using hrest.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
            hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1,
            by rw [Nat.add_comm n 1]; exact hall⟩
          clear hstep hrest hb' ht' hres
          let m := rest.length
          have hcube : m * (m + 1) * (m + 10) + m + 11 ≤
              (m + 1) * (m + 2) * (m + 11) + (m + 1) + 10 := by
            nlinarith
          simp only [List.length_nil, List.length_cons, Nat.add_zero] at hn ⊢
          exact le_trans (Nat.add_le_add_right hn 1) (by omega)
      | litPos =>
          cases w with
          | nil => simp [tokLitsGo] at hlen
          | cons bw wt =>
              let v1 : SatVerState := { v with t := none, b1 := bw, b := none, eqFlag := true }
              let S1 := Function.update (Function.update S .ts rest) .w wt
              have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
                  some ⟨some .p2RevVar, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
                simp [satVerProg, Turing.TM2.stepAux, hts, hw, v1, S1, Function.update]
              have hrevV := revTransfer_evals (satVerFinTM2 exact3).m .var1Rev .var1 (by intro h; cases h)
                id false (fun u => u.b) (fun u o => { u with b := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevVar .p2Inner rfl pref.reverse v1 S1 rfl (by simp [S1, hvr])
              have hS1_v1 : S1 .var1 = [] := by simp [S1, hv1]
              rw [hS1_v1, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevV
              let S2 := Function.update (Function.update S1 .var1Rev []) .var1 pref
              have hnd' : noDanglingBits false rest = true := by simpa [noDanglingBits] using hnd
              have hlen' : (tokLitsGo [] rest).length = wt.length := by
                simp [tokLitsGo] at hlen; exact hlen
              rcases satVer_p2Inner_evals exact3 pref rest wt [] v1 S2 rfl rfl
                (by simp [S2, S1]) (by simp [S2, S1]) (by simp [S2]) (by simp [S2, S1, hvt])
                rfl hnd' hlen' with ⟨ni, c0', hni, hrunI⟩
              let v2 : SatVerState := { v1 with eqFlag := true, c0 := c0', ok := v.ok && checkOneVar pref bw (tokLitsGo [] rest) wt }
              let S3 := Function.update (Function.update
                (Function.update (Function.update
                  (Function.update (Function.update S2 .ts []) .w [])
                  .tmpTs rest.reverse)
                .tmpW wt.reverse)
                .var1 pref) .var1Tmp []
              have hrunI' : (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[ni]
                  (some ⟨some .p2Inner, v1, S2⟩) = some ⟨some .p2RevTmpTs, v2, S3⟩ := by
                simpa [S2, S1, htt, htw, v1, v2, S3] using hrunI
              have hrevTs := revTransfer_evals (satVerFinTM2 exact3).m .tmpTs .ts (by intro h; cases h)
                id .bit0 (fun u => u.t) (fun u o => { u with t := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevTmpTs .p2RevTmpW rfl rest.reverse v2 S3 rfl (by simp [S3])
              have hS3_ts : S3 .ts = [] := by simp [S3]
              rw [hS3_ts, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevTs
              let S4 := Function.update (Function.update S3 .tmpTs []) .ts rest
              have hrevW := revTransfer_evals (satVerFinTM2 exact3).m .tmpW .w (by intro h; cases h)
                id false (fun u => u.b) (fun u o => { u with b := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevTmpW .p2ClearVar rfl wt.reverse v2 S4 rfl (by simp [S4, S3])
              have hS4_w : S4 .w = [] := by simp [S4, S3]
              rw [hS4_w, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevW
              let S5 := Function.update (Function.update S4 .tmpW []) .w wt
              have hclr := clearStack_evals (satVerFinTM2 exact3).m .var1 (fun u => u.b)
                (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2ClearVar .p2Outer rfl pref v2 S5 rfl (by simp [S5, S4, S3])
              let S6 := Function.update S5 .var1 []
              rcases ih wt [] v2 S6 rfl rfl (by simp [S6, S5, S4]) (by simp [S6, S5])
                (by simp [S6, S5, S4, S3, S2]) (by simp [S6])
                (by simp [S6, S5, S4, S3]) (by simp [S6, S5, S4]) (by simp [S6, S5])
                hnd' hlen' with ⟨nrec, v', S', hnrec, hb', ht', hres, hrest⟩
              have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                  (step_to_iter1 hstep)
                  hrevV) hrunI') hrevTs) hrevW) hclr) hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hwt_le : wt.length ≤ rest.length := by
                rw [← hlen']
                clear hlen' hlen hrest hnrec hrunI' hrunI hrevV hrevTs hrevW hclr ih
                have : ∀ (rb : List Bool) (r0 : List CNFToken), (tokLitsGo rb r0).length ≤ r0.length := by
                  intro rb r0; induction r0 generalizing rb with
                  | nil => simp [tokLitsGo]
                  | cons t0 rs0 ih0 =>
                      cases t0 <;> simp only [tokLitsGo, List.length_cons]
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                      · exact Nat.succ_le_succ (ih0 _)
                      · exact Nat.succ_le_succ (ih0 _)
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                exact this [] rest
              refine ⟨_, v', S', ?_, hb', ht',
                by simpa [v2, tokLitsGo, pairConsistent, Bool.and_assoc] using hres,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hall⟩
              have hbound :
                  1 + (pref.length + 1) + ni + (rest.length + 1) + (wt.length + 1) +
                    (pref.length + 1) + nrec ≤
                  (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                    (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 := by
                clear hstep hrevV hrunI hrunI' hrevTs hrevW hclr hrest hall ih
                simp only [List.length_nil, Nat.add_zero] at hnrec
                have hcube : rest.length * (rest.length + 1) * (rest.length + 10) +
                      rest.length * (pref.length + 4) + 2 * pref.length + 3 * rest.length + 16 ≤
                    (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                      (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 := by
                  have hexp : (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                        (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 =
                      rest.length * (rest.length + 1) * (rest.length + 10) +
                        rest.length * (pref.length + 4) + 2 * pref.length + 3 * rest.length + 16 +
                        (3 * rest.length ^ 2 * pref.length + 3 * rest.length * pref.length ^ 2 +
                          pref.length ^ 3 + 3 * rest.length ^ 2 + 27 * rest.length * pref.length +
                          14 * pref.length ^ 2 + 19 * rest.length + 33 * pref.length + 17) := by
                    ring
                  rw [hexp]; exact Nat.le_add_right _ _
                omega
              simp only [List.length_cons]
              exact hbound
      | litNeg =>
          cases w with
          | nil => simp [tokLitsGo] at hlen
          | cons bw wt =>
              let v1 : SatVerState := { v with t := none, b1 := bw, b := none, eqFlag := true }
              let S1 := Function.update (Function.update S .ts rest) .w wt
              have hstep : Turing.TM2.step (satVerFinTM2 exact3).m ⟨some .p2Outer, v, S⟩ =
                  some ⟨some .p2RevVar, v1, S1⟩ := by
                change some (Turing.TM2.stepAux (satVerProg exact3 .p2Outer) v S) = _
                simp [satVerProg, Turing.TM2.stepAux, hts, hw, v1, S1, Function.update]
              have hrevV := revTransfer_evals (satVerFinTM2 exact3).m .var1Rev .var1 (by intro h; cases h)
                id false (fun u => u.b) (fun u o => { u with b := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevVar .p2Inner rfl pref.reverse v1 S1 rfl (by simp [S1, hvr])
              have hS1_v1 : S1 .var1 = [] := by simp [S1, hv1]
              rw [hS1_v1, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevV
              let S2 := Function.update (Function.update S1 .var1Rev []) .var1 pref
              have hnd' : noDanglingBits false rest = true := by simpa [noDanglingBits] using hnd
              have hlen' : (tokLitsGo [] rest).length = wt.length := by
                simp [tokLitsGo] at hlen; exact hlen
              rcases satVer_p2Inner_evals exact3 pref rest wt [] v1 S2 rfl rfl
                (by simp [S2, S1]) (by simp [S2, S1]) (by simp [S2]) (by simp [S2, S1, hvt])
                rfl hnd' hlen' with ⟨ni, c0', hni, hrunI⟩
              let v2 : SatVerState := { v1 with eqFlag := true, c0 := c0', ok := v.ok && checkOneVar pref bw (tokLitsGo [] rest) wt }
              let S3 := Function.update (Function.update
                (Function.update (Function.update
                  (Function.update (Function.update S2 .ts []) .w [])
                  .tmpTs rest.reverse)
                .tmpW wt.reverse)
                .var1 pref) .var1Tmp []
              have hrunI' : (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[ni]
                  (some ⟨some .p2Inner, v1, S2⟩) = some ⟨some .p2RevTmpTs, v2, S3⟩ := by
                simpa [S2, S1, htt, htw, v1, v2, S3] using hrunI
              have hrevTs := revTransfer_evals (satVerFinTM2 exact3).m .tmpTs .ts (by intro h; cases h)
                id .bit0 (fun u => u.t) (fun u o => { u with t := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevTmpTs .p2RevTmpW rfl rest.reverse v2 S3 rfl (by simp [S3])
              have hS3_ts : S3 .ts = [] := by simp [S3]
              rw [hS3_ts, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevTs
              let S4 := Function.update (Function.update S3 .tmpTs []) .ts rest
              have hrevW := revTransfer_evals (satVerFinTM2 exact3).m .tmpW .w (by intro h; cases h)
                id false (fun u => u.b) (fun u o => { u with b := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2RevTmpW .p2ClearVar rfl wt.reverse v2 S4 rfl (by simp [S4, S3])
              have hS4_w : S4 .w = [] := by simp [S4, S3]
              rw [hS4_w, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hrevW
              let S5 := Function.update (Function.update S4 .tmpW []) .w wt
              have hclr := clearStack_evals (satVerFinTM2 exact3).m .var1 (fun u => u.b)
                (fun u o => { u with b := o }) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .p2ClearVar .p2Outer rfl pref v2 S5 rfl (by simp [S5, S4, S3])
              let S6 := Function.update S5 .var1 []
              rcases ih wt [] v2 S6 rfl rfl (by simp [S6, S5, S4]) (by simp [S6, S5])
                (by simp [S6, S5, S4, S3, S2]) (by simp [S6])
                (by simp [S6, S5, S4, S3]) (by simp [S6, S5, S4]) (by simp [S6, S5])
                hnd' hlen' with ⟨nrec, v', S', hnrec, hb', ht', hres, hrest⟩
              have hall := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                  (step_to_iter1 hstep)
                  hrevV) hrunI') hrevTs) hrevW) hclr) hrest.2.2.2.2.2.2.2.2.2.2.2.2.2
              have hwt_le : wt.length ≤ rest.length := by
                rw [← hlen']
                clear hlen' hlen hrest hnrec hrunI' hrunI hrevV hrevTs hrevW hclr ih
                have : ∀ (rb : List Bool) (r0 : List CNFToken), (tokLitsGo rb r0).length ≤ r0.length := by
                  intro rb r0; induction r0 generalizing rb with
                  | nil => simp [tokLitsGo]
                  | cons t0 rs0 ih0 =>
                      cases t0 <;> simp only [tokLitsGo, List.length_cons]
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                      · exact Nat.succ_le_succ (ih0 _)
                      · exact Nat.succ_le_succ (ih0 _)
                      · exact le_trans (ih0 _) (Nat.le_succ _)
                exact this [] rest
              refine ⟨_, v', S', ?_, hb', ht',
                by simpa [v2, tokLitsGo, pairConsistent, Bool.and_assoc] using hres,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.2.1,
                by simpa [S6, S5, S4, S3, S2, S1] using hrest.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.1,
                hrest.2.2.2.2.2.2.2.2.2.2.2.1, hrest.2.2.2.2.2.2.2.2.2.2.2.2.1, hall⟩
              have hbound :
                  1 + (pref.length + 1) + ni + (rest.length + 1) + (wt.length + 1) +
                    (pref.length + 1) + nrec ≤
                  (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                    (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 := by
                clear hstep hrevV hrunI hrunI' hrevTs hrevW hclr hrest hall ih
                simp only [List.length_nil, Nat.add_zero] at hnrec
                have hcube : rest.length * (rest.length + 1) * (rest.length + 10) +
                      rest.length * (pref.length + 4) + 2 * pref.length + 3 * rest.length + 16 ≤
                    (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                      (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 := by
                  have hexp : (rest.length + 1 + pref.length) * (rest.length + 1 + pref.length + 1) *
                        (rest.length + 1 + pref.length + 10) + (rest.length + 1) + 10 =
                      rest.length * (rest.length + 1) * (rest.length + 10) +
                        rest.length * (pref.length + 4) + 2 * pref.length + 3 * rest.length + 16 +
                        (3 * rest.length ^ 2 * pref.length + 3 * rest.length * pref.length ^ 2 +
                          pref.length ^ 3 + 3 * rest.length ^ 2 + 27 * rest.length * pref.length +
                          14 * pref.length ^ 2 + 19 * rest.length + 33 * pref.length + 17) := by
                    ring
                  rw [hexp]; exact Nat.le_add_right _ _
                omega
              simp only [List.length_cons]
              exact hbound

lemma tokLits_len_eq_of_pass1 {exact3 : Bool} {ts : List CNFToken} {w : List Bool}
    (h : pass1Check exact3 ts w = true) : (tokLits ts).length = w.length := by
  have haux : ∀ (ts0 : List CNFToken) (w0 rb : List Bool) (iv lb cs : Bool) (cl : Option (Fin 4)),
      pass1Go exact3 iv lb cs cl ts0 w0 = true → (tokLitsGo rb ts0).length = w0.length := by
    intro ts0; induction ts0 with
    | nil =>
        intro w0 rb iv lb cs cl hg
        cases w0 with
        | nil => rfl
        | cons _ _ => simp [pass1Go] at hg
    | cons t0 rs ih =>
        intro w0 rb iv lb cs cl hg
        cases t0 with
        | bit0 => exact ih w0 (false :: rb) true false cs cl hg
        | bit1 => exact ih w0 (true :: rb) true true cs cl hg
        | endClause =>
            simp only [pass1Go] at hg; split_ifs at hg
            exact ih w0 [] false true false (some 0) hg
        | litPos =>
            cases w0 with
            | nil => simp [pass1Go] at hg
            | cons _ wt =>
                simp only [pass1Go] at hg; split_ifs at hg
                simp [tokLitsGo, ih wt [] false true _ _ hg]
        | litNeg =>
            cases w0 with
            | nil => simp [pass1Go] at hg
            | cons _ wt =>
                simp only [pass1Go] at hg; split_ifs at hg
                simp [tokLitsGo, ih wt [] false true _ _ hg]
  exact haux ts w [] false true false (some 0) h

/-- Polynomial-time `FinStackTM2` computing `satVerFn exact3`. -/
lemma satVer_evals_in_time (exact3 : Bool) (s w : List Bool) :
    ∃ n : ℕ,
      n ≤ Polynomial.eval
        ((encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)).length
        (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X ^ 2 +
          Polynomial.C 40 * Polynomial.X + Polynomial.C 80) ∧
      (flip bind (Turing.TM2.step (satVerFinTM2 exact3).m))^[n]
        (some (initList (satVerFinTM2 exact3)
          (((encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)).map
            (Equiv.refl (Bool ⊕ Bool)).invFun))) =
        some (haltList (satVerFinTM2 exact3)
          ((encodeBool (satVerFn exact3 (s, w))).map (Equiv.refl Bool).invFun)) := by
        let M := satVerFinTM2 exact3
        let inp := (encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)
        have hlen_inp : inp.length = s.length + w.length := by
          simp [inp, encodingProd, encodingList]
        have h0 : (initList M (inp.map (Equiv.refl (Bool ⊕ Bool)).invFun)).stk .inp = inp := by
          have := initList_stk_eq M (inp.map (Equiv.refl (Bool ⊕ Bool)).invFun)
          dsimp only [M, satVerFinTM2] at this; simpa [List.map_id] using this
        have hS0 : ∀ k : SatVerStk, k ≠ .inp →
            (initList M (inp.map (Equiv.refl (Bool ⊕ Bool)).invFun)).stk k = [] := fun k hk =>
          initList_stk_ne M _ hk
        have hp_split := satVer_split_evals exact3 inp satVerInit _ rfl h0
        have hs_fm : inp.filterMap fmInl = s := by
          simp [inp, encodingProd, encodingList, List.filterMap_append, List.filterMap_map, fmInl]
        have hw_fm : inp.filterMap fmInr = w := by
          simp [inp, encodingProd, encodingList, List.filterMap_append, List.filterMap_map, fmInr]
        rw [hs_fm, hw_fm, hS0 .sRev (by intro h; cases h), hS0 .wRev (by intro h; cases h),
          List.append_nil, List.append_nil] at hp_split
        let S1 := Function.update
          (Function.update (Function.update (initList M (inp.map (Equiv.refl (Bool ⊕ Bool)).invFun)).stk .inp [])
            .sRev s.reverse)
          .wRev w.reverse
        have hp_revS := revTransfer_evals M.m .sRev .s (by intro h; cases h)
          id false (fun u => u.b) (fun u o => { u with b := o })
          (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .revS .dec0 rfl s.reverse satVerInit S1 rfl (by simp [S1])
        have hS1_s : S1 .s = [] := by simp [S1]
        rw [hS1_s, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revS
        let S2 := Function.update (Function.update S1 .sRev []) .s s
        rcases satVer_dec_evals exact3 s satVerInit S2 rfl rfl (by simp [S2])
          with ⟨nd, lbld, vd, Sd, hnd, hdb, hdt, hdiv, hdlb, hdcs, hdcl, hdok, hdpres, hdsl, hdtsl, hrun_d, hdspec⟩
        cases hdec : decodeTokens s with
        | none =>
            simp only [hdec] at hdspec
            rcases hdspec with ⟨rfl, hresd⟩
            rcases satVer_clr_evals exact3 vd Sd hdb hdt
              (by rw [hdpres .inp (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1])
              (by rw [hdpres .out (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1])
              with ⟨nc, hnc, hrun_c⟩
            have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _ hp_split hp_revS) hrun_d) hrun_c
            have hres_eq : vd.res = satVerFn exact3 (s, w) := by simp [satVerFn, hdec, hresd]
            rw [hres_eq] at hrun
            refine ⟨_, ?_, hrun⟩
            have hd_other : ∀ k : SatVerStk, k ≠ .s → k ≠ .tsRev → (Sd k).length = (S2 k).length :=
              fun k h1 h2 => congrArg List.length (hdpres k h1 h2)
            have : (Sd .sRev).length = 0 := by rw [hd_other .sRev (by intro h; cases h) (by intro h; cases h)]; simp [S2]
            have : (Sd .wRev).length = w.length := by rw [hd_other .wRev (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .w).length = 0 := by rw [hd_other .w (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .ts).length = 0 := by rw [hd_other .ts (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .tmpTs).length = 0 := by rw [hd_other .tmpTs (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .tmpW).length = 0 := by rw [hd_other .tmpW (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .var1Rev).length = 0 := by rw [hd_other .var1Rev (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .var1).length = 0 := by rw [hd_other .var1 (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (Sd .var1Tmp).length = 0 := by rw [hd_other .var1Tmp (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have : (S2 .tsRev).length = 0 := by simp [S2, S1]
            clear hrun hp_split hp_revS hrun_d hrun_c
            have hlen_enc : ((encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)).length =
                s.length + w.length := hlen_inp
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X, hlen_enc]
            nlinarith
        | some ts =>
            simp only [hdec] at hdspec
            rcases hdspec with ⟨rfl, hdtsr, hds, hvdres⟩
            have hS2_tsr : S2 .tsRev = [] := by simp [S2, S1]
            rw [hS2_tsr, List.append_nil] at hdtsr
            have hts_len : ts.length ≤ s.length := by
              have h1 := congrArg List.length hdtsr
              rw [List.length_reverse] at h1
              rw [hS2_tsr, List.length_nil, Nat.zero_add] at hdtsl
              omega
            have hp_revTs := revTransfer_evals M.m .tsRev .ts (by intro h; cases h)
              id .bit0 (fun u => u.t) (fun u o => { u with t := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
              .revTs .revW rfl ts.reverse vd Sd hdt hdtsr
            have hSd_ts : Sd .ts = [] := by
              rw [hdpres .ts (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            rw [hSd_ts, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revTs
            let S3 := Function.update (Function.update Sd .tsRev []) .ts ts
            have hp_revW := revTransfer_evals M.m .wRev .w (by intro h; cases h)
              id false (fun u => u.b) (fun u o => { u with b := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
              .revW .p1 rfl w.reverse vd S3 hdb (by
                simp [S3]; rw [hdpres .wRev (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1])
            have hS3_w : S3 .w = [] := by
              simp [S3]; rw [hdpres .w (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            rw [hS3_w, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revW
            let S4 := Function.update (Function.update S3 .wRev []) .w w
            rcases satVer_p1_evals exact3 ts w vd S4 hdb hdt (fun _ => hdlb) (by simp [S4, S3]) (by simp [S4])
              with ⟨np1, lblp1, vp1, Sp1, hnp1, hpb, hpt, hpok, hppres, hptsl, hptsrl, hpwl, hpwrl, hrun_p1, hpspec⟩
            have hS4_tsr : S4 .tsRev = [] := by simp [S4, S3]
            have hS4_wr : S4 .wRev = [] := by simp [S4, S3]
            have hS4_inp : S4 .inp = [] := by
              simp [S4, S3]; rw [hdpres .inp (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_out : S4 .out = [] := by
              simp [S4, S3]; rw [hdpres .out (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_sRev : S4 .sRev = [] := by
              simp [S4, S3]; rw [hdpres .sRev (by intro h; cases h) (by intro h; cases h)]; simp [S2]
            have hS4_s : S4 .s = [] := by simp [S4, S3, hds]
            have hS4_tmpTs : S4 .tmpTs = [] := by
              simp [S4, S3]; rw [hdpres .tmpTs (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_tmpW : S4 .tmpW = [] := by
              simp [S4, S3]; rw [hdpres .tmpW (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_v1r : S4 .var1Rev = [] := by
              simp [S4, S3]; rw [hdpres .var1Rev (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_v1 : S4 .var1 = [] := by
              simp [S4, S3]; rw [hdpres .var1 (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hS4_v1t : S4 .var1Tmp = [] := by
              simp [S4, S3]; rw [hdpres .var1Tmp (by intro h; cases h) (by intro h; cases h)]; simp [S2, S1]
            have hp1_eq : pass1Go exact3 vd.inVar vd.lastBit vd.clauseSat vd.clLen ts w =
                pass1Check exact3 ts w := by
              rw [hdiv, hdlb, hdcs, hdcl]; rfl
            rw [hp1_eq] at hpspec
            by_cases hp1_ok : pass1Check exact3 ts w = true
            · simp only [hp1_ok, ↓reduceIte] at hpspec
              rcases hpspec with ⟨rfl, hpts_e, hpw_e, hptsr_eq, hpwr_eq, hpres_eq⟩
              rw [hS4_tsr, List.append_nil] at hptsr_eq
              rw [hS4_wr, List.append_nil] at hpwr_eq
              have hp_revTs2 := revTransfer_evals M.m .tsRev .ts (by intro h; cases h)
                id .bit0 (fun u => u.t) (fun u o => { u with t := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .revTs2 .revW2 rfl ts.reverse vp1 Sp1 hpt hptsr_eq
              rw [hpts_e, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revTs2
              let S5 := Function.update (Function.update Sp1 .tsRev []) .ts ts
              have hp_revW2 := revTransfer_evals M.m .wRev .w (by intro h; cases h)
                id false (fun u => u.b) (fun u o => { u with b := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                .revW2 .p2Outer rfl w.reverse vp1 S5 hpb (by simp [S5, hpwr_eq])
              have hS5_w : S5 .w = [] := by simp [S5, hpw_e]
              rw [hS5_w, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revW2
              let S6 := Function.update (Function.update S5 .wRev []) .w w
              have hnd_ts : noDanglingBits false ts = true := by
                rcases (pass1Go_sound_aux exact3 ts w [] [] [] false true false (some 0)
                  hp1_ok rfl rfl rfl).1 with ⟨φ, hφ⟩
                exact noDanglingBits_of_decodeCNFGo ts [] [] [] φ hφ
              have htl_len : (tokLits ts).length = w.length := tokLits_len_eq_of_pass1 hp1_ok
              rcases satVer_p2Outer_evals exact3 ts w [] vp1 S6 hpb hpt
                (by simp [S6, S5]) (by simp [S6])
                (by simp [S6, S5]; rw [hppres .var1Rev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_v1r)
                (by simp [S6, S5]; rw [hppres .var1 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_v1)
                (by simp [S6, S5]; rw [hppres .var1Tmp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_v1t)
                (by simp [S6, S5]; rw [hppres .tmpTs (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_tmpTs)
                (by simp [S6, S5]; rw [hppres .tmpW (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_tmpW)
                hnd_ts htl_len with ⟨np2, vp2, Sp2, hnp2, hb2, ht2, hres2, hrest2⟩
              have hS6_inp : S6 .inp = [] := by
                simp [S6, S5]; rw [hppres .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_inp
              have hS6_out : S6 .out = [] := by
                simp [S6, S5]; rw [hppres .out (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_out
              have hS6_sRev : S6 .sRev = [] := by
                simp [S6, S5]; rw [hppres .sRev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_sRev
              have hS6_s : S6 .s = [] := by
                simp [S6, S5]; rw [hppres .s (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]; exact hS4_s
              rcases satVer_clr_evals exact3 vp2 Sp2 hb2 ht2
                (hrest2.1.trans hS6_inp) (hrest2.2.1.trans hS6_out) with ⟨nc, hnc, hrun_c⟩
              have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                  (iterate_step_trans _ (iterate_step_trans _ hp_split hp_revS) hrun_d)
                  hp_revTs) hp_revW) hrun_p1) hp_revTs2) hp_revW2)
                (iterate_step_trans _ hrest2.2.2.2.2.2.2.2.2.2.2.2.2.2 hrun_c)
              have hres_eq : vp2.res = satVerFn exact3 (s, w) := by
                have hvok : vp1.ok = true := by rw [hpok, hdok]; rfl
                simp [satVerFn, hdec, hp1_ok, hres2, hvok, tokLits]
              rw [hres_eq] at hrun
              refine ⟨_, ?_, hrun⟩
              have : (Sp2 .sRev).length = 0 := by rw [hrest2.2.2.1, hS6_sRev]; rfl
              have : (Sp2 .s).length = 0 := by rw [hrest2.2.2.2.1, hS6_s]; rfl
              have : (Sp2 .wRev).length = 0 := by rw [hrest2.2.2.2.2.1]; simp [S6]
              have : (Sp2 .tsRev).length = 0 := by rw [hrest2.2.2.2.2.2.1]; simp [S6, S5]
              have : (Sp2 .ts).length = 0 := by rw [hrest2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .w).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .tmpTs).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .tmpW).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .var1Rev).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .var1).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
              have : (Sp2 .var1Tmp).length = 0 := by rw [hrest2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
              simp only [List.length_nil, Nat.add_zero] at hnp2
              clear hrun hp_split hp_revS hrun_d hp_revTs hp_revW hrun_p1 hp_revTs2 hp_revW2 hrun_c hrest2
              have hlen_enc : ((encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)).length =
                  s.length + w.length := hlen_inp
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X, hlen_enc]
              have hts_cube : ts.length * (ts.length + 1) * (ts.length + 10) ≤
                  (s.length + w.length) * (s.length + w.length + 1) * (s.length + w.length + 10) :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
              have hN_bound : (s.length + w.length) * (s.length + w.length + 1) * (s.length + w.length + 10) +
                  10 * (s.length + w.length) + 40 ≤
                  2 * (s.length + w.length) ^ 3 + 20 * (s.length + w.length) ^ 2 +
                  40 * (s.length + w.length) + 80 := by
                have hexp : (s.length + w.length) * (s.length + w.length + 1) * (s.length + w.length + 10) =
                    (s.length + w.length) ^ 3 + 11 * (s.length + w.length) ^ 2 + 10 * (s.length + w.length) := by
                  ring
                have h3 := Nat.zero_le ((s.length + w.length) ^ 3)
                have h2 := Nat.zero_le ((s.length + w.length) ^ 2)
                rw [hexp]; linarith
              linarith [hts_cube, hN_bound, hnp2, hnp1, hnd, hnc, hts_len]
            · have hp1_f : pass1Check exact3 ts w = false :=
                Bool.eq_false_iff.mpr hp1_ok
              simp only [hp1_f, Bool.false_eq_true, ↓reduceIte] at hpspec
              rcases hpspec with ⟨rfl, hres_f⟩
              have hp_other : ∀ k : SatVerStk, k ≠ .ts → k ≠ .tsRev → k ≠ .w → k ≠ .wRev →
                  (Sp1 k).length = (S4 k).length :=
                fun k h1 h2 h3 h4 => congrArg List.length (hppres k h1 h2 h3 h4)
              rcases satVer_clr_evals exact3 vp1 Sp1 hpb hpt
                ((hppres .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hS4_inp)
                ((hppres .out (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans hS4_out)
                with ⟨nc, hnc, hrun_c⟩
              have hrun := iterate_step_trans _ (iterate_step_trans _ (iterate_step_trans _
                (iterate_step_trans _ (iterate_step_trans _ hp_split hp_revS) hrun_d)
                hp_revTs) hp_revW) (iterate_step_trans _ hrun_p1 hrun_c)
              have hres_eq : vp1.res = satVerFn exact3 (s, w) := by
                simp [satVerFn, hdec, hp1_f, hres_f]
              rw [hres_eq] at hrun
              refine ⟨_, ?_, hrun⟩
              have : (Sp1 .sRev).length = 0 := by rw [hp_other .sRev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_sRev]; rfl
              have : (Sp1 .s).length = 0 := by rw [hp_other .s (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_s]; rfl
              have : (Sp1 .tmpTs).length = 0 := by rw [hp_other .tmpTs (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_tmpTs]; rfl
              have : (Sp1 .tmpW).length = 0 := by rw [hp_other .tmpW (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_tmpW]; rfl
              have : (Sp1 .var1Rev).length = 0 := by rw [hp_other .var1Rev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_v1r]; rfl
              have : (Sp1 .var1).length = 0 := by rw [hp_other .var1 (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_v1]; rfl
              have : (Sp1 .var1Tmp).length = 0 := by rw [hp_other .var1Tmp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h), hS4_v1t]; rfl
              rw [hS4_tsr] at hptsrl; rw [hS4_wr] at hpwrl
              simp only [List.length_nil, Nat.zero_add] at hptsrl hpwrl
              clear hrun hp_split hp_revS hrun_d hp_revTs hp_revW hrun_p1 hrun_c
              have hlen_enc : ((encodingProd (encodingList Bool) (encodingList Bool)).encode (s, w)).length =
                  s.length + w.length := hlen_inp
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_C, Polynomial.eval_X, hlen_enc]
              nlinarith

/-- Polynomial-time `FinStackTM2` computing `satVerFn exact3`. -/
noncomputable def satVerFinStackTM2 (exact3 : Bool) :
    FinStackTM2ComputableInPolyTime
      (encodingProd (encodingList Bool) (encodingList Bool)).encode
      encodeBool (satVerFn exact3) where
  toTM2 :=
    { tm := satVerFinTM2 exact3
      inputAlphabet := Equiv.refl (Bool ⊕ Bool)
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C 20 * Polynomial.X ^ 2 +
        Polynomial.C 40 * Polynomial.X + Polynomial.C 80
      outputsFun := fun ⟨s, w⟩ =>
        let h := satVer_evals_in_time exact3 s w
        ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩ }
  stkAlphabetFin
    | .inp => inferInstance
    | .sRev | .s | .wRev | .w | .tmpW | .var1Rev | .var1 | .var1Tmp | .out => inferInstance
    | .tsRev | .ts | .tmpTs => inferInstance

/-- `SAT` is in `NP` via a genuine polynomial-time `FinTM2` verifier using a sparse
literal-occurrence witness of length at most `|s|`. -/
theorem sat_mem_NP : InNP SAT := by
  refine ⟨Polynomial.X, satVerFn false, ?_, ⟨(satVerFinStackTM2 false).toTM2⟩⟩
  intro s
  constructor
  · rintro ⟨φ, hdec, hsat⟩
    rcases satVerFn_complete (exact3 := false) hdec (by simp) hsat with ⟨w, hw, hok⟩
    exact ⟨w, by simpa using hw, hok⟩
  · rintro ⟨w, _, hok⟩
    rcases satVerFn_sound hok with ⟨φ, hdec, _, hsat⟩
    exact ⟨φ, hdec, hsat⟩

/-- `ThreeSAT` is in `NP` via the same polynomial-time `FinTM2` verifier with exact clause-length
checking (`c.length = 3`). -/
theorem threeSat_mem_NP : InNP ThreeSAT := by
  refine ⟨Polynomial.X, satVerFn true, ?_, ⟨(satVerFinStackTM2 true).toTM2⟩⟩
  intro s
  constructor
  · rintro ⟨φ, hdec, he3, hsat⟩
    rcases satVerFn_complete (exact3 := true) hdec (fun _ => he3) hsat with ⟨w, hw, hok⟩
    exact ⟨w, by simpa using hw, hok⟩
  · rintro ⟨w, _, hok⟩
    rcases satVerFn_sound hok with ⟨φ, hdec, he3, hsat⟩
    exact ⟨φ, hdec, he3 rfl, hsat⟩

end TruthMines.Core.Complexity.CookLevin
