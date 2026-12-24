module

public import Mathlib.Computability.Encoding
public import Mathlib.Computability.Language
public import Mathlib.Data.List.Basic

/-!
# Boolean CNF, 3-CNF, canonical binary encodings, `SAT`, and `3-SAT`

This module defines standard Boolean literals, clauses, CNF formulas (over unbounded `ℕ`
variable indices, distinct from the fixed-width `Fin n` formulas in `SwitchingLemma.Formula`),
evaluation semantics, satisfiability, canonical 3-bit binary encodings built on Mathlib's binary
`Computability.encodeNat` / `Computability.decodeNat` (individual literals and clauses carry
delimiters, while complete formulas terminate at end-of-input and are not prefix-free), the
languages `SAT` and `ThreeSAT` over `Bool`, and the polynomial-size clause-splitting reduction
`toExactThreeCNF` from `CNF` to exact `3-CNF` (every clause has length `3`, allowing repeated
variables) preserving satisfiability.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.CookLevin

open Computability

/-! ### Formulas and semantics -/

/-- A Boolean literal: variable index `var` and polarity `pos` (`true` for `x_var`,
`false` for `¬x_var`). -/
structure Lit where
  var : ℕ
  pos : Bool
  deriving DecidableEq, Repr

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- A CNF formula is a conjunction of clauses. -/
abbrev CNF := List Clause

/-- Evaluate a literal under a truth assignment `α : ℕ → Bool`. -/
def Lit.eval (α : ℕ → Bool) (l : Lit) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Evaluate a clause (disjunction; the empty clause is `false`). -/
def Clause.eval (α : ℕ → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- Evaluate a CNF formula (conjunction; the empty formula is `true`). -/
def CNF.eval (α : ℕ → Bool) (φ : CNF) : Bool :=
  φ.all (Clause.eval α)

/-- A CNF formula is satisfiable if some assignment `α : ℕ → Bool` makes it evaluate to `true`. -/
def CNF.Satisfiable (φ : CNF) : Prop :=
  ∃ α : ℕ → Bool, φ.eval α = true

/-- A CNF formula is an exact 3-CNF if every clause has exactly `3` literal occurrences
(repeated variables within a clause are allowed). -/
def CNF.IsExactThreeCNF (φ : CNF) : Prop :=
  ∀ c ∈ φ, c.length = 3

/-! ### Tokenization and canonical 3-bit binary encoding -/

/-- Token alphabet for canonical 3-bit binary encoding of CNF formulas.
Individual literals end in `.litPos`/`.litNeg` and clauses end in `.endClause`, while complete
formulas terminate at end-of-input (so complete formula encodings are not prefix-free).
Variable indices use Mathlib's LSB-first canonical binary `encodeNat` (either empty for `0`
or ending in `.bit1`). -/
inductive CNFToken : Type
  | bit0
  | bit1
  | litPos
  | litNeg
  | endClause
  deriving DecidableEq, Repr

instance : Fintype CNFToken where
  elems := {.bit0, .bit1, .litPos, .litNeg, .endClause}
  complete t := by cases t <;> simp

instance : Inhabited CNFToken := ⟨.bit0⟩

/-- Convert a Boolean digit to its CNF token. -/
def bitTok (b : Bool) : CNFToken := if b then .bit1 else .bit0

/-- Fixed 3-bit encoding of each token. -/
def CNFToken.toBits : CNFToken → List Bool
  | .bit0 => [false, false, false]
  | .bit1 => [false, false, true]
  | .litPos => [false, true, false]
  | .litNeg => [false, true, true]
  | .endClause => [true, false, false]

/-- Decode a 3-bit chunk into a `CNFToken`. -/
def CNFToken.ofBits : Bool → Bool → Bool → Option CNFToken
  | false, false, false => some .bit0
  | false, false, true => some .bit1
  | false, true, false => some .litPos
  | false, true, true => some .litNeg
  | true, false, false => some .endClause
  | _, _, _ => none

/-- Decode a bitstring into a list of tokens in 3-bit chunks. -/
def decodeTokens : List Bool → Option (List CNFToken)
  | [] => some []
  | b₀ :: b₁ :: b₂ :: rest =>
      match CNFToken.ofBits b₀ b₁ b₂, decodeTokens rest with
      | some t, some ts => some (t :: ts)
      | _, _ => none
  | _ => none

/-- Encode a list of tokens into a bitstring. -/
def encodeTokens (ts : List CNFToken) : List Bool :=
  ts.flatMap CNFToken.toBits

@[simp]
lemma decodeTokens_encodeTokens (ts : List CNFToken) :
    decodeTokens (encodeTokens ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      cases t <;> simp [encodeTokens, CNFToken.toBits, decodeTokens, CNFToken.ofBits, show decodeTokens (List.flatMap CNFToken.toBits rest) = some rest from ih]

/-- Check that a variable bit list is canonical (either empty for `0` or ending in `true`). -/
def isCanonBits : List Bool → Bool
  | [] => true
  | [b] => b
  | _ :: rest => isCanonBits rest

lemma isCanonBits_eq_getLastD (bs : List Bool) :
    isCanonBits bs = bs.getLast?.getD true := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      cases tl with
      | nil => rfl
      | cons b' tl' =>
          simp only [isCanonBits, List.getLast?_cons_cons] at ih ⊢
          exact ih

lemma isCanonBits_append_true (bs : List Bool) : isCanonBits (bs ++ [true]) = true := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      cases rest with
      | nil => exact ih
      | cons b' rs => simpa [isCanonBits] using ih

lemma isCanonBits_encodePosNum (p : PosNum) : isCanonBits (encodePosNum p) = true := by
  have hcons : ∀ (b : Bool) (l : List Bool), l ≠ [] → isCanonBits (b :: l) = isCanonBits l := by
    intro b l hne; cases l with
    | nil => contradiction
    | cons _ _ => rfl
  induction p with
  | one => rfl
  | bit0 m ih =>
      rw [encodePosNum, hcons false _ (encodePosNum_nonempty m), ih]
  | bit1 m ih =>
      rw [encodePosNum, hcons true _ (encodePosNum_nonempty m), ih]

lemma isCanonBits_encodeNat (n : ℕ) : isCanonBits (encodeNat n) = true := by
  change isCanonBits (encodeNum (n : Num)) = true
  cases (n : Num) with
  | zero => rfl
  | pos p => exact isCanonBits_encodePosNum p

private lemma posNum_nat_cast_eq (p : PosNum) : ((p : ℕ) : Num) = Num.pos p := by
  have h : ((((p : ℕ) : Num) : ℕ)) = (p : ℕ) := Num.to_of_nat (p : ℕ)
  cases hc : ((p : ℕ) : Num) with
  | zero =>
      rw [hc] at h
      have hp : 0 < (p : ℕ) := PosNum.cast_pos p
      change 0 = (p : ℕ) at h; omega
  | pos q =>
      rw [hc] at h
      have hqp : (q : ℕ) = (p : ℕ) := h
      have hcmp := PosNum.cmp_to_nat q p
      have : q = p := by
        cases hco : PosNum.cmp q p <;> rw [hco] at hcmp <;> dsimp at hcmp <;> [omega; exact hcmp; omega]
      subst this; rfl

lemma encodeNat_decodeNat_of_isCanon {bs : List Bool} (h : isCanonBits bs = true) :
    encodeNat (decodeNat bs) = bs := by
  have hpos : ∀ l : List Bool, l ≠ [] → isCanonBits l = true →
      encodePosNum (decodePosNum l) = l := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons b rest ih =>
        intro _ hc
        cases b with
        | false =>
            have hne : rest ≠ [] := by
              intro hnil; subst hnil; simp [isCanonBits] at hc
            have hcr : isCanonBits rest = true := by
              cases rest with
              | nil => contradiction
              | cons b' rs => simpa [isCanonBits] using hc
            simp [decodePosNum, encodePosNum, ih hne hcr]
        | true =>
            cases rest with
            | nil => simp [decodePosNum, encodePosNum]
            | cons b' rs =>
                have hcr : isCanonBits (b' :: rs) = true := by
                  simpa [isCanonBits] using hc
                simp [decodePosNum, encodePosNum, ih (List.cons_ne_nil _ _) hcr]
  cases bs with
  | nil => rfl
  | cons b rest =>
      have hnum : (decodeNat (b :: rest) : Num) = Num.pos (decodePosNum (b :: rest)) := by
        unfold decodeNat decodeNum
        simp only [List.cons_ne_nil, ↓reduceIte]
        have h0 : (((decodePosNum (b :: rest) : PosNum) : Num) : ℕ) = (decodePosNum (b :: rest) : ℕ) := by simp
        exact (congrArg (fun n : ℕ => (n : Num)) h0).trans (posNum_nat_cast_eq _)
      change encodeNum (decodeNat (b :: rest) : Num) = b :: rest
      rw [hnum]
      exact hpos (b :: rest) (List.cons_ne_nil _ _) h

lemma encodeNat_eq_iff_eq {v₁ v₂ : ℕ} : encodeNat v₁ = encodeNat v₂ ↔ v₁ = v₂ :=
  ⟨fun h => encodingNatBool.encode_injective h, congrArg encodeNat⟩

lemma encodeNat_mul_two (v : ℕ) :
    encodeNat (2 * v) = if v = 0 then [] else false :: encodeNat v := by
  by_cases hv : v = 0
  · subst hv; rfl
  · simp only [hv, ↓reduceIte]
    cases h : (v : Num) with
    | zero =>
        exfalso
        have : ((v : Num) : ℕ) = 0 := by rw [h]; rfl
        exact hv (by simpa using this)
    | pos p =>
        have hv_nat : v = (p : ℕ) := by
          have := congrArg (fun m : Num => (m : ℕ)) h
          simpa using this
        have h2 : ((2 * v : ℕ) : Num) = Num.pos (PosNum.bit0 p) := by
          rw [hv_nat]
          have hbit : ((PosNum.bit0 p : PosNum) : ℕ) = 2 * (p : ℕ) := by
            rw [PosNum.cast_bit0]; omega
          rw [← hbit]
          exact posNum_nat_cast_eq (PosNum.bit0 p)
        change encodeNum ((2 * v : ℕ) : Num) = false :: encodeNum (v : Num)
        rw [h2, h]
        rfl

lemma encodeNat_mul_two_add_one (v : ℕ) :
    encodeNat (2 * v + 1) = true :: encodeNat v := by
  cases h : (v : Num) with
  | zero =>
      have hv : v = 0 := by
        have : ((v : Num) : ℕ) = 0 := by rw [h]; rfl
        simpa using this
      subst hv; rfl
  | pos p =>
      have hv_nat : v = (p : ℕ) := by
        have := congrArg (fun m : Num => (m : ℕ)) h
        simpa using this
      have hbit : ((PosNum.bit1 p : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by
        rw [PosNum.cast_bit1]; omega
      have h2 : ((2 * v + 1 : ℕ) : Num) = Num.pos (PosNum.bit1 p) := by
        rw [hv_nat, ← hbit]
        exact posNum_nat_cast_eq (PosNum.bit1 p)
      change encodeNum ((2 * v + 1 : ℕ) : Num) = true :: encodeNum (v : Num)
      rw [h2, h]
      rfl

/-- Length upper bound `(encodeNat n).length ≤ n` for Mathlib's binary `encodeNat`. -/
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

/-- Encode a literal into tokens. -/
def encodeLit (l : Lit) : List CNFToken :=
  (encodeNat l.var).map bitTok ++
    [if l.pos then .litPos else .litNeg]

/-- Encode a clause into tokens. -/
def encodeClause (c : Clause) : List CNFToken :=
  c.flatMap encodeLit ++ [.endClause]

/-- Encode a CNF formula into tokens. -/
def encodeCNF (φ : CNF) : List CNFToken :=
  φ.flatMap encodeClause

/-- Encode a CNF formula into a bitstring. -/
def encodeCNFBits (φ : CNF) : List Bool :=
  encodeTokens (encodeCNF φ)

/-- Decode tokens into a CNF formula, enforcing canonical binary variable indices and rejecting
dangling variable bits before `.endClause` or end of input. -/
def decodeCNFGo (revBits : List Bool) (revClause : Clause) (revForm : CNF) :
    List CNFToken → Option CNF
  | [] =>
      if revBits.isEmpty && revClause.isEmpty then some revForm.reverse else none
  | .bit0 :: rest =>
      decodeCNFGo (false :: revBits) revClause revForm rest
  | .bit1 :: rest =>
      decodeCNFGo (true :: revBits) revClause revForm rest
  | .litPos :: rest =>
      let bits := revBits.reverse
      if isCanonBits bits then
        decodeCNFGo [] (⟨decodeNat bits, true⟩ :: revClause) revForm rest
      else none
  | .litNeg :: rest =>
      let bits := revBits.reverse
      if isCanonBits bits then
        decodeCNFGo [] (⟨decodeNat bits, false⟩ :: revClause) revForm rest
      else none
  | .endClause :: rest =>
      if revBits.isEmpty then
        decodeCNFGo [] [] (revClause.reverse :: revForm) rest
      else none

/-- Decode a token list into a CNF formula. -/
def decodeCNFTokens (ts : List CNFToken) : Option CNF :=
  decodeCNFGo [] [] [] ts

/-- Decode a bitstring into a CNF formula. -/
def decodeCNFBits (s : List Bool) : Option CNF :=
  match decodeTokens s with
  | some ts => decodeCNFTokens ts
  | none => none

private lemma decodeCNFGo_bits (bs : List Bool) (revBits : List Bool)
    (revClause : Clause) (revForm : CNF) (rest : List CNFToken) :
    decodeCNFGo revBits revClause revForm
        (bs.map bitTok ++ rest) =
      decodeCNFGo (bs.reverse ++ revBits) revClause revForm rest := by
  induction bs generalizing revBits with
  | nil => simp
  | cons b rs ih =>
      cases b <;> simp [bitTok, decodeCNFGo, ih, List.reverse_cons, List.append_assoc]

private lemma decodeCNFGo_encodeLit (l : Lit) (revClause : Clause) (revForm : CNF)
    (rest : List CNFToken) :
    decodeCNFGo [] revClause revForm (encodeLit l ++ rest) =
      decodeCNFGo [] (l :: revClause) revForm rest := by
  unfold encodeLit
  rw [List.append_assoc, decodeCNFGo_bits, List.append_nil]
  have hc : isCanonBits (encodeNat l.var) = true := isCanonBits_encodeNat l.var
  have hd : decodeNat (encodeNat l.var) = l.var := by
    change ((decodeNum (encodeNum (l.var : Num)) : Num) : ℕ) = l.var
    rw [decode_encodeNum]; simp
  cases l with
  | mk v p =>
      cases p <;> simp [decodeCNFGo, hc, hd]

private lemma decodeCNFGo_encodeClause_lits (c : Clause) (revClause : Clause) (revForm : CNF)
    (rest : List CNFToken) :
    decodeCNFGo [] revClause revForm (c.flatMap encodeLit ++ rest) =
      decodeCNFGo [] (c.reverse ++ revClause) revForm rest := by
  induction c generalizing revClause with
  | nil => simp
  | cons l rs ih =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [decodeCNFGo_encodeLit, ih]
      simp [List.reverse_cons, List.append_assoc]

private lemma decodeCNFGo_encodeCNF (φ : CNF) (revForm : CNF) (rest : List CNFToken) :
    decodeCNFGo [] [] revForm (encodeCNF φ ++ rest) =
      decodeCNFGo [] [] (φ.reverse ++ revForm) rest := by
  induction φ generalizing revForm with
  | nil => simp [encodeCNF]
  | cons c rs ih =>
      simp only [encodeCNF, List.flatMap_cons, List.append_assoc, encodeClause]
      rw [decodeCNFGo_encodeClause_lits, List.append_nil]
      simp only [List.singleton_append, decodeCNFGo, List.isEmpty_nil, ↓reduceIte,
        List.reverse_reverse]
      change decodeCNFGo [] [] (c :: revForm) (encodeCNF rs ++ rest) = _
      rw [ih]
      simp [List.reverse_cons, List.append_assoc]

@[simp]
lemma decodeCNFTokens_encodeCNF (φ : CNF) :
    decodeCNFTokens (encodeCNF φ) = some φ := by
  unfold decodeCNFTokens
  have h := decodeCNFGo_encodeCNF φ [] []
  simpa [decodeCNFGo] using h

@[simp]
lemma decodeCNFBits_encodeCNFBits (φ : CNF) :
    decodeCNFBits (encodeCNFBits φ) = some φ := by
  simp [decodeCNFBits, encodeCNFBits]

lemma encodeCNFTokens_of_decodeCNFTokens {ts : List CNFToken} {φ : CNF}
    (h : decodeCNFTokens ts = some φ) : encodeCNF φ = ts := by
  have hgo : ∀ (ts : List CNFToken) (revBits : List Bool) (revClause : Clause)
      (revForm : CNF) (φ : CNF),
      decodeCNFGo revBits revClause revForm ts = some φ →
      encodeCNF φ =
        encodeCNF revForm.reverse ++
          revClause.reverse.flatMap encodeLit ++
          revBits.reverse.map bitTok ++ ts := by
    intro ts
    induction ts with
    | nil =>
        intro revBits revClause revForm φ hd
        simp only [decodeCNFGo] at hd
        split_ifs at hd with hcond
        · simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
          rcases hcond with ⟨hb, hc⟩
          simp only [Option.some.injEq] at hd
          subst hd; subst hb; subst hc
          simp
    | cons t rest ih =>
        intro revBits revClause revForm φ hd
        cases t with
        | bit0 =>
            have := ih (false :: revBits) revClause revForm φ hd
            simpa [bitTok, List.reverse_cons, List.map_append, List.append_assoc] using this
        | bit1 =>
            have := ih (true :: revBits) revClause revForm φ hd
            simpa [bitTok, List.reverse_cons, List.map_append, List.append_assoc] using this
        | litPos =>
            simp only [decodeCNFGo] at hd
            split_ifs at hd with hc
            · have he := ih [] (⟨decodeNat revBits.reverse, true⟩ :: revClause) revForm φ hd
              simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
                List.reverse_nil, List.map_nil, List.append_nil, encodeLit, ↓reduceIte,
                encodeNat_decodeNat_of_isCanon hc, List.append_assoc, List.singleton_append] at he
              simpa only [List.append_assoc] using he
        | litNeg =>
            simp only [decodeCNFGo] at hd
            split_ifs at hd with hc
            · have he := ih [] (⟨decodeNat revBits.reverse, false⟩ :: revClause) revForm φ hd
              simp only [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
                List.reverse_nil, List.map_nil, List.append_nil, encodeLit, Bool.false_eq_true,
                ↓reduceIte, encodeNat_decodeNat_of_isCanon hc, List.append_assoc,
                List.singleton_append] at he
              simpa only [List.append_assoc] using he
        | endClause =>
            simp only [decodeCNFGo] at hd
            split_ifs at hd with hb
            · rw [List.isEmpty_iff] at hb
              subst hb
              have he := ih [] [] (revClause.reverse :: revForm) φ hd
              simpa [encodeCNF, encodeClause, List.reverse_cons, List.flatMap_append,
                List.append_assoc] using he
  simpa [decodeCNFTokens, encodeCNF] using hgo ts [] [] [] φ h

lemma encodeTokens_of_decodeTokens {s : List Bool} {ts : List CNFToken}
    (h : decodeTokens s = some ts) : encodeTokens ts = s := by
  have hlen : ∀ (n : ℕ) (s : List Bool) (ts : List CNFToken),
      s.length ≤ n → decodeTokens s = some ts → encodeTokens ts = s := by
    intro n
    induction n with
    | zero =>
        intro s ts hle hd
        have hs : s = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
        subst hs; simp [decodeTokens] at hd; subst hd; rfl
    | succ n ih =>
        intro s ts hle hd
        match s with
        | [] => simp [decodeTokens] at hd; subst hd; rfl
        | [b₀] => simp [decodeTokens] at hd
        | [b₀, b₁] => simp [decodeTokens] at hd
        | b₀ :: b₁ :: b₂ :: rest =>
            simp only [decodeTokens] at hd
            cases hof : CNFToken.ofBits b₀ b₁ b₂ with
            | none => rw [hof] at hd; cases hd
            | some t =>
                rw [hof] at hd
                cases hr : decodeTokens rest with
                | none => rw [hr] at hd; cases hd
                | some rs =>
                    rw [hr] at hd
                    simp only [Option.some.injEq] at hd
                    subst hd
                    have hrest := ih rest rs (by simp at hle; omega) hr
                    have ht : t.toBits = [b₀, b₁, b₂] := by
                      cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [CNFToken.ofBits] at hof <;>
                        subst hof <;> rfl
                    simpa [encodeTokens, ht] using hrest
  exact hlen s.length s ts le_rfl h

lemma encodeCNFBits_of_decodeCNFBits {s : List Bool} {φ : CNF}
    (h : decodeCNFBits s = some φ) : encodeCNFBits φ = s := by
  unfold decodeCNFBits at h
  cases hdt : decodeTokens s with
  | none => rw [hdt] at h; cases h
  | some ts =>
      rw [hdt] at h
      simp only [encodeCNFBits, encodeCNFTokens_of_decodeCNFTokens h,
        encodeTokens_of_decodeTokens hdt]

/-! ### `SAT` and `ThreeSAT` languages -/

/-- The language `SAT` of canonically encoded satisfiable CNF formulas. -/
def SAT : Language Bool :=
  { s | ∃ φ : CNF, decodeCNFBits s = some φ ∧ φ.Satisfiable }

/-- The language `ThreeSAT` of canonically encoded satisfiable exact 3-CNF formulas
(every clause has length `3`). -/
def ThreeSAT : Language Bool :=
  { s | ∃ φ : CNF, decodeCNFBits s = some φ ∧ φ.IsExactThreeCNF ∧ φ.Satisfiable }

/-! ### Pure `SAT → exact 3-SAT` clause splitting -/

/-- Map an original literal to even variable index `2 * l.var`. -/
def liftLit (l : Lit) : Lit :=
  ⟨2 * l.var, l.pos⟩

/-- Fresh auxiliary literal with odd variable index `2 * z + 1`. -/
def auxLit (z : ℕ) (pos : Bool) : Lit :=
  ⟨2 * z + 1, pos⟩

/-- Split a clause into exact 3-clauses over even original variables and fresh odd auxiliary
variables starting at index `z`, returning the next unused auxiliary index and the emitted
clauses. -/
def splitClause (z : ℕ) : Clause → ℕ × CNF
  | [] =>
      let a := auxLit z true
      let na := auxLit z false
      let b := auxLit (z + 1) true
      let nb := auxLit (z + 1) false
      let c := auxLit (z + 2) true
      let nc := auxLit (z + 2) false
      (z + 3, [
        [a, b, c], [a, b, nc], [a, nb, c], [a, nb, nc],
        [na, b, c], [na, b, nc], [na, nb, c], [na, nb, nc]
      ])
  | [l₁] =>
      let l₁' := liftLit l₁
      let a := auxLit z true
      let na := auxLit z false
      let b := auxLit (z + 1) true
      let nb := auxLit (z + 1) false
      (z + 2, [
        [l₁', a, b], [l₁', a, nb], [l₁', na, b], [l₁', na, nb]
      ])
  | [l₁, l₂] =>
      let l₁' := liftLit l₁
      let l₂' := liftLit l₂
      let a := auxLit z true
      let na := auxLit z false
      (z + 1, [[l₁', l₂', a], [l₁', l₂', na]])
  | [l₁, l₂, l₃] =>
      (z, [[liftLit l₁, liftLit l₂, liftLit l₃]])
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
      splitClauseTail z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rest)
where
  splitClauseTail (z : ℕ) (x₁ x₂ x₃ : Lit) : List Lit → ℕ × CNF
    | [] => (z, [[x₁, x₂, x₃]])
    | l :: rest =>
        let (z', cs) := splitClauseTail (z + 1) (auxLit z false) x₃ (liftLit l) rest
        (z', [x₁, x₂, auxLit z true] :: cs)

/-- Split every clause in a CNF formula sequentially using disjoint fresh auxiliary indices. -/
def toExactThreeCNFGo (z : ℕ) : CNF → ℕ × CNF
  | [] => (z, [])
  | c :: rest =>
      let (z₁, cs₁) := splitClause z c
      let (z₂, cs₂) := toExactThreeCNFGo z₁ rest
      (z₂, cs₁ ++ cs₂)

/-- Convert any CNF formula into an equisatisfiable exact 3-CNF formula. -/
def toExactThreeCNF (φ : CNF) : CNF :=
  (toExactThreeCNFGo 0 φ).2

/-- A fixed unsatisfiable exact 3-CNF formula (used for malformed inputs). -/
def unsat3CNF : CNF :=
  (splitClause 0 []).2

private lemma splitClauseTail_exact3 (z : ℕ) (x₁ x₂ x₃ : Lit) (rest : List Lit) :
    CNF.IsExactThreeCNF (splitClause.splitClauseTail z x₁ x₂ x₃ rest).2 := by
  induction rest generalizing z x₁ x₂ x₃ with
  | nil =>
      intro c hc
      simp [splitClause.splitClauseTail] at hc
      subst hc; rfl
  | cons l rs ih =>
      intro c hc
      simp only [splitClause.splitClauseTail] at hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · rfl
      · exact ih (z + 1) (auxLit z false) x₃ (liftLit l) c hmem

lemma splitClause_exact3 (z : ℕ) (c : Clause) :
    CNF.IsExactThreeCNF (splitClause z c).2 := by
  match c with
  | [] => intro d hd; simp [splitClause] at hd; rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  | [l₁] => intro d hd; simp [splitClause] at hd; rcases hd with rfl|rfl|rfl|rfl <;> rfl
  | [l₁, l₂] => intro d hd; simp [splitClause] at hd; rcases hd with rfl|rfl <;> rfl
  | [l₁, l₂, l₃] => intro d hd; simp [splitClause] at hd; subst hd; rfl
  | l₁ :: l₂ :: l₃ :: l₄ :: rs =>
      exact splitClauseTail_exact3 z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rs)

lemma toExactThreeCNF_exact3 (φ : CNF) : (toExactThreeCNF φ).IsExactThreeCNF := by
  have hgo : ∀ z φ, CNF.IsExactThreeCNF (toExactThreeCNFGo z φ).2 := by
    intro z φ
    induction φ generalizing z with
    | nil => intro c hc; cases hc
    | cons c rs ih =>
        intro d hd
        simp only [toExactThreeCNFGo, List.mem_append] at hd
        rcases hd with h1 | h2
        · exact splitClause_exact3 z c d h1
        · exact ih (splitClause z c).1 d h2
  exact hgo 0 φ

lemma unsat3CNF_not_satisfiable : ¬ unsat3CNF.Satisfiable := by
  rintro ⟨α, hα⟩
  simp only [unsat3CNF, splitClause, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Lit.eval, auxLit, Bool.or_eq_true] at hα
  cases h1 : α 1 <;> cases h3 : α 3 <;> cases h5 : α 5 <;> simp [h1, h3, h5] at hα

private lemma splitClauseTail_fst_ge (z : ℕ) (x₁ x₂ x₃ : Lit) (rest : List Lit) :
    z ≤ (splitClause.splitClauseTail z x₁ x₂ x₃ rest).1 := by
  induction rest generalizing z x₁ x₂ x₃ with
  | nil => simp [splitClause.splitClauseTail]
  | cons l rs ih =>
      simp only [splitClause.splitClauseTail]
      exact le_trans (Nat.le_succ z) (ih (z + 1) (auxLit z false) x₃ (liftLit l))

private lemma splitClause_fst_ge (z : ℕ) (c : Clause) : z ≤ (splitClause z c).1 := by
  match c with
  | [] => simp [splitClause]
  | [_] => simp [splitClause]
  | [_, _] => simp [splitClause]
  | [_, _, _] => simp [splitClause]
  | _ :: _ :: _ :: _ :: rs => exact splitClauseTail_fst_ge z _ _ _ (_ :: rs)



/-- Evaluation of `splitClauseTail` preserves truth when we only care about indices
outside `[z, z')`. -/
private lemma splitClauseTail_sound (α : ℕ → Bool) (z : ℕ) (x₁ x₂ x₃ : Lit) (rest : List Lit)
    (h : (splitClause.splitClauseTail z x₁ x₂ x₃ rest).2.eval α = true) :
    (x₁.eval α || x₂.eval α || x₃.eval α || rest.any (fun l => (liftLit l).eval α)) = true := by
  induction rest generalizing z x₁ x₂ x₃ with
  | nil =>
      simpa [splitClause.splitClauseTail, CNF.eval, Clause.eval, Bool.or_assoc] using h
  | cons l rs ih =>
      simp only [splitClause.splitClauseTail, CNF.eval, List.all_cons, Bool.and_eq_true,
        Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at h
      have hhead : x₁.eval α = true ∨ x₂.eval α = true ∨ (auxLit z true).eval α = true := by
        simpa [Bool.or_eq_true, Bool.or_assoc] using h.1
      have htail := ih (z + 1) (auxLit z false) x₃ (liftLit l) h.2
      simp only [Bool.or_eq_true, List.any_cons, Bool.or_assoc] at htail ⊢
      rcases hhead with hx₁ | hx₂ | hz
      · left; exact hx₁
      · right; left; exact hx₂
      · rcases htail with hnz | hx₃ | hl | hrs
        · exfalso
          simp [Lit.eval, auxLit] at hz hnz
          rw [hz] at hnz; cases hnz
        · right; right; left; exact hx₃
        · right; right; right; left; exact hl
        · right; right; right; right; exact hrs

private lemma splitClauseTail_complete (α : ℕ → Bool) (z : ℕ) (x₁ x₂ x₃ : Lit) (rest : List Lit)
    (hx₁ : ∀ k, x₁.var = 2 * k + 1 → k < z)
    (hx₂ : ∀ k, x₂.var = 2 * k + 1 → k < z)
    (hx₃ : ∀ k, x₃.var = 2 * k + 1 → k < z)
    (hsat : (x₁.eval α || x₂.eval α || x₃.eval α ||
      rest.any (fun l => (liftLit l).eval α)) = true) :
    ∃ β : ℕ → Bool,
      (∀ v, (∀ k, z ≤ k → k < (splitClause.splitClauseTail z x₁ x₂ x₃ rest).1 →
        v ≠ 2 * k + 1) → β v = α v) ∧
      (splitClause.splitClauseTail z x₁ x₂ x₃ rest).2.eval β = true := by
  induction rest generalizing α z x₁ x₂ x₃ with
  | nil =>
      refine ⟨α, fun _ _ => rfl, ?_⟩
      simpa [splitClause.splitClauseTail, CNF.eval, Clause.eval, Bool.or_assoc] using hsat
  | cons l rs ih =>
      let tailLit : Bool := x₃.eval α || (liftLit l).eval α ||
        rs.any (fun r => (liftLit r).eval α)
      let α' : ℕ → Bool := Function.update α (2 * z + 1) tailLit
      have hge := splitClauseTail_fst_ge (z + 1) (auxLit z false) x₃ (liftLit l) rs
      have hne1 : x₁.var ≠ 2 * z + 1 := fun heq => by have := hx₁ z heq; omega
      have hne2 : x₂.var ≠ 2 * z + 1 := fun heq => by have := hx₂ z heq; omega
      have hne3 : x₃.var ≠ 2 * z + 1 := fun heq => by have := hx₃ z heq; omega
      have hev_ne : ∀ r : Lit, (liftLit r).var ≠ 2 * z + 1 := fun r heq => by
        dsimp [liftLit] at heq; omega
      have h1_eq : x₁.eval α' = x₁.eval α := by simp [Lit.eval, α', Function.update_of_ne hne1]
      have h2_eq : x₂.eval α' = x₂.eval α := by simp [Lit.eval, α', Function.update_of_ne hne2]
      have h3_eq : x₃.eval α' = x₃.eval α := by simp [Lit.eval, α', Function.update_of_ne hne3]
      have hl_eq : (liftLit l).eval α' = (liftLit l).eval α := by
        simp [Lit.eval, α', Function.update_of_ne (hev_ne l)]
      have hrs_eq : rs.any (fun r => (liftLit r).eval α') =
          rs.any (fun r => (liftLit r).eval α) := by
        congr 1; funext r; simp [Lit.eval, α', Function.update_of_ne (hev_ne r)]
      have hz_true : (auxLit z true).eval α' = tailLit := by simp [Lit.eval, auxLit, α']
      have hz_false : (auxLit z false).eval α' = !tailLit := by simp [Lit.eval, auxLit, α']
      have hsat_tail : ((auxLit z false).eval α' || x₃.eval α' || (liftLit l).eval α' ||
          rs.any (fun r => (liftLit r).eval α')) = true := by
        rw [hz_false, h3_eq, hl_eq, hrs_eq]
        cases h : tailLit <;> simp_all [tailLit, Bool.or_assoc]
      rcases ih α' (z + 1) (auxLit z false) x₃ (liftLit l)
        (fun k hk => by dsimp [auxLit] at hk; omega)
        (fun k hk => Nat.lt_succ_of_lt (hx₃ k hk))
        (fun k hk => by dsimp [liftLit] at hk; omega)
        hsat_tail with ⟨β, hβ_eq, hβ_eval⟩
      refine ⟨β, ?_, ?_⟩
      · intro v hv
        have hβ_α' : β v = α' v := hβ_eq v fun k hk1 hk2 =>
          hv k (by omega) (by simpa [splitClause.splitClauseTail] using hk2)
        rw [hβ_α']
        have hv_ne : v ≠ 2 * z + 1 := hv z le_rfl (by
          simp only [splitClause.splitClauseTail]; omega)
        simp [α', Function.update_of_ne hv_ne]
      · simp only [splitClause.splitClauseTail, CNF.eval, List.all_cons, Bool.and_eq_true,
          Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
        refine ⟨?_, hβ_eval⟩
        have h1β : x₁.eval β = x₁.eval α := by
          have := hβ_eq x₁.var (fun k hk1 _ heq => by have := hx₁ k heq; omega)
          rw [← h1_eq]; simp [Lit.eval, this]
        have h2β : x₂.eval β = x₂.eval α := by
          have := hβ_eq x₂.var (fun k hk1 _ heq => by have := hx₂ k heq; omega)
          rw [← h2_eq]; simp [Lit.eval, this]
        have hzβ : (auxLit z true).eval β = tailLit := by
          have := hβ_eq (2 * z + 1) (fun k hk1 _ heq => by omega)
          simp [Lit.eval, auxLit, this, α']
        simp only [Bool.or_eq_true, Bool.or_assoc] at hsat ⊢
        rcases hsat with hx1 | hx2 | hrest
        · left; rw [h1β]; exact hx1
        · right; left; rw [h2β]; exact hx2
        · right; right; rw [hzβ]; simpa [tailLit, Bool.or_assoc] using hrest


lemma splitClause_sound (α : ℕ → Bool) (z : ℕ) (c : Clause)
    (h : (splitClause z c).2.eval α = true) :
    c.eval (fun v => α (2 * v)) = true := by
  have hlift : ∀ l : Lit, (liftLit l).eval α = l.eval (fun v => α (2 * v)) := by
    intro l; cases l.pos <;> rfl
  match c with
  | [] =>
      simp only [splitClause, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Lit.eval, auxLit, Bool.or_eq_true] at h
      cases h0 : α (2 * z + 1) <;> cases h1 : α (2 * (z + 1) + 1) <;> cases h2 : α (2 * (z + 2) + 1) <;> simp [h0, h1, h2] at h
  | [l₁] =>
      simp only [splitClause, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Lit.eval, auxLit, Bool.or_eq_true] at h
      rw [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, ← hlift l₁]
      cases h0 : α (2 * z + 1) <;> cases h1 : α (2 * (z + 1) + 1) <;> simp_all [Lit.eval]
  | [l₁, l₂] =>
      simp only [splitClause, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Lit.eval, auxLit, Bool.or_eq_true] at h
      rw [Clause.eval, List.any_cons, List.any_cons, List.any_nil, Bool.or_false,
        ← hlift l₁, ← hlift l₂]
      cases h0 : α (2 * z + 1) <;> simp_all [Lit.eval, Bool.or_eq_true]
  | [l₁, l₂, l₃] =>
      simpa [splitClause, CNF.eval, Clause.eval, hlift] using h
  | l₁ :: l₂ :: l₃ :: l₄ :: rs =>
      have hs := splitClauseTail_sound α z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rs) h
      simpa [Clause.eval, hlift, Bool.or_assoc] using hs

lemma splitClause_complete (α : ℕ → Bool) (z : ℕ) (c : Clause)
    (hsat : c.eval (fun v => α (2 * v)) = true) :
    ∃ β : ℕ → Bool,
      (∀ v, (∀ k, z ≤ k → k < (splitClause z c).1 → v ≠ 2 * k + 1) → β v = α v) ∧
      (splitClause z c).2.eval β = true := by
  have hlift : ∀ (γ : ℕ → Bool) (l : Lit), (liftLit l).eval γ = l.eval (fun v => γ (2 * v)) := by
    intro γ l; cases l.pos <;> rfl
  match c with
  | [] => simp [Clause.eval] at hsat
  | [l₁] =>
      refine ⟨α, fun _ _ => rfl, ?_⟩
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, ← hlift α l₁] at hsat
      simp [splitClause, CNF.eval, Clause.eval, hsat]
  | [l₁, l₂] =>
      refine ⟨α, fun _ _ => rfl, ?_⟩
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, ← hlift α l₁,
        ← hlift α l₂, Bool.or_eq_true] at hsat
      simp only [splitClause, CNF.eval, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true]
      rcases hsat with h1 | h2
      · simp [h1]
      · simp [h2]
  | [l₁, l₂, l₃] =>
      refine ⟨α, fun _ _ => rfl, ?_⟩
      simpa [splitClause, CNF.eval, Clause.eval, hlift] using hsat
  | l₁ :: l₂ :: l₃ :: l₄ :: rs =>
      have hsat' : ((liftLit l₁).eval α || (liftLit l₂).eval α || (liftLit l₃).eval α ||
          (l₄ :: rs).any (fun l => (liftLit l).eval α)) = true := by
        simpa [Clause.eval, hlift, Bool.or_assoc] using hsat
      exact splitClauseTail_complete α z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rs)
        (fun k hk => by dsimp [liftLit] at hk; omega)
        (fun k hk => by dsimp [liftLit] at hk; omega)
        (fun k hk => by dsimp [liftLit] at hk; omega)
        hsat'

/-- Exact 3-CNF evaluation only depends on odd auxiliary variables in `[z, z')` plus even
variables. -/
private lemma splitClauseTail_eval_congr {α β : ℕ → Bool} (z : ℕ) (x₁ x₂ x₃ : Lit)
    (rest : List Lit)
    (heven : ∀ k, β (2 * k) = α (2 * k))
    (hx₁ : β x₁.var = α x₁.var) (hx₂ : β x₂.var = α x₂.var) (hx₃ : β x₃.var = α x₃.var)
    (hodd : ∀ k, z ≤ k → k < (splitClause.splitClauseTail z x₁ x₂ x₃ rest).1 →
      β (2 * k + 1) = α (2 * k + 1)) :
    (splitClause.splitClauseTail z x₁ x₂ x₃ rest).2.eval β =
      (splitClause.splitClauseTail z x₁ x₂ x₃ rest).2.eval α := by
  induction rest generalizing z x₁ x₂ x₃ with
  | nil =>
      simp [splitClause.splitClauseTail, CNF.eval, Clause.eval, Lit.eval, hx₁, hx₂, hx₃]
  | cons l rs ih =>
      have hge := splitClauseTail_fst_ge (z + 1) (auxLit z false) x₃ (liftLit l) rs
      have hz_eq : β (2 * z + 1) = α (2 * z + 1) :=
        hodd z le_rfl (by simp only [splitClause.splitClauseTail]; omega)
      have htail := ih (z + 1) (auxLit z false) x₃ (liftLit l)
        (by simp [auxLit, hz_eq]) hx₃ (by simp [liftLit, heven])
        (fun k hk1 hk2 => hodd k (by omega) (by simpa [splitClause.splitClauseTail] using hk2))
      simp only [splitClause.splitClauseTail, CNF.eval, List.all_cons, Clause.eval, List.any_cons,
        List.any_nil, Bool.or_false, Lit.eval, auxLit, hx₁, hx₂, hz_eq]
      exact congrArg _ htail

lemma splitClause_eval_congr {α β : ℕ → Bool} (z : ℕ) (c : Clause)
    (heven : ∀ k, β (2 * k) = α (2 * k))
    (hodd : ∀ k, z ≤ k → k < (splitClause z c).1 → β (2 * k + 1) = α (2 * k + 1)) :
    (splitClause z c).2.eval β = (splitClause z c).2.eval α := by
  match c with
  | [] =>
      have h0 : β (2 * z + 1) = α (2 * z + 1) := hodd z le_rfl (by simp [splitClause])
      have h1 : β (2 * (z + 1) + 1) = α (2 * (z + 1) + 1) := hodd (z + 1) (by omega) (by simp [splitClause])
      have h2 : β (2 * (z + 2) + 1) = α (2 * (z + 2) + 1) := hodd (z + 2) (by omega) (by simp [splitClause])
      simp [splitClause, CNF.eval, Clause.eval, Lit.eval, auxLit, h0, h1, h2]
  | [l₁] =>
      have h0 : β (2 * z + 1) = α (2 * z + 1) := hodd z le_rfl (by simp [splitClause])
      have h1 : β (2 * (z + 1) + 1) = α (2 * (z + 1) + 1) := hodd (z + 1) (by omega) (by simp [splitClause])
      simp [splitClause, CNF.eval, Clause.eval, Lit.eval, liftLit, auxLit, heven, h0, h1]
  | [l₁, l₂] =>
      have h0 : β (2 * z + 1) = α (2 * z + 1) := hodd z le_rfl (by simp [splitClause])
      simp [splitClause, CNF.eval, Clause.eval, Lit.eval, liftLit, auxLit, heven, h0]
  | [l₁, l₂, l₃] =>
      simp [splitClause, CNF.eval, Clause.eval, Lit.eval, liftLit, heven]
  | l₁ :: l₂ :: l₃ :: l₄ :: rs =>
      exact splitClauseTail_eval_congr z (liftLit l₁) (liftLit l₂) (liftLit l₃) (l₄ :: rs)
        heven (heven l₁.var) (heven l₂.var) (heven l₃.var) hodd

private lemma toExactThreeCNFGo_fst_ge (z : ℕ) (φ : CNF) :
    z ≤ (toExactThreeCNFGo z φ).1 := by
  induction φ generalizing z with
  | nil => simp [toExactThreeCNFGo]
  | cons c rs ih =>
      exact le_trans (splitClause_fst_ge z c) (ih (splitClause z c).1)

private lemma toExactThreeCNFGo_satisfiable_iff (z : ℕ) (φ : CNF) :
    φ.Satisfiable ↔ (toExactThreeCNFGo z φ).2.Satisfiable := by
  constructor
  · rintro ⟨α, hα⟩
    let α₀ : ℕ → Bool := fun v => α (v / 2)
    have hα₀ : ∀ v, α₀ (2 * v) = α v := fun v => by simp [α₀]
    have hbuild : ∀ (z : ℕ) (φ : CNF) (γ : ℕ → Bool),
        φ.eval (fun v => γ (2 * v)) = true →
        ∃ β : ℕ → Bool,
          (∀ v, (∀ k, z ≤ k → k < (toExactThreeCNFGo z φ).1 → v ≠ 2 * k + 1) → β v = γ v) ∧
          (toExactThreeCNFGo z φ).2.eval β = true := by
      intro z φ
      induction φ generalizing z with
      | nil =>
          intro γ _
          exact ⟨γ, fun _ _ => rfl, rfl⟩
      | cons c rs ih =>
          intro γ hsat
          simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hsat
          rcases splitClause_complete γ z c hsat.1 with ⟨γ₁, hγ₁_eq, hγ₁_eval⟩
          have hge1 := splitClause_fst_ge z c
          have hge2 := toExactThreeCNFGo_fst_ge (splitClause z c).1 rs
          have hγ₁_even : ∀ v, γ₁ (2 * v) = γ (2 * v) := fun v =>
            hγ₁_eq (2 * v) (fun k _ _ heq => by omega)
          have hsat_rs : CNF.eval (fun v => γ₁ (2 * v)) rs = true := by
            have : (fun v => γ₁ (2 * v)) = (fun v => γ (2 * v)) := funext hγ₁_even
            rw [this]; exact hsat.2
          rcases ih (splitClause z c).1 γ₁ hsat_rs with ⟨β, hβ_eq, hβ_eval⟩
          refine ⟨β, ?_, ?_⟩
          · intro v hv
            have h1 : β v = γ₁ v := hβ_eq v (fun k hk1 hk2 =>
              hv k (le_trans hge1 hk1) (by simpa [toExactThreeCNFGo] using hk2))
            have h2 : γ₁ v = γ v := hγ₁_eq v (fun k hk1 hk2 =>
              hv k hk1 (by simpa [toExactThreeCNFGo] using lt_of_lt_of_le hk2 hge2))
            exact h1.trans h2
          · simp only [toExactThreeCNFGo, CNF.eval, List.all_append, Bool.and_eq_true]
            refine ⟨?_, hβ_eval⟩
            change CNF.eval β (splitClause z c).2 = true
            rw [splitClause_eval_congr z c
              (fun k => hβ_eq (2 * k) (fun j _ _ heq => by omega))
              (fun k _ hk2 => hβ_eq (2 * k + 1) (fun j hj1 _ heq => by omega))]
            exact hγ₁_eval
    have hα_ev : φ.eval (fun v => α₀ (2 * v)) = true := by
      have : (fun v => α₀ (2 * v)) = α := funext hα₀
      rw [this]; exact hα
    rcases hbuild z φ α₀ hα_ev with ⟨β, _, hβ⟩
    exact ⟨β, hβ⟩
  · rintro ⟨β, hβ⟩
    refine ⟨fun v => β (2 * v), ?_⟩
    have hsound : ∀ z φ, (toExactThreeCNFGo z φ).2.eval β = true →
        φ.eval (fun v => β (2 * v)) = true := by
      intro z φ
      induction φ generalizing z with
      | nil => intro _; rfl
      | cons c rs ih =>
          intro h
          simp only [toExactThreeCNFGo, CNF.eval, List.all_append, Bool.and_eq_true] at h
          simp only [CNF.eval, List.all_cons, Bool.and_eq_true]
          exact ⟨splitClause_sound β z c h.1, ih (splitClause z c).1 h.2⟩
    exact hsound z φ hβ

/-- `toExactThreeCNF` preserves satisfiability. -/
theorem toExactThreeCNF_satisfiable_iff (φ : CNF) :
    φ.Satisfiable ↔ (toExactThreeCNF φ).Satisfiable :=
  toExactThreeCNFGo_satisfiable_iff 0 φ

end TruthMines.Core.Complexity.CookLevin
