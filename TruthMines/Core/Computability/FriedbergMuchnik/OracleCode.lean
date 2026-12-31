/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.TuringDegree

/-!
# Oracle Partial Recursive Codes, Step-Bounded Evaluation, and the Use Principle

This module defines an explicit Gödel numbering `OracleCode` for oracle partial recursive
functions, mirroring `Nat.Partrec.Code` with an additional `oracle` constructor, and establishes:

1. **Oracle Enumeration Theorem** (`turingReducible_iff_exists_code`):
   `f ≤ᵀ g ↔ ∃ c : OracleCode, evalOracle g c = f`, connecting `OracleCode` directly to
   Mathlib's `Nat.RecursiveIn` and `TuringReducible` (`≤ᵀ`).
2. **Kleene `T`-Predicate and Trace-Bounded Oracle Evaluation** (`isValidTrace`,
   `evalnBitmask`, `primrec_isValidTrace`, `primrec_evalnBitmask`):
   a primitive recursive derivation-tree verifier `isValidTrace mask t` for finite-bitmask
   oracles encoded via `Nat.testBit`, together with the trace-bounded bitmask evaluator
   `evalnBitmask s mask c n` that inspects oracle bits only at positions `< s`.
3. **Use Principle, Soundness, and Completeness** (`evalnBitmask_use`, `evalnBitmask_mono`,
   `evalnBitmask_sound_charPart`, `evalnBitmask_complete_charPart`):
   bridging finite-bitmask trace evaluation to characteristic partial functions `charPart P`
   of predicates `P : ℕ → Prop`.

## References

- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter II.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 3.
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable
open scoped Computability

namespace TruthMines.Core.Computability.FriedbergMuchnik

/-! ### Oracle partial recursive codes -/

/-- Codes for oracle partial recursive functions `ℕ →. ℕ`, extending `Nat.Partrec.Code` with an
explicit `oracle` query constructor. -/
inductive OracleCode : Type
  | zero : OracleCode
  | succ : OracleCode
  | left : OracleCode
  | right : OracleCode
  | oracle : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | rfind' : OracleCode → OracleCode
  deriving DecidableEq

compile_inductive% OracleCode

namespace OracleCode

instance instInhabited : Inhabited OracleCode := ⟨zero⟩

/-- Code for the constant function returning `n`. -/
protected def const : ℕ → OracleCode
  | 0 => zero
  | n + 1 => comp succ (OracleCode.const n)

/-- Code for the identity function `ℕ → ℕ`. -/
protected def id : OracleCode := pair left right

/-- Currying a binary-encoded code `c` with first argument `n`. -/
def curry (c : OracleCode) (n : ℕ) : OracleCode :=
  comp c (pair (OracleCode.const n) OracleCode.id)

/-- Embed an ordinary `Nat.Partrec.Code` (making no oracle calls) into `OracleCode`. -/
def ofCode : Nat.Partrec.Code → OracleCode
  | .zero => zero
  | .succ => succ
  | .left => left
  | .right => right
  | .pair cf cg => pair (ofCode cf) (ofCode cg)
  | .comp cf cg => comp (ofCode cf) (ofCode cg)
  | .prec cf cg => prec (ofCode cf) (ofCode cg)
  | .rfind' cf => rfind' (ofCode cf)

/-- Replace every `oracle` leaf in `c` with the oracle code `d`. -/
def substOracle (c d : OracleCode) : OracleCode :=
  match c with
  | zero => zero
  | succ => succ
  | left => left
  | right => right
  | oracle => d
  | pair cf cg => pair (cf.substOracle d) (cg.substOracle d)
  | comp cf cg => comp (cf.substOracle d) (cg.substOracle d)
  | prec cf cg => prec (cf.substOracle d) (cg.substOracle d)
  | rfind' cf => rfind' (cf.substOracle d)

/-- Gödel encoding of `OracleCode` as a natural number using 5 base tags (`0..4`) and
mod-4 / div-4 compound tags (`4 * payload + 5..8`). -/
def encodeCode : OracleCode → ℕ
  | zero => 0
  | succ => 1
  | left => 2
  | right => 3
  | oracle => 4
  | pair cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5
  | comp cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6
  | prec cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7
  | rfind' cf => 4 * encodeCode cf + 8

/-- Decoder inverse to `encodeCode`, dispatching on `n < 5` and `(n - 5) % 4`. -/
def ofNatCode (n : ℕ) : OracleCode :=
  if h : n < 5 then
    match n with
    | 0 => zero
    | 1 => succ
    | 2 => left
    | 3 => right
    | _ => oracle
  else
    let tag := (n - 5) % 4
    let payload := (n - 5) / 4
    have hpayload : payload < n := by omega
    have _h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
    have _h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
    if tag = 0 then
      pair (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else if tag = 1 then
      comp (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else if tag = 2 then
      prec (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else
      rfind' (ofNatCode payload)

private theorem encodeCode_ofNatCode : ∀ n, encodeCode (ofNatCode n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 5
    · unfold ofNatCode
      simp only [hlt, ↓reduceDIte]
      rcases n with _ | _ | _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    · unfold ofNatCode
      simp only [hlt, ↓reduceDIte]
      set payload := (n - 5) / 4
      have hpayload : payload < n := by omega
      have h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
      have h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
      have hcases : (n - 5) % 4 = 0 ∨ (n - 5) % 4 = 1 ∨ (n - 5) % 4 = 2 ∨ (n - 5) % 4 = 3 := by
        omega
      rcases hcases with htag | htag | htag | htag
      · simp only [htag, ↓reduceIte, encodeCode, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · simp only [htag, Nat.one_ne_zero, ↓reduceIte, encodeCode, ih _ h1, ih _ h2,
          Nat.pair_unpair]; omega
      · simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, encodeCode,
          ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, encodeCode,
          ih _ hpayload]; omega

private theorem ofNatCode_encodeCode (c : OracleCode) : ofNatCode (encodeCode c) = c := by
  induction c with
  | zero | succ | left | right | oracle =>
    unfold encodeCode ofNatCode; rfl
  | pair cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg)) % 4 = 0 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg)) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, ↓reduceIte, Nat.unpair_pair, ihf, ihg]
  | comp cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1 := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1) % 4 = 1 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, Nat.one_ne_zero, ↓reduceIte,
      Nat.unpair_pair, ihf, ihg]
  | prec cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2 := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2) % 4 = 2 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      ↓reduceIte, Nat.unpair_pair, ihf, ihg]
  | rfind' cf ihf =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * encodeCode cf + 8 < 5 := by omega
    have hsub : 4 * encodeCode cf + 8 - 5 = 4 * encodeCode cf + 3 := by omega
    have hmod : (4 * encodeCode cf + 3) % 4 = 3 := by omega
    have hdiv : (4 * encodeCode cf + 3) / 4 = encodeCode cf := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      ↓reduceIte, ihf]

instance instDenumerable : Denumerable OracleCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := private ofNatCode_encodeCode
      right_inv := private encodeCode_ofNatCode }

theorem encodeCode_eq : encode = encodeCode := rfl
theorem ofNatCode_eq : ofNat OracleCode = ofNatCode := rfl

section PrimrecConstructors
open Primrec

private theorem primrec_binTag (k : ℕ) :
    Primrec fun p : OracleCode × OracleCode =>
      4 * Nat.pair (encode p.1) (encode p.2) + k :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)))
    (Primrec.const k)

theorem primrec₂_pair : Primrec₂ pair := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 5).of_eq fun _ => rfl

theorem primrec₂_comp : Primrec₂ comp := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 6).of_eq fun _ => rfl

theorem primrec₂_prec : Primrec₂ prec := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 7).of_eq fun _ => rfl

theorem primrec_rfind' : Primrec rfind' := by
  refine Primrec.encode_iff.1 ?_
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
    (Primrec.const 8)).of_eq fun _ => rfl

/-- Structural recursion on `OracleCode` is primitive recursive, proved directly via strong
recursion on `encode c` using the mod-4 / div-4 tag decomposition. -/
theorem primrec_recOn {α σ} [Primcodable α] [Primcodable σ]
    {c : α → OracleCode} (hc : Primrec c)
    {z : α → σ} (hz : Primrec z)
    {s : α → σ} (hs : Primrec s)
    {l : α → σ} (hl : Primrec l)
    {r : α → σ} (hr : Primrec r)
    {o : α → σ} (ho : Primrec o)
    {pr : α → OracleCode → OracleCode → σ → σ → σ}
    (hpr : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      pr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {co : α → OracleCode → OracleCode → σ → σ → σ}
    (hco : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      co a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {pc : α → OracleCode → OracleCode → σ → σ → σ}
    (hpc : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      pc a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {rf : α → OracleCode → σ → σ}
    (hrf : Primrec fun a : α × OracleCode × σ => rf a.1 a.2.1 a.2.2) :
    let F (a : α) (c : OracleCode) : σ :=
      OracleCode.recOn c (z a) (s a) (l a) (r a) (o a) (pr a) (co a) (pc a) (rf a)
    Primrec fun a => F a (c a) := by
  intro F
  let step : α × List σ → Option σ := fun p =>
    let a := p.1
    let hist := p.2
    let n := hist.length
    if n = 0 then some (z a)
    else if n = 1 then some (s a)
    else if n = 2 then some (l a)
    else if n = 3 then some (r a)
    else if n = 4 then some (o a)
    else
      let tag := (n - 5) % 4
      let payload := (n - 5) / 4
      if tag = 3 then
        (hist[payload]?).map fun h0 => rf a (ofNat OracleCode payload) h0
      else
        (hist[payload.unpair.1]?).bind fun h1 =>
          (hist[payload.unpair.2]?).map fun h2 =>
            let c1 := ofNat OracleCode payload.unpair.1
            let c2 := ofNat OracleCode payload.unpair.2
            if tag = 0 then pr a c1 c2 h1 h2
            else if tag = 1 then co a c1 c2 h1 h2
            else pc a c1 c2 h1 h2
  have ha : Primrec (fun p : α × List σ => p.1) := Primrec.fst
  have hhist : Primrec (fun p : α × List σ => p.2) := Primrec.snd
  have hn : Primrec (fun p : α × List σ => p.2.length) := Primrec.list_length.comp hhist
  have hshift : Primrec (fun p : α × List σ => p.2.length - 5) :=
    Primrec.nat_sub.comp hn (Primrec.const 5)
  have htag : Primrec (fun p : α × List σ => (p.2.length - 5) % 4) :=
    Primrec.nat_mod.comp hshift (Primrec.const 4)
  have hpay : Primrec (fun p : α × List σ => (p.2.length - 5) / 4) :=
    Primrec.nat_div.comp hshift (Primrec.const 4)
  have hpay1 : Primrec (fun p : α × List σ => ((p.2.length - 5) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have hpay2 : Primrec (fun p : α × List σ => ((p.2.length - 5) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hrf_branch : Primrec fun p : α × List σ =>
      (p.2[(p.2.length - 5) / 4]?).map fun h0 =>
        rf p.1 (ofNat OracleCode ((p.2.length - 5) / 4)) h0 := by
    refine Primrec.option_map (Primrec.list_getElem?.comp hhist hpay) (Primrec₂.mk ?_)
    exact hrf.comp <|
      (ha.comp Primrec.fst).pair <|
        ((Primrec.ofNat OracleCode).comp (hpay.comp Primrec.fst)).pair Primrec.snd
  have hbin_branch : Primrec fun p : α × List σ =>
      (p.2[((p.2.length - 5) / 4).unpair.1]?).bind fun h1 =>
        (p.2[((p.2.length - 5) / 4).unpair.2]?).map fun h2 =>
          let c1 := ofNat OracleCode ((p.2.length - 5) / 4).unpair.1
          let c2 := ofNat OracleCode ((p.2.length - 5) / 4).unpair.2
          if (p.2.length - 5) % 4 = 0 then pr p.1 c1 c2 h1 h2
          else if (p.2.length - 5) % 4 = 1 then co p.1 c1 c2 h1 h2
          else pc p.1 c1 c2 h1 h2 := by
    refine Primrec.option_bind (Primrec.list_getElem?.comp hhist hpay1) (Primrec₂.mk ?_)
    refine Primrec.option_map
      (Primrec.list_getElem?.comp (hhist.comp Primrec.fst) (hpay2.comp Primrec.fst))
      (Primrec₂.mk ?_)
    have hp0 : Primrec (fun q : ((α × List σ) × σ) × σ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hargs : Primrec fun q : ((α × List σ) × σ) × σ =>
        (q.1.1.1,
         ofNat OracleCode ((q.1.1.2.length - 5) / 4).unpair.1,
         ofNat OracleCode ((q.1.1.2.length - 5) / 4).unpair.2,
         q.1.2, q.2) :=
      (ha.comp hp0).pair <|
        ((Primrec.ofNat OracleCode).comp (hpay1.comp hp0)).pair <|
          ((Primrec.ofNat OracleCode).comp (hpay2.comp hp0)).pair <|
            (Primrec.snd.comp Primrec.fst).pair Primrec.snd
    exact Primrec.ite (Primrec.eq.comp (htag.comp hp0) (Primrec.const 0)) (hpr.comp hargs)
      (Primrec.ite (Primrec.eq.comp (htag.comp hp0) (Primrec.const 1)) (hco.comp hargs)
        (hpc.comp hargs))
  have hstep : Primrec₂ (fun a hist => step (a, hist)) := by
    refine Primrec₂.mk ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.option_some.comp (hz.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.option_some.comp (hs.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 2)) (Primrec.option_some.comp (hl.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 3)) (Primrec.option_some.comp (hr.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 4)) (Primrec.option_some.comp (ho.comp ha)) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hrf_branch hbin_branch
  have hrec : Primrec fun p : α × ℕ => F p.1 (ofNat OracleCode p.2) := by
    refine Primrec.nat_strong_rec (fun a n => F a (ofNat OracleCode n)) hstep ?_
    intro a n
    dsimp only [step]
    have hlen : ((List.range n).map fun k => F a (ofNat OracleCode k)).length = n := by simp
    rw [hlen]
    by_cases hlt : n < 5
    · rcases n with _ | _ | _ | _ | _ | n
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · omega
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hne2 : n ≠ 2 := by omega
      have hne3 : n ≠ 3 := by omega
      have hne4 : n ≠ 4 := by omega
      simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
      set payload := (n - 5) / 4
      have hpayload : payload < n := by omega
      have h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
      have h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
      have hget : ∀ k, k < n →
          ((List.range n).map fun j => F a (ofNat OracleCode j))[k]? =
            some (F a (ofNat OracleCode k)) := fun k hk => by
        rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_map, List.getElem_range]
      have hcases : (n - 5) % 4 = 0 ∨ (n - 5) % 4 = 1 ∨ (n - 5) % 4 = 2 ∨ (n - 5) % 4 = 3 := by
        omega
      rcases hcases with htag | htag | htag | htag
      · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, ↓reduceIte, F, ofNatCode_eq]
        rfl
      · simp only [htag, Nat.reduceEqDiff, Nat.one_ne_zero, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, Nat.one_ne_zero, ↓reduceIte, F, ofNatCode_eq]
        rfl
      · simp only [htag, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          F, ofNatCode_eq]
        rfl
      · simp only [htag, ↓reduceIte, hget _ hpayload, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          F, ofNatCode_eq]
        rfl
  exact (hrec.comp (Primrec.id.pair (Primrec.encode.comp hc))).of_eq fun a => by
    simp [Denumerable.ofNat_encode]

theorem primrec_const : Primrec OracleCode.const := by
  have hstep : Primrec₂ (fun (_ : ℕ) (q : ℕ × OracleCode) => comp succ q.2) :=
    primrec₂_comp.comp (_root_.Primrec.const succ) (Primrec.snd.comp Primrec.snd)
  have hrec := Primrec.nat_rec (_root_.Primrec.const zero) hstep
  refine (hrec.comp Primrec.id Primrec.id).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [id_eq] at ih
    exact congrArg (comp succ) ih

theorem primrec₂_curry : Primrec₂ curry := by
  have hconst : Primrec (fun p : OracleCode × ℕ => OracleCode.const p.2) :=
    primrec_const.comp Primrec.snd
  have harg : Primrec (fun p : OracleCode × ℕ => pair (OracleCode.const p.2) OracleCode.id) :=
    primrec₂_pair.comp hconst (_root_.Primrec.const OracleCode.id)
  exact primrec₂_comp.comp Primrec.fst harg

theorem primrec_substOracle (d : OracleCode) : Primrec (fun c : OracleCode => c.substOracle d) := by
  refine (primrec_recOn Primrec.id
    (_root_.Primrec.const zero)
    (_root_.Primrec.const succ)
    (_root_.Primrec.const left)
    (_root_.Primrec.const right)
    (_root_.Primrec.const d)
    (pr := fun _ _ _ hf hg => pair hf hg)
      (primrec₂_pair.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (co := fun _ _ _ hf hg => comp hf hg)
      (primrec₂_comp.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (pc := fun _ _ _ hf hg => prec hf hg)
      (primrec₂_prec.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (rf := fun _ _ hf => rfind' hf)
      (primrec_rfind'.comp (snd.comp snd))).of_eq fun c => ?_
  dsimp only [id_eq]
  induction c with
  | zero | succ | left | right | oracle => rfl
  | pair cf cg ihf ihg => exact congrArg₂ pair ihf ihg
  | comp cf cg ihf ihg => exact congrArg₂ comp ihf ihg
  | prec cf cg ihf ihg => exact congrArg₂ prec ihf ihg
  | rfind' cf ihf => exact congrArg rfind' ihf

end PrimrecConstructors

end OracleCode

/-! ### Oracle evaluation and the Oracle Enumeration Theorem -/

/-- Explicit step-by-step partial primitive recursion helper for `evalOracle`. -/
def evalOraclePrec (base step : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => base a
  | k + 1 => (evalOraclePrec base step a k).bind fun acc => step (Nat.pair a (Nat.pair k acc))

/-- Interpretation of an `OracleCode` relative to a partial oracle `g : ℕ →. ℕ`. -/
def evalOracle (g : ℕ →. ℕ) : OracleCode → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun x => Part.some (x + 1)
  | .left => fun x => Part.some x.unpair.1
  | .right => fun x => Part.some x.unpair.2
  | .oracle => g
  | .pair cf cg => fun x =>
      (evalOracle g cf x).bind fun u =>
        (evalOracle g cg x).map fun v => Nat.pair u v
  | .comp cf cg => fun x =>
      (evalOracle g cg x).bind (evalOracle g cf)
  | .prec cf cg => fun x =>
      evalOraclePrec (evalOracle g cf) (evalOracle g cg) x.unpair.1 x.unpair.2
  | .rfind' cf => fun x =>
      let a := x.unpair.1
      let m := x.unpair.2
      (Nat.rfind fun k =>
        (evalOracle g cf (Nat.pair a (k + m))).map fun v => decide (v = 0)).map (· + m)

@[simp]
theorem evalOracle_const (g : ℕ →. ℕ) : ∀ n m, evalOracle g (OracleCode.const n) m = Part.some n
  | 0, _ => rfl
  | n + 1, m => by
    simp [OracleCode.const, evalOracle, evalOracle_const g n m]

@[simp]
theorem evalOracle_id (g : ℕ →. ℕ) (n : ℕ) : evalOracle g OracleCode.id n = Part.some n := by
  simp [OracleCode.id, evalOracle]

@[simp]
theorem evalOracle_curry (g : ℕ →. ℕ) (c : OracleCode) (n x : ℕ) :
    evalOracle g (c.curry n) x = evalOracle g c (Nat.pair n x) := by
  simp only [OracleCode.curry, evalOracle, evalOracle_const, evalOracle_id,
    Part.bind_some, Part.map_some]
  exact Part.ext fun y => by
    change y ∈ (Part.some (Nat.pair n x)).bind (fun z => evalOracle g c z) ↔ _
    simp

theorem evalOracle_substOracle (g : ℕ →. ℕ) (d c : OracleCode) :
    evalOracle g (c.substOracle d) = evalOracle (evalOracle g d) c := by
  induction c with
  | zero | succ | left | right | oracle => rfl
  | pair cf cg ihf ihg =>
    funext n; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | comp cf cg ihf ihg =>
    funext n; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | prec cf cg ihf ihg =>
    funext p; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | rfind' cf ihf =>
    funext p; simp only [OracleCode.substOracle, evalOracle, ihf]

/-- Shifted minimization preserves `Nat.RecursiveIn`. -/
theorem nat_recursiveIn_rfind' {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O
      (Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun k => k = 0) <$> f (Nat.pair a (n + m))).map (· + m)) := by
  have harg : Nat.Primrec fun q : ℕ =>
      Nat.pair (Nat.unpair (Nat.unpair q).1).1 ((Nat.unpair q).2 + (Nat.unpair (Nat.unpair q).1).2) := by
    rw [← Primrec.nat_iff]
    exact Primrec₂.natPair.comp
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
  have hinner : Nat.RecursiveIn O fun q =>
      f (Nat.pair (Nat.unpair (Nat.unpair q).1).1 ((Nat.unpair q).2 + (Nat.unpair (Nat.unpair q).1).2)) :=
    (hf.comp harg.recursiveIn).of_eq fun q => Part.ext fun y => by
      change y ∈ (Part.some _).bind (fun z => f z) ↔ _
      simp
  have hrf : Nat.RecursiveIn O fun p =>
      Nat.rfind fun n => (fun k => k = 0) <$> f (Nat.pair p.unpair.1 (n + p.unpair.2)) :=
    (Nat.RecursiveIn.rfind hinner).of_eq fun p => by simp
  have hadd : Nat.RecursiveIn O (fun q => (q.unpair.1 + q.unpair.2 : ℕ)) :=
    Nat.Primrec.add.recursiveIn
  refine (hadd.comp (hrf.pair Nat.RecursiveIn.right)).of_eq fun p => ?_
  ext x
  simp [Nat.unpaired, Seq.seq, Part.map_eq_map, Part.bind_eq_bind, Part.mem_bind_iff,
    Part.mem_map_iff, eq_comm]

private theorem evalOraclePrec_eq_natRec (base step : ℕ →. ℕ) (a : ℕ) :
    ∀ k, evalOraclePrec base step a k =
      Nat.rec (base a) (fun y ih => ih.bind fun i => step (Nat.pair a (Nat.pair y i))) k
  | 0 => rfl
  | k + 1 => by
    simp only [evalOraclePrec, evalOraclePrec_eq_natRec base step a k]

/-- Every `OracleCode` evaluates to a function in `Nat.RecursiveIn {g}`. -/
theorem evalOracle_recursiveIn (g : ℕ →. ℕ) (c : OracleCode) :
    Nat.RecursiveIn {g} (evalOracle g c) := by
  induction c with
  | zero => exact Nat.RecursiveIn.zero.of_eq fun _ => rfl
  | succ => exact Nat.RecursiveIn.succ.of_eq fun _ => rfl
  | left => exact Nat.RecursiveIn.left.of_eq fun _ => rfl
  | right => exact Nat.RecursiveIn.right.of_eq fun _ => rfl
  | oracle => exact Nat.RecursiveIn.oracle g (by simp)
  | pair _ _ ih₁ ih₂ =>
    exact (ih₁.pair ih₂).of_eq fun x => Part.ext fun y => by
      simp [evalOracle, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  | comp _ _ ih₁ ih₂ =>
    exact (ih₁.comp ih₂).of_eq fun x => by
      simp [evalOracle, Bind.bind]
  | prec _ _ ih₁ ih₂ =>
    exact (ih₁.prec ih₂).of_eq fun x => by
      simpa [evalOracle, Nat.unpaired, Part.bind_eq_bind] using
        (evalOraclePrec_eq_natRec (evalOracle g _) (evalOracle g _) x.unpair.1 x.unpair.2).symm
  | rfind' _ ih =>
    exact (nat_recursiveIn_rfind' ih).of_eq fun x => by
      simp [evalOracle, Nat.unpaired, Part.map_eq_map]

/-- Every function in `Nat.RecursiveIn {g}` is realized by some `OracleCode`. -/
theorem exists_code_of_recursiveIn {g f : ℕ →. ℕ} (hf : Nat.RecursiveIn {g} f) :
    ∃ c : OracleCode, evalOracle g c = f := by
  induction hf with
  | zero => exact ⟨.zero, funext fun _ => rfl⟩
  | succ => exact ⟨.succ, funext fun _ => rfl⟩
  | left => exact ⟨.left, funext fun _ => rfl⟩
  | right => exact ⟨.right, funext fun _ => rfl⟩
  | oracle h hh =>
    have hEq : h = g := Set.mem_singleton_iff.mp hh
    exact ⟨.oracle, by simpa [evalOracle] using hEq.symm⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁⟩ := ih₁
    obtain ⟨c₂, h₂⟩ := ih₂
    refine ⟨.pair c₁ c₂, funext fun x => Part.ext fun y => ?_⟩
    simp [evalOracle, h₁, h₂, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁⟩ := ih₁
    obtain ⟨c₂, h₂⟩ := ih₂
    exact ⟨.comp c₁ c₂, funext fun x => by simp [evalOracle, h₁, h₂, Bind.bind]⟩
  | prec _ _ ih₁ ih₂ =>
    obtain ⟨c₁, h₁⟩ := ih₁
    obtain ⟨c₂, h₂⟩ := ih₂
    refine ⟨.prec c₁ c₂, funext fun x => ?_⟩
    simpa [evalOracle, h₁, h₂, Nat.unpaired, Part.bind_eq_bind] using
      evalOraclePrec_eq_natRec _ _ x.unpair.1 x.unpair.2
  | rfind _ ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨.comp (.rfind' c) (.pair OracleCode.id .zero), ?_⟩
    funext a
    ext v
    simp [evalOracle, hc, OracleCode.id, Part.map_eq_map, Part.mem_map_iff]

/-- **Oracle Enumeration Theorem**: a partial function `f : ℕ →. ℕ` is Turing reducible to `g`
if and only if `f` is the evaluation of some `OracleCode` relative to oracle `g`. -/
theorem turingReducible_iff_exists_code {f g : ℕ →. ℕ} :
    f ≤ᵀ g ↔ ∃ c : OracleCode, evalOracle g c = f := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  exact ⟨exists_code_of_recursiveIn, fun ⟨c, hc⟩ => hc ▸ evalOracle_recursiveIn g c⟩

/-! ### Bitmask operations -/

theorem primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem bodd_eq_mod_two_bne_zero : ∀ n : ℕ, n.bodd = (n % 2 != 0)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.bodd_succ, bodd_eq_mod_two_bne_zero n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem primrec₂_testBit : Primrec₂ Nat.testBit :=
  (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst
    (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))).of_eq fun p => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    exact bodd_eq_mod_two_bne_zero _

/-- Set bit `x` of natural-number bitmask `mask` to `1`. -/
def setBit (mask x : ℕ) : ℕ :=
  if mask.testBit x then mask else mask + 2 ^ x

theorem primrec₂_setBit : Primrec₂ setBit :=
  (Primrec.cond primrec₂_testBit Primrec.fst
    (Primrec.nat_add.comp Primrec.fst
      (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))).of_eq fun p => by
    simp [setBit, Bool.cond_eq_ite]

private theorem add_two_pow_eq_or_of_testBit_false :
    ∀ {mask x : ℕ}, mask.testBit x = false → mask + 2 ^ x = mask ||| 2 ^ x
  | mask, 0, hx => by
    have hmod : mask % 2 = 0 := by
      have h0 : mask.testBit 0 = (mask % 2 != 0) := by
        simp [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      rw [h0] at hx
      rcases Nat.mod_two_eq_zero_or_one mask with h | h
      · exact h
      · simp [h] at hx
    have heven : mask = 2 * (mask / 2) := by omega
    rw [heven, pow_zero]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (2 * (mask / 2) + 1) / 2 = mask / 2 := by omega
      have h2 : (2 * (mask / 2)) / 2 = mask / 2 := by omega
      simp [h1, h2]
  | mask, x + 1, hx => by
    have hx' : (mask / 2).testBit x = false := by
      simpa [Nat.testBit_succ] using hx
    have ih := add_two_pow_eq_or_of_testBit_false hx'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp [Nat.add_mod, pow_succ, Nat.mul_mod_left]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (mask + 2 ^ (x + 1)) / 2 = mask / 2 + 2 ^ x := by
        rw [pow_succ, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hdiv2 : 2 ^ (x + 1) / 2 = 2 ^ x := by
        rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [hdiv, hdiv2, ih, Nat.testBit_or]

theorem testBit_setBit (mask x y : ℕ) :
    (setBit mask x).testBit y = (decide (x = y) || mask.testBit y) := by
  unfold setBit
  by_cases hx : mask.testBit x = true
  · simp only [hx, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]
  · have hxf : mask.testBit x = false := Bool.eq_false_iff.2 hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    rw [add_two_pow_eq_or_of_testBit_false hxf, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

/-! ### Kleene derivation-tree `T`-predicate and bitmask-bounded evaluation -/

/-- Pack a derivation-tree node `(c, x, y, payload)` into a positive natural number strictly
larger than `x`, `y`, `payload`, and both halves of `payload.unpair`. -/
def packTrace (c : OracleCode) (x y payload : ℕ) : ℕ :=
  Nat.pair (Nat.pair (OracleCode.encodeCode c) x) (Nat.pair y payload) + 1

/-- Encoded `OracleCode` stored in a trace number `t`. -/
def traceCode (t : ℕ) : ℕ := (t - 1).unpair.1.unpair.1

/-- Input argument stored in a trace number `t`. -/
def traceInput (t : ℕ) : ℕ := (t - 1).unpair.1.unpair.2

/-- Output value stored in a trace number `t`. -/
def traceOutput (t : ℕ) : ℕ := (t - 1).unpair.2.unpair.1

/-- Sub-trace payload stored in a trace number `t`. -/
def tracePayload (t : ℕ) : ℕ := (t - 1).unpair.2.unpair.2

theorem packTrace_pos (c : OracleCode) (x y payload : ℕ) :
    0 < packTrace c x y payload :=
  Nat.succ_pos _

theorem traceCode_packTrace (c : OracleCode) (x y payload : ℕ) :
    traceCode (packTrace c x y payload) = OracleCode.encodeCode c := by
  simp [traceCode, packTrace]

theorem traceInput_packTrace (c : OracleCode) (x y payload : ℕ) :
    traceInput (packTrace c x y payload) = x := by
  simp [traceInput, packTrace]

theorem traceOutput_packTrace (c : OracleCode) (x y payload : ℕ) :
    traceOutput (packTrace c x y payload) = y := by
  simp [traceOutput, packTrace]

theorem tracePayload_packTrace (c : OracleCode) (x y payload : ℕ) :
    tracePayload (packTrace c x y payload) = payload := by
  simp [tracePayload, packTrace]

theorem traceInput_lt {t : ℕ} (ht : 0 < t) : traceInput t < t := by
  have h1 : (t - 1).unpair.1.unpair.2 ≤ (t - 1).unpair.1 := Nat.unpair_right_le _
  have h2 : (t - 1).unpair.1 ≤ t - 1 := Nat.unpair_left_le _
  have h3 : t - 1 < t := Nat.sub_lt ht (by decide)
  exact lt_of_le_of_lt (le_trans h1 h2) h3

theorem tracePayload_lt {t : ℕ} (ht : 0 < t) : tracePayload t < t := by
  have h1 : (t - 1).unpair.2.unpair.2 ≤ (t - 1).unpair.2 := Nat.unpair_right_le _
  have h2 : (t - 1).unpair.2 ≤ t - 1 := Nat.unpair_right_le _
  have h3 : t - 1 < t := Nat.sub_lt ht (by decide)
  exact lt_of_le_of_lt (le_trans h1 h2) h3

theorem tracePayload_left_lt {t : ℕ} (ht : 0 < t) : (tracePayload t).unpair.1 < t :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (tracePayload_lt ht)

theorem tracePayload_right_lt {t : ℕ} (ht : 0 < t) : (tracePayload t).unpair.2 < t :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (tracePayload_lt ht)

private theorem primrec_traceCode : Primrec traceCode :=
  Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp <| Primrec.unpair.comp <|
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

private theorem primrec_traceInput : Primrec traceInput :=
  Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp <| Primrec.unpair.comp <|
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

private theorem primrec_traceOutput : Primrec traceOutput :=
  Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp <|
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

private theorem primrec_tracePayload : Primrec tracePayload :=
  Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.snd.comp <| Primrec.unpair.comp <|
    Primrec.nat_sub.comp Primrec.id (Primrec.const 1)

/-- Local verification rule for a single derivation-tree node `t` given validity flags `b₁, b₂`
for its two unpacked sub-traces `(tracePayload t).unpair.1` and `(tracePayload t).unpair.2`. -/
def checkTraceNode (mask t : ℕ) (b₁ b₂ : Bool) : Bool :=
  if t = 0 then false
  else
    let code := traceCode t
    let x := traceInput t
    let y := traceOutput t
    let pay := tracePayload t
    let t₁ := pay.unpair.1
    let t₂ := pay.unpair.2
    let y₁ := traceOutput t₁
    let y₂ := traceOutput t₂
    if code = 0 then
      decide (y = 0) && decide (pay = 0)
    else if code = 1 then
      decide (y = x + 1) && decide (pay = 0)
    else if code = 2 then
      decide (y = x.unpair.1) && decide (pay = 0)
    else if code = 3 then
      decide (y = x.unpair.2) && decide (pay = 0)
    else if code = 4 then
      decide (y = if mask.testBit x then 1 else 0) && decide (pay = 0)
    else
      let tag := (code - 5) % 4
      let cpay := (code - 5) / 4
      let c₁ := cpay.unpair.1
      let c₂ := cpay.unpair.2
      if tag = 0 then
        b₁ && b₂ &&
          decide (traceCode t₁ = c₁) && decide (traceInput t₁ = x) &&
          decide (traceCode t₂ = c₂) && decide (traceInput t₂ = x) &&
          decide (y = Nat.pair y₁ y₂)
      else if tag = 1 then
        b₂ && b₁ &&
          decide (traceCode t₂ = c₂) && decide (traceInput t₂ = x) &&
          decide (traceCode t₁ = c₁) && decide (traceInput t₁ = y₂) &&
          decide (y = y₁)
      else if tag = 2 then
        if x.unpair.2 = 0 then
          b₁ &&
            decide (traceCode t₁ = c₁) && decide (traceInput t₁ = x.unpair.1) &&
            decide (t₂ = 0) && decide (y = y₁)
        else
          b₁ && b₂ &&
            decide (traceCode t₁ = code) &&
            decide (traceInput t₁ = Nat.pair x.unpair.1 (x.unpair.2 - 1)) &&
            decide (traceCode t₂ = c₂) &&
            decide (traceInput t₂ = Nat.pair x.unpair.1 (Nat.pair (x.unpair.2 - 1) y₁)) &&
            decide (y = y₂)
      else
        if y₁ = 0 then
          b₁ &&
            decide (traceCode t₁ = cpay) && decide (traceInput t₁ = x) &&
            decide (t₂ = 0) && decide (y = x.unpair.2)
        else
          b₁ && b₂ &&
            decide (traceCode t₁ = cpay) && decide (traceInput t₁ = x) &&
            decide (traceCode t₂ = code) &&
            decide (traceInput t₂ = Nat.pair x.unpair.1 (x.unpair.2 + 1)) &&
            decide (y = y₂)

/-- Kleene `T`-predicate: `isValidTrace mask t = true` iff `t` encodes a valid evaluation
derivation tree for `OracleCode.ofNatCode (traceCode t)` on input `traceInput t` with output
`traceOutput t` against the bitmask oracle `mask`. -/
def isValidTrace (mask t : ℕ) : Bool :=
  if ht : t = 0 then false
  else
    have hpos : 0 < t := Nat.pos_of_ne_zero ht
    have _h₁ : (tracePayload t).unpair.1 < t := tracePayload_left_lt hpos
    have _h₂ : (tracePayload t).unpair.2 < t := tracePayload_right_lt hpos
    checkTraceNode mask t
      (isValidTrace mask (tracePayload t).unpair.1)
      (isValidTrace mask (tracePayload t).unpair.2)

theorem isValidTrace_zero (mask : ℕ) : isValidTrace mask 0 = false := by
  unfold isValidTrace; simp

theorem isValidTrace_eq_checkTraceNode (mask t : ℕ) :
    isValidTrace mask t =
      checkTraceNode mask t
        (isValidTrace mask (tracePayload t).unpair.1)
        (isValidTrace mask (tracePayload t).unpair.2) := by
  by_cases ht : t = 0
  · subst ht; unfold isValidTrace checkTraceNode; simp
  · conv_lhs => unfold isValidTrace
    simp [ht]

private theorem primrec_decide_eq {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

private theorem primrec_bool_and {α : Type*} [Primcodable α]
    {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a && g a) :=
  (Primrec.cond hf hg (Primrec.const false)).of_eq fun a => by
    cases f a <;> simp

private theorem primrec_checkTraceNode :
    Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => checkTraceNode p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let hmask : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  let ht : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let hb₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  let hb₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => p.2) :=
    Primrec.snd
  let hcode : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceCode p.1.1.2) :=
    primrec_traceCode.comp ht
  let hx : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceInput p.1.1.2) :=
    primrec_traceInput.comp ht
  let hy : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceOutput p.1.1.2) :=
    primrec_traceOutput.comp ht
  let hpay : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => tracePayload p.1.1.2) :=
    primrec_tracePayload.comp ht
  let ht₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (tracePayload p.1.1.2).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  let ht₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (tracePayload p.1.1.2).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  let hy₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceOutput (tracePayload p.1.1.2).unpair.1) :=
    primrec_traceOutput.comp ht₁
  let hy₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceOutput (tracePayload p.1.1.2).unpair.2) :=
    primrec_traceOutput.comp ht₂
  let htc₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceCode (tracePayload p.1.1.2).unpair.1) :=
    primrec_traceCode.comp ht₁
  let hti₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceInput (tracePayload p.1.1.2).unpair.1) :=
    primrec_traceInput.comp ht₁
  let htc₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceCode (tracePayload p.1.1.2).unpair.2) :=
    primrec_traceCode.comp ht₂
  let hti₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceInput (tracePayload p.1.1.2).unpair.2) :=
    primrec_traceInput.comp ht₂
  let hx₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (traceInput p.1.1.2).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hx)
  let hx₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (traceInput p.1.1.2).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hx)
  let hshift : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => traceCode p.1.1.2 - 5) :=
    Primrec.nat_sub.comp hcode (Primrec.const 5)
  let htag : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (traceCode p.1.1.2 - 5) % 4) :=
    Primrec.nat_mod.comp hshift (Primrec.const 4)
  let hcpay : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (traceCode p.1.1.2 - 5) / 4) :=
    Primrec.nat_div.comp hshift (Primrec.const 4)
  let hc₁ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => ((traceCode p.1.1.2 - 5) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hcpay)
  let hc₂ : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => ((traceCode p.1.1.2 - 5) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hcpay)
  have hbit : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      if p.1.1.1.testBit (traceInput p.1.1.2) then 1 else 0) :=
    (Primrec.cond (primrec₂_testBit.comp hmask hx) (Primrec.const 1) (Primrec.const 0)).of_eq
      fun p => by simp [Bool.cond_eq_ite]
  have hpair_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.1.2 && p.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = ((traceCode p.1.1.2 - 5) / 4).unpair.1) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 = traceInput p.1.1.2) &&
        decide (traceCode (tracePayload p.1.1.2).unpair.2 = ((traceCode p.1.1.2 - 5) / 4).unpair.2) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.2 = traceInput p.1.1.2) &&
        decide (traceOutput p.1.1.2 = Nat.pair
          (traceOutput (tracePayload p.1.1.2).unpair.1)
          (traceOutput (tracePayload p.1.1.2).unpair.2))) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and
            (primrec_bool_and
              (primrec_bool_and hb₁ hb₂)
              (primrec_decide_eq htc₁ hc₁))
            (primrec_decide_eq hti₁ hx))
          (primrec_decide_eq htc₂ hc₂))
        (primrec_decide_eq hti₂ hx))
      (primrec_decide_eq hy (Primrec₂.natPair.comp hy₁ hy₂))
  have hcomp_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.2 && p.1.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.2 = ((traceCode p.1.1.2 - 5) / 4).unpair.2) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.2 = traceInput p.1.1.2) &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = ((traceCode p.1.1.2 - 5) / 4).unpair.1) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 = traceOutput (tracePayload p.1.1.2).unpair.2) &&
        decide (traceOutput p.1.1.2 = traceOutput (tracePayload p.1.1.2).unpair.1)) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and
            (primrec_bool_and
              (primrec_bool_and hb₂ hb₁)
              (primrec_decide_eq htc₂ hc₂))
            (primrec_decide_eq hti₂ hx))
          (primrec_decide_eq htc₁ hc₁))
        (primrec_decide_eq hti₁ hy₂))
      (primrec_decide_eq hy hy₁)
  have hprec0_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.1.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = ((traceCode p.1.1.2 - 5) / 4).unpair.1) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 = (traceInput p.1.1.2).unpair.1) &&
        decide ((tracePayload p.1.1.2).unpair.2 = 0) &&
        decide (traceOutput p.1.1.2 = traceOutput (tracePayload p.1.1.2).unpair.1)) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and hb₁ (primrec_decide_eq htc₁ hc₁))
          (primrec_decide_eq hti₁ hx₁))
        (primrec_decide_eq ht₂ (Primrec.const 0)))
      (primrec_decide_eq hy hy₁)
  let hxm : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool => (traceInput p.1.1.2).unpair.2 - 1) :=
    Primrec.nat_sub.comp hx₂ (Primrec.const 1)
  have hprecS_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.1.2 && p.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = traceCode p.1.1.2) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 =
          Nat.pair (traceInput p.1.1.2).unpair.1 ((traceInput p.1.1.2).unpair.2 - 1)) &&
        decide (traceCode (tracePayload p.1.1.2).unpair.2 = ((traceCode p.1.1.2 - 5) / 4).unpair.2) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.2 =
          Nat.pair (traceInput p.1.1.2).unpair.1
            (Nat.pair ((traceInput p.1.1.2).unpair.2 - 1)
              (traceOutput (tracePayload p.1.1.2).unpair.1))) &&
        decide (traceOutput p.1.1.2 = traceOutput (tracePayload p.1.1.2).unpair.2)) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and
            (primrec_bool_and
              (primrec_bool_and hb₁ hb₂)
              (primrec_decide_eq htc₁ hcode))
            (primrec_decide_eq hti₁ (Primrec₂.natPair.comp hx₁ hxm)))
          (primrec_decide_eq htc₂ hc₂))
        (primrec_decide_eq hti₂ (Primrec₂.natPair.comp hx₁ (Primrec₂.natPair.comp hxm hy₁))))
      (primrec_decide_eq hy hy₂)
  have hprec_br := Primrec.ite (Primrec.eq.comp hx₂ (Primrec.const 0)) hprec0_br hprecS_br
  have hrf0_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.1.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = (traceCode p.1.1.2 - 5) / 4) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 = traceInput p.1.1.2) &&
        decide ((tracePayload p.1.1.2).unpair.2 = 0) &&
        decide (traceOutput p.1.1.2 = (traceInput p.1.1.2).unpair.2)) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and hb₁ (primrec_decide_eq htc₁ hcpay))
          (primrec_decide_eq hti₁ hx))
        (primrec_decide_eq ht₂ (Primrec.const 0)))
      (primrec_decide_eq hy hx₂)
  have hrfS_br : Primrec (fun p : ((ℕ × ℕ) × Bool) × Bool =>
      p.1.2 && p.2 &&
        decide (traceCode (tracePayload p.1.1.2).unpair.1 = (traceCode p.1.1.2 - 5) / 4) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.1 = traceInput p.1.1.2) &&
        decide (traceCode (tracePayload p.1.1.2).unpair.2 = traceCode p.1.1.2) &&
        decide (traceInput (tracePayload p.1.1.2).unpair.2 =
          Nat.pair (traceInput p.1.1.2).unpair.1 ((traceInput p.1.1.2).unpair.2 + 1)) &&
        decide (traceOutput p.1.1.2 = traceOutput (tracePayload p.1.1.2).unpair.2)) :=
    primrec_bool_and
      (primrec_bool_and
        (primrec_bool_and
          (primrec_bool_and
            (primrec_bool_and
              (primrec_bool_and hb₁ hb₂)
              (primrec_decide_eq htc₁ hcpay))
            (primrec_decide_eq hti₁ hx))
          (primrec_decide_eq htc₂ hcode))
        (primrec_decide_eq hti₂ (Primrec₂.natPair.comp hx₁ (Primrec.succ.comp hx₂))))
      (primrec_decide_eq hy hy₂)
  have hrf_br := Primrec.ite (Primrec.eq.comp hy₁ (Primrec.const 0)) hrf0_br hrfS_br
  have hcomp_all :=
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hpair_br <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hcomp_br <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hprec_br hrf_br
  have hzero_br := primrec_bool_and (primrec_decide_eq hy (Primrec.const 0))
    (primrec_decide_eq hpay (Primrec.const 0))
  have hsucc_br := primrec_bool_and (primrec_decide_eq hy (Primrec.succ.comp hx))
    (primrec_decide_eq hpay (Primrec.const 0))
  have hleft_br := primrec_bool_and (primrec_decide_eq hy hx₁)
    (primrec_decide_eq hpay (Primrec.const 0))
  have hright_br := primrec_bool_and (primrec_decide_eq hy hx₂)
    (primrec_decide_eq hpay (Primrec.const 0))
  have horacle_br := primrec_bool_and (primrec_decide_eq hy hbit)
    (primrec_decide_eq hpay (Primrec.const 0))
  have hmain :=
    Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const false) <|
    Primrec.ite (Primrec.eq.comp hcode (Primrec.const 0)) hzero_br <|
    Primrec.ite (Primrec.eq.comp hcode (Primrec.const 1)) hsucc_br <|
    Primrec.ite (Primrec.eq.comp hcode (Primrec.const 2)) hleft_br <|
    Primrec.ite (Primrec.eq.comp hcode (Primrec.const 3)) hright_br <|
    Primrec.ite (Primrec.eq.comp hcode (Primrec.const 4)) horacle_br hcomp_all
  exact hmain.of_eq fun _ => rfl

/-- The Kleene derivation-tree `T`-predicate `isValidTrace` is primitive recursive in `(mask, t)`. -/
theorem primrec₂_isValidTrace : Primrec₂ isValidTrace := by
  let step : ℕ → List Bool → Option Bool := fun mask hist =>
    let t := hist.length
    let pay := tracePayload t
    let b₁ := decide (hist[pay.unpair.1]? = some true)
    let b₂ := decide (hist[pay.unpair.2]? = some true)
    some (checkTraceNode mask t b₁ b₂)
  have hmask : Primrec (fun p : ℕ × List Bool => p.1) := Primrec.fst
  have hhist : Primrec (fun p : ℕ × List Bool => p.2) := Primrec.snd
  have ht : Primrec (fun p : ℕ × List Bool => p.2.length) := Primrec.list_length.comp hhist
  have hpay : Primrec (fun p : ℕ × List Bool => tracePayload p.2.length) :=
    primrec_tracePayload.comp ht
  have ht₁ : Primrec (fun p : ℕ × List Bool => (tracePayload p.2.length).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have ht₂ : Primrec (fun p : ℕ × List Bool => (tracePayload p.2.length).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hb₁ : Primrec (fun p : ℕ × List Bool =>
      decide (p.2[(tracePayload p.2.length).unpair.1]? = some true)) :=
    primrec_decide_eq (Primrec.list_getElem?.comp hhist ht₁) (Primrec.const (some true))
  have hb₂ : Primrec (fun p : ℕ × List Bool =>
      decide (p.2[(tracePayload p.2.length).unpair.2]? = some true)) :=
    primrec_decide_eq (Primrec.list_getElem?.comp hhist ht₂) (Primrec.const (some true))
  have hstep : Primrec₂ step :=
    Primrec₂.mk <|
      Primrec.option_some.comp (primrec_checkTraceNode.comp (((hmask.pair ht).pair hb₁).pair hb₂))
  refine Primrec₂.mk (Primrec.nat_strong_rec (f := isValidTrace) (g := step) hstep ?_)
  intro mask t
  change some (checkTraceNode mask ((List.range t).map (isValidTrace mask)).length
      (decide (((List.range t).map (isValidTrace mask))[(tracePayload ((List.range t).map (isValidTrace mask)).length).unpair.1]? = some true))
      (decide (((List.range t).map (isValidTrace mask))[(tracePayload ((List.range t).map (isValidTrace mask)).length).unpair.2]? = some true))) =
    some (isValidTrace mask t)
  rw [List.length_map, List.length_range]
  apply congrArg some
  rw [isValidTrace_eq_checkTraceNode]
  by_cases ht0 : t = 0
  · subst ht0; unfold checkTraceNode; simp
  · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
    have h₁ : (tracePayload t).unpair.1 < t := tracePayload_left_lt hpos
    have h₂ : (tracePayload t).unpair.2 < t := tracePayload_right_lt hpos
    have hg₁ : ((List.range t).map (isValidTrace mask))[(tracePayload t).unpair.1]? =
        some (isValidTrace mask (tracePayload t).unpair.1) := by
      simp [List.getElem?_map, List.getElem?_range h₁]
    have hg₂ : ((List.range t).map (isValidTrace mask))[(tracePayload t).unpair.2]? =
        some (isValidTrace mask (tracePayload t).unpair.2) := by
      simp [List.getElem?_map, List.getElem?_range h₂]
    rw [hg₁, hg₂]
    cases isValidTrace mask (tracePayload t).unpair.1 <;>
      cases isValidTrace mask (tracePayload t).unpair.2 <;> rfl

/-- **Use Principle for Kleene traces**: `isValidTrace mask t` depends only on the bits of `mask`
at positions strictly below `t`. -/
theorem isValidTrace_congr_mask {mask₁ mask₂ t : ℕ}
    (h : ∀ q < t, Nat.testBit mask₁ q = Nat.testBit mask₂ q) :
    isValidTrace mask₁ t = isValidTrace mask₂ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simp [isValidTrace_zero]
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      have h₁ : (tracePayload t).unpair.1 < t := tracePayload_left_lt hpos
      have h₂ : (tracePayload t).unpair.2 < t := tracePayload_right_lt hpos
      have hx : traceInput t < t := traceInput_lt hpos
      conv_lhs => rw [isValidTrace_eq_checkTraceNode]
      conv_rhs => rw [isValidTrace_eq_checkTraceNode]
      rw [ih _ h₁ (fun q hq => h q (lt_trans hq h₁)),
          ih _ h₂ (fun q hq => h q (lt_trans hq h₂))]
      unfold checkTraceNode
      simp only [ht0, ↓reduceIte, h (traceInput t) hx]

/-- Bounded oracle evaluation relative to a natural-number bitmask `mask`: searches all Kleene
derivation trace codes `t < k` and returns the output of the first valid trace for `(c, n)`. -/
def evalnBitmask (k mask : ℕ) (c : OracleCode) (n : ℕ) : Option ℕ :=
  match k with
  | 0 => none
  | k + 1 =>
    match evalnBitmask k mask c n with
    | some y => some y
    | none =>
      if isValidTrace mask k && decide (traceCode k = OracleCode.encodeCode c) &&
          decide (traceInput k = n)
      then some (traceOutput k)
      else none

theorem evalnBitmask_use {k mask₁ mask₂ : ℕ} {c : OracleCode} {n : ℕ}
    (h : ∀ q < k, Nat.testBit mask₁ q = Nat.testBit mask₂ q) :
    evalnBitmask k mask₁ c n = evalnBitmask k mask₂ c n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold evalnBitmask
    rw [ih (fun q hq => h q (Nat.lt_succ_of_lt hq))]
    rw [isValidTrace_congr_mask (fun q hq => h q (lt_trans hq (Nat.lt_succ_self k)))]

private theorem evalnBitmask_mono_k {k₁ k₂ mask : ℕ} {c : OracleCode} {n x : ℕ}
    (hk : k₁ ≤ k₂) (hx : x ∈ evalnBitmask k₁ mask c n) :
    x ∈ evalnBitmask k₂ mask c n := by
  induction hk with
  | refl => exact hx
  | @step m _ ih =>
    unfold evalnBitmask
    have hEq : evalnBitmask m mask c n = some x := ih
    simp [hEq]

theorem evalnBitmask_mono {k₁ k₂ mask₁ mask₂ : ℕ} {c : OracleCode} {n x : ℕ}
    (hk : k₁ ≤ k₂) (h : ∀ q < k₁, Nat.testBit mask₁ q = Nat.testBit mask₂ q)
    (hx : x ∈ evalnBitmask k₁ mask₁ c n) :
    x ∈ evalnBitmask k₂ mask₂ c n := by
  rw [evalnBitmask_use h] at hx
  exact evalnBitmask_mono_k hk hx

private theorem exists_validTrace_of_mem_evalnBitmask {k mask : ℕ} {c : OracleCode} {n x : ℕ}
    (hx : x ∈ evalnBitmask k mask c n) :
    ∃ t < k, isValidTrace mask t = true ∧ traceCode t = OracleCode.encodeCode c ∧
      traceInput t = n ∧ traceOutput t = x := by
  induction k with
  | zero => simp [evalnBitmask] at hx
  | succ k ih =>
    unfold evalnBitmask at hx
    cases hprev : evalnBitmask k mask c n with
    | some y =>
      rw [hprev] at hx
      have hxy : y = x := Option.some.inj hx
      subst hxy
      obtain ⟨t, htk, hval, htc, hti, hto⟩ := ih hprev
      exact ⟨t, Nat.lt_succ_of_lt htk, hval, htc, hti, hto⟩
    | none =>
      rw [hprev] at hx
      by_cases hcond :
          (isValidTrace mask k && decide (traceCode k = OracleCode.encodeCode c) &&
            decide (traceInput k = n)) = true
      · simp only [hcond, ↓reduceIte, Option.mem_def, Option.some.injEq] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨k, Nat.lt_succ_self k, hcond.1.1, hcond.1.2, hcond.2, hx⟩
      · simp [hcond] at hx

private theorem evalnBitmask_isSome_of_validTrace {k mask t : ℕ} {c : OracleCode} {n : ℕ}
    (htk : t < k) (hval : isValidTrace mask t = true)
    (htc : traceCode t = OracleCode.encodeCode c) (hti : traceInput t = n) :
    (evalnBitmask k mask c n).isSome = true := by
  induction k with
  | zero => exact absurd htk (Nat.not_lt_zero _)
  | succ k ih =>
    unfold evalnBitmask
    cases hprev : evalnBitmask k mask c n with
    | some y => simp
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 htk with hlt | rfl
      · have hsome := ih hlt
        simp [hprev] at hsome
      · simp [hval, htc, hti]

/-- Primitive recursiveness of the bitmask-bounded oracle evaluator `evalnBitmask`. -/
theorem primrec_evalnBitmask :
    Primrec (fun p : ((ℕ × ℕ) × OracleCode) × ℕ => evalnBitmask p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let step : ((ℕ × OracleCode) × ℕ) → ℕ × Option ℕ → Option ℕ := fun q s =>
    match s.2 with
    | some y => some y
    | none =>
      if isValidTrace q.1.1 s.1 &&
          decide (traceCode s.1 = OracleCode.encodeCode q.1.2) &&
          decide (traceInput s.1 = q.2)
      then some (traceOutput s.1)
      else none
  have hstep : Primrec₂ step := by
    refine Primrec₂.mk ?_
    let hmask : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) => p.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    let hc : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) => p.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    let hn : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) => p.1.2) :=
      Primrec.snd.comp Primrec.fst
    let hk : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    let hacc : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) => p.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hcond : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) =>
        isValidTrace p.1.1.1 p.2.1 &&
          decide (traceCode p.2.1 = OracleCode.encodeCode p.1.1.2) &&
          decide (traceInput p.2.1 = p.1.2)) :=
      primrec_bool_and
        (primrec_bool_and
          (primrec₂_isValidTrace.comp hmask hk)
          (primrec_decide_eq (primrec_traceCode.comp hk) (Primrec.encode.comp hc)))
        (primrec_decide_eq (primrec_traceInput.comp hk) hn)
    have hnone_br : Primrec (fun p : (((ℕ × OracleCode) × ℕ) × ℕ × Option ℕ) =>
        if isValidTrace p.1.1.1 p.2.1 &&
            decide (traceCode p.2.1 = OracleCode.encodeCode p.1.1.2) &&
            decide (traceInput p.2.1 = p.1.2)
        then some (traceOutput p.2.1)
        else none) :=
      (Primrec.cond hcond (Primrec.option_some.comp (primrec_traceOutput.comp hk))
        (Primrec.const none)).of_eq fun p => by simp [Bool.cond_eq_ite]
    refine (Primrec.option_casesOn hacc hnone_br
      (Primrec.option_some.comp₂ Primrec₂.right)).of_eq fun p => ?_
    cases h : p.2.2 <;> simp [step, h]
  have hF := Primrec.nat_rec (Primrec.const (none : Option ℕ)) hstep
  refine (hF.comp
    (((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).of_eq fun p => ?_
  induction p.1.1.1 with
  | zero => rfl
  | succ k ih =>
    change step _ (k, _) = evalnBitmask (k + 1) _ _ _
    rw [ih]
    rfl

/-! ### Characteristic partial functions of predicates -/

/-- Characteristic partial function `ℕ →. ℕ` of a predicate `P : ℕ → Prop` (returning `1` if `P n`
and `0` otherwise). -/
noncomputable def charPart (P : ℕ → Prop) : ℕ →. ℕ :=
  open scoped Classical in fun n => Part.some (if P n then 1 else 0)

theorem charPart_eq_some (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    charPart P n = Part.some (if P n then 1 else 0) := by
  unfold charPart
  by_cases h : P n <;> simp [h]

theorem mem_charPart_iff {P : ℕ → Prop} {n v : ℕ} :
    v ∈ charPart P n ↔ (P n ∧ v = 1) ∨ (¬ P n ∧ v = 0) := by
  unfold charPart
  by_cases h : P n <;> simp [h]

theorem one_mem_charPart {P : ℕ → Prop} {n : ℕ} (h : P n) : 1 ∈ charPart P n :=
  mem_charPart_iff.2 (Or.inl ⟨h, rfl⟩)

theorem zero_mem_charPart {P : ℕ → Prop} {n : ℕ} (h : ¬ P n) : 0 ∈ charPart P n :=
  mem_charPart_iff.2 (Or.inr ⟨h, rfl⟩)

/-- Bitmask encoding the first `k` truth values of a predicate `P : ℕ → Prop`. -/
noncomputable def prefixMask (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    open scoped Classical in
    if P k then setBit (prefixMask P k) k else prefixMask P k

theorem testBit_prefixMask (P : ℕ → Prop) :
    ∀ {k q : ℕ}, q < k → (Nat.testBit (prefixMask P k) q = true ↔ P q)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, q, h => by
    unfold prefixMask
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hq | rfl
    · by_cases hk : P k
      · simp only [hk, ↓reduceIte, testBit_setBit]
        have hne : k ≠ q := ne_of_gt hq
        simp [hne, testBit_prefixMask P hq]
      · simp only [hk, ↓reduceIte]
        exact testBit_prefixMask P hq
    · by_cases hq : P q
      · simp [hq, testBit_setBit]
      · simp only [hq, ↓reduceIte]
        suffices ∀ m r, m ≤ r → Nat.testBit (prefixMask P m) r = false by
          simp [this q q le_rfl]
        intro m
        induction m with
        | zero => intro r _; simp [prefixMask]
        | succ m ih =>
          intro r hr
          unfold prefixMask
          by_cases hm : P m
          · simp only [hm, ↓reduceIte, testBit_setBit]
            have hne : m ≠ r := by omega
            simp [hne, ih r (by omega)]
          · simp only [hm, ↓reduceIte]
            exact ih r (by omega)

/-! ### Soundness and completeness of Kleene derivation traces -/

private theorem ofNatCode_compound_cases {code : ℕ} (hge : ¬ code < 5) :
    let tag := (code - 5) % 4
    let cpay := (code - 5) / 4
    (tag = 0 → OracleCode.ofNatCode code =
      OracleCode.pair (OracleCode.ofNatCode cpay.unpair.1) (OracleCode.ofNatCode cpay.unpair.2)) ∧
    (tag = 1 → OracleCode.ofNatCode code =
      OracleCode.comp (OracleCode.ofNatCode cpay.unpair.1) (OracleCode.ofNatCode cpay.unpair.2)) ∧
    (tag = 2 → OracleCode.ofNatCode code =
      OracleCode.prec (OracleCode.ofNatCode cpay.unpair.1) (OracleCode.ofNatCode cpay.unpair.2)) ∧
    (tag = 3 → OracleCode.ofNatCode code =
      OracleCode.rfind' (OracleCode.ofNatCode cpay)) := by
  dsimp only
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · conv_lhs => unfold OracleCode.ofNatCode
    simp [hge, h0]
  · conv_lhs => unfold OracleCode.ofNatCode
    simp [hge, h1]
  · conv_lhs => unfold OracleCode.ofNatCode
    simp [hge, h2]
  · conv_lhs => unfold OracleCode.ofNatCode
    simp [hge, h3]

/-- **Soundness of Kleene traces**: every valid derivation trace `t` relative to a bitmask
agreeing with `P` below `t` witnesses genuine oracle evaluation `evalOracle (charPart P)`. -/
theorem isValidTrace_sound_charPart {P : ℕ → Prop} {mask t : ℕ}
    (hagree : ∀ q < t, Nat.testBit mask q = true ↔ P q)
    (hval : isValidTrace mask t = true) :
    traceOutput t ∈ evalOracle (charPart P) (OracleCode.ofNatCode (traceCode t)) (traceInput t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht0 : t = 0
    · subst ht0; simp [isValidTrace_zero] at hval
    have hpos : 0 < t := Nat.pos_of_ne_zero ht0
    have h₁lt : (tracePayload t).unpair.1 < t := tracePayload_left_lt hpos
    have h₂lt : (tracePayload t).unpair.2 < t := tracePayload_right_lt hpos
    have hxlt : traceInput t < t := traceInput_lt hpos
    rw [isValidTrace_eq_checkTraceNode] at hval
    unfold checkTraceNode at hval
    simp only [ht0, ↓reduceIte] at hval
    set code := traceCode t
    set x := traceInput t
    set y := traceOutput t
    set pay := tracePayload t
    set t₁ := pay.unpair.1
    set t₂ := pay.unpair.2
    have hih₁ : isValidTrace mask t₁ = true →
        traceOutput t₁ ∈ evalOracle (charPart P) (OracleCode.ofNatCode (traceCode t₁)) (traceInput t₁) :=
      fun hv => ih t₁ h₁lt (fun q hq => hagree q (lt_trans hq h₁lt)) hv
    have hih₂ : isValidTrace mask t₂ = true →
        traceOutput t₂ ∈ evalOracle (charPart P) (OracleCode.ofNatCode (traceCode t₂)) (traceInput t₂) :=
      fun hv => ih t₂ h₂lt (fun q hq => hagree q (lt_trans hq h₂lt)) hv
    by_cases hc0 : code = 0
    · simp only [hc0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      rw [hc0]
      have hof : OracleCode.ofNatCode 0 = .zero := by unfold OracleCode.ofNatCode; simp
      rw [hof, evalOracle, hval.1]; exact Part.mem_some 0
    simp only [hc0, ↓reduceIte] at hval
    by_cases hc1 : code = 1
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      rw [hc1]
      have hof : OracleCode.ofNatCode 1 = .succ := by unfold OracleCode.ofNatCode; simp
      rw [hof, evalOracle, hval.1]; exact Part.mem_some (x + 1)
    simp only [hc1, ↓reduceIte] at hval
    by_cases hc2 : code = 2
    · simp only [hc2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      rw [hc2]
      have hof : OracleCode.ofNatCode 2 = .left := by unfold OracleCode.ofNatCode; simp
      rw [hof, evalOracle, hval.1]; exact Part.mem_some x.unpair.1
    simp only [hc2, ↓reduceIte] at hval
    by_cases hc3 : code = 3
    · simp only [hc3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      rw [hc3]
      have hof : OracleCode.ofNatCode 3 = .right := by unfold OracleCode.ofNatCode; simp
      rw [hof, evalOracle, hval.1]; exact Part.mem_some x.unpair.2
    simp only [hc3, ↓reduceIte] at hval
    by_cases hc4 : code = 4
    · simp only [hc4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      rw [hc4]
      have hof : OracleCode.ofNatCode 4 = .oracle := by unfold OracleCode.ofNatCode; simp
      rw [hof, evalOracle, hval.1]
      by_cases hb : mask.testBit x = true
      · simp only [hb, ↓reduceIte]
        exact one_mem_charPart ((hagree x hxlt).1 hb)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact zero_mem_charPart (fun hp => hb ((hagree x hxlt).2 hp))
    have hge : ¬ code < 5 := by omega
    simp only [hc4, ↓reduceIte] at hval
    have ⟨hT0, hT1, hT2, hT3⟩ := ofNatCode_compound_cases hge
    have hcases : (code - 5) % 4 = 0 ∨ (code - 5) % 4 = 1 ∨
        (code - 5) % 4 = 2 ∨ (code - 5) % 4 = 3 := by omega
    rcases hcases with htag | htag | htag | htag
    · -- pair
      simp only [htag, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, htc₁⟩, hti₁⟩, htc₂⟩, hti₂⟩, hy⟩ := hval
      have he₁ := hih₁ hv₁; rw [htc₁, hti₁] at he₁
      have he₂ := hih₂ hv₂; rw [htc₂, hti₂] at he₂
      rw [hT0 htag, evalOracle, hy]
      simp only [Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨traceOutput t₁, he₁, traceOutput t₂, he₂, rfl⟩
    · -- comp
      simp only [htag, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨⟨⟨⟨hv₂, hv₁⟩, htc₂⟩, hti₂⟩, htc₁⟩, hti₁⟩, hy⟩ := hval
      have he₂ := hih₂ hv₂; rw [htc₂, hti₂] at he₂
      have he₁ := hih₁ hv₁; rw [htc₁, hti₁] at he₁
      rw [hT1 htag, evalOracle, hy]
      exact Part.mem_bind he₂ he₁
    · -- prec
      simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hval
      rw [hT2 htag, evalOracle]
      dsimp only
      by_cases hx2 : x.unpair.2 = 0
      · simp only [hx2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨⟨⟨hv₁, htc₁⟩, hti₁⟩, _⟩, hy⟩ := hval
        have he₁ := hih₁ hv₁; rw [htc₁, hti₁] at he₁
        rw [hx2, evalOraclePrec, hy]; exact he₁
      · simp only [hx2, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, htc₁⟩, hti₁⟩, htc₂⟩, hti₂⟩, hy⟩ := hval
        have he₁ := hih₁ hv₁; rw [htc₁, hti₁, hT2 htag] at he₁
        have he₂ := hih₂ hv₂; rw [htc₂, hti₂] at he₂
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx2
        rw [hm, evalOraclePrec]
        have hm' : x.unpair.2 - 1 = m := by omega
        rw [hm'] at he₁ he₂
        simp only [evalOracle, Nat.unpair_pair] at he₁
        rw [hy]
        exact Part.mem_bind he₁ he₂
    · -- rfind'
      simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hval
      rw [hT3 htag, evalOracle]
      by_cases hy1 : traceOutput t₁ = 0
      · simp only [hy1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨⟨⟨hv₁, htc₁⟩, hti₁⟩, _⟩, hy⟩ := hval
        have he₁ := hih₁ hv₁; rw [htc₁, hti₁] at he₁
        rw [hy]
        have h0 : 0 ∈ evalOracle (charPart P) (OracleCode.ofNatCode ((code - 5) / 4))
            (Nat.pair x.unpair.1 x.unpair.2) := by
          simpa [hy1, Nat.pair_unpair] using he₁
        let p : ℕ →. Bool := fun i =>
          (evalOracle (charPart P) (OracleCode.ofNatCode ((code - 5) / 4))
            (Nat.pair x.unpair.1 (i + x.unpair.2))).map fun k => decide (k = 0)
        have hzero : 0 ∈ Nat.rfind p := by
          rw [Nat.mem_rfind]
          refine ⟨?_, fun {m} hm => absurd hm (Nat.not_lt_zero _)⟩
          simp only [p, Part.mem_map_iff, Nat.zero_add]
          exact ⟨0, h0, rfl⟩
        exact (Part.mem_map_iff _).2 ⟨0, hzero, Nat.zero_add _⟩
      · simp only [hy1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨⟨⟨⟨⟨hv₁, hv₂⟩, htc₁⟩, hti₁⟩, htc₂⟩, hti₂⟩, hy⟩ := hval
        have he₁ := hih₁ hv₁; rw [htc₁, hti₁] at he₁
        have he₂ := hih₂ hv₂; rw [htc₂, hti₂, hT3 htag] at he₂
        simp only [evalOracle, Nat.unpair_pair, Part.mem_map_iff] at he₂
        obtain ⟨j, hj, hjEq⟩ := he₂
        let p' : ℕ →. Bool := fun i =>
          (evalOracle (charPart P) (OracleCode.ofNatCode ((code - 5) / 4))
            (Nat.pair x.unpair.1 (i + (x.unpair.2 + 1)))).map fun k => decide (k = 0)
        have hj' : j ∈ Nat.rfind p' := hj
        rw [Nat.mem_rfind] at hj'
        obtain ⟨hjT, hjF⟩ := hj'
        let p : ℕ →. Bool := fun i =>
          (evalOracle (charPart P) (OracleCode.ofNatCode ((code - 5) / 4))
            (Nat.pair x.unpair.1 (i + x.unpair.2))).map fun k => decide (k = 0)
        have hstep : j + 1 ∈ Nat.rfind p := by
          rw [Nat.mem_rfind]
          refine ⟨?_, fun {m} hm => ?_⟩
          · have hadd : j + 1 + x.unpair.2 = j + (x.unpair.2 + 1) := by omega
            simpa only [p, p', hadd] using hjT
          · cases m with
            | zero =>
              simp only [p, Nat.zero_add, Part.mem_map_iff]
              exact ⟨traceOutput t₁, by simpa [Nat.pair_unpair] using he₁,
                decide_eq_false hy1⟩
            | succ m =>
              have hm' : m < j := Nat.lt_of_succ_lt_succ hm
              have hadd : m + 1 + x.unpair.2 = m + (x.unpair.2 + 1) := by omega
              simpa only [p, p', hadd] using hjF hm'
        rw [hy, ← hjEq]
        exact (Part.mem_map_iff _).2 ⟨j + 1, hstep, by omega⟩

/-- **Completeness of Kleene traces**: every halting evaluation `x ∈ evalOracle (charPart P) c n`
admits a natural-number derivation trace `t` valid for every bitmask agreeing with `P` below `t`. -/
theorem exists_isValidTrace_of_evalOracle_charPart {P : ℕ → Prop} :
    ∀ {c : OracleCode} {n x : ℕ},
      x ∈ evalOracle (charPart P) c n →
      ∃ t : ℕ, traceCode t = OracleCode.encodeCode c ∧ traceInput t = n ∧ traceOutput t = x ∧
        ∀ mask, (∀ q < t, Nat.testBit mask q = true ↔ P q) → isValidTrace mask t = true := by
  intro c
  induction c with
  | zero =>
    intro n x hx
    simp only [evalOracle, Part.mem_some_iff] at hx
    subst hx
    refine ⟨packTrace .zero n 0 0, traceCode_packTrace .., traceInput_packTrace ..,
      traceOutput_packTrace .., fun mask _ => ?_⟩
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    simp [packTrace, traceCode, traceOutput, tracePayload, OracleCode.encodeCode]
  | succ =>
    intro n x hx
    simp only [evalOracle, Part.mem_some_iff] at hx
    subst hx
    refine ⟨packTrace .succ n (n + 1) 0, traceCode_packTrace .., traceInput_packTrace ..,
      traceOutput_packTrace .., fun mask _ => ?_⟩
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    simp [packTrace, traceCode, traceInput, traceOutput, tracePayload, OracleCode.encodeCode]
  | left =>
    intro n x hx
    simp only [evalOracle, Part.mem_some_iff] at hx
    subst hx
    refine ⟨packTrace .left n n.unpair.1 0, traceCode_packTrace .., traceInput_packTrace ..,
      traceOutput_packTrace .., fun mask _ => ?_⟩
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    simp [packTrace, traceCode, traceInput, traceOutput, tracePayload, OracleCode.encodeCode]
  | right =>
    intro n x hx
    simp only [evalOracle, Part.mem_some_iff] at hx
    subst hx
    refine ⟨packTrace .right n n.unpair.2 0, traceCode_packTrace .., traceInput_packTrace ..,
      traceOutput_packTrace .., fun mask _ => ?_⟩
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    simp [packTrace, traceCode, traceInput, traceOutput, tracePayload, OracleCode.encodeCode]
  | oracle =>
    intro n x hx
    simp only [evalOracle, mem_charPart_iff] at hx
    refine ⟨packTrace .oracle n x 0, traceCode_packTrace .., traceInput_packTrace ..,
      traceOutput_packTrace .., fun mask hagree => ?_⟩
    have hnlt : n < packTrace .oracle n x 0 := by
      simpa [traceInput_packTrace] using traceInput_lt (packTrace_pos .oracle n x 0)
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    simp only [Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
      traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, OracleCode.encodeCode]
    rcases hx with ⟨hp, rfl⟩ | ⟨hnp, rfl⟩
    · simp [(hagree n hnlt).2 hp]
    · have hf : mask.testBit n = false := Bool.eq_false_iff.2 fun hb => hnp ((hagree n hnlt).1 hb)
      simp [hf]
  | pair cf cg ihf ihg =>
    intro n x hx
    simp only [evalOracle, Part.mem_bind_iff, Part.mem_map_iff] at hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hx
    obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihf hy₁
    obtain ⟨t₂, htc₂, hti₂, hto₂, hv₂⟩ := ihg hy₂
    let t := packTrace (.pair cf cg) n (Nat.pair y₁ y₂) (Nat.pair t₁ t₂)
    refine ⟨t, traceCode_packTrace .., traceInput_packTrace .., traceOutput_packTrace ..,
      fun mask hagree => ?_⟩
    have h₁lt : t₁ < t := by
      simpa [t, tracePayload_packTrace] using
        tracePayload_left_lt (packTrace_pos (.pair cf cg) n (Nat.pair y₁ y₂) (Nat.pair t₁ t₂))
    have h₂lt : t₂ < t := by
      simpa [t, tracePayload_packTrace] using
        tracePayload_right_lt (packTrace_pos (.pair cf cg) n (Nat.pair y₁ y₂) (Nat.pair t₁ t₂))
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    have hc : OracleCode.encodeCode (.pair cf cg) =
        4 * Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) + 5 := rfl
    have hne0 : OracleCode.encodeCode (.pair cf cg) ≠ 0 := by omega
    have hne1 : OracleCode.encodeCode (.pair cf cg) ≠ 1 := by omega
    have hne2 : OracleCode.encodeCode (.pair cf cg) ≠ 2 := by omega
    have hne3 : OracleCode.encodeCode (.pair cf cg) ≠ 3 := by omega
    have hne4 : OracleCode.encodeCode (.pair cf cg) ≠ 4 := by omega
    have hmod : (OracleCode.encodeCode (.pair cf cg) - 5) % 4 = 0 := by omega
    have hdiv : (OracleCode.encodeCode (.pair cf cg) - 5) / 4 =
        Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) := by omega
    simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
      traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
      hne0, hne1, hne2, hne3, hne4, hmod, hdiv,
      hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
      hv₂ mask (fun q hq => hagree q (lt_trans hq h₂lt)),
      htc₁, hti₁, hto₁, htc₂, hti₂, hto₂, decide_true, Bool.and_true]
  | comp cf cg ihf ihg =>
    intro n x hx
    simp only [evalOracle] at hx
    obtain ⟨y₂, hy₂, hy₁⟩ := Part.mem_bind_iff.1 hx
    obtain ⟨t₂, htc₂, hti₂, hto₂, hv₂⟩ := ihg hy₂
    obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihf hy₁
    let t := packTrace (.comp cf cg) n x (Nat.pair t₁ t₂)
    refine ⟨t, traceCode_packTrace .., traceInput_packTrace .., traceOutput_packTrace ..,
      fun mask hagree => ?_⟩
    have h₁lt : t₁ < t := by
      simpa [t, tracePayload_packTrace] using
        tracePayload_left_lt (packTrace_pos (.comp cf cg) n x (Nat.pair t₁ t₂))
    have h₂lt : t₂ < t := by
      simpa [t, tracePayload_packTrace] using
        tracePayload_right_lt (packTrace_pos (.comp cf cg) n x (Nat.pair t₁ t₂))
    rw [isValidTrace_eq_checkTraceNode]
    unfold checkTraceNode
    have hc : OracleCode.encodeCode (.comp cf cg) =
        4 * Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) + 6 := rfl
    have hne0 : OracleCode.encodeCode (.comp cf cg) ≠ 0 := by omega
    have hne1 : OracleCode.encodeCode (.comp cf cg) ≠ 1 := by omega
    have hne2 : OracleCode.encodeCode (.comp cf cg) ≠ 2 := by omega
    have hne3 : OracleCode.encodeCode (.comp cf cg) ≠ 3 := by omega
    have hne4 : OracleCode.encodeCode (.comp cf cg) ≠ 4 := by omega
    have hmod : (OracleCode.encodeCode (.comp cf cg) - 5) % 4 = 1 := by omega
    have hdiv : (OracleCode.encodeCode (.comp cf cg) - 5) / 4 =
        Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) := by omega
    simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
      traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
      hne0, hne1, hne2, hne3, hne4, hmod, hdiv, Nat.one_ne_zero,
      hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
      hv₂ mask (fun q hq => hagree q (lt_trans hq h₂lt)),
      htc₁, hti₁, hto₁, htc₂, hti₂, hto₂, decide_true, Bool.and_true]
  | prec cf cg ihf ihg =>
    intro n x hx
    have hpair : ∀ a m x, x ∈ evalOracle (charPart P) (.prec cf cg) (Nat.pair a m) →
        ∃ t : ℕ, traceCode t = OracleCode.encodeCode (.prec cf cg) ∧
          traceInput t = Nat.pair a m ∧ traceOutput t = x ∧
          ∀ mask, (∀ q < t, Nat.testBit mask q = true ↔ P q) → isValidTrace mask t = true := by
      intro a m
      induction m with
      | zero =>
        intro x hx
        simp only [evalOracle, evalOraclePrec, Nat.unpair_pair] at hx
        obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihf hx
        let t := packTrace (.prec cf cg) (Nat.pair a 0) x (Nat.pair t₁ 0)
        refine ⟨t, traceCode_packTrace .., traceInput_packTrace .., traceOutput_packTrace ..,
          fun mask hagree => ?_⟩
        have h₁lt : t₁ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_left_lt (packTrace_pos (.prec cf cg) (Nat.pair a 0) x (Nat.pair t₁ 0))
        rw [isValidTrace_eq_checkTraceNode]
        unfold checkTraceNode
        have hc : OracleCode.encodeCode (.prec cf cg) =
            4 * Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) + 7 := rfl
        have hne0 : OracleCode.encodeCode (.prec cf cg) ≠ 0 := by omega
        have hne1 : OracleCode.encodeCode (.prec cf cg) ≠ 1 := by omega
        have hne2 : OracleCode.encodeCode (.prec cf cg) ≠ 2 := by omega
        have hne3 : OracleCode.encodeCode (.prec cf cg) ≠ 3 := by omega
        have hne4 : OracleCode.encodeCode (.prec cf cg) ≠ 4 := by omega
        have hmod : (OracleCode.encodeCode (.prec cf cg) - 5) % 4 = 2 := by omega
        have hdiv : (OracleCode.encodeCode (.prec cf cg) - 5) / 4 =
            Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) := by omega
        simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
          traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
          hne0, hne1, hne2, hne3, hne4, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
          htc₁, hti₁, hto₁, decide_true, Bool.and_true]
      | succ m ihm =>
        intro x hx
        simp only [evalOracle, evalOraclePrec, Nat.unpair_pair] at hx
        obtain ⟨y₁, hy₁, hy₂⟩ := Part.mem_bind_iff.1 hx
        have hy₁' : y₁ ∈ evalOracle (charPart P) (.prec cf cg) (Nat.pair a m) := by
          simpa [evalOracle, Nat.unpair_pair] using hy₁
        obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihm y₁ hy₁'
        obtain ⟨t₂, htc₂, hti₂, hto₂, hv₂⟩ := ihg hy₂
        let t := packTrace (.prec cf cg) (Nat.pair a (m + 1)) x (Nat.pair t₁ t₂)
        refine ⟨t, traceCode_packTrace .., traceInput_packTrace .., traceOutput_packTrace ..,
          fun mask hagree => ?_⟩
        have h₁lt : t₁ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_left_lt (packTrace_pos (.prec cf cg) (Nat.pair a (m + 1)) x (Nat.pair t₁ t₂))
        have h₂lt : t₂ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_right_lt (packTrace_pos (.prec cf cg) (Nat.pair a (m + 1)) x (Nat.pair t₁ t₂))
        rw [isValidTrace_eq_checkTraceNode]
        unfold checkTraceNode
        have hc : OracleCode.encodeCode (.prec cf cg) =
            4 * Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) + 7 := rfl
        have hne0 : OracleCode.encodeCode (.prec cf cg) ≠ 0 := by omega
        have hne1 : OracleCode.encodeCode (.prec cf cg) ≠ 1 := by omega
        have hne2 : OracleCode.encodeCode (.prec cf cg) ≠ 2 := by omega
        have hne3 : OracleCode.encodeCode (.prec cf cg) ≠ 3 := by omega
        have hne4 : OracleCode.encodeCode (.prec cf cg) ≠ 4 := by omega
        have hmod : (OracleCode.encodeCode (.prec cf cg) - 5) % 4 = 2 := by omega
        have hdiv : (OracleCode.encodeCode (.prec cf cg) - 5) / 4 =
            Nat.pair (OracleCode.encodeCode cf) (OracleCode.encodeCode cg) := by omega
        simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
          traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
          hne0, hne1, hne2, hne3, hne4, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          Nat.succ_ne_zero, Nat.add_sub_cancel,
          hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
          hv₂ mask (fun q hq => hagree q (lt_trans hq h₂lt)),
          htc₁, hti₁, hto₁, htc₂, hti₂, hto₂, decide_true, Bool.and_true]
    simpa [Nat.pair_unpair] using hpair n.unpair.1 n.unpair.2 x (by simpa [Nat.pair_unpair] using hx)
  | rfind' cf ihf =>
    intro n x hx
    simp only [evalOracle, Part.mem_map_iff] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have haux : ∀ j m,
        j ∈ Nat.rfind (p := fun i =>
          (evalOracle (charPart P) cf (Nat.pair n.unpair.1 (i + m))).map fun k => decide (k = 0)) →
        ∃ t : ℕ, traceCode t = OracleCode.encodeCode (.rfind' cf) ∧
          traceInput t = Nat.pair n.unpair.1 m ∧ traceOutput t = j + m ∧
          ∀ mask, (∀ q < t, Nat.testBit mask q = true ↔ P q) → isValidTrace mask t = true := by
      intro j
      induction j with
      | zero =>
        intro m hm
        obtain ⟨hm0, _⟩ := (Nat.mem_rfind (p := fun i =>
          (evalOracle (charPart P) cf (Nat.pair n.unpair.1 (i + m))).map fun k => decide (k = 0))).1 hm
        simp only [Nat.zero_add, Part.mem_map_iff] at hm0
        obtain ⟨v, hv, hv0⟩ := hm0
        have hvEq : v = 0 := of_decide_eq_true hv0
        subst hvEq
        obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihf hv
        let t := packTrace (.rfind' cf) (Nat.pair n.unpair.1 m) m (Nat.pair t₁ 0)
        refine ⟨t, traceCode_packTrace .., traceInput_packTrace ..,
          by simp [t, traceOutput_packTrace], fun mask hagree => ?_⟩
        have h₁lt : t₁ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_left_lt (packTrace_pos (.rfind' cf) (Nat.pair n.unpair.1 m) m (Nat.pair t₁ 0))
        rw [isValidTrace_eq_checkTraceNode]
        unfold checkTraceNode
        have hc : OracleCode.encodeCode (.rfind' cf) = 4 * OracleCode.encodeCode cf + 8 := rfl
        have hne0 : OracleCode.encodeCode (.rfind' cf) ≠ 0 := by omega
        have hne1 : OracleCode.encodeCode (.rfind' cf) ≠ 1 := by omega
        have hne2 : OracleCode.encodeCode (.rfind' cf) ≠ 2 := by omega
        have hne3 : OracleCode.encodeCode (.rfind' cf) ≠ 3 := by omega
        have hne4 : OracleCode.encodeCode (.rfind' cf) ≠ 4 := by omega
        have hmod : (OracleCode.encodeCode (.rfind' cf) - 5) % 4 = 3 := by omega
        have hdiv : (OracleCode.encodeCode (.rfind' cf) - 5) / 4 = OracleCode.encodeCode cf := by omega
        simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
          traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
          hne0, hne1, hne2, hne3, hne4, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
          htc₁, hti₁, hto₁, decide_true, Bool.and_true]
      | succ j ihj =>
        intro m hm
        obtain ⟨hmT, hmF⟩ := (Nat.mem_rfind (p := fun i =>
          (evalOracle (charPart P) cf (Nat.pair n.unpair.1 (i + m))).map fun k => decide (k = 0))).1 hm
        have h0F := hmF (Nat.zero_lt_succ j)
        simp only [Nat.zero_add, Part.mem_map_iff] at h0F
        obtain ⟨v, hv, hvF⟩ := h0F
        have hvne : v ≠ 0 := of_decide_eq_false hvF
        obtain ⟨t₁, htc₁, hti₁, hto₁, hv₁⟩ := ihf hv
        have hj' : j ∈ Nat.rfind (p := fun i =>
            (evalOracle (charPart P) cf (Nat.pair n.unpair.1 (i + (m + 1)))).map fun k => decide (k = 0)) := by
          refine (Nat.mem_rfind (p := fun i =>
            (evalOracle (charPart P) cf (Nat.pair n.unpair.1 (i + (m + 1)))).map fun k => decide (k = 0))).2 ?_
          refine ⟨?_, fun {k} hk => ?_⟩
          · have hadd : j + (m + 1) = j + 1 + m := by omega
            simpa only [hadd] using hmT
          · have hadd : k + (m + 1) = k + 1 + m := by omega
            simpa only [hadd] using hmF (Nat.succ_lt_succ hk)
        obtain ⟨t₂, htc₂, hti₂, hto₂, hv₂⟩ := ihj (m + 1) hj'
        let t := packTrace (.rfind' cf) (Nat.pair n.unpair.1 m) (j + 1 + m) (Nat.pair t₁ t₂)
        refine ⟨t, traceCode_packTrace .., traceInput_packTrace .., traceOutput_packTrace ..,
          fun mask hagree => ?_⟩
        have h₁lt : t₁ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_left_lt (packTrace_pos (.rfind' cf) (Nat.pair n.unpair.1 m) (j + 1 + m) (Nat.pair t₁ t₂))
        have h₂lt : t₂ < t := by
          simpa [t, tracePayload_packTrace] using
            tracePayload_right_lt (packTrace_pos (.rfind' cf) (Nat.pair n.unpair.1 m) (j + 1 + m) (Nat.pair t₁ t₂))
        rw [isValidTrace_eq_checkTraceNode]
        unfold checkTraceNode
        have hc : OracleCode.encodeCode (.rfind' cf) = 4 * OracleCode.encodeCode cf + 8 := rfl
        have hne0 : OracleCode.encodeCode (.rfind' cf) ≠ 0 := by omega
        have hne1 : OracleCode.encodeCode (.rfind' cf) ≠ 1 := by omega
        have hne2 : OracleCode.encodeCode (.rfind' cf) ≠ 2 := by omega
        have hne3 : OracleCode.encodeCode (.rfind' cf) ≠ 3 := by omega
        have hne4 : OracleCode.encodeCode (.rfind' cf) ≠ 4 := by omega
        have hmod : (OracleCode.encodeCode (.rfind' cf) - 5) % 4 = 3 := by omega
        have hdiv : (OracleCode.encodeCode (.rfind' cf) - 5) / 4 = OracleCode.encodeCode cf := by omega
        have hout : j + 1 + m = j + (m + 1) := by omega
        simp only [t, Nat.ne_of_gt (packTrace_pos ..), ↓reduceIte, traceCode_packTrace,
          traceInput_packTrace, traceOutput_packTrace, tracePayload_packTrace, Nat.unpair_pair,
          hne0, hne1, hne2, hne3, hne4, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          hv₁ mask (fun q hq => hagree q (lt_trans hq h₁lt)),
          hv₂ mask (fun q hq => hagree q (lt_trans hq h₂lt)),
          htc₁, hti₁, hto₁, htc₂, hti₂, hto₂, hvne, hout, decide_true, Bool.and_true]
    simpa [Nat.pair_unpair] using haux j n.unpair.2 hj

/-- Soundness bridge from `evalnBitmask` to `evalOracle (charPart P)` whenever `mask` agrees with
`P` on all queries `< k`. -/
theorem evalnBitmask_sound_charPart {P : ℕ → Prop} {k mask : ℕ} {c : OracleCode} {n x : ℕ}
    (h : ∀ q < k, Nat.testBit mask q = true ↔ P q)
    (hx : x ∈ evalnBitmask k mask c n) :
    x ∈ evalOracle (charPart P) c n := by
  obtain ⟨t, htk, hval, htc, hti, hto⟩ := exists_validTrace_of_mem_evalnBitmask hx
  have hsound := isValidTrace_sound_charPart (fun q hq => h q (lt_trans hq htk)) hval
  have hof : OracleCode.ofNatCode (OracleCode.encodeCode c) = c := by
    rw [← OracleCode.ofNatCode_eq, ← OracleCode.encodeCode_eq, Denumerable.ofNat_encode]
  rw [htc, hof, hti, hto] at hsound
  exact hsound

/-- Completeness and soundness characterization of `evalOracle (charPart P)` via finite-bitmask
bounded evaluation. -/
theorem evalOracle_charPart_iff_exists_evalnBitmask {P : ℕ → Prop} {c : OracleCode} {n x : ℕ} :
    x ∈ evalOracle (charPart P) c n ↔
      ∃ k mask, (∀ q < k, Nat.testBit mask q = true ↔ P q) ∧ x ∈ evalnBitmask k mask c n := by
  constructor
  · intro hx
    obtain ⟨t, htc, hti, _, hval⟩ := exists_isValidTrace_of_evalOracle_charPart hx
    refine ⟨t + 1, prefixMask P (t + 1), fun q hq => testBit_prefixMask P hq, ?_⟩
    have hvt : isValidTrace (prefixMask P (t + 1)) t = true :=
      hval _ fun q hq => testBit_prefixMask P (lt_trans hq (Nat.lt_succ_self t))
    have hsome := evalnBitmask_isSome_of_validTrace (Nat.lt_succ_self t) hvt htc hti
    cases hev : evalnBitmask (t + 1) (prefixMask P (t + 1)) c n with
    | none => simp [hev] at hsome
    | some y =>
      have hy : y ∈ evalOracle (charPart P) c n :=
        evalnBitmask_sound_charPart (fun q hq => testBit_prefixMask P hq) hev
      have hxy : y = x := Part.mem_unique hy hx
      subst hxy
      rfl
  · rintro ⟨k, mask, hagree, hx⟩
    exact evalnBitmask_sound_charPart hagree hx

end TruthMines.Core.Computability.FriedbergMuchnik
