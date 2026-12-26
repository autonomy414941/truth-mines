module

public import Mathlib.Computability.Encoding
public import Mathlib.Computability.Language
public import Mathlib.Computability.TuringMachine.Computable
public import TruthMines.Core.Complexity.CookLevin.CookLevin
public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates

/-!
# Cook–Reckhow Propositional Proof Systems

Formalization of the Cook–Reckhow (1979) framework for propositional proof systems connected
directly to `TruthMines.Core.Complexity.CookLevin` (`InP`, `InNP`, `PolyTimeReducible`,
`NPComplete`, `SAT`, `pairBoolEncoding`, `sat_npComplete`) and
`TruthMines.Core.Complexity.FiniteStackTM2`:

1. **Co-nondeterministic complexity classes & `UNSAT`:**
   - `InCoNP`, `CoNPHard`, `CoNPComplete`, `NPeqCoNP`, and `UNSAT` (over `CookLevin.decodeCNFBits`).
   - `satCompl_coNPComplete : CoNPComplete SATᶜ` and `unsat_coNPComplete : CoNPComplete UNSAT`,
     proved via a 1-pass linear-time `FinStackTM2` CNF-encoding validator.
2. **Verifier-based propositional proof systems (`ProofSystem L`):**
   - Soundness, completeness, polynomial-time verification on `CookLevin.pairBoolEncoding`,
     `IsPolyBounded`, `Simulates`, `PSimulates` (preorder: reflexive, transitive, preserves
     polynomial boundedness), `PEquiv` (equivalence relation).
   - `exists_polyBounded_proofSystem_iff_inNP`: `L` has a polynomially bounded proof system iff
     `InNP L`.
3. **Cook–Reckhow surjective-function proof systems (`CRProofSystem L`):**
   - Exact Cook–Reckhow (1979, Definition 1.1) formulation: a polynomial-time function
     `toFun : List Bool → List Bool` whose range is `L`.
   - `CRProofSystem.Simulates`, `CRProofSystem.PSimulates`, `CRProofSystem.PEquiv`, and explicit
     polynomial-time conversions `CRProofSystem.toProofSystem` and `ProofSystem.toCRProofSystem`.
   - `exists_polyBounded_crProofSystem_iff_inNP`: for nonempty `L`, `L` has a polynomially
     bounded Cook–Reckhow proof system iff `InNP L`.
4. **The Cook–Reckhow Theorem (1979):**
   - `cook_reckhow_of_coNPComplete`, `cook_reckhow_satCompl`, `cook_reckhow_unsat`, and the
     surjective-function forms `cook_reckhow_surjective_of_coNPComplete`,
     `cook_reckhow_surjective_satCompl`, `cook_reckhow_surjective_unsat`:
     a `coNP`-complete language (in particular `UNSAT` or `SATᶜ`) admits a polynomially bounded
     propositional proof system if and only if `NP = coNP`.

## References

- S. A. Cook and R. A. Reckhow, *The relative efficiency of propositional proof systems*,
  Journal of Symbolic Logic 44(1) (1979), 36–50.
- J. Krajíček, *Proof Complexity*, Cambridge University Press (2019).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.ProofComplexity

open Computability Turing StateTransition
open scoped Classical
open TruthMines.Core.Complexity.CookLevin
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ### `coNP`, `coNP`-completeness, `NP = coNP`, and `UNSAT` -/

/-- Decision problem `L : Language αΓ` is in `coNP` if its complement `Lᶜ` is in `NP`. -/
def InCoNP {αΓ : Type} (L : Language αΓ) : Prop :=
  InNP Lᶜ

/-- A language `L` is `coNP`-hard if every binary language in `coNP` reduces to `L` in
polynomial time. -/
def CoNPHard {βΓ : Type} (L : Language βΓ) : Prop :=
  ∀ L' : Language Bool, InCoNP L' → PolyTimeReducible L' L

/-- A language `L` is `coNP`-complete if it is in `coNP` and `coNP`-hard. -/
def CoNPComplete {βΓ : Type} (L : Language βΓ) : Prop :=
  InCoNP L ∧ CoNPHard L

/-- The complexity class equality `NP = coNP` on binary languages. -/
def NPeqCoNP : Prop :=
  ∀ L : Language Bool, InNP L ↔ InCoNP L

/-- The language of canonically binary-encoded unsatisfiable CNF formulas, directly dual to
`CookLevin.SAT`. -/
def UNSAT : Language Bool :=
  { s | ∃ φ : CNF, decodeCNFBits s = some φ ∧ ¬ φ.Satisfiable }

lemma polyTimeReducible_compl {αΓ βΓ : Type} {L₁ : Language αΓ} {L₂ : Language βΓ}
    (h : PolyTimeReducible L₁ L₂) : PolyTimeReducible L₁ᶜ L₂ᶜ := by
  rcases h with ⟨f, hf_iff, htm⟩
  exact ⟨f, fun x => not_congr (hf_iff x), htm⟩

theorem InCoNP.of_reducible {L₁ L₂ : Language Bool}
    (hred : PolyTimeReducible L₁ L₂) (h : InCoNP L₂) : InCoNP L₁ :=
  InNP.of_reducible (polyTimeReducible_compl hred) h

theorem CoNPHard.of_reducible {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ}
    (hhard : CoNPHard L₁) (hred : PolyTimeReducible L₁ L₂) : CoNPHard L₂ :=
  fun L' hL' => (hhard L' hL').trans hred

theorem CoNPComplete.of_reducible {αΓ βΓ : Type} [Fintype αΓ] [Inhabited αΓ]
    {L₁ : Language αΓ} {L₂ : Language βΓ}
    (hcomp : CoNPComplete L₁) (hred : PolyTimeReducible L₁ L₂) (hcoNP : InCoNP L₂) :
    CoNPComplete L₂ :=
  ⟨hcoNP, hcomp.2.of_reducible hred⟩

lemma coNPHard_compl_iff_npHard {L : Language Bool} : CoNPHard Lᶜ ↔ NPHard L := by
  constructor
  · intro h L' hL'
    have hco : InCoNP L'ᶜ := by simpa [InCoNP] using hL'
    have hred := polyTimeReducible_compl (h L'ᶜ hco)
    simpa only [compl_compl] using hred
  · intro h L' hL'
    have hred := polyTimeReducible_compl (h L'ᶜ hL')
    simpa only [compl_compl] using hred

/-- `SATᶜ` is `coNP`-complete, directly from the Cook–Levin theorem (`CookLevin.sat_npComplete`). -/
theorem satCompl_coNPComplete : CoNPComplete SATᶜ := by
  refine ⟨?_, coNPHard_compl_iff_npHard.mpr sat_npHard⟩
  unfold InCoNP
  simpa only [compl_compl] using sat_mem_NP

/-- Concrete non-vacuous witness: the empty CNF is encoded in `SAT`. -/
lemma encodeCNFBits_nil_mem_SAT : encodeCNFBits [] ∈ SAT :=
  ⟨[], decodeCNFBits_encodeCNFBits [], ⟨fun _ => false, rfl⟩⟩

/-- Concrete non-vacuous witness: `[[]]` (containing the empty clause) is encoded in `UNSAT`. -/
lemma encodeCNFBits_emptyClause_mem_UNSAT : encodeCNFBits [[]] ∈ UNSAT := by
  refine ⟨[[]], decodeCNFBits_encodeCNFBits [[]], ?_⟩
  rintro ⟨α, hα⟩
  simp [CNF.eval, Clause.eval] at hα

lemma unsat_nonempty : UNSAT.Nonempty :=
  ⟨encodeCNFBits [[]], encodeCNFBits_emptyClause_mem_UNSAT⟩

lemma satCompl_nonempty : SATᶜ.Nonempty := by
  refine ⟨encodeCNFBits [[]], ?_⟩
  rintro ⟨φ, hdec, hsat⟩
  rw [decodeCNFBits_encodeCNFBits] at hdec
  cases hdec
  rcases hsat with ⟨α, hα⟩
  simp [CNF.eval, Clause.eval] at hα

lemma unsat_subset_satCompl : ∀ s, s ∈ UNSAT → s ∈ SATᶜ := by
  intro s hs hsat
  rcases hs with ⟨φ₁, hdec₁, hunsat⟩
  rcases hsat with ⟨φ₂, hdec₂, hsat₂⟩
  rw [hdec₁] at hdec₂
  cases hdec₂
  exact hunsat hsat₂

/-! ### Reusable `FinStackTM2` gadgets -/

/-- Push a constant list of symbols onto stack `k` (so `xs.reverse` ends up on top) in one step. -/
def pushListStmt {K : Type} {Γ : K → Type} {Λ σ : Type} (k : K) :
    List (Γ k) → Turing.TM2.Stmt Γ Λ σ → Turing.TM2.Stmt Γ Λ σ
  | [], cont => cont
  | x :: rest, cont => .push k (fun _ => x) (pushListStmt k rest cont)

lemma stepAux_pushListStmt {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) (xs : List (Γ k)) (cont : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    Turing.TM2.stepAux (pushListStmt k xs cont) v S =
      Turing.TM2.stepAux cont v (Function.update S k (xs.reverse ++ S k)) := by
  induction xs generalizing S with
  | nil => simp [pushListStmt]
  | cons x rest ih =>
      dsimp only [pushListStmt, Turing.TM2.stepAux]
      rw [ih (Function.update S k (x :: S k)), Function.update_idem, Function.update_self]
      simp [List.reverse_cons, List.append_assoc]

/-! ### One-pass `FinStackTM2` validator for `CookLevin.decodeCNFBits` and `coNP`-completeness of `UNSAT` -/

/-- DFA bit-accumulator state mirroring `CookLevin.decodeCNFGo`. -/
inductive ValidCNFBitState : Type
  | empty | lastFalse | lastTrue | dead
  deriving DecidableEq

instance : Fintype ValidCNFBitState :=
  ⟨{.empty, .lastFalse, .lastTrue, .dead}, fun s => by cases s <;> simp⟩

/-- Single-token transition of the CNF-encoding validator DFA. -/
def validCNFStep (st : ValidCNFBitState × Bool) : Option CNFToken → ValidCNFBitState × Bool
  | none => (.dead, false)
  | some .bit0 =>
      match st.1 with
      | .dead => (.dead, false)
      | _ => (.lastFalse, st.2)
  | some .bit1 =>
      match st.1 with
      | .dead => (.dead, false)
      | _ => (.lastTrue, st.2)
  | some .litPos =>
      match st.1 with
      | .empty | .lastTrue => (.empty, false)
      | _ => (.dead, false)
  | some .litNeg =>
      match st.1 with
      | .empty | .lastTrue => (.empty, false)
      | _ => (.dead, false)
  | some .endClause =>
      match st.1 with
      | .empty => (.empty, true)
      | _ => (.dead, false)

/-- Stream-level bitstring validator running 3-bit chunk decoding and `validCNFStep` in one pass. -/
def validCNFStreamStep (st : ValidCNFBitState × Bool) : List Bool → Bool
  | [] => decide (st.1 = .empty ∧ st.2 = true)
  | b0 :: b1 :: b2 :: rest =>
      validCNFStreamStep (validCNFStep st (CNFToken.ofBits b0 b1 b2)) rest
  | _ => false

private def bitStateOf : List Bool → ValidCNFBitState
  | [] => .empty
  | false :: _ => .lastFalse
  | true :: _ => .lastTrue

private lemma validCNFStep_dead (o : Option CNFToken) :
    validCNFStep (.dead, false) o = (.dead, false) := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

private lemma foldl_validCNFStep_dead (ts : List CNFToken) :
    ts.foldl (fun st t => validCNFStep st (some t)) (.dead, false) = (.dead, false) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
      simp only [List.foldl_cons, validCNFStep_dead]
      exact ih

private lemma validCNFStreamStep_dead (s : List Bool) :
    validCNFStreamStep (.dead, false) s = false := by
  have hmain : ∀ (m : ℕ) (s : List Bool), s.length ≤ m →
      validCNFStreamStep (.dead, false) s = false := by
    intro m
    induction m with
    | zero =>
        intro s hs
        cases s with
        | nil => rfl
        | cons _ _ => simp at hs
    | succ m ih =>
        intro s hs
        cases s with
        | nil => rfl
        | cons b0 rest0 =>
            cases rest0 with
            | nil => rfl
            | cons b1 rest1 =>
                cases rest1 with
                | nil => rfl
                | cons b2 rest =>
                    simp only [validCNFStreamStep, validCNFStep_dead]
                    exact ih rest (by simp at hs; omega)
  exact hmain s.length s le_rfl

private lemma decodeCNFGo_isSome_eq (ts : List CNFToken) (revBits : List Bool)
    (revClause : Clause) (revForm : CNF) :
    (decodeCNFGo revBits revClause revForm ts).isSome =
      let st' := ts.foldl (fun st t => validCNFStep st (some t))
        (bitStateOf revBits, revClause.isEmpty)
      decide (st'.1 = .empty ∧ st'.2 = true) := by
  induction ts generalizing revBits revClause revForm with
  | nil =>
      cases revBits with
      | nil => cases revClause <;> rfl
      | cons b rs => cases b <;> cases revClause <;> rfl
  | cons t rest ih =>
      cases t with
      | bit0 =>
          have hst : validCNFStep (bitStateOf revBits, revClause.isEmpty) (some .bit0) =
              (bitStateOf (false :: revBits), revClause.isEmpty) := by
            cases revBits with
            | nil => rfl
            | cons b _ => cases b <;> rfl
          simpa only [decodeCNFGo, List.foldl_cons, hst] using ih (false :: revBits) revClause revForm
      | bit1 =>
          have hst : validCNFStep (bitStateOf revBits, revClause.isEmpty) (some .bit1) =
              (bitStateOf (true :: revBits), revClause.isEmpty) := by
            cases revBits with
            | nil => rfl
            | cons b _ => cases b <;> rfl
          simpa only [decodeCNFGo, List.foldl_cons, hst] using ih (true :: revBits) revClause revForm
      | litPos =>
          cases revBits with
          | nil =>
              have hst : validCNFStep (bitStateOf [], revClause.isEmpty) (some .litPos) =
                  (bitStateOf [], (⟨decodeNat [], true⟩ :: revClause).isEmpty) := rfl
              simpa only [decodeCNFGo, List.reverse_nil, isCanonBits, ↓reduceIte,
                List.foldl_cons, hst] using
                ih [] (⟨decodeNat [], true⟩ :: revClause) revForm
          | cons b rs =>
              cases b with
              | false =>
                  have hc : isCanonBits (false :: rs).reverse = false := by
                    rw [isCanonBits_eq_getLastD, List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                    rfl
                  have hst : validCNFStep (bitStateOf (false :: rs), revClause.isEmpty) (some .litPos) =
                      (.dead, false) := rfl
                  simp only [decodeCNFGo, hc, List.foldl_cons, hst, foldl_validCNFStep_dead]
                  rfl
              | true =>
                  have hc : isCanonBits (true :: rs).reverse = true := by
                    rw [List.reverse_cons]
                    exact isCanonBits_append_true rs.reverse
                  have hst : validCNFStep (bitStateOf (true :: rs), revClause.isEmpty) (some .litPos) =
                      (bitStateOf [], (⟨decodeNat (true :: rs).reverse, true⟩ :: revClause).isEmpty) := rfl
                  simpa only [decodeCNFGo, hc, ↓reduceIte, List.foldl_cons, hst] using
                    ih [] (⟨decodeNat (true :: rs).reverse, true⟩ :: revClause) revForm
      | litNeg =>
          cases revBits with
          | nil =>
              have hst : validCNFStep (bitStateOf [], revClause.isEmpty) (some .litNeg) =
                  (bitStateOf [], (⟨decodeNat [], false⟩ :: revClause).isEmpty) := rfl
              simpa only [decodeCNFGo, List.reverse_nil, isCanonBits, ↓reduceIte,
                List.foldl_cons, hst] using
                ih [] (⟨decodeNat [], false⟩ :: revClause) revForm
          | cons b rs =>
              cases b with
              | false =>
                  have hc : isCanonBits (false :: rs).reverse = false := by
                    rw [isCanonBits_eq_getLastD, List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
                    rfl
                  have hst : validCNFStep (bitStateOf (false :: rs), revClause.isEmpty) (some .litNeg) =
                      (.dead, false) := rfl
                  simp only [decodeCNFGo, hc, List.foldl_cons, hst, foldl_validCNFStep_dead]
                  rfl
              | true =>
                  have hc : isCanonBits (true :: rs).reverse = true := by
                    rw [List.reverse_cons]
                    exact isCanonBits_append_true rs.reverse
                  have hst : validCNFStep (bitStateOf (true :: rs), revClause.isEmpty) (some .litNeg) =
                      (bitStateOf [], (⟨decodeNat (true :: rs).reverse, false⟩ :: revClause).isEmpty) := rfl
                  simpa only [decodeCNFGo, hc, ↓reduceIte, List.foldl_cons, hst] using
                    ih [] (⟨decodeNat (true :: rs).reverse, false⟩ :: revClause) revForm
      | endClause =>
          cases revBits with
          | nil =>
              have hst : validCNFStep (bitStateOf [], revClause.isEmpty) (some .endClause) =
                  (bitStateOf [], ([] : Clause).isEmpty) := rfl
              simpa only [decodeCNFGo, List.isEmpty_nil, ↓reduceIte, List.foldl_cons, hst] using
                ih [] [] (revClause.reverse :: revForm)
          | cons b rs =>
              cases b with
              | false =>
                  have hst : validCNFStep (bitStateOf (false :: rs), revClause.isEmpty) (some .endClause) =
                      (.dead, false) := rfl
                  simp only [decodeCNFGo, List.foldl_cons, hst, foldl_validCNFStep_dead]
                  rfl
              | true =>
                  have hst : validCNFStep (bitStateOf (true :: rs), revClause.isEmpty) (some .endClause) =
                      (.dead, false) := rfl
                  simp only [decodeCNFGo, List.foldl_cons, hst, foldl_validCNFStep_dead]
                  rfl

private lemma validCNFStreamStep_eq_decodeTokens (s : List Bool) (st : ValidCNFBitState × Bool) :
    validCNFStreamStep st s =
      match decodeTokens s with
      | some ts =>
          let st' := ts.foldl (fun acc t => validCNFStep acc (some t)) st
          decide (st'.1 = .empty ∧ st'.2 = true)
      | none => false := by
  have hmain : ∀ (m : ℕ) (s : List Bool) (st : ValidCNFBitState × Bool), s.length ≤ m →
      validCNFStreamStep st s =
        match decodeTokens s with
        | some ts =>
            let st' := ts.foldl (fun acc t => validCNFStep acc (some t)) st
            decide (st'.1 = .empty ∧ st'.2 = true)
        | none => false := by
    intro m
    induction m with
    | zero =>
        intro s st hs
        cases s with
        | nil => rfl
        | cons _ _ => simp at hs
    | succ m ih =>
        intro s st hs
        cases s with
        | nil => rfl
        | cons b0 rest0 =>
            cases rest0 with
            | nil => rfl
            | cons b1 rest1 =>
                cases rest1 with
                | nil => rfl
                | cons b2 rest =>
                    simp only [validCNFStreamStep, decodeTokens]
                    cases htok : CNFToken.ofBits b0 b1 b2 with
                    | none =>
                        simp only [validCNFStep]
                        exact validCNFStreamStep_dead rest
                    | some t =>
                        rw [ih rest (validCNFStep st (some t)) (by simp at hs; omega)]
                        cases decodeTokens rest with
                        | none => rfl
                        | some ts => rfl
  exact hmain s.length s st le_rfl

lemma validCNFStreamStep_eq_isSome (s : List Bool) :
    validCNFStreamStep (.empty, true) s = (decodeCNFBits s).isSome := by
  rw [validCNFStreamStep_eq_decodeTokens]
  unfold decodeCNFBits
  cases decodeTokens s with
  | none => rfl
  | some ts =>
      symm
      exact decodeCNFGo_isSome_eq ts [] [] []

/-- Replace any syntactically invalid CNF bitstring by a fixed `fallback` bitstring. -/
def replaceInvalidCNFFn (fallback : List Bool) (s : List Bool) : List Bool :=
  if (decodeCNFBits s).isSome then s else fallback

inductive RInvLbl : Type
  | scan | emitOrig | clearCopy | pushFb | halt
  deriving DecidableEq

instance : Fintype RInvLbl :=
  ⟨{.scan, .emitOrig, .clearCopy, .pushFb, .halt}, fun l => by cases l <;> simp⟩

structure RInvState where
  b0 : Option Bool
  b1 : Option Bool
  b2 : Option Bool
  bs : ValidCNFBitState
  ce : Bool
  deriving DecidableEq

instance : Fintype RInvState :=
  Fintype.ofEquiv
    (Option Bool × Option Bool × Option Bool × ValidCNFBitState × Bool)
    { toFun := fun ⟨b0, b1, b2, bs, ce⟩ => ⟨b0, b1, b2, bs, ce⟩
      invFun := fun s => ⟨s.b0, s.b1, s.b2, s.bs, s.ce⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def rInvInit : RInvState := ⟨none, none, none, .empty, true⟩

def rInvProg (fallback : List Bool) :
    RInvLbl → Turing.TM2.Stmt (mapStkΓ Bool Bool) RInvLbl RInvState
  | .scan =>
      .pop .s0 (fun v o => { v with b0 := o })
        (.branch (fun v => v.b0.isSome)
          (.push .s1 (fun v => v.b0.getD false)
            (.pop .s0 (fun v o => { v with b1 := o })
              (.branch (fun v => v.b1.isSome)
                (.push .s1 (fun v => v.b1.getD false)
                  (.pop .s0 (fun v o => { v with b2 := o })
                    (.branch (fun v => v.b2.isSome)
                      (.push .s1 (fun v => v.b2.getD false)
                        (.load (fun v =>
                          let st' := validCNFStep (v.bs, v.ce)
                            (CNFToken.ofBits (v.b0.getD false) (v.b1.getD false) (v.b2.getD false))
                          ⟨none, none, none, st'.1, st'.2⟩)
                          (.goto fun _ => .scan)))
                      (.load (fun _ => rInvInit) (.goto fun _ => .clearCopy)))))
                (.load (fun _ => rInvInit) (.goto fun _ => .clearCopy)))))
          (.branch (fun v => decide (v.bs = .empty ∧ v.ce = true))
            (.load (fun _ => rInvInit) (.goto fun _ => .emitOrig))
            (.load (fun _ => rInvInit) (.goto fun _ => .clearCopy))))
  | .emitOrig =>
      revTransferStmt .s1 .s2 id false (fun v => v.b0) (fun v o => { v with b0 := o }) .emitOrig .halt
  | .clearCopy =>
      clearStackStmt .s1 (fun v => v.b0) (fun v o => { v with b0 := o }) .clearCopy .pushFb
  | .pushFb =>
      pushListStmt .s2 fallback.reverse (.goto fun _ => .halt)
  | .halt => .halt

abbrev rInvFinTM2 (fallback : List Bool) : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ Bool Bool
  Λ := RInvLbl
  main := .scan
  σ := RInvState
  initialState := rInvInit
  m := rInvProg fallback

lemma rInv_scan_evals (fallback : List Bool) :
    ∀ (m : ℕ) (s acc : List Bool) (st : ValidCNFBitState × Bool)
      (S : ∀ k, List (mapStkΓ Bool Bool k)),
      s.length ≤ m → S .s0 = s → S .s1 = acc → S .s2 = [] →
      ∃ n ≤ s.length + acc.length + 4 + s.length,
        (flip bind (Turing.TM2.step (rInvFinTM2 fallback).m))^[n]
          (some ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩) =
        some (haltList (rInvFinTM2 fallback)
          (if validCNFStreamStep st s then (s.reverse ++ acc).reverse else fallback)) := by
  intro m
  induction m with
  | zero =>
      intro s acc st S hs h0 h1 h2
      cases s with
      | nil =>
          by_cases hok : st.1 = .empty ∧ st.2 = true
          · have hdec : decide (st.1 = .empty ∧ st.2 = true) = true := decide_eq_true hok
            have hstep1 : Turing.TM2.step (rInvFinTM2 fallback).m
                ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩ =
                some ⟨some .emitOrig, rInvInit, Function.update S .s0 []⟩ := by
              change some (Turing.TM2.stepAux (rInvProg fallback .scan) _ S) = _
              simp only [rInvProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
                Option.isSome_none, hdec, cond]
            let S1 := Function.update S .s0 []
            have hS1_1 : S1 .s1 = acc := by simp [S1, h1]
            have hS1_2 : S1 .s2 = [] := by simp [S1, h2]
            have hp2 := revTransfer_evals (rInvFinTM2 fallback).m .s1 .s2 (fun h => by cases h) id false
              (fun v => v.b0) (fun v o => { v with b0 := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _, _⟩ => rfl)
              .emitOrig .halt rfl acc rInvInit S1 rfl hS1_1
            rw [hS1_2, List.append_nil, List.map_id] at hp2
            have hstk : Function.update (Function.update S1 .s1 []) .s2 acc.reverse =
                (haltList (rInvFinTM2 fallback) acc.reverse).stk := by
              funext k; cases k <;> simp [S1, haltList, rInvFinTM2, Function.update]
            rw [hstk] at hp2
            let ev1 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩
                (some ⟨some .emitOrig, rInvInit, S1⟩) :=
              ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
            let ev2 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .emitOrig, rInvInit, S1⟩
                (some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) acc.reverse).stk⟩) :=
              ⟨acc.length + 1, hp2⟩
            let ev3 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) acc.reverse).stk⟩
                (some (haltList (rInvFinTM2 fallback) acc.reverse)) := ⟨1, rfl⟩
            let ev := evalsTo_seq (evalsTo_seq ev1 ev2) ev3
            refine ⟨ev.steps, ?_, ?_⟩
            · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]; simp; omega
            · simp only [validCNFStreamStep, hdec, ↓reduceIte, List.reverse_nil, List.nil_append]
              exact ev.evals_in_steps
          · have hdec : decide (st.1 = .empty ∧ st.2 = true) = false := decide_eq_false hok
            have hstep1 : Turing.TM2.step (rInvFinTM2 fallback).m
                ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩ =
                some ⟨some .clearCopy, rInvInit, Function.update S .s0 []⟩ := by
              change some (Turing.TM2.stepAux (rInvProg fallback .scan) _ S) = _
              simp only [rInvProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
                Option.isSome_none, hdec, cond]
            let S1 := Function.update S .s0 []
            have hS1_1 : S1 .s1 = acc := by simp [S1, h1]
            have hp2 := clearStack_evals (rInvFinTM2 fallback).m .s1
              (fun v => v.b0) (fun v o => { v with b0 := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _, _⟩ => rfl)
              .clearCopy .pushFb rfl acc rInvInit S1 rfl hS1_1
            let S2 := Function.update S1 .s1 []
            have hS2_2 : S2 .s2 = [] := by simp [S2, S1, h2]
            have hstep3 : Turing.TM2.step (rInvFinTM2 fallback).m
                ⟨some .pushFb, rInvInit, S2⟩ =
                some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩ := by
              change some (Turing.TM2.stepAux (rInvProg fallback .pushFb) rInvInit S2) = _
              dsimp only [rInvProg]
              rw [stepAux_pushListStmt]
              simp only [Turing.TM2.stepAux, hS2_2, List.reverse_reverse, List.append_nil]
              congr 2; funext k; cases k <;> simp [S2, S1, haltList, rInvFinTM2, Function.update]
            let ev1 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩
                (some ⟨some .clearCopy, rInvInit, S1⟩) :=
              ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
            let ev2 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .clearCopy, rInvInit, S1⟩
                (some ⟨some .pushFb, rInvInit, S2⟩) := ⟨acc.length + 1, hp2⟩
            let ev3 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .pushFb, rInvInit, S2⟩
                (some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩) :=
              ⟨1, by rw [Function.iterate_one]; exact hstep3⟩
            let ev4 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩
                (some (haltList (rInvFinTM2 fallback) fallback)) := ⟨1, rfl⟩
            let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4
            refine ⟨ev.steps, ?_, ?_⟩
            · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]; simp; omega
            · simp only [validCNFStreamStep, hdec, Bool.false_eq_true, ↓reduceIte]
              exact ev.evals_in_steps
      | cons _ _ => simp at hs
  | succ m ih =>
      intro s acc st S hs h0 h1 h2
      cases s with
      | nil => exact ih [] acc st S (by simp) h0 h1 h2
      | cons b0 rest0 =>
          cases rest0 with
          | nil =>
              let S1 := Function.update (Function.update S .s0 []) .s1 (b0 :: acc)
              have hstep1 : Turing.TM2.step (rInvFinTM2 fallback).m
                  ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩ =
                  some ⟨some .clearCopy, rInvInit, S1⟩ := by
                change some (Turing.TM2.stepAux (rInvProg fallback .scan) _ S) = _
                simp only [rInvProg, Turing.TM2.stepAux, h0, h1, List.head?_cons, List.tail_cons,
                  List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none,
                  Option.getD_some, cond, Function.update_self,
                  Function.update_of_ne ((fun h => by cases h) : MapStk.s0 ≠ .s1),
                  Function.update_of_ne ((fun h => by cases h) : MapStk.s1 ≠ .s0)]
                congr 2; funext k; cases k <;> simp [S1, Function.update]
              have hp2 := clearStack_evals (rInvFinTM2 fallback).m .s1
                (fun v => v.b0) (fun v o => { v with b0 := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _, _⟩ => rfl)
                .clearCopy .pushFb rfl (b0 :: acc) rInvInit S1 rfl (by simp [S1])
              let S2 := Function.update S1 .s1 []
              have hS2_2 : S2 .s2 = [] := by simp [S2, S1, h2]
              have hstep3 : Turing.TM2.step (rInvFinTM2 fallback).m
                  ⟨some .pushFb, rInvInit, S2⟩ =
                  some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩ := by
                change some (Turing.TM2.stepAux (rInvProg fallback .pushFb) rInvInit S2) = _
                dsimp only [rInvProg]
                rw [stepAux_pushListStmt]
                simp only [Turing.TM2.stepAux, hS2_2, List.reverse_reverse, List.append_nil]
                congr 2; funext k; cases k <;> simp [S2, S1, haltList, rInvFinTM2, Function.update]
              let ev1 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                  ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩
                  (some ⟨some .clearCopy, rInvInit, S1⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
              let ev2 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                  ⟨some .clearCopy, rInvInit, S1⟩
                  (some ⟨some .pushFb, rInvInit, S2⟩) := ⟨(b0 :: acc).length + 1, hp2⟩
              let ev3 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                  ⟨some .pushFb, rInvInit, S2⟩
                  (some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep3⟩
              let ev4 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                  ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩
                  (some (haltList (rInvFinTM2 fallback) fallback)) := ⟨1, rfl⟩
              let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4
              refine ⟨ev.steps, ?_, ?_⟩
              · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]; simp; omega
              · simp only [validCNFStreamStep, Bool.false_eq_true, ↓reduceIte]
                exact ev.evals_in_steps
          | cons b1 rest1 =>
              cases rest1 with
              | nil =>
                  let S1 := Function.update (Function.update S .s0 []) .s1 (b1 :: b0 :: acc)
                  have hstep1 : Turing.TM2.step (rInvFinTM2 fallback).m
                      ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩ =
                      some ⟨some .clearCopy, rInvInit, S1⟩ := by
                    change some (Turing.TM2.stepAux (rInvProg fallback .scan) _ S) = _
                    simp only [rInvProg, Turing.TM2.stepAux, h0, h1, List.head?_cons, List.tail_cons,
                      List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none,
                      Option.getD_some, cond, Function.update_self,
                      Function.update_of_ne ((fun h => by cases h) : MapStk.s0 ≠ .s1),
                      Function.update_of_ne ((fun h => by cases h) : MapStk.s1 ≠ .s0)]
                    congr 2; funext k; cases k <;> simp [S1, Function.update]
                  have hp2 := clearStack_evals (rInvFinTM2 fallback).m .s1
                    (fun v => v.b0) (fun v o => { v with b0 := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _, _, _⟩ => rfl)
                    .clearCopy .pushFb rfl (b1 :: b0 :: acc) rInvInit S1 rfl (by simp [S1])
                  let S2 := Function.update S1 .s1 []
                  have hS2_2 : S2 .s2 = [] := by simp [S2, S1, h2]
                  have hstep3 : Turing.TM2.step (rInvFinTM2 fallback).m
                      ⟨some .pushFb, rInvInit, S2⟩ =
                      some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩ := by
                    change some (Turing.TM2.stepAux (rInvProg fallback .pushFb) rInvInit S2) = _
                    dsimp only [rInvProg]
                    rw [stepAux_pushListStmt]
                    simp only [Turing.TM2.stepAux, hS2_2, List.reverse_reverse, List.append_nil]
                    congr 2; funext k; cases k <;> simp [S2, S1, haltList, rInvFinTM2, Function.update]
                  let ev1 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                      ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩
                      (some ⟨some .clearCopy, rInvInit, S1⟩) :=
                    ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
                  let ev2 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                      ⟨some .clearCopy, rInvInit, S1⟩
                      (some ⟨some .pushFb, rInvInit, S2⟩) := ⟨(b1 :: b0 :: acc).length + 1, hp2⟩
                  let ev3 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                      ⟨some .pushFb, rInvInit, S2⟩
                      (some ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩) :=
                    ⟨1, by rw [Function.iterate_one]; exact hstep3⟩
                  let ev4 : EvalsTo (Turing.TM2.step (rInvFinTM2 fallback).m)
                      ⟨some .halt, rInvInit, (haltList (rInvFinTM2 fallback) fallback).stk⟩
                      (some (haltList (rInvFinTM2 fallback) fallback)) := ⟨1, rfl⟩
                  let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4
                  refine ⟨ev.steps, ?_, ?_⟩
                  · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4]; simp; omega
                  · simp only [validCNFStreamStep, Bool.false_eq_true, ↓reduceIte]
                    exact ev.evals_in_steps
              | cons b2 rest =>
                  let st' := validCNFStep st (CNFToken.ofBits b0 b1 b2)
                  let S1 := Function.update (Function.update S .s0 rest) .s1 (b2 :: b1 :: b0 :: acc)
                  have hstep1 : Turing.TM2.step (rInvFinTM2 fallback).m
                      ⟨some .scan, ⟨none, none, none, st.1, st.2⟩, S⟩ =
                      some ⟨some .scan, ⟨none, none, none, st'.1, st'.2⟩, S1⟩ := by
                    change some (Turing.TM2.stepAux (rInvProg fallback .scan) _ S) = _
                    simp only [rInvProg, Turing.TM2.stepAux, h0, h1, List.head?_cons, List.tail_cons,
                      Option.isSome_some, Option.getD_some, cond, Function.update_self,
                      Function.update_of_ne ((fun h => by cases h) : MapStk.s0 ≠ .s1),
                      Function.update_of_ne ((fun h => by cases h) : MapStk.s1 ≠ .s0)]
                    congr 2; funext k; cases k <;> simp [S1, Function.update]
                  rcases ih rest (b2 :: b1 :: b0 :: acc) st' S1 (by simp at hs; omega)
                    (by simp [S1]) (by simp [S1]) (by simp [S1, h2]) with ⟨n, hn, hrun⟩
                  refine ⟨n + 1, by simp at hn ⊢; omega, ?_⟩
                  rw [Function.iterate_succ_apply, flip_bind_some, hstep1]
                  have hrev : (rest.reverse ++ b2 :: b1 :: b0 :: acc).reverse =
                      ((b0 :: b1 :: b2 :: rest).reverse ++ acc).reverse := by
                    simp [List.reverse_cons, List.append_assoc]
                  simpa [validCNFStreamStep, st', hrev] using hrun

/-- Linear-time `FinStackTM2` computing `replaceInvalidCNFFn fallback`. -/
noncomputable def replaceInvalidCNFFinStackTM2 (fallback : List Bool) :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (replaceInvalidCNFFn fallback) where
  toTM2 :=
    { tm := rInvFinTM2 fallback
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
      outputsFun := fun s => by
        have h0 : (initList (rInvFinTM2 fallback) (s.map (Equiv.refl Bool).invFun)).stk .s0 = s := by
          have := initList_stk_eq (rInvFinTM2 fallback) (s.map (Equiv.refl Bool).invFun)
          dsimp only [rInvFinTM2] at this
          simpa [List.map_id] using this
        let hex := rInv_scan_evals fallback s.length s [] (.empty, true)
          (initList (rInvFinTM2 fallback) (s.map (Equiv.refl Bool).invFun)).stk
          le_rfl h0 rfl rfl
        have hval : (if validCNFStreamStep (.empty, true) s then (s.reverse ++ []).reverse else fallback) =
            replaceInvalidCNFFn fallback s := by
          simp [replaceInvalidCNFFn, validCNFStreamStep_eq_isSome]
        have hrun : (flip bind (Turing.TM2.step (rInvFinTM2 fallback).m))^[hex.choose]
            (some (initList (rInvFinTM2 fallback) (s.map (Equiv.refl Bool).invFun))) =
            some (haltList (rInvFinTM2 fallback)
              ((replaceInvalidCNFFn fallback s).map (Equiv.refl Bool).invFun)) := by
          have h := hex.choose_spec.2.trans
            (congrArg (fun l => some (haltList (rInvFinTM2 fallback) l)) hval)
          have hmap : (replaceInvalidCNFFn fallback s).map (Equiv.refl Bool).invFun =
              replaceInvalidCNFFn fallback s := List.map_id _
          rw [hmap]
          exact h
        refine ⟨⟨hex.choose, hrun⟩, ?_⟩
        have hn := hex.choose_spec.1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          id_eq, List.length_nil] at hn ⊢
        omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .s1 => inferInstance
    | .s2 => inferInstance

/-- Polynomial-time many-one reduction `SATᶜ ≤_p UNSAT`. -/
theorem satCompl_reducible_unsat : PolyTimeReducible SATᶜ UNSAT := by
  refine ⟨replaceInvalidCNFFn (encodeCNFBits [[]]), ?_,
    ⟨(replaceInvalidCNFFinStackTM2 (encodeCNFBits [[]])).toTM2⟩⟩
  intro s
  unfold replaceInvalidCNFFn
  cases hdec : decodeCNFBits s with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ => encodeCNFBits_emptyClause_mem_UNSAT, fun _ hsat => ?_⟩
      rcases hsat with ⟨φ, hdec', _⟩
      rw [hdec] at hdec'; cases hdec'
  | some φ =>
      simp only [Option.isSome_some, ↓reduceIte]
      constructor
      · intro hnot
        refine ⟨φ, hdec, fun hsat => hnot ⟨φ, hdec, hsat⟩⟩
      · rintro ⟨ψ, hdec', hunsat⟩ ⟨ψ', hdec'', hsat⟩
        rw [hdec] at hdec' hdec''
        cases hdec'; cases hdec''
        exact hunsat hsat

/-- Polynomial-time many-one reduction `UNSATᶜ ≤_p SAT`. -/
theorem unsatCompl_reducible_sat : PolyTimeReducible UNSATᶜ SAT := by
  refine ⟨replaceInvalidCNFFn (encodeCNFBits []), ?_,
    ⟨(replaceInvalidCNFFinStackTM2 (encodeCNFBits [])).toTM2⟩⟩
  intro s
  unfold replaceInvalidCNFFn
  cases hdec : decodeCNFBits s with
  | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ => encodeCNFBits_nil_mem_SAT, fun _ hunsat => ?_⟩
      rcases hunsat with ⟨φ, hdec', _⟩
      rw [hdec] at hdec'; cases hdec'
  | some φ =>
      simp only [Option.isSome_some, ↓reduceIte]
      constructor
      · intro hnot
        refine ⟨φ, hdec, ?_⟩
        by_contra hunsat
        exact hnot ⟨φ, hdec, hunsat⟩
      · rintro ⟨ψ, hdec', hsat⟩ ⟨ψ', hdec'', hunsat⟩
        rw [hdec] at hdec' hdec''
        cases hdec'; cases hdec''
        exact hunsat hsat

/-- `UNSAT` belongs to `coNP`. -/
theorem unsat_mem_coNP : InCoNP UNSAT :=
  InNP.of_reducible unsatCompl_reducible_sat sat_mem_NP

/-- `UNSAT` is `coNP`-hard. -/
theorem unsat_coNPHard : CoNPHard UNSAT :=
  satCompl_coNPComplete.2.of_reducible satCompl_reducible_unsat

/-- `UNSAT` is `coNP`-complete. -/
theorem unsat_coNPComplete : CoNPComplete UNSAT :=
  ⟨unsat_mem_coNP, unsat_coNPHard⟩

/-! ### Additional `FinStackTM2` combinators for `p`-simulation and Cook–Reckhow equivalence -/

/-! #### Projection `snd` on tagged lists -/

def sndProg {αΓ βΓ : Type} [Inhabited βΓ] :
    FstLbl → Turing.TM2.Stmt (mapStkΓ (αΓ ⊕ βΓ) βΓ) FstLbl (Option (αΓ ⊕ βΓ) × Option βΓ)
  | .scan =>
      .pop .s0 (fun v x => (x, v.2))
        (.branch (fun v => v.1.isSome)
          (.branch (fun v => match v.1 with | some (.inr _) => true | _ => false)
            (.push .s1 (fun v => match v.1 with | some (.inr b) => b | _ => default)
              (.load (fun _ => (none, none)) (.goto fun _ => .scan)))
            (.load (fun _ => (none, none)) (.goto fun _ => .scan)))
          (.load (fun _ => (none, none)) (.goto fun _ => .rev)))
  | .rev =>
      revTransferStmt .s1 .s2 id default Prod.snd (fun v o => (v.1, o)) .rev .halt
  | .halt => .halt

abbrev sndFinTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ] : FinTM2 where
  K := MapStk
  k₀ := .s0
  k₁ := .s2
  Γ := mapStkΓ (αΓ ⊕ βΓ) βΓ
  Λ := FstLbl
  main := .scan
  σ := Option (αΓ ⊕ βΓ) × Option βΓ
  initialState := (none, none)
  m := sndProg

lemma snd_scan_evals {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ]
    (s : List (αΓ ⊕ βΓ)) (S : ∀ k, List (mapStkΓ (αΓ ⊕ βΓ) βΓ k)) (h0 : S .s0 = s) :
    (flip bind (Turing.TM2.step (sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m))^[s.length + 1]
        (some ⟨some .scan, (none, none), S⟩) =
      some ⟨some .rev, (none, none),
        Function.update (Function.update S .s0 []) .s1
          ((s.filterMap (fun | .inl _ => none | .inr b => some b)).reverse ++ S .s1)⟩ := by
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one]
      have hstep : Turing.TM2.step (sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
          ⟨some .scan, (none, none), S⟩ = some ⟨some .rev, (none, none), S⟩ := by
        change some (Turing.TM2.stepAux (sndProg .scan) (none, none) S) = _
        simp only [sndProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      change Turing.TM2.step (sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
        ⟨some .scan, (none, none), S⟩ = _
      rw [hstep]
      congr 2; funext k; cases k <;> simp [Function.update, h0]
  | cons x rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases x with
      | inl a =>
          let S' := Function.update S .s0 rest
          have hstep : Turing.TM2.step (sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
              ⟨some .scan, (none, none), S⟩ = some ⟨some .scan, (none, none), S'⟩ := by
            change some (Turing.TM2.stepAux (sndProg .scan) (none, none) S) = _
            simp only [sndProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            rfl
          rw [hstep, ih S' rfl]
          congr 2; funext k
          cases k <;> simp [S', Function.update]
      | inr b =>
          let S' := Function.update (Function.update S .s0 rest) .s1 (b :: S .s1)
          have hstep : Turing.TM2.step (sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)).m
              ⟨some .scan, (none, none), S⟩ = some ⟨some .scan, (none, none), S'⟩ := by
            change some (Turing.TM2.stepAux (sndProg .scan) (none, none) S) = _
            simp only [sndProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond]
            rfl
          rw [hstep, ih S' rfl]
          congr 2; funext k
          cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]

/-- Linear-time `FinStackTM2` extracting the `Sum.inr` elements of a tagged list. -/
noncomputable def sndFinStackTM2 {αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ] [Inhabited βΓ] :
    FinStackTM2ComputableInPolyTime (id : List (αΓ ⊕ βΓ) → List (αΓ ⊕ βΓ))
      (id : List βΓ → List βΓ)
      (fun s => s.filterMap (fun | .inl _ => none | .inr b => some b)) where
  toTM2 :=
    { tm := sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)
      inputAlphabet := Equiv.refl (αΓ ⊕ βΓ)
      outputAlphabet := Equiv.refl βΓ
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
      outputsFun := fun s => by
        let M := sndFinTM2 (αΓ := αΓ) (βΓ := βΓ)
        let out := s.filterMap (fun | .inl _ => none | .inr b => some b)
        have h0 : (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s0 = s := by
          have := initList_stk_eq M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)
          dsimp only [M, sndFinTM2] at this
          simpa [List.map_id] using this
        have hp1 := snd_scan_evals s _ h0
        have h1_emp : (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s1 = [] := rfl
        rw [h1_emp, List.append_nil] at hp1
        let S1 := Function.update
          (Function.update (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun)).stk .s0 [])
          .s1 out.reverse
        have hp2 := revTransfer_evals M.m .s1 .s2 (fun h => by cases h) id default
          Prod.snd (fun v o => (v.1, o)) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
          .rev .halt rfl out.reverse (none, none) S1 rfl rfl
        have hS1_s2 : S1 .s2 = [] := rfl
        rw [hS1_s2, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp2
        have hstk_end : Function.update (Function.update S1 .s1 []) .s2 out =
            (haltList M (out.map (Equiv.refl βΓ).invFun)).stk := by
          funext k; cases k <;> simp [S1, M, sndFinTM2, haltList, Function.update, List.map_id]
        rw [hstk_end] at hp2
        let ev1 : EvalsTo (Turing.TM2.step M.m)
            (initList M (s.map (Equiv.refl (αΓ ⊕ βΓ)).invFun))
            (some ⟨some .rev, (none, none), S1⟩) := ⟨s.length + 1, hp1⟩
        let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .rev, (none, none), S1⟩
            (some ⟨some .halt, (none, none), (haltList M (out.map (Equiv.refl βΓ).invFun)).stk⟩) :=
          ⟨out.length + 1, hp2⟩
        let ev3 : EvalsTo (Turing.TM2.step M.m)
            ⟨some .halt, (none, none), (haltList M (out.map (Equiv.refl βΓ).invFun)).stk⟩
            (some (haltList M (out.map (Equiv.refl βΓ).invFun))) := ⟨1, rfl⟩
        refine ⟨evalsTo_seq (evalsTo_seq ev1 ev2) ev3, ?_⟩
        have hlen : out.length ≤ s.length := List.length_filterMap_le _ _
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          id_eq]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]
        omega }
  stkAlphabetFin
    | .s0 => inferInstance
    | .s1 => inferInstance
    | .s2 => inferInstance

/-- Projection `(x, π) ↦ π` on `pairBoolEncoding`. -/
noncomputable def sndPairFinStackTM2 :
    FinStackTM2ComputableInPolyTime pairBoolEncoding.encode (id : List Bool → List Bool)
      (fun p : List Bool × List Bool => p.2) :=
  finStackReencode sndFinStackTM2 pairBoolEncoding.encode (fun _ => rfl) (fun p => by
    simp [pairBoolEncoding, encodingProd, encodingList, List.filterMap_append, List.filterMap_map])

/-! #### Pairing `(x, π) ↦ (x, g (x, π))` via `evalsTo_embedStmtR` -/

inductive PairWithAuxStk : Type
  | inp | xRev | inRev | gRev | out
  deriving DecidableEq

instance : Fintype PairWithAuxStk :=
  ⟨{.inp, .xRev, .inRev, .gRev, .out}, fun k => by cases k <;> simp⟩

abbrev pairWithAuxΓ : PairWithAuxStk → Type
  | .inp => Bool ⊕ Bool
  | .xRev => Bool
  | .inRev => Bool ⊕ Bool
  | .gRev => Bool
  | .out => Bool ⊕ Bool

inductive PairWithLbl (Λ : Type) : Type
  | split | loadSub | run (l : Λ) | revG | emitG | emitX | halt
  deriving DecidableEq

instance {Λ : Type} [Fintype Λ] : Fintype (PairWithLbl Λ) :=
  Fintype.ofEquiv (Fin 6 ⊕ Λ)
    { toFun := fun
        | .inl 0 => .split | .inl 1 => .loadSub | .inl 2 => .revG
        | .inl 3 => .emitG | .inl 4 => .emitX | .inl 5 => .halt | .inr l => .run l
      invFun := fun
        | .split => .inl 0 | .loadSub => .inl 1 | .revG => .inl 2
        | .emitG => .inl 3 | .emitX => .inl 4 | .halt => .inl 5 | .run l => .inr l
      left_inv := fun x => by cases x with | inl i => fin_cases i <;> rfl | inr l => rfl
      right_inv := fun x => by cases x <;> rfl }

structure PairWithAuxState where
  cur : Option (Bool ⊕ Bool)
  b : Option Bool
  deriving DecidableEq

instance : Fintype PairWithAuxState :=
  Fintype.ofEquiv (Option (Bool ⊕ Bool) × Option Bool)
    { toFun := fun ⟨c, b⟩ => ⟨c, b⟩
      invFun := fun s => ⟨s.cur, s.b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def pairWithProg (sub : FinTM2) (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀)
    (eOut : sub.Γ sub.k₁ ≃ Bool) :
    PairWithLbl sub.Λ →
      Turing.TM2.Stmt (sumΓ pairWithAuxΓ sub.Γ) (PairWithLbl sub.Λ) (PairWithAuxState × sub.σ)
  | .split =>
      .pop (.inl .inp) (fun v o => ({ v.1 with cur := o }, v.2))
        (.branch (fun v => v.1.cur.isSome)
          (.push (.inl .inRev) (fun v => v.1.cur.getD (.inl false))
            (.branch (fun v => match v.1.cur with | some (.inl _) => true | _ => false)
              (.push (.inl .xRev)
                (fun v => match v.1.cur with | some (.inl b) => b | _ => false)
                (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .split)))
              (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .split))))
          (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .loadSub)))
  | .loadSub =>
      revTransferStmt (.inl .inRev) (.inr sub.k₀) eIn (eIn (.inl false))
        (fun v => v.1.cur.map eIn) (fun v o => ({ v.1 with cur := o.map eIn.symm }, v.2))
        .loadSub (.run sub.main)
  | .run l => embedStmtR PairWithLbl.run .revG (sub.m l)
  | .revG =>
      revTransferStmt (.inr sub.k₁) (.inl .gRev) eOut false
        (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
        .revG .emitG
  | .emitG =>
      revTransferStmt (.inl .gRev) (.inl .out) Sum.inr (.inr false)
        (fun v => v.1.cur)
        (fun v o => ({ v.1 with cur := o }, v.2))
        .emitG .emitX
  | .emitX =>
      revTransferStmt (.inl .xRev) (.inl .out) Sum.inl (.inl false)
        (fun v => v.1.cur)
        (fun v o => ({ v.1 with cur := o }, v.2))
        .emitX .halt
  | .halt => .halt

abbrev pairWithFinTM2 (sub : FinTM2) (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀)
    (eOut : sub.Γ sub.k₁ ≃ Bool) : FinTM2 :=
  letI : Fintype sub.K := sub.kFin
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  { K := PairWithAuxStk ⊕ sub.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := sumΓ pairWithAuxΓ sub.Γ
    Λ := PairWithLbl sub.Λ
    main := .split
    σ := PairWithAuxState × sub.σ
    initialState := (⟨none, none⟩, sub.initialState)
    m := pairWithProg sub eIn eOut }

lemma pairWith_split_evals (sub : FinTM2) (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀)
    (eOut : sub.Γ sub.k₁ ≃ Bool) (s : List (Bool ⊕ Bool)) (vs : sub.σ)
    (S : ∀ k, List (sumΓ pairWithAuxΓ sub.Γ k)) (h0 : S (.inl .inp) = s) :
    (flip bind (Turing.TM2.step (pairWithFinTM2 sub eIn eOut).m))^[s.length + 1]
        (some ⟨some .split, (⟨none, none⟩, vs), S⟩) =
      some ⟨some .loadSub, (⟨none, none⟩, vs),
        Function.update
          (Function.update
            (Function.update S (.inl .inp) [])
            (.inl .inRev) (s.reverse ++ S (.inl .inRev)))
          (.inl .xRev)
          ((s.filterMap (fun | .inl b => some b | .inr _ => none)).reverse ++ S (.inl .xRev))⟩ := by
  let : DecidableEq sub.K := sub.kDecidableEq
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
      have hstep : Turing.TM2.step (pairWithFinTM2 sub eIn eOut).m
          ⟨some .split, (⟨none, none⟩, vs), S⟩ =
          some ⟨some .loadSub, (⟨none, none⟩, vs), S⟩ := by
        change some (Turing.TM2.stepAux (pairWithProg sub eIn eOut .split) _ S) = _
        simp only [pairWithProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k with
        | inl a => cases a <;> simp [Function.update, h0]
        | inr b => simp [Function.update]
      rw [hstep]
      congr 2; funext k; cases k with
      | inl a => cases a <;> simp [Function.update, h0]
      | inr b => simp [Function.update]
  | cons x rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases x with
      | inl a =>
          let S' := Function.update
            (Function.update (Function.update S (.inl .inp) rest)
              (.inl .inRev) (.inl a :: S (.inl .inRev)))
            (.inl .xRev) (a :: S (.inl .xRev))
          have hstep : Turing.TM2.step (pairWithFinTM2 sub eIn eOut).m
              ⟨some .split, (⟨none, none⟩, vs), S⟩ =
              some ⟨some .split, (⟨none, none⟩, vs), S'⟩ := by
            change some (Turing.TM2.stepAux (pairWithProg sub eIn eOut .split) _ S) = _
            simp only [pairWithProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k with
          | inl c => cases c <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr c => simp [S', Function.update]
      | inr b =>
          let S' := Function.update (Function.update S (.inl .inp) rest)
            (.inl .inRev) (.inr b :: S (.inl .inRev))
          have hstep : Turing.TM2.step (pairWithFinTM2 sub eIn eOut).m
              ⟨some .split, (⟨none, none⟩, vs), S⟩ =
              some ⟨some .split, (⟨none, none⟩, vs), S'⟩ := by
            change some (Turing.TM2.stepAux (pairWithProg sub eIn eOut .split) _ S) = _
            simp only [pairWithProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k with
          | inl c => cases c <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr c => simp [S', Function.update]

/-- Lift `g : List Bool × List Bool → List Bool` to `(x, π) ↦ (x, g (x, π))` in `FinStackTM2`. -/
noncomputable def pairFstWithFinStackTM2 {g : List Bool × List Bool → List Bool}
    (hg : FinStackTM2ComputableInPolyTime pairBoolEncoding.encode (id : List Bool → List Bool) g) :
    FinStackTM2ComputableInPolyTime pairBoolEncoding.encode pairBoolEncoding.encode
      (fun p : List Bool × List Bool => (p.1, g p)) :=
  let sub := hg.toTM2.tm
  let eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀ := hg.toTM2.inputAlphabet.symm
  let eOut : sub.Γ sub.k₁ ≃ Bool := hg.toTM2.outputAlphabet
  let M := pairWithFinTM2 sub eIn eOut
  letI : ∀ k : sub.K, Fintype (sub.Γ k) := hg.stkAlphabetFin
  { toTM2 :=
      { tm := M
        inputAlphabet := Equiv.refl (Bool ⊕ Bool)
        outputAlphabet := Equiv.refl (Bool ⊕ Bool)
        time := Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * outLenPoly hg.toTM2 +
          hg.toTM2.time + Polynomial.C 10
        outputsFun := fun ⟨x, π⟩ => by
          letI : DecidableEq sub.K := sub.kDecidableEq
          let xs := pairBoolEncoding.encode (x, π)
          have hxs_x : xs.filterMap (fun | .inl b => some b | .inr _ => none) = x := by
            simp [xs, pairBoolEncoding, encodingProd, encodingList, List.filterMap_append,
              List.filterMap_map]
          have h0 : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inp) = xs := by
            have := initList_stk_eq M (xs.map (Equiv.refl _).invFun)
            dsimp only [M] at this; simpa [List.map_id] using this
          have hS0 : ∀ k : PairWithAuxStk ⊕ sub.K, k ≠ .inl .inp →
              (initList M (xs.map (Equiv.refl _).invFun)).stk k = [] := fun k hk =>
            initList_stk_ne M _ hk
          have hp1 := pairWith_split_evals sub eIn eOut xs sub.initialState _ h0
          have hS0_inRev : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inRev) = [] :=
            hS0 _ (fun h => by cases h)
          have hS0_xRev : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .xRev) = [] :=
            hS0 _ (fun h => by cases h)
          rw [hS0_inRev, hS0_xRev, List.append_nil, List.append_nil, hxs_x] at hp1
          let S1 := Function.update
            (Function.update
              (Function.update (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inp) [])
              (.inl .inRev) xs.reverse)
            (.inl .xRev) x.reverse
          have hp2 := revTransfer_evals M.m (.inl .inRev) (.inr sub.k₀) (by simp)
            eIn (eIn (.inl false))
            (fun v => v.1.cur.map eIn) (fun v o => ({ v.1 with cur := o.map eIn.symm }, v.2))
            (fun _ _ => by simp) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => by simp)
            .loadSub (.run sub.main) rfl xs.reverse (⟨none, none⟩, sub.initialState) S1 rfl
            (by dsimp only [S1]; rw [Function.update_of_ne (fun h => by cases h), Function.update_self])
          have hS1_k0 : S1 (.inr sub.k₀) = [] := by
            simp [S1, Function.update, initList]
          rw [hS1_k0, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp2
          let S_aux : ∀ k, List (pairWithAuxΓ k) := fun
            | .xRev => x.reverse | _ => []
          let S_sub := (initList sub (xs.map hg.toTM2.inputAlphabet.invFun)).stk
          have hS2_eq : Function.update (Function.update S1 (.inl .inRev) []) (.inr sub.k₀)
              (xs.map eIn) = sumStk S_aux S_sub := by
            funext k; cases k with
            | inl a =>
                cases a <;> (
                  dsimp only [S1, S_aux, sumStk, M, initList, pairWithFinTM2]
                  repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (fun h => by cases h)])
                  try rw [dite_eq_right (fun h => by cases h)])
            | inr b =>
                dsimp only [S1, S_sub, sumStk]
                by_cases hb : b = sub.k₀
                · subst hb; rw [Function.update_self, initList_stk_eq]; rfl
                · rw [Function.update_of_ne (fun h => hb (Sum.inr.inj h)),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h)]
                  exact (hS0 (.inr b) (by intro h; cases h)).trans (initList_stk_ne sub _ hb).symm
          rw [hS2_eq] at hp2
          let hout := hg.toTM2.outputsFun (x, π)
          let c_end := haltList sub ((g (x, π)).map hg.toTM2.outputAlphabet.invFun)
          have hp3 := evalsTo_embedStmtR sub M.m PairWithLbl.run .revG (fun _ => rfl)
            hout.steps (initList sub (xs.map hg.toTM2.inputAlphabet.invFun)) c_end
            ⟨none, none⟩ S_aux rfl hout.evals_in_steps
          let S3 := sumStk S_aux c_end.stk
          have hc1 : c_end.stk sub.k₁ = (g (x, π)).map hg.toTM2.outputAlphabet.invFun :=
            haltList_stk_eq sub _
          have hp4 := revTransfer_evals M.m (.inr sub.k₁) (.inl .gRev) (by simp)
            eOut false
            (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
            .revG .emitG rfl ((g (x, π)).map hg.toTM2.outputAlphabet.invFun)
            (⟨none, none⟩, c_end.var) S3 rfl (by simp [S3, hc1])
          have hmap_g : (((g (x, π)).map hg.toTM2.outputAlphabet.invFun).map eOut).reverse =
              (g (x, π)).reverse := by
            simp [List.map_map, Function.comp_def, eOut]
          have hS3_gRev : S3 (.inl .gRev) = [] := rfl
          rw [hS3_gRev, List.append_nil, hmap_g, List.length_map] at hp4
          let S4 := Function.update (Function.update S3 (.inr sub.k₁) []) (.inl .gRev) (g (x, π)).reverse
          have hp5 := revTransfer_evals M.m (.inl .gRev) (.inl .out) (fun h => by cases h)
            Sum.inr (.inr false)
            (fun v => v.1.cur)
            (fun v o => ({ v.1 with cur := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
            .emitG .emitX rfl (g (x, π)).reverse (⟨none, none⟩, c_end.var) S4 rfl rfl
          have hS4_out : S4 (.inl .out) = [] := by simp [S4, S3, S_aux, Function.update]
          rw [hS4_out, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp5
          let S5 := Function.update (Function.update S4 (.inl .gRev) []) (.inl .out) ((g (x, π)).map Sum.inr)
          have hp6 := revTransfer_evals M.m (.inl .xRev) (.inl .out) (fun h => by cases h)
            Sum.inl (.inl false)
            (fun v => v.1.cur)
            (fun v o => ({ v.1 with cur := o }, v.2))
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
            .emitX .halt rfl x.reverse (⟨none, none⟩, c_end.var) S5 rfl
            (by simp [S5, S4, S3, S_aux])
          have hS5_out : S5 (.inl .out) = (g (x, π)).map Sum.inr := by simp [S5]
          rw [hS5_out, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp6
          have hS6_eq : Function.update (Function.update S5 (.inl .xRev) []) (.inl .out)
              (x.map Sum.inl ++ (g (x, π)).map Sum.inr) =
              (haltList M ((pairBoolEncoding.encode (x, g (x, π))).map (Equiv.refl _).invFun)).stk := by
            funext k; cases k with
            | inl a => cases a <;> simp [S5, S4, S3, S_aux, M, haltList, Function.update,
                pairBoolEncoding, encodingProd, encodingList]
            | inr b =>
                by_cases hb : b = sub.k₁
                · subst hb; simp [S5, S4, S3, M, haltList, Function.update]
                · have hce : c_end.stk b = [] := haltList_stk_ne sub _ hb
                  simp [S5, S4, S3, M, haltList, Function.update, hb, hce]
          rw [hS6_eq] at hp6
          let ev1 : EvalsTo (Turing.TM2.step M.m)
              (initList M (xs.map (Equiv.refl _).invFun))
              (some ⟨some .loadSub, (⟨none, none⟩, sub.initialState), S1⟩) := ⟨xs.length + 1, hp1⟩
          let ev2 : EvalsTo (Turing.TM2.step M.m) ⟨some .loadSub, _, S1⟩
              (some ⟨some (.run sub.main), _, sumStk S_aux S_sub⟩) := ⟨xs.length + 1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step M.m) ⟨some (.run sub.main), _, sumStk S_aux S_sub⟩
              (some ⟨some .revG, _, S3⟩) := ⟨hout.steps, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step M.m) ⟨some .revG, _, S3⟩
              (some ⟨some .emitG, _, S4⟩) := ⟨(g (x, π)).length + 1, hp4⟩
          let ev5 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitG, _, S4⟩
              (some ⟨some .emitX, _, S5⟩) := ⟨(g (x, π)).length + 1, hp5⟩
          let ev6 : EvalsTo (Turing.TM2.step M.m) ⟨some .emitX, _, S5⟩
              (some ⟨some .halt, (⟨none, none⟩, c_end.var),
                (haltList M ((pairBoolEncoding.encode (x, g (x, π))).map (Equiv.refl _).invFun)).stk⟩) :=
            ⟨x.length + 1, hp6⟩
          let ev7 : EvalsTo (Turing.TM2.step M.m) ⟨some .halt, _, _⟩
              (some (haltList M ((pairBoolEncoding.encode (x, g (x, π))).map (Equiv.refl _).invFun))) :=
            ⟨1, rfl⟩
          refine ⟨evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
            (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7, ?_⟩
          have hg_le : (g (x, π)).length ≤ (outLenPoly hg.toTM2).eval xs.length := by
            simpa [xs] using tm2ComputableInPolyTime_output_length_le hg.toTM2 (x, π)
          have ht_le : hout.steps ≤ hg.toTM2.time.eval xs.length := by
            simpa [xs] using hout.steps_le_m
          have hx_le : x.length ≤ xs.length := by
            simp [xs, pairBoolEncoding, encodingProd, encodingList]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
          dsimp only [xs] at hg_le ht_le hx_le ⊢
          omega }
    stkAlphabetFin := sumΓFintype (Γ₁ := pairWithAuxΓ) (fun k => by cases k <;> infer_instance)
      hg.stkAlphabetFin }

/-! #### Equality check `(a, b) ↦ decide (a = b)` on `pairBoolEncoding` -/

inductive EqPairStk : Type
  | inp | aRev | bRev | out
  deriving DecidableEq

instance : Fintype EqPairStk := ⟨{.inp, .aRev, .bRev, .out}, fun k => by cases k <;> simp⟩

abbrev eqPairΓ : EqPairStk → Type
  | .inp => Bool ⊕ Bool
  | .aRev => Bool
  | .bRev => Bool
  | .out => Bool

inductive EqPairLbl : Type
  | split | cmp | clearA | clearB | pushFalse | halt
  deriving DecidableEq

instance : Fintype EqPairLbl :=
  ⟨{.split, .cmp, .clearA, .clearB, .pushFalse, .halt}, fun l => by cases l <;> simp⟩

structure EqPairState where
  cur : Option (Bool ⊕ Bool)
  a : Option Bool
  b : Option Bool
  deriving DecidableEq

instance : Fintype EqPairState :=
  Fintype.ofEquiv (Option (Bool ⊕ Bool) × Option Bool × Option Bool)
    { toFun := fun ⟨c, a, b⟩ => ⟨c, a, b⟩
      invFun := fun s => ⟨s.cur, s.a, s.b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def eqPairProg : EqPairLbl → Turing.TM2.Stmt eqPairΓ EqPairLbl EqPairState
  | .split =>
      .pop .inp (fun v o => { v with cur := o })
        (.branch (fun v => v.cur.isSome)
          (.branch (fun v => match v.cur with | some (.inl _) => true | _ => false)
            (.push .aRev (fun v => match v.cur with | some (.inl x) => x | _ => false)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .split)))
            (.push .bRev (fun v => match v.cur with | some (.inr y) => y | _ => false)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .split))))
          (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .cmp)))
  | .cmp =>
      .pop .aRev (fun v o => { v with a := o })
        (.pop .bRev (fun v o => { v with b := o })
          (.branch (fun v => v.a.isNone && v.b.isNone)
            (.push .out (fun _ => true)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .halt)))
            (.branch (fun v => match v.a, v.b with | some x, some y => x == y | _, _ => false)
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .cmp))
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .clearA)))))
  | .clearA =>
      clearStackStmt .aRev (fun v => v.a) (fun v o => { v with a := o }) .clearA .clearB
  | .clearB =>
      clearStackStmt .bRev (fun v => v.b) (fun v o => { v with b := o }) .clearB .pushFalse
  | .pushFalse =>
      .push .out (fun _ => false) (.goto fun _ => .halt)
  | .halt => .halt

abbrev eqPairFinTM2 : FinTM2 where
  K := EqPairStk
  k₀ := .inp
  k₁ := .out
  Γ := eqPairΓ
  Λ := EqPairLbl
  main := .split
  σ := EqPairState
  initialState := ⟨none, none, none⟩
  m := eqPairProg

lemma eqPair_split_evals (s : List (Bool ⊕ Bool)) (S : ∀ k, List (eqPairΓ k))
    (h0 : S .inp = s) :
    (flip bind (Turing.TM2.step eqPairFinTM2.m))^[s.length + 1]
        (some ⟨some .split, ⟨none, none, none⟩, S⟩) =
      some ⟨some .cmp, ⟨none, none, none⟩,
        Function.update
          (Function.update
            (Function.update S .inp [])
            .aRev ((s.filterMap (fun | .inl a => some a | .inr _ => none)).reverse ++ S .aRev))
          .bRev ((s.filterMap (fun | .inl _ => none | .inr b => some b)).reverse ++ S .bRev)⟩ := by
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
      have hstep : Turing.TM2.step eqPairFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
          some ⟨some .cmp, ⟨none, none, none⟩, S⟩ := by
        change some (Turing.TM2.stepAux (eqPairProg .split) _ S) = _
        simp only [eqPairProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k <;> simp [Function.update, h0]
      rw [hstep]
      congr 2; funext k; cases k <;> simp [Function.update, h0]
  | cons x rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases x with
      | inl a =>
          let S' := Function.update (Function.update S .inp rest) .aRev (a :: S .aRev)
          have hstep : Turing.TM2.step eqPairFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
              some ⟨some .split, ⟨none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .split) _ S) = _
            simp only [eqPairProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond,
              Function.update_of_ne ((fun h => by cases h) : EqPairStk.aRev ≠ .inp)]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
      | inr b =>
          let S' := Function.update (Function.update S .inp rest) .bRev (b :: S .bRev)
          have hstep : Turing.TM2.step eqPairFinTM2.m ⟨some .split, ⟨none, none, none⟩, S⟩ =
              some ⟨some .split, ⟨none, none, none⟩, S'⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .split) _ S) = _
            simp only [eqPairProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, cond,
              Function.update_of_ne ((fun h => by cases h) : EqPairStk.bRev ≠ .inp)]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]

lemma eqPair_cmp_evals (xs ys : List Bool) (S : ∀ k, List (eqPairΓ k))
    (h0 : S .inp = []) (ha : S .aRev = xs) (hb : S .bRev = ys) (ho : S .out = []) :
    ∃ n ≤ xs.length + ys.length + 5,
      (flip bind (Turing.TM2.step eqPairFinTM2.m))^[n]
        (some ⟨some .cmp, ⟨none, none, none⟩, S⟩) =
      some (haltList eqPairFinTM2 (encodeBool (decide (xs = ys)))) := by
  induction xs generalizing ys S with
  | nil =>
      cases ys with
      | nil =>
          have hstep1 : Turing.TM2.step eqPairFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
              some ⟨some .halt, ⟨none, none, none⟩,
                (haltList eqPairFinTM2 (encodeBool true)).stk⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .cmp) _ S) = _
            simp only [eqPairProg, Turing.TM2.stepAux, ha, hb, List.head?_nil, List.tail_nil,
              Option.isNone_none, Bool.and_self, cond,
              Function.update_of_ne ((fun h => by cases h) : EqPairStk.bRev ≠ .aRev)]
            congr 1; simp only [haltList, eqPairFinTM2, encodeBool]; congr 1
            funext k; cases k <;> simp [Function.update, h0, ho]
          refine ⟨2, by omega, ?_⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply, flip_bind_some, hstep1]
          rfl
      | cons y yr =>
          let S1 := Function.update (Function.update S .aRev []) .bRev yr
          have hstep1 : Turing.TM2.step eqPairFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
              some ⟨some .clearA, ⟨none, none, none⟩, S1⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .cmp) _ S) = _
            simp only [eqPairProg, Turing.TM2.stepAux, ha, hb, List.head?_nil, List.tail_nil,
              List.head?_cons, List.tail_cons, Option.isNone_none, Option.isNone_some,
              Bool.and_false, cond, Function.update_of_ne (by decide : EqPairStk.bRev ≠ .aRev)]
            rfl
          have hp2 := clearStack_evals eqPairFinTM2.m .aRev
            (fun v => v.a) (fun v o => { v with a := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
            .clearA .clearB rfl [] ⟨none, none, none⟩ S1 rfl (by simp [S1])
          let S2 := Function.update S1 .aRev []
          have hp3 := clearStack_evals eqPairFinTM2.m .bRev
            (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
            .clearB .pushFalse rfl yr ⟨none, none, none⟩ S2 rfl (by simp [S2, S1])
          let S3 := Function.update S2 .bRev []
          have hstep4 : Turing.TM2.step eqPairFinTM2.m ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩ =
              some ⟨some .halt, ⟨none, none, none⟩,
                (haltList eqPairFinTM2 (encodeBool false)).stk⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .pushFalse) _ S3) = _
            simp only [eqPairProg, Turing.TM2.stepAux]
            congr 1; simp only [haltList, eqPairFinTM2, encodeBool]; congr 1
            funext k; cases k <;> simp [S3, S2, S1, Function.update, h0, ho]
          let ev1 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .cmp, ⟨none, none, none⟩, S⟩ (some ⟨some .clearA, ⟨none, none, none⟩, S1⟩) :=
            ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
          let ev2 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .clearA, ⟨none, none, none⟩, S1⟩ (some ⟨some .clearB, ⟨none, none, none⟩, S2⟩) :=
            ⟨1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .clearB, ⟨none, none, none⟩, S2⟩ (some ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩) :=
            ⟨yr.length + 1, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩
              (some ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩) :=
            ⟨1, by rw [Function.iterate_one]; exact hstep4⟩
          let ev5 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩
              (some (haltList eqPairFinTM2 (encodeBool false))) := ⟨1, rfl⟩
          let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5
          refine ⟨ev.steps, ?_, ?_⟩
          · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]; simp; omega
          · rw [show decide (([] : List Bool) = y :: yr) = false from rfl]
            exact ev.evals_in_steps
  | cons x xr ih =>
      cases ys with
      | nil =>
          let S1 := Function.update (Function.update S .aRev xr) .bRev []
          have hstep1 : Turing.TM2.step eqPairFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
              some ⟨some .clearA, ⟨none, none, none⟩, S1⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .cmp) _ S) = _
            simp only [eqPairProg, Turing.TM2.stepAux, ha, hb, List.head?_nil, List.tail_nil,
              List.head?_cons, List.tail_cons, Option.isNone_none, Option.isNone_some,
              Bool.false_and, cond, Function.update_of_ne (by decide : EqPairStk.bRev ≠ .aRev)]
            rfl
          have hp2 := clearStack_evals eqPairFinTM2.m .aRev
            (fun v => v.a) (fun v o => { v with a := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
            .clearA .clearB rfl xr ⟨none, none, none⟩ S1 rfl (by simp [S1])
          let S2 := Function.update S1 .aRev []
          have hp3 := clearStack_evals eqPairFinTM2.m .bRev
            (fun v => v.b) (fun v o => { v with b := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
            .clearB .pushFalse rfl [] ⟨none, none, none⟩ S2 rfl (by simp [S2, S1])
          let S3 := Function.update S2 .bRev []
          have hstep4 : Turing.TM2.step eqPairFinTM2.m ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩ =
              some ⟨some .halt, ⟨none, none, none⟩,
                (haltList eqPairFinTM2 (encodeBool false)).stk⟩ := by
            change some (Turing.TM2.stepAux (eqPairProg .pushFalse) _ S3) = _
            simp only [eqPairProg, Turing.TM2.stepAux]
            congr 1; simp only [haltList, eqPairFinTM2, encodeBool]; congr 1
            funext k; cases k <;> simp [S3, S2, S1, Function.update, h0, ho]
          let ev1 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .cmp, ⟨none, none, none⟩, S⟩ (some ⟨some .clearA, ⟨none, none, none⟩, S1⟩) :=
            ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
          let ev2 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .clearA, ⟨none, none, none⟩, S1⟩ (some ⟨some .clearB, ⟨none, none, none⟩, S2⟩) :=
            ⟨xr.length + 1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .clearB, ⟨none, none, none⟩, S2⟩ (some ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩) :=
            ⟨1, hp3⟩
          let ev4 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩
              (some ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩) :=
            ⟨1, by rw [Function.iterate_one]; exact hstep4⟩
          let ev5 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
              ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩
              (some (haltList eqPairFinTM2 (encodeBool false))) := ⟨1, rfl⟩
          let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5
          refine ⟨ev.steps, ?_, ?_⟩
          · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]; simp; omega
          · rw [show decide (x :: xr = ([] : List Bool)) = false from rfl]
            exact ev.evals_in_steps
      | cons y yr =>
          let S1 := Function.update (Function.update S .aRev xr) .bRev yr
          by_cases hxy : x = y
          · subst hxy
            have hstep1 : Turing.TM2.step eqPairFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
                some ⟨some .cmp, ⟨none, none, none⟩, S1⟩ := by
              change some (Turing.TM2.stepAux (eqPairProg .cmp) _ S) = _
              simp only [eqPairProg, Turing.TM2.stepAux, ha, hb, List.head?_cons, List.tail_cons,
                Option.isNone_some, Bool.false_and, beq_self_eq_true, cond,
                Function.update_of_ne (by decide : EqPairStk.bRev ≠ .aRev)]
              rfl
            rcases ih yr S1 (by simp [S1, h0]) (by simp [S1]) (by simp [S1]) (by simp [S1, ho]) with
              ⟨n, hn, hrun⟩
            refine ⟨n + 1, by simp at hn ⊢; omega, ?_⟩
            rw [Function.iterate_succ_apply, flip_bind_some, hstep1]
            simpa using hrun
          · have hbeq : (x == y) = false := beq_false_of_ne hxy
            have hstep1 : Turing.TM2.step eqPairFinTM2.m ⟨some .cmp, ⟨none, none, none⟩, S⟩ =
                some ⟨some .clearA, ⟨none, none, none⟩, S1⟩ := by
              change some (Turing.TM2.stepAux (eqPairProg .cmp) _ S) = _
              simp only [eqPairProg, Turing.TM2.stepAux, ha, hb, List.head?_cons, List.tail_cons,
                Option.isNone_some, Bool.false_and, hbeq, cond,
                Function.update_of_ne (by decide : EqPairStk.bRev ≠ .aRev)]
              rfl
            have hp2 := clearStack_evals eqPairFinTM2.m .aRev
              (fun v => v.a) (fun v o => { v with a := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
              .clearA .clearB rfl xr ⟨none, none, none⟩ S1 rfl (by simp [S1])
            let S2 := Function.update S1 .aRev []
            have hp3 := clearStack_evals eqPairFinTM2.m .bRev
              (fun v => v.b) (fun v o => { v with b := o })
              (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
              .clearB .pushFalse rfl yr ⟨none, none, none⟩ S2 rfl (by simp [S2, S1])
            let S3 := Function.update S2 .bRev []
            have hstep4 : Turing.TM2.step eqPairFinTM2.m ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩ =
                some ⟨some .halt, ⟨none, none, none⟩,
                  (haltList eqPairFinTM2 (encodeBool false)).stk⟩ := by
              change some (Turing.TM2.stepAux (eqPairProg .pushFalse) _ S3) = _
              simp only [eqPairProg, Turing.TM2.stepAux]
              congr 1; simp only [haltList, eqPairFinTM2, encodeBool]; congr 1
              funext k; cases k <;> simp [S3, S2, S1, Function.update, h0, ho]
            let ev1 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
                ⟨some .cmp, ⟨none, none, none⟩, S⟩ (some ⟨some .clearA, ⟨none, none, none⟩, S1⟩) :=
              ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
            let ev2 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
                ⟨some .clearA, ⟨none, none, none⟩, S1⟩ (some ⟨some .clearB, ⟨none, none, none⟩, S2⟩) :=
              ⟨xr.length + 1, hp2⟩
            let ev3 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
                ⟨some .clearB, ⟨none, none, none⟩, S2⟩ (some ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩) :=
              ⟨yr.length + 1, hp3⟩
            let ev4 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
                ⟨some .pushFalse, ⟨none, none, none⟩, S3⟩
                (some ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩) :=
              ⟨1, by rw [Function.iterate_one]; exact hstep4⟩
            let ev5 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
                ⟨some .halt, ⟨none, none, none⟩, (haltList eqPairFinTM2 (encodeBool false)).stk⟩
                (some (haltList eqPairFinTM2 (encodeBool false))) := ⟨1, rfl⟩
            let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5
            refine ⟨ev.steps, ?_, ?_⟩
            · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]; simp; omega
            · rw [decide_eq_false (fun h => hxy (List.cons.inj h).1)]
              exact ev.evals_in_steps

/-- Linear-time `FinStackTM2` deciding equality `a = b` on `pairBoolEncoding`. -/
noncomputable def eqPairFinStackTM2 :
    FinStackTM2ComputableInPolyTime pairBoolEncoding.encode encodeBool
      (fun p : List Bool × List Bool => decide (p.1 = p.2)) where
  toTM2 :=
    { tm := eqPairFinTM2
      inputAlphabet := Equiv.refl (Bool ⊕ Bool)
      outputAlphabet := Equiv.refl Bool
      time := Polynomial.C 2 * Polynomial.X + Polynomial.C 6
      outputsFun := fun ⟨a, b⟩ => by
        let s := pairBoolEncoding.encode (a, b)
        have h0 : (initList eqPairFinTM2 (s.map (Equiv.refl _).invFun)).stk .inp = s := by
          have := initList_stk_eq eqPairFinTM2 (s.map (Equiv.refl _).invFun)
          dsimp only [eqPairFinTM2] at this; simpa [List.map_id] using this
        have ha_f : s.filterMap (fun | .inl x => some x | .inr _ => none) = a := by
          simp [s, pairBoolEncoding, encodingProd, encodingList, List.filterMap_append,
            List.filterMap_map]
        have hb_f : s.filterMap (fun | .inl _ => none | .inr y => some y) = b := by
          simp [s, pairBoolEncoding, encodingProd, encodingList, List.filterMap_append,
            List.filterMap_map]
        have hp1 := eqPair_split_evals s _ h0
        have ha0 : (initList eqPairFinTM2 (s.map (Equiv.refl _).invFun)).stk .aRev = [] := rfl
        have hb0 : (initList eqPairFinTM2 (s.map (Equiv.refl _).invFun)).stk .bRev = [] := rfl
        rw [ha0, hb0, List.append_nil, List.append_nil, ha_f, hb_f] at hp1
        let S1 := Function.update
          (Function.update
            (Function.update (initList eqPairFinTM2 (s.map (Equiv.refl _).invFun)).stk .inp [])
            .aRev a.reverse)
          .bRev b.reverse
        let hex := eqPair_cmp_evals a.reverse b.reverse S1 (by simp [S1]) (by simp [S1])
          (by simp [S1]) (by simp [S1, initList])
        have heq_rev : decide (a.reverse = b.reverse) = decide (a = b) := by
          by_cases h : a = b
          · subst h; simp
          · have h' : a.reverse ≠ b.reverse := fun hr => h (List.reverse_injective hr)
            simp [h, h']
        have hrun : (flip bind (Turing.TM2.step eqPairFinTM2.m))^[hex.choose]
            (some ⟨some .cmp, ⟨none, none, none⟩, S1⟩) =
            some (haltList eqPairFinTM2 (encodeBool (decide (a = b)))) :=
          hex.choose_spec.2.trans
            (congrArg (fun b => some (haltList eqPairFinTM2 (encodeBool b))) heq_rev)
        let ev1 : EvalsTo (Turing.TM2.step eqPairFinTM2.m)
            (initList eqPairFinTM2 (s.map (Equiv.refl _).invFun))
            (some ⟨some .cmp, ⟨none, none, none⟩, S1⟩) := ⟨s.length + 1, hp1⟩
        let ev2 : EvalsTo (Turing.TM2.step eqPairFinTM2.m) ⟨some .cmp, ⟨none, none, none⟩, S1⟩
            (some (haltList eqPairFinTM2 (encodeBool (decide (a = b))))) := ⟨hex.choose, hrun⟩
        refine ⟨evalsTo_seq ev1 ev2, ?_⟩
        have hn := hex.choose_spec.1
        have hrev_a : a.reverse.length = a.length := List.length_reverse
        have hrev_b : b.reverse.length = b.length := List.length_reverse
        have hs_len : s.length = a.length + b.length := by
          simp [s, pairBoolEncoding, encodingProd, encodingList]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [evalsTo_seq, EvalsTo.trans, ev1, ev2]
        change hex.choose + (s.length + 1) ≤ 2 * s.length + 6
        omega }
  stkAlphabetFin
    | .inp | .aRev | .bRev | .out => inferInstance

/-! #### Self-delimiting binary pair encoding `encodeBoolPair` / `decodeBoolPair` -/

/-- Self-delimiting binary encoding of a pair `(x, π) : List Bool × List Bool` into a single
bitstring of length `2 * x.length + 2 + π.length`. -/
def encodeBoolPair (p : List Bool × List Bool) : List Bool :=
  p.1.flatMap (fun b => [true, b]) ++ [false, false] ++ p.2

lemma encodeBoolPair_length (x π : List Bool) :
    (encodeBoolPair (x, π)).length = 2 * x.length + 2 + π.length := by
  unfold encodeBoolPair
  have hfm : (x.flatMap (fun b => [true, b])).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b xs ih => simp [List.flatMap_cons, ih]; omega
  simp [hfm]; omega

/-- Tail-recursive decoder inverting `encodeBoolPair`. -/
def decodeBoolPairGo (xRev : List Bool) : List Bool → List Bool × List Bool
  | true :: b :: rest => decodeBoolPairGo (b :: xRev) rest
  | false :: _ :: rest => (xRev.reverse, rest)
  | _ => (xRev.reverse, [])

/-- Decode a bitstring into a pair `(x, π) : List Bool × List Bool`. -/
def decodeBoolPair (w : List Bool) : List Bool × List Bool :=
  decodeBoolPairGo [] w

@[simp]
lemma decodeBoolPair_encodeBoolPair (x π : List Bool) :
    decodeBoolPair (encodeBoolPair (x, π)) = (x, π) := by
  have hgo : ∀ (xs xRev : List Bool),
      decodeBoolPairGo xRev (xs.flatMap (fun b => [true, b]) ++ [false, false] ++ π) =
        (xRev.reverse ++ xs, π) := by
    intro xs
    induction xs with
    | nil => intro xRev; simp [decodeBoolPairGo]
    | cons b rs ih =>
        intro xRev
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, decodeBoolPairGo]
        rw [ih (b :: xRev)]
        simp [List.reverse_cons, List.append_assoc]
  simpa [decodeBoolPair, encodeBoolPair] using hgo x []

inductive DecPairStk : Type
  | inp | xRev | piRev | out
  deriving DecidableEq

instance : Fintype DecPairStk := ⟨{.inp, .xRev, .piRev, .out}, fun k => by cases k <;> simp⟩

abbrev decPairΓ : DecPairStk → Type
  | .inp => Bool
  | .xRev => Bool
  | .piRev => Bool
  | .out => Bool ⊕ Bool

inductive DecPairLbl : Type
  | parseX | copyPi | emitPi | emitX | halt
  deriving DecidableEq

instance : Fintype DecPairLbl :=
  ⟨{.parseX, .copyPi, .emitPi, .emitX, .halt}, fun l => by cases l <;> simp⟩

structure DecPairState where
  b0 : Option Bool
  b1 : Option Bool
  cur : Option (Bool ⊕ Bool)
  deriving DecidableEq

instance : Fintype DecPairState :=
  Fintype.ofEquiv (Option Bool × Option Bool × Option (Bool ⊕ Bool))
    { toFun := fun ⟨b0, b1, cur⟩ => ⟨b0, b1, cur⟩
      invFun := fun s => ⟨s.b0, s.b1, s.cur⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def decPairProg : DecPairLbl → Turing.TM2.Stmt decPairΓ DecPairLbl DecPairState
  | .parseX =>
      .pop .inp (fun v o => { v with b0 := o })
        (.branch (fun v => v.b0.isSome)
          (.pop .inp (fun v o => { v with b1 := o })
            (.branch (fun v => v.b1.isSome)
              (.branch (fun v => v.b0.getD false)
                (.push .xRev (fun v => v.b1.getD false)
                  (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .parseX)))
                (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .copyPi)))
              (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .emitX))))
          (.load (fun _ => ⟨none, none, none⟩) (.goto fun _ => .emitX)))
  | .copyPi =>
      revTransferStmt .inp .piRev id false (fun v => v.b0) (fun v o => { v with b0 := o }) .copyPi .emitPi
  | .emitPi =>
      revTransferStmt .piRev .out Sum.inr (.inr false)
        (fun v => v.cur) (fun v o => { v with cur := o })
        .emitPi .emitX
  | .emitX =>
      revTransferStmt .xRev .out Sum.inl (.inl false)
        (fun v => v.cur) (fun v o => { v with cur := o })
        .emitX .halt
  | .halt => .halt

abbrev decPairFinTM2 : FinTM2 where
  K := DecPairStk
  k₀ := .inp
  k₁ := .out
  Γ := decPairΓ
  Λ := DecPairLbl
  main := .parseX
  σ := DecPairState
  initialState := ⟨none, none, none⟩
  m := decPairProg

lemma decPair_evals :
    ∀ (m : ℕ) (w xRev : List Bool) (S : ∀ k, List (decPairΓ k)),
      w.length ≤ m → S .inp = w → S .xRev = xRev → S .piRev = [] → S .out = [] →
      ∃ n ≤ 3 * w.length + xRev.length + 6,
        (flip bind (Turing.TM2.step decPairFinTM2.m))^[n]
          (some ⟨some .parseX, ⟨none, none, none⟩, S⟩) =
        some (haltList decPairFinTM2 (pairBoolEncoding.encode (decodeBoolPairGo xRev w))) := by
  intro m
  induction m with
  | zero =>
      intro w xRev S hw h0 hx hp ho
      cases w with
      | nil =>
          have hstep1 : Turing.TM2.step decPairFinTM2.m ⟨some .parseX, ⟨none, none, none⟩, S⟩ =
              some ⟨some .emitX, ⟨none, none, none⟩, Function.update S .inp []⟩ := by
            change some (Turing.TM2.stepAux (decPairProg .parseX) _ S) = _
            simp only [decPairProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
              Option.isSome_none, cond]
          let S1 := Function.update S .inp []
          have hp2 := revTransfer_evals decPairFinTM2.m .xRev .out (by decide) Sum.inl (.inl false)
            (fun v => v.cur) (fun v o => { v with cur := o })
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
            .emitX .halt rfl xRev ⟨none, none, none⟩ S1 rfl (by simp [S1, hx])
          have hS1_o : S1 .out = [] := by simp [S1, ho]
          rw [hS1_o, List.append_nil, ← List.map_reverse] at hp2
          have hstk : Function.update (Function.update S1 .xRev []) .out (xRev.reverse.map Sum.inl) =
              (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk := by
            funext k; cases k <;> simp [S1, haltList, decPairFinTM2, Function.update,
              pairBoolEncoding, encodingProd, encodingList, hp]
          rw [hstk] at hp2
          let ev1 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
              ⟨some .parseX, ⟨none, none, none⟩, S⟩ (some ⟨some .emitX, ⟨none, none, none⟩, S1⟩) :=
            ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
          let ev2 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
              ⟨some .emitX, ⟨none, none, none⟩, S1⟩
              (some ⟨some .halt, ⟨none, none, none⟩,
                (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk⟩) :=
            ⟨xRev.length + 1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
              ⟨some .halt, ⟨none, none, none⟩,
                (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk⟩
              (some (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, [])))) := ⟨1, rfl⟩
          let ev := evalsTo_seq (evalsTo_seq ev1 ev2) ev3
          refine ⟨ev.steps, ?_, ?_⟩
          · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]; simp; omega
          · simp only [decodeBoolPairGo]; exact ev.evals_in_steps
      | cons _ _ => simp at hw
  | succ m ih =>
      intro w xRev S hw h0 hx hp ho
      cases w with
      | nil => exact ih [] xRev S (by simp) h0 hx hp ho
      | cons b0 rest0 =>
          cases rest0 with
          | nil =>
              have hstep1 : Turing.TM2.step decPairFinTM2.m ⟨some .parseX, ⟨none, none, none⟩, S⟩ =
                  some ⟨some .emitX, ⟨none, none, none⟩, Function.update S .inp []⟩ := by
                change some (Turing.TM2.stepAux (decPairProg .parseX) _ S) = _
                simp only [decPairProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                  List.head?_nil, List.tail_nil, Option.isSome_some, Option.isSome_none, cond,
                  Function.update_self, Function.update_idem]
              let S1 := Function.update S .inp []
              have hp2 := revTransfer_evals decPairFinTM2.m .xRev .out (by decide) Sum.inl (.inl false)
                (fun v => v.cur) (fun v o => { v with cur := o })
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
                .emitX .halt rfl xRev ⟨none, none, none⟩ S1 rfl (by simp [S1, hx])
              have hS1_o : S1 .out = [] := by simp [S1, ho]
              rw [hS1_o, List.append_nil, ← List.map_reverse] at hp2
              have hstk : Function.update (Function.update S1 .xRev []) .out (xRev.reverse.map Sum.inl) =
                  (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk := by
                funext k; cases k <;> simp [S1, haltList, decPairFinTM2, Function.update,
                  pairBoolEncoding, encodingProd, encodingList, hp]
              rw [hstk] at hp2
              let ev1 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                  ⟨some .parseX, ⟨none, none, none⟩, S⟩ (some ⟨some .emitX, ⟨none, none, none⟩, S1⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
              let ev2 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                  ⟨some .emitX, ⟨none, none, none⟩, S1⟩
                  (some ⟨some .halt, ⟨none, none, none⟩,
                    (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk⟩) :=
                ⟨xRev.length + 1, hp2⟩
              let ev3 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                  ⟨some .halt, ⟨none, none, none⟩,
                    (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, []))).stk⟩
                  (some (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, [])))) := ⟨1, rfl⟩
              let ev := evalsTo_seq (evalsTo_seq ev1 ev2) ev3
              refine ⟨ev.steps, ?_, ?_⟩
              · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3]; simp; omega
              · cases b0 <;> (simp only [decodeBoolPairGo]; exact ev.evals_in_steps)
          | cons b1 rest =>
              cases b0 with
              | true =>
                  let S1 := Function.update (Function.update S .inp rest) .xRev (b1 :: xRev)
                  have hstep1 : Turing.TM2.step decPairFinTM2.m ⟨some .parseX, ⟨none, none, none⟩, S⟩ =
                      some ⟨some .parseX, ⟨none, none, none⟩, S1⟩ := by
                    change some (Turing.TM2.stepAux (decPairProg .parseX) _ S) = _
                    simp only [decPairProg, Turing.TM2.stepAux, h0, hx, List.head?_cons, List.tail_cons,
                      Option.isSome_some, Option.getD_some, cond, Function.update_self, Function.update_idem,
                      Function.update_of_ne (by decide : DecPairStk.xRev ≠ .inp)]
                    rfl
                  rcases ih rest (b1 :: xRev) S1 (by simp at hw; omega)
                      (by simp [S1]) (by simp [S1]) (by simp [S1, hp]) (by simp [S1, ho]) with
                    ⟨n, hn, hrun⟩
                  refine ⟨n + 1, by simp at hn ⊢; omega, ?_⟩
                  rw [Function.iterate_succ_apply, flip_bind_some, hstep1]
                  simpa [decodeBoolPairGo] using hrun
              | false =>
                  let S1 := Function.update S .inp rest
                  have hstep1 : Turing.TM2.step decPairFinTM2.m ⟨some .parseX, ⟨none, none, none⟩, S⟩ =
                      some ⟨some .copyPi, ⟨none, none, none⟩, S1⟩ := by
                    change some (Turing.TM2.stepAux (decPairProg .parseX) _ S) = _
                    simp only [decPairProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
                      Option.isSome_some, Option.getD_some, cond, Function.update_self, Function.update_idem]
                    rfl
                  have hp2 := revTransfer_evals decPairFinTM2.m .inp .piRev (by decide) id false
                    (fun v => v.b0) (fun v o => { v with b0 := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
                    .copyPi .emitPi rfl rest ⟨none, none, none⟩ S1 rfl (by simp [S1])
                  have hS1_p : S1 .piRev = [] := by simp [S1, hp]
                  rw [hS1_p, List.append_nil, List.map_id] at hp2
                  let S2 := Function.update (Function.update S1 .inp []) .piRev rest.reverse
                  have hp3 := revTransfer_evals decPairFinTM2.m .piRev .out (by decide) Sum.inr (.inr false)
                    (fun v => v.cur) (fun v o => { v with cur := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
                    .emitPi .emitX rfl rest.reverse ⟨none, none, none⟩ S2 rfl (by simp [S2])
                  have hS2_o : S2 .out = [] := by simp [S2, S1, ho]
                  rw [hS2_o, List.append_nil, ← List.map_reverse, List.reverse_reverse, List.length_reverse] at hp3
                  let S3 := Function.update (Function.update S2 .piRev []) .out (rest.map Sum.inr)
                  have hp4 := revTransfer_evals decPairFinTM2.m .xRev .out (by decide) Sum.inl (.inl false)
                    (fun v => v.cur) (fun v o => { v with cur := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨_, _, _⟩ => rfl)
                    .emitX .halt rfl xRev ⟨none, none, none⟩ S3 rfl (by simp [S3, S2, S1, hx])
                  have hS3_o : S3 .out = rest.map Sum.inr := by simp [S3]
                  rw [hS3_o, ← List.map_reverse] at hp4
                  have hstk : Function.update (Function.update S3 .xRev []) .out
                      (xRev.reverse.map Sum.inl ++ rest.map Sum.inr) =
                      (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, rest))).stk := by
                    funext k; cases k <;> simp [S3, S2, S1, haltList, decPairFinTM2, Function.update,
                      pairBoolEncoding, encodingProd, encodingList]
                  rw [hstk] at hp4
                  let ev1 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                      ⟨some .parseX, ⟨none, none, none⟩, S⟩ (some ⟨some .copyPi, ⟨none, none, none⟩, S1⟩) :=
                    ⟨1, by rw [Function.iterate_one]; exact hstep1⟩
                  let ev2 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                      ⟨some .copyPi, ⟨none, none, none⟩, S1⟩ (some ⟨some .emitPi, ⟨none, none, none⟩, S2⟩) :=
                    ⟨rest.length + 1, hp2⟩
                  let ev3 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                      ⟨some .emitPi, ⟨none, none, none⟩, S2⟩ (some ⟨some .emitX, ⟨none, none, none⟩, S3⟩) :=
                    ⟨rest.length + 1, hp3⟩
                  let ev4 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                      ⟨some .emitX, ⟨none, none, none⟩, S3⟩
                      (some ⟨some .halt, ⟨none, none, none⟩,
                        (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, rest))).stk⟩) :=
                    ⟨xRev.length + 1, hp4⟩
                  let ev5 : EvalsTo (Turing.TM2.step decPairFinTM2.m)
                      ⟨some .halt, ⟨none, none, none⟩,
                        (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, rest))).stk⟩
                      (some (haltList decPairFinTM2 (pairBoolEncoding.encode (xRev.reverse, rest)))) :=
                    ⟨1, rfl⟩
                  let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5
                  refine ⟨ev.steps, ?_, ?_⟩
                  · dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5]; simp; omega
                  · simp only [decodeBoolPairGo]; exact ev.evals_in_steps

/-- Linear-time `FinStackTM2` computing `decodeBoolPair`. -/
noncomputable def decodeBoolPairFinStackTM2 :
    FinStackTM2ComputableInPolyTime (id : List Bool → List Bool) pairBoolEncoding.encode
      decodeBoolPair where
  toTM2 :=
    { tm := decPairFinTM2
      inputAlphabet := Equiv.refl Bool
      outputAlphabet := Equiv.refl (Bool ⊕ Bool)
      time := Polynomial.C 3 * Polynomial.X + Polynomial.C 6
      outputsFun := fun w => by
        have h0 : (initList decPairFinTM2 (w.map (Equiv.refl Bool).invFun)).stk .inp = w := by
          have := initList_stk_eq decPairFinTM2 (w.map (Equiv.refl Bool).invFun)
          dsimp only [decPairFinTM2] at this; simpa [List.map_id] using this
        let hex := decPair_evals w.length w []
          (initList decPairFinTM2 (w.map (Equiv.refl Bool).invFun)).stk
          le_rfl h0 rfl rfl rfl
        have hrun : (flip bind (Turing.TM2.step decPairFinTM2.m))^[hex.choose]
            (some (initList decPairFinTM2 (w.map (Equiv.refl Bool).invFun))) =
            some (haltList decPairFinTM2
              ((pairBoolEncoding.encode (decodeBoolPair w)).map (Equiv.refl _).invFun)) := by
          have hmap : (pairBoolEncoding.encode (decodeBoolPair w)).map
              (Equiv.refl (Bool ⊕ Bool)).invFun =
              pairBoolEncoding.encode (decodeBoolPair w) := List.map_id _
          rw [hmap]
          exact hex.choose_spec.2
        refine ⟨⟨hex.choose, hrun⟩, ?_⟩
        have hn := hex.choose_spec.1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          id_eq, List.length_nil] at hn ⊢
        omega }
  stkAlphabetFin
    | .inp | .xRev | .piRev | .out => inferInstance

/-! #### Conditional output `(x, π) ↦ if V (x, π) then x else x₀` -/

inductive CondVerAuxStk : Type
  | inp | xRev | inRev | out
  deriving DecidableEq

instance : Fintype CondVerAuxStk := ⟨{.inp, .xRev, .inRev, .out}, fun k => by cases k <;> simp⟩

abbrev condVerAuxΓ : CondVerAuxStk → Type
  | .inp => Bool ⊕ Bool
  | .xRev => Bool
  | .inRev => Bool ⊕ Bool
  | .out => Bool

inductive CondVerLbl (Λ : Type) : Type
  | split | loadSub | run (l : Λ) | checkOut | emitX | clearX | pushX0 | halt
  deriving DecidableEq

instance {Λ : Type} [Fintype Λ] : Fintype (CondVerLbl Λ) :=
  Fintype.ofEquiv (Fin 7 ⊕ Λ)
    { toFun := fun
        | .inl 0 => .split | .inl 1 => .loadSub | .inl 2 => .checkOut
        | .inl 3 => .emitX | .inl 4 => .clearX | .inl 5 => .pushX0
        | .inl 6 => .halt | .inr l => .run l
      invFun := fun
        | .split => .inl 0 | .loadSub => .inl 1 | .checkOut => .inl 2
        | .emitX => .inl 3 | .clearX => .inl 4 | .pushX0 => .inl 5
        | .halt => .inl 6 | .run l => .inr l
      left_inv := fun x => by cases x with | inl i => fin_cases i <;> rfl | inr l => rfl
      right_inv := fun x => by cases x <;> rfl }

def condVerProg (x₀ : List Bool) (sub : FinTM2) (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀)
    (eOut : sub.Γ sub.k₁ ≃ Bool) :
    CondVerLbl sub.Λ →
      Turing.TM2.Stmt (sumΓ condVerAuxΓ sub.Γ) (CondVerLbl sub.Λ) (PairWithAuxState × sub.σ)
  | .split =>
      .pop (.inl .inp) (fun v o => ({ v.1 with cur := o }, v.2))
        (.branch (fun v => v.1.cur.isSome)
          (.push (.inl .inRev) (fun v => v.1.cur.getD (.inl false))
            (.branch (fun v => match v.1.cur with | some (.inl _) => true | _ => false)
              (.push (.inl .xRev)
                (fun v => match v.1.cur with | some (.inl b) => b | _ => false)
                (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .split)))
              (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .split))))
          (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .loadSub)))
  | .loadSub =>
      revTransferStmt (.inl .inRev) (.inr sub.k₀) eIn (eIn (.inl false))
        (fun v => v.1.cur.map eIn) (fun v o => ({ v.1 with cur := o.map eIn.symm }, v.2))
        .loadSub (.run sub.main)
  | .run l => embedStmtR CondVerLbl.run .checkOut (sub.m l)
  | .checkOut =>
      .pop (.inr sub.k₁) (fun v o => ({ v.1 with b := o.map eOut }, v.2))
        (.branch (fun v => v.1.b.getD false)
          (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .emitX))
          (.load (fun v => (⟨none, none⟩, v.2)) (.goto fun _ => .clearX)))
  | .emitX =>
      revTransferStmt (.inl .xRev) (.inl .out) id false
        (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
        .emitX .halt
  | .clearX =>
      clearStackStmt (.inl .xRev) (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
        .clearX .pushX0
  | .pushX0 =>
      pushListStmt (.inl .out) x₀.reverse (.goto fun _ => .halt)
  | .halt => .halt

abbrev condVerFinTM2 (x₀ : List Bool) (sub : FinTM2) (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀)
    (eOut : sub.Γ sub.k₁ ≃ Bool) : FinTM2 :=
  letI : Fintype sub.K := sub.kFin
  letI : DecidableEq sub.K := sub.kDecidableEq
  letI : Fintype sub.Λ := sub.ΛFin
  letI : Fintype sub.σ := sub.σFin
  { K := CondVerAuxStk ⊕ sub.K
    k₀ := .inl .inp
    k₁ := .inl .out
    Γ := sumΓ condVerAuxΓ sub.Γ
    Λ := CondVerLbl sub.Λ
    main := .split
    σ := PairWithAuxState × sub.σ
    initialState := (⟨none, none⟩, sub.initialState)
    m := condVerProg x₀ sub eIn eOut }

lemma condVer_split_evals (x₀ : List Bool) (sub : FinTM2)
    (eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀) (eOut : sub.Γ sub.k₁ ≃ Bool)
    (s : List (Bool ⊕ Bool)) (vs : sub.σ)
    (S : ∀ k, List (sumΓ condVerAuxΓ sub.Γ k)) (h0 : S (.inl .inp) = s) :
    (flip bind (Turing.TM2.step (condVerFinTM2 x₀ sub eIn eOut).m))^[s.length + 1]
        (some ⟨some .split, (⟨none, none⟩, vs), S⟩) =
      some ⟨some .loadSub, (⟨none, none⟩, vs),
        Function.update
          (Function.update
            (Function.update S (.inl .inp) [])
            (.inl .inRev) (s.reverse ++ S (.inl .inRev)))
          (.inl .xRev)
          ((s.filterMap (fun | .inl b => some b | .inr _ => none)).reverse ++ S (.inl .xRev))⟩ := by
  let : DecidableEq sub.K := sub.kDecidableEq
  induction s generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
      have hstep : Turing.TM2.step (condVerFinTM2 x₀ sub eIn eOut).m
          ⟨some .split, (⟨none, none⟩, vs), S⟩ =
          some ⟨some .loadSub, (⟨none, none⟩, vs), S⟩ := by
        change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .split) _ S) = _
        simp only [condVerProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond]
        congr 2; funext k; cases k with
        | inl a => cases a <;> simp [Function.update, h0]
        | inr b => simp [Function.update]
      rw [hstep]
      congr 2; funext k; cases k with
      | inl a => cases a <;> simp [Function.update, h0]
      | inr b => simp [Function.update]
  | cons x rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases x with
      | inl a =>
          let S' := Function.update
            (Function.update (Function.update S (.inl .inp) rest)
              (.inl .inRev) (.inl a :: S (.inl .inRev)))
            (.inl .xRev) (a :: S (.inl .xRev))
          have hstep : Turing.TM2.step (condVerFinTM2 x₀ sub eIn eOut).m
              ⟨some .split, (⟨none, none⟩, vs), S⟩ =
              some ⟨some .split, (⟨none, none⟩, vs), S'⟩ := by
            change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .split) _ S) = _
            simp only [condVerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k with
          | inl c => cases c <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr c => simp [S', Function.update]
      | inr b =>
          let S' := Function.update (Function.update S (.inl .inp) rest)
            (.inl .inRev) (.inr b :: S (.inl .inRev))
          have hstep : Turing.TM2.step (condVerFinTM2 x₀ sub eIn eOut).m
              ⟨some .split, (⟨none, none⟩, vs), S⟩ =
              some ⟨some .split, (⟨none, none⟩, vs), S'⟩ := by
            change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .split) _ S) = _
            simp only [condVerProg, Turing.TM2.stepAux, h0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, cond]
            rfl
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k; cases k with
          | inl c => cases c <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
          | inr c => simp [S', Function.update]

/-- Given a poly-time verifier `V` and fallback string `x₀`, compute
`(x, π) ↦ if V (x, π) then x else x₀` in `FinStackTM2`. -/
noncomputable def condOutOfVerFinStackTM2 (x₀ : List Bool) {V : List Bool × List Bool → Bool}
    (hV : FinStackTM2ComputableInPolyTime pairBoolEncoding.encode encodeBool V) :
    FinStackTM2ComputableInPolyTime pairBoolEncoding.encode (id : List Bool → List Bool)
      (fun p : List Bool × List Bool => if V p then p.1 else x₀) :=
  let sub := hV.toTM2.tm
  let eIn : (Bool ⊕ Bool) ≃ sub.Γ sub.k₀ := hV.toTM2.inputAlphabet.symm
  let eOut : sub.Γ sub.k₁ ≃ Bool := hV.toTM2.outputAlphabet
  let M := condVerFinTM2 x₀ sub eIn eOut
  letI : ∀ k : sub.K, Fintype (sub.Γ k) := hV.stkAlphabetFin
  { toTM2 :=
      { tm := M
        inputAlphabet := Equiv.refl (Bool ⊕ Bool)
        outputAlphabet := Equiv.refl Bool
        time := Polynomial.C 3 * Polynomial.X + hV.toTM2.time + Polynomial.C 8
        outputsFun := fun ⟨x, π⟩ => by
          letI : DecidableEq sub.K := sub.kDecidableEq
          let xs := pairBoolEncoding.encode (x, π)
          have hxs_x : xs.filterMap (fun | .inl b => some b | .inr _ => none) = x := by
            simp [xs, pairBoolEncoding, encodingProd, encodingList, List.filterMap_append,
              List.filterMap_map]
          have h0 : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inp) = xs := by
            have := initList_stk_eq M (xs.map (Equiv.refl _).invFun)
            dsimp only [M] at this; simpa [List.map_id] using this
          have hS0 : ∀ k : CondVerAuxStk ⊕ sub.K, k ≠ .inl .inp →
              (initList M (xs.map (Equiv.refl _).invFun)).stk k = [] := fun k hk =>
            initList_stk_ne M _ hk
          have hp1 := condVer_split_evals x₀ sub eIn eOut xs sub.initialState _ h0
          have hS0_inRev : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inRev) = [] :=
            hS0 _ (fun h => by cases h)
          have hS0_xRev : (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .xRev) = [] :=
            hS0 _ (fun h => by cases h)
          rw [hS0_inRev, hS0_xRev, List.append_nil, List.append_nil, hxs_x] at hp1
          let S1 := Function.update
            (Function.update
              (Function.update (initList M (xs.map (Equiv.refl _).invFun)).stk (.inl .inp) [])
              (.inl .inRev) xs.reverse)
            (.inl .xRev) x.reverse
          have hp2 := revTransfer_evals M.m (.inl .inRev) (.inr sub.k₀) (by simp)
            eIn (eIn (.inl false))
            (fun v => v.1.cur.map eIn) (fun v o => ({ v.1 with cur := o.map eIn.symm }, v.2))
            (fun _ _ => by simp) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => by simp)
            .loadSub (.run sub.main) rfl xs.reverse (⟨none, none⟩, sub.initialState) S1 rfl
            (by dsimp only [S1]; rw [Function.update_of_ne (fun h => by cases h), Function.update_self])
          have hS1_k0 : S1 (.inr sub.k₀) = [] := by
            simp [S1, Function.update, initList]
          rw [hS1_k0, List.append_nil, List.map_reverse, List.reverse_reverse, List.length_reverse] at hp2
          let S_aux : ∀ k, List (condVerAuxΓ k) := fun
            | .xRev => x.reverse | _ => []
          let S_sub := (initList sub (xs.map hV.toTM2.inputAlphabet.invFun)).stk
          have hS2_eq : Function.update (Function.update S1 (.inl .inRev) []) (.inr sub.k₀)
              (xs.map eIn) = sumStk S_aux S_sub := by
            funext k; cases k with
            | inl a =>
                cases a <;> (
                  dsimp only [S1, S_aux, sumStk, M, initList, condVerFinTM2]
                  repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (fun h => by cases h)])
                  try rw [dite_eq_right (fun h => by cases h)])
            | inr b =>
                dsimp only [S1, S_sub, sumStk]
                by_cases hb : b = sub.k₀
                · subst hb; rw [Function.update_self, initList_stk_eq]; rfl
                · rw [Function.update_of_ne (fun h => hb (Sum.inr.inj h)),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h),
                    Function.update_of_ne (by intro h; cases h)]
                  exact (hS0 (.inr b) (by intro h; cases h)).trans (initList_stk_ne sub _ hb).symm
          rw [hS2_eq] at hp2
          let hout := hV.toTM2.outputsFun (x, π)
          let c_end := haltList sub ((encodeBool (V (x, π))).map hV.toTM2.outputAlphabet.invFun)
          have hp3 := evalsTo_embedStmtR sub M.m CondVerLbl.run .checkOut (fun _ => rfl)
            hout.steps (initList sub (xs.map hV.toTM2.inputAlphabet.invFun)) c_end
            ⟨none, none⟩ S_aux rfl hout.evals_in_steps
          let S3 := sumStk S_aux c_end.stk
          have hc1 : S3 (.inr sub.k₁) = [eOut.symm (V (x, π))] := by
            simp [S3, c_end, haltList_stk_eq, encodeBool, eOut]
          let S4 := Function.update S3 (.inr sub.k₁) []
          let ev1 : EvalsTo (Turing.TM2.step M.m)
              (initList M (xs.map (Equiv.refl _).invFun))
              (some ⟨some .loadSub, (⟨none, none⟩, sub.initialState), S1⟩) := ⟨xs.length + 1, hp1⟩
          let ev2 : EvalsTo (Turing.TM2.step M.m)
              ⟨some .loadSub, (⟨none, none⟩, sub.initialState), S1⟩
              (some ⟨some (.run sub.main), (⟨none, none⟩, sub.initialState), sumStk S_aux S_sub⟩) :=
            ⟨xs.length + 1, hp2⟩
          let ev3 : EvalsTo (Turing.TM2.step M.m)
              ⟨some (.run sub.main), (⟨none, none⟩, sub.initialState), sumStk S_aux S_sub⟩
              (some ⟨some .checkOut, (⟨none, none⟩, c_end.var), S3⟩) := ⟨hout.steps, hp3⟩
          have ht_le : hout.steps ≤ hV.toTM2.time.eval xs.length := by
            simpa [xs] using hout.steps_le_m
          have hx_le : x.length ≤ xs.length := by
            simp [xs, pairBoolEncoding, encodingProd, encodingList]
          cases hVb : V (x, π) with
          | true =>
              have hstep4 : Turing.TM2.step M.m ⟨some .checkOut, (⟨none, none⟩, c_end.var), S3⟩ =
                  some ⟨some .emitX, (⟨none, none⟩, c_end.var), S4⟩ := by
                change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .checkOut) _ S3) = _
                simp only [condVerProg, Turing.TM2.stepAux, hc1, hVb, List.head?_cons, List.tail_cons,
                  Option.map_some, Equiv.apply_symm_apply, Option.getD_some, cond]
                rfl
              have hp5 := revTransfer_evals M.m (.inl .xRev) (.inl .out) (fun h => by cases h) id false
                (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
                .emitX .halt rfl x.reverse (⟨none, none⟩, c_end.var) S4 rfl
                (by simp [S4, S3, S_aux])
              have hS4_o : S4 (.inl .out) = [] := by simp [S4, S3, S_aux]
              rw [hS4_o, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp5
              have hstk : Function.update (Function.update S4 (.inl .xRev) []) (.inl .out) x =
                  (haltList M (x.map (Equiv.refl Bool).invFun)).stk := by
                funext k; cases k with
                | inl a => cases a <;> simp [S4, S3, S_aux, M, haltList, Function.update, List.map_id]
                | inr b =>
                    by_cases hb : b = sub.k₁
                    · subst hb; simp [S4, S3, M, haltList, Function.update]
                    · have hce : c_end.stk b = [] := haltList_stk_ne sub _ hb
                      simp [S4, S3, M, haltList, Function.update, hb, hce]
              rw [hstk] at hp5
              let ev4 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .checkOut, (⟨none, none⟩, c_end.var), S3⟩
                  (some ⟨some .emitX, (⟨none, none⟩, c_end.var), S4⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep4⟩
              let ev5 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .emitX, (⟨none, none⟩, c_end.var), S4⟩
                  (some ⟨some .halt, (⟨none, none⟩, c_end.var),
                    (haltList M (x.map (Equiv.refl Bool).invFun)).stk⟩) := ⟨x.length + 1, hp5⟩
              let ev6 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .halt, (⟨none, none⟩, c_end.var),
                    (haltList M (x.map (Equiv.refl Bool).invFun)).stk⟩
                  (some (haltList M (x.map (Equiv.refl Bool).invFun))) := ⟨1, rfl⟩
              let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6
              simp only [↓reduceIte]
              refine ⟨ev, ?_⟩
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6]
              dsimp only [xs] at ht_le hx_le ⊢; omega
          | false =>
              have hstep4 : Turing.TM2.step M.m ⟨some .checkOut, (⟨none, none⟩, c_end.var), S3⟩ =
                  some ⟨some .clearX, (⟨none, none⟩, c_end.var), S4⟩ := by
                change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .checkOut) _ S3) = _
                simp only [condVerProg, Turing.TM2.stepAux, hc1, hVb, List.head?_cons, List.tail_cons,
                  Option.map_some, Equiv.apply_symm_apply, Option.getD_some, cond]
                rfl
              have hp5 := clearStack_evals M.m (.inl .xRev)
                (fun v => v.1.b) (fun v o => ({ v.1 with b := o }, v.2))
                (fun _ _ => rfl) (fun _ _ _ => rfl) (fun ⟨⟨_, _⟩, _⟩ => rfl)
                .clearX .pushX0 rfl x.reverse (⟨none, none⟩, c_end.var) S4 rfl
                (by simp [S4, S3, S_aux])
              let S5 := Function.update S4 (.inl .xRev) []
              have hS5_o : S5 (.inl .out) = [] := by simp [S5, S4, S3, S_aux, Function.update]
              have hstep6 : Turing.TM2.step M.m ⟨some .pushX0, (⟨none, none⟩, c_end.var), S5⟩ =
                  some ⟨some .halt, (⟨none, none⟩, c_end.var),
                    (haltList M (x₀.map (Equiv.refl Bool).invFun)).stk⟩ := by
                change some (Turing.TM2.stepAux (condVerProg x₀ sub eIn eOut .pushX0) _ S5) = _
                dsimp only [condVerProg]
                rw [stepAux_pushListStmt]
                simp only [Turing.TM2.stepAux, hS5_o, List.reverse_reverse, List.append_nil]
                congr 2; funext k; cases k with
                | inl a => cases a <;> simp [S5, S4, S3, S_aux, M, haltList, Function.update, List.map_id]
                | inr b =>
                    by_cases hb : b = sub.k₁
                    · subst hb; simp [S5, S4, S3, M, haltList, Function.update]
                    · have hce : c_end.stk b = [] := haltList_stk_ne sub _ hb
                      simp [S5, S4, S3, M, haltList, Function.update, hb, hce]
              let ev4 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .checkOut, (⟨none, none⟩, c_end.var), S3⟩
                  (some ⟨some .clearX, (⟨none, none⟩, c_end.var), S4⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep4⟩
              let ev5 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .clearX, (⟨none, none⟩, c_end.var), S4⟩
                  (some ⟨some .pushX0, (⟨none, none⟩, c_end.var), S5⟩) :=
                ⟨x.length + 1, by simpa using hp5⟩
              let ev6 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .pushX0, (⟨none, none⟩, c_end.var), S5⟩
                  (some ⟨some .halt, (⟨none, none⟩, c_end.var),
                    (haltList M (x₀.map (Equiv.refl Bool).invFun)).stk⟩) :=
                ⟨1, by rw [Function.iterate_one]; exact hstep6⟩
              let ev7 : EvalsTo (Turing.TM2.step M.m)
                  ⟨some .halt, (⟨none, none⟩, c_end.var),
                    (haltList M (x₀.map (Equiv.refl Bool).invFun)).stk⟩
                  (some (haltList M (x₀.map (Equiv.refl Bool).invFun))) := ⟨1, rfl⟩
              let ev := evalsTo_seq (evalsTo_seq (evalsTo_seq (evalsTo_seq
                (evalsTo_seq (evalsTo_seq ev1 ev2) ev3) ev4) ev5) ev6) ev7
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨ev, ?_⟩
              simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              dsimp only [ev, evalsTo_seq, EvalsTo.trans, ev1, ev2, ev3, ev4, ev5, ev6, ev7]
              dsimp only [xs] at ht_le hx_le ⊢; omega }
    stkAlphabetFin := sumΓFintype (Γ₁ := condVerAuxΓ) (fun k => by cases k <;> infer_instance)
      hV.stkAlphabetFin }

/-! ### Verifier-based Propositional Proof Systems (`ProofSystem L`) -/

/-- A propositional proof system for a language `L : Language Bool`, specified by a
polynomial-time verifier `verify : List Bool × List Bool → Bool` that is sound (`verify (x, π) → x ∈ L`)
and complete (`x ∈ L → ∃ π, verify (x, π) = true`). -/
structure ProofSystem (L : Language Bool) where
  verify : List Bool × List Bool → Bool
  sound : ∀ x π, verify (x, π) = true → x ∈ L
  complete : ∀ x, x ∈ L → ∃ π : List Bool, verify (x, π) = true
  polyTime : Nonempty (TM2ComputableInPolyTime pairBoolEncoding.encode encodeBool verify)

/-- A proof system `P` is polynomially bounded if every `x ∈ L` admits a proof of length bounded
by a fixed polynomial in `x.length`. -/
def ProofSystem.IsPolyBounded {L : Language Bool} (P : ProofSystem L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x ∈ L, ∃ π : List Bool,
    π.length ≤ p.eval x.length ∧ P.verify (x, π) = true

/-- Proof system `P` (polynomially) simulates `Q` (`Q` proofs can be replaced by polynomially
bounded `P` proofs). -/
def ProofSystem.Simulates {L : Language Bool} (P Q : ProofSystem L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x π, Q.verify (x, π) = true →
    ∃ π' : List Bool, π'.length ≤ p.eval (x.length + π.length) ∧ P.verify (x, π') = true

/-- Proof system `P` `p`-simulates `Q`: there is a polynomial-time proof translator
`t : List Bool × List Bool → List Bool` mapping valid `Q`-proofs of `x` to valid `P`-proofs of `x`. -/
def ProofSystem.PSimulates {L : Language Bool} (P Q : ProofSystem L) : Prop :=
  ∃ t : List Bool × List Bool → List Bool,
    (∀ x π, Q.verify (x, π) = true → P.verify (x, t (x, π)) = true) ∧
    Nonempty (TM2ComputableInPolyTime pairBoolEncoding.encode (id : List Bool → List Bool) t)

/-- Two proof systems are `p`-equivalent if each `p`-simulates the other. -/
def ProofSystem.PEquiv {L : Language Bool} (P Q : ProofSystem L) : Prop :=
  P.PSimulates Q ∧ Q.PSimulates P

theorem ProofSystem.Simulates.refl {L : Language Bool} (P : ProofSystem L) : P.Simulates P :=
  ⟨Polynomial.X, fun _ π h => ⟨π, by simp, h⟩⟩

theorem ProofSystem.Simulates.trans {L : Language Bool} {P Q R : ProofSystem L}
    (hPQ : P.Simulates Q) (hQR : Q.Simulates R) : P.Simulates R := by
  rcases hPQ with ⟨p, hp⟩
  rcases hQR with ⟨q, hq⟩
  refine ⟨p.comp (Polynomial.X + q), fun x π hR => ?_⟩
  rcases hq x π hR with ⟨π₁, hπ₁, hQ⟩
  rcases hp x π₁ hQ with ⟨π₂, hπ₂, hP⟩
  refine ⟨π₂, le_trans hπ₂ ?_, hP⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  exact poly_eval_mono p (by omega)

theorem ProofSystem.Simulates.isPolyBounded {L : Language Bool} {P Q : ProofSystem L}
    (hsim : P.Simulates Q) (hQ : Q.IsPolyBounded) : P.IsPolyBounded := by
  rcases hsim with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  refine ⟨p.comp (Polynomial.X + q), fun x hx => ?_⟩
  rcases hq x hx with ⟨π, hπ, hQok⟩
  rcases hp x π hQok with ⟨π', hπ', hPok⟩
  refine ⟨π', le_trans hπ' ?_, hPok⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  exact poly_eval_mono p (by omega)

theorem ProofSystem.PSimulates.refl {L : Language Bool} (P : ProofSystem L) : P.PSimulates P :=
  ⟨fun p => p.2, fun _ _ h => h, ⟨sndPairFinStackTM2.toTM2⟩⟩

theorem ProofSystem.PSimulates.trans {L : Language Bool} {P Q R : ProofSystem L}
    (hPQ : P.PSimulates Q) (hQR : Q.PSimulates R) : P.PSimulates R := by
  rcases hPQ with ⟨t₁, ht₁, ⟨htm₁⟩⟩
  rcases hQR with ⟨t₂, ht₂, ⟨htm₂⟩⟩
  let hPair := pairFstWithFinStackTM2 (finStackOfTM2 htm₂)
  let hComp := compFinStackTM2 hPair (finStackOfTM2 htm₁)
  exact ⟨fun p => t₁ (p.1, t₂ p), fun x π hR => ht₁ x (t₂ (x, π)) (ht₂ x π hR), ⟨hComp.toTM2⟩⟩

theorem ProofSystem.PSimulates.toSimulates {L : Language Bool} {P Q : ProofSystem L}
    (h : P.PSimulates Q) : P.Simulates Q := by
  rcases h with ⟨t, ht, ⟨htm⟩⟩
  refine ⟨outLenPoly htm, fun x π hQ => ⟨t (x, π), ?_, ht x π hQ⟩⟩
  have hlen := tm2ComputableInPolyTime_output_length_le htm (x, π)
  simpa [pairBoolEncoding, encodingProd, encodingList] using hlen

theorem ProofSystem.PSimulates.isPolyBounded {L : Language Bool} {P Q : ProofSystem L}
    (h : P.PSimulates Q) (hQ : Q.IsPolyBounded) : P.IsPolyBounded :=
  h.toSimulates.isPolyBounded hQ

theorem ProofSystem.PEquiv.refl {L : Language Bool} (P : ProofSystem L) : P.PEquiv P :=
  ⟨.refl P, .refl P⟩

theorem ProofSystem.PEquiv.symm {L : Language Bool} {P Q : ProofSystem L}
    (h : P.PEquiv Q) : Q.PEquiv P :=
  ⟨h.2, h.1⟩

theorem ProofSystem.PEquiv.trans {L : Language Bool} {P Q R : ProofSystem L}
    (h₁ : P.PEquiv Q) (h₂ : Q.PEquiv R) : P.PEquiv R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem ProofSystem.PEquiv.isPolyBounded_iff {L : Language Bool} {P Q : ProofSystem L}
    (h : P.PEquiv Q) : P.IsPolyBounded ↔ Q.IsPolyBounded :=
  ⟨h.2.isPolyBounded, h.1.isPolyBounded⟩

/-- Core characterization: a binary language `L` admits a polynomially bounded propositional proof
system if and only if `L ∈ NP`. -/
theorem exists_polyBounded_proofSystem_iff_inNP (L : Language Bool) :
    (∃ P : ProofSystem L, P.IsPolyBounded) ↔ InNP L := by
  constructor
  · rintro ⟨P, p, hp⟩
    refine ⟨p, P.verify, ?_, P.polyTime⟩
    intro x
    exact ⟨fun hx => hp x hx, fun ⟨π, _, hok⟩ => P.sound x π hok⟩
  · rintro ⟨q, V, hV_iff, ⟨hV_tm⟩⟩
    -- Enforce witness length `w.length ≤ q.eval x.length` before running `V` using CookLevin.TM2Closure.
    let hHorner := hornerPolyCarryFinStackTM2 q
    let hHorner' := finStackReencode
      (eb₂ := fun p : List Bool × List Bool =>
        encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
      (f₂ := fun p : List Bool × List Bool => p)
      hHorner id (fun _ => rfl) (fun _ => rfl)
    let hCmp := finStackReencode
      (eb₂ := optPairEnc (αΓ := Bool))
      (f₂ := fun p : List Bool × List Bool =>
        if p.2.length ≤ q.eval p.1.length then some p else none)
      cmpLenTagFinStackTM2
      (fun p : List Bool × List Bool =>
        encodeTri p.1 p.2 (List.replicate (q.eval p.1.length) false))
      (fun _ => rfl)
      (fun p => by
        simp only [cmpLenTagFn, encodeTri, List.filterMap_append, List.filterMap_map,
          Function.comp_def, List.length_replicate, List.filterMap_some,
          List.filterMap_none, List.append_nil, List.nil_append]
        by_cases hw : p.2.length ≤ q.eval p.1.length
        · simp [hw, optPairEnc, encodingProd, encodingList, List.map_append, List.map_map,
            Function.comp_def]
        · simp [hw, optPairEnc])
    let hGuard := guardOptFinStackTM2 (finStackOfTM2 hV_tm)
    let hChain := compFinStackTM2 (compFinStackTM2 hHorner' hCmp) hGuard
    let P : ProofSystem L :=
      { verify := fun p => if p.2.length ≤ q.eval p.1.length then V p else false
        sound := fun x π hok => by
          by_cases hlen : π.length ≤ q.eval x.length
          · simp only [hlen, ↓reduceIte] at hok
            exact (hV_iff x).mpr ⟨π, hlen, hok⟩
          · simp only [hlen, ↓reduceIte] at hok; cases hok
        complete := fun x hx => by
          rcases (hV_iff x).mp hx with ⟨π, hlen, hok⟩
          exact ⟨π, by simp [hlen, hok]⟩
        polyTime := ⟨tm2Reencode hChain.toTM2 id (fun _ => rfl) (fun p => by
          simp only [Function.comp_def]
          by_cases hw : p.2.length ≤ q.eval p.1.length <;> simp [hw])⟩ }
    refine ⟨P, q, fun x hx => ?_⟩
    rcases (hV_iff x).mp hx with ⟨π, hlen, hok⟩
    exact ⟨π, hlen, by simp [P, hlen, hok]⟩

/-! ### Cook–Reckhow (1979, Definition 1.1) Surjective-Function Proof Systems (`CRProofSystem L`) -/

/-- Original Cook–Reckhow (1979) propositional proof system for `L : Language Bool`:
a polynomial-time computable function `toFun : List Bool → List Bool` whose range is `L`. -/
structure CRProofSystem (L : Language Bool) where
  toFun : List Bool → List Bool
  range_eq : ∀ x : List Bool, x ∈ L ↔ ∃ π : List Bool, toFun π = x
  polyTime : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) toFun)

lemma CRProofSystem.sound {L : Language Bool} (P : CRProofSystem L) (π : List Bool) :
    P.toFun π ∈ L :=
  (P.range_eq (P.toFun π)).mpr ⟨π, rfl⟩

lemma CRProofSystem.complete {L : Language Bool} (P : CRProofSystem L) {x : List Bool} (hx : x ∈ L) :
    ∃ π : List Bool, P.toFun π = x :=
  (P.range_eq x).mp hx

/-- A Cook–Reckhow proof system is polynomially bounded if every `x ∈ L` has a preimage `π` of
length bounded by a polynomial in `x.length`. -/
def CRProofSystem.IsPolyBounded {L : Language Bool} (P : CRProofSystem L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x ∈ L, ∃ π : List Bool,
    π.length ≤ p.eval x.length ∧ P.toFun π = x

/-- Simulation between Cook–Reckhow proof systems. -/
def CRProofSystem.Simulates {L : Language Bool} (P Q : CRProofSystem L) : Prop :=
  ∃ p : Polynomial ℕ, ∀ π : List Bool,
    ∃ π' : List Bool, π'.length ≤ p.eval π.length ∧ P.toFun π' = Q.toFun π

/-- `p`-simulation between Cook–Reckhow proof systems (Cook–Reckhow 1979, Definition 1.5). -/
def CRProofSystem.PSimulates {L : Language Bool} (P Q : CRProofSystem L) : Prop :=
  ∃ t : List Bool → List Bool,
    (∀ π : List Bool, P.toFun (t π) = Q.toFun π) ∧
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) t)

/-- `p`-equivalence between Cook–Reckhow proof systems. -/
def CRProofSystem.PEquiv {L : Language Bool} (P Q : CRProofSystem L) : Prop :=
  P.PSimulates Q ∧ Q.PSimulates P

theorem CRProofSystem.PSimulates.refl {L : Language Bool} (P : CRProofSystem L) :
    P.PSimulates P :=
  ⟨id, fun _ => rfl, ⟨idComputableInPolyTime id⟩⟩

theorem CRProofSystem.PSimulates.trans {L : Language Bool} {P Q R : CRProofSystem L}
    (hPQ : P.PSimulates Q) (hQR : Q.PSimulates R) : P.PSimulates R := by
  rcases hPQ with ⟨t₁, ht₁, ⟨htm₁⟩⟩
  rcases hQR with ⟨t₂, ht₂, ⟨htm₂⟩⟩
  exact ⟨t₁ ∘ t₂, fun π => (ht₁ (t₂ π)).trans (ht₂ π), ⟨compComputableInPolyTime htm₂ htm₁⟩⟩

theorem CRProofSystem.PSimulates.toSimulates {L : Language Bool} {P Q : CRProofSystem L}
    (h : P.PSimulates Q) : P.Simulates Q := by
  rcases h with ⟨t, ht, ⟨htm⟩⟩
  exact ⟨outLenPoly htm, fun π => ⟨t π, tm2ComputableInPolyTime_output_length_le htm π, ht π⟩⟩

theorem CRProofSystem.Simulates.isPolyBounded {L : Language Bool} {P Q : CRProofSystem L}
    (hsim : P.Simulates Q) (hQ : Q.IsPolyBounded) : P.IsPolyBounded := by
  rcases hsim with ⟨p, hp⟩
  rcases hQ with ⟨q, hq⟩
  refine ⟨p.comp q, fun x hx => ?_⟩
  rcases hq x hx with ⟨π, hπ, hQeq⟩
  rcases hp π with ⟨π', hπ', hPeq⟩
  refine ⟨π', le_trans hπ' ?_, hPeq.trans hQeq⟩
  simp only [Polynomial.eval_comp]
  exact poly_eval_mono p hπ

theorem CRProofSystem.PSimulates.isPolyBounded {L : Language Bool} {P Q : CRProofSystem L}
    (h : P.PSimulates Q) (hQ : Q.IsPolyBounded) : P.IsPolyBounded :=
  h.toSimulates.isPolyBounded hQ

theorem CRProofSystem.PEquiv.refl {L : Language Bool} (P : CRProofSystem L) : P.PEquiv P :=
  ⟨.refl P, .refl P⟩

theorem CRProofSystem.PEquiv.symm {L : Language Bool} {P Q : CRProofSystem L}
    (h : P.PEquiv Q) : Q.PEquiv P :=
  ⟨h.2, h.1⟩

theorem CRProofSystem.PEquiv.trans {L : Language Bool} {P Q R : CRProofSystem L}
    (h₁ : P.PEquiv Q) (h₂ : Q.PEquiv R) : P.PEquiv R :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Convert a surjective-function `CRProofSystem L` into a verifier-based `ProofSystem L`. -/
noncomputable def CRProofSystem.toProofSystem {L : Language Bool} (P : CRProofSystem L) :
    ProofSystem L :=
  let htm := Classical.choice P.polyTime
  let hSndF := compFinStackTM2 sndPairFinStackTM2 (finStackOfTM2 htm)
  let hPair := pairFstWithFinStackTM2 hSndF
  let hVer := compFinStackTM2 hPair eqPairFinStackTM2
  { verify := fun p => decide (p.1 = P.toFun p.2)
    sound := fun x π hok => (P.range_eq x).mpr ⟨π, (of_decide_eq_true hok).symm⟩
    complete := fun x hx => by
      rcases (P.range_eq x).mp hx with ⟨π, hπ⟩
      exact ⟨π, decide_eq_true hπ.symm⟩
    polyTime := ⟨hVer.toTM2⟩ }

lemma CRProofSystem.toProofSystem_isPolyBounded {L : Language Bool} {P : CRProofSystem L}
    (h : P.IsPolyBounded) : P.toProofSystem.IsPolyBounded := by
  rcases h with ⟨p, hp⟩
  refine ⟨p, fun x hx => ?_⟩
  rcases hp x hx with ⟨π, hlen, hπ⟩
  exact ⟨π, hlen, decide_eq_true hπ.symm⟩

/-- Convert a verifier-based `ProofSystem L` into a surjective-function `CRProofSystem L` given
any witness `x₀ ∈ L`. -/
noncomputable def ProofSystem.toCRProofSystem {L : Language Bool} (P : ProofSystem L)
    {x₀ : List Bool} (hx₀ : x₀ ∈ L) : CRProofSystem L :=
  let htm := Classical.choice P.polyTime
  let hCond := condOutOfVerFinStackTM2 x₀ (finStackOfTM2 htm)
  let hComp := compFinStackTM2 decodeBoolPairFinStackTM2 hCond
  { toFun := fun w =>
      let p := decodeBoolPair w
      if P.verify p then p.1 else x₀
    range_eq := fun x => by
      constructor
      · intro hx
        rcases P.complete x hx with ⟨π, hπ⟩
        refine ⟨encodeBoolPair (x, π), ?_⟩
        simp [hπ]
      · rintro ⟨w, hw⟩
        dsimp only at hw
        by_cases hv : P.verify (decodeBoolPair w) = true
        · simp only [hv, ↓reduceIte] at hw
          rw [← hw]
          exact P.sound _ _ hv
        · simp only [hv] at hw
          rw [← hw]
          exact hx₀
    polyTime := ⟨hComp.toTM2⟩ }

lemma ProofSystem.toCRProofSystem_isPolyBounded {L : Language Bool} {P : ProofSystem L}
    {x₀ : List Bool} (hx₀ : x₀ ∈ L) (h : P.IsPolyBounded) :
    (P.toCRProofSystem hx₀).IsPolyBounded := by
  rcases h with ⟨p, hp⟩
  refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + p, fun x hx => ?_⟩
  rcases hp x hx with ⟨π, hlen, hok⟩
  refine ⟨encodeBoolPair (x, π), ?_, by simp [ProofSystem.toCRProofSystem, hok]⟩
  rw [encodeBoolPair_length]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Surjective-function characterization: for any nonempty language `L : Language Bool`,
`L` has a polynomially bounded Cook–Reckhow proof system if and only if `L ∈ NP`. -/
theorem exists_polyBounded_crProofSystem_iff_inNP {L : Language Bool} (hne : L.Nonempty) :
    (∃ P : CRProofSystem L, P.IsPolyBounded) ↔ InNP L := by
  constructor
  · rintro ⟨P, hP⟩
    exact (exists_polyBounded_proofSystem_iff_inNP L).mp
      ⟨P.toProofSystem, P.toProofSystem_isPolyBounded hP⟩
  · intro hNP
    rcases (exists_polyBounded_proofSystem_iff_inNP L).mpr hNP with ⟨P, hP⟩
    rcases hne with ⟨x₀, hx₀⟩
    exact ⟨P.toCRProofSystem hx₀, P.toCRProofSystem_isPolyBounded hx₀ hP⟩

/-! ### The Cook–Reckhow Theorem (1979) -/

/-- **Cook–Reckhow Theorem (1979), general `coNP`-complete form (verifier formulation):**
for any `coNP`-complete language `L : Language Bool`, there exists a polynomially bounded
propositional proof system for `L` if and only if `NP = coNP`. -/
theorem cook_reckhow_of_coNPComplete {L : Language Bool} (hL : CoNPComplete L) :
    (∃ P : ProofSystem L, P.IsPolyBounded) ↔ NPeqCoNP := by
  rw [exists_polyBounded_proofSystem_iff_inNP L]
  constructor
  · intro hL_NP
    have hcoNP_sub_NP : ∀ M : Language Bool, InCoNP M → InNP M := fun M hM =>
      InNP.of_reducible (hL.2 M hM) hL_NP
    intro M
    constructor
    · intro hM_NP
      have hMc_coNP : InCoNP Mᶜ := by simpa [InCoNP] using hM_NP
      exact hcoNP_sub_NP Mᶜ hMc_coNP
    · exact hcoNP_sub_NP M
  · intro heq
    exact (heq L).mpr hL.1

/-- **Cook–Reckhow Theorem (1979) for `SATᶜ` (verifier formulation):**
`SATᶜ` admits a polynomially bounded propositional proof system iff `NP = coNP`. -/
theorem cook_reckhow_satCompl :
    (∃ P : ProofSystem SATᶜ, P.IsPolyBounded) ↔ NPeqCoNP :=
  cook_reckhow_of_coNPComplete satCompl_coNPComplete

/-- **Cook–Reckhow Theorem (1979) for `UNSAT` (verifier formulation):**
`UNSAT` admits a polynomially bounded propositional proof system iff `NP = coNP`. -/
theorem cook_reckhow_unsat :
    (∃ P : ProofSystem UNSAT, P.IsPolyBounded) ↔ NPeqCoNP :=
  cook_reckhow_of_coNPComplete unsat_coNPComplete

/-- **Cook–Reckhow Theorem (1979), general `coNP`-complete form (surjective-function formulation):**
for any nonempty `coNP`-complete language `L : Language Bool`, there exists a polynomially bounded
Cook–Reckhow proof system `f : List Bool → List Bool` with range `L` if and only if `NP = coNP`. -/
theorem cook_reckhow_surjective_of_coNPComplete {L : Language Bool}
    (hL : CoNPComplete L) (hne : L.Nonempty) :
    (∃ P : CRProofSystem L, P.IsPolyBounded) ↔ NPeqCoNP := by
  rw [exists_polyBounded_crProofSystem_iff_inNP hne, ← exists_polyBounded_proofSystem_iff_inNP L]
  exact cook_reckhow_of_coNPComplete hL

/-- **Cook–Reckhow Theorem (1979) for `SATᶜ` (surjective-function formulation).** -/
theorem cook_reckhow_surjective_satCompl :
    (∃ P : CRProofSystem SATᶜ, P.IsPolyBounded) ↔ NPeqCoNP :=
  cook_reckhow_surjective_of_coNPComplete satCompl_coNPComplete satCompl_nonempty

/-- **Cook–Reckhow Theorem (1979) for `UNSAT` (surjective-function formulation).** -/
theorem cook_reckhow_surjective_unsat :
    (∃ P : CRProofSystem UNSAT, P.IsPolyBounded) ↔ NPeqCoNP :=
  cook_reckhow_surjective_of_coNPComplete unsat_coNPComplete unsat_nonempty

end TruthMines.Core.Complexity.ProofComplexity
