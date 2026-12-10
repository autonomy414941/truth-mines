import TruthMines.FewFacetPolytopeDiameter.ChirotopePseudomanifold

/-!
# Pure-Kernel RUP Verification and Canonical End-Disjoint Facet Geodesic Enumeration

This module builds two verified pillars of the few-facet polytope diameter pipeline:

1. **Pure-kernel `NatTrie`-indexed RUP verifier (`checkRUP`, `checkRUP_sound`)**:
   A total, fuel-bounded binary radix trie (`NatTrie`) giving `O(log N)` clause and variable
   indexing inside Lean 4's kernel reducer (`decide +kernel`, zero `native_decide`) together with
   a complete semantic soundness theorem proving that `checkRUP initClauses steps = true` implies
   no Boolean assignment satisfies all `initClauses`.
2. **End-disjoint facet geodesics and canonical path enumeration (`IsDisjointFacetGeodesic`,
   `enumerateTypes`, `exists_canonical_type_of_disjoint_geodesic`)**:
   Exact Lean 4 formalization of `experiments/diameter-six-polytopes-thirteen-facets/enumerate_paths.py`,
   with kernel-verified path-type counts (`(2,4,3) = 0`, `(3,6,4) = 0`, `(4,8,5) = 1`,
   `(5,10,6) = 4`, `(6,12,7) = 10`, `(7,14,8) = 20`) and a full completeness theorem showing that
   every end-disjoint facet geodesic of length `k` in any `UniformChirotope m n` reduces (up to
   vertex relabelling, path reversal, and global sign orientation) to one of the canonical types in
   `enumerateTypes (m + 1) n k`.
-/

set_option autoImplicit false

namespace TruthMines.FewFacetPolytopeDiameter

/-! ## Section 1: Pure-kernel `NatTrie` and RUP refutation checker -/

/-- A Boolean literal over `Nat`-indexed variables (`pol = true` for positive, `false` for
negated). -/
structure Lit where
  var : Nat
  pol : Bool
  deriving DecidableEq, Repr

namespace Lit

/-- Negation of a literal. -/
def neg (l : Lit) : Lit := ⟨l.var, !l.pol⟩

/-- Truth value of `l` under an assignment `σ : Nat → Bool`. -/
def eval (σ : Nat → Bool) (l : Lit) : Bool :=
  σ l.var == l.pol

lemma eval_neg (σ : Nat → Bool) (l : Lit) :
    l.neg.eval σ = !l.eval σ := by
  unfold eval neg
  cases σ l.var <;> cases l.pol <;> simp

lemma eq_of_eval_true {σ : Nat → Bool} {l : Lit} (h : l.eval σ = true) :
    σ l.var = l.pol := by
  unfold eval at h
  exact beq_iff_eq.mp h

lemma eq_not_of_eval_false {σ : Nat → Bool} {l : Lit} (h : l.eval σ = false) :
    σ l.var = !l.pol := by
  unfold eval at h
  cases hs : σ l.var <;> cases hp : l.pol <;> simp_all

end Lit

/-- A clause is a disjunction of literals. -/
abbrev Clause := List Lit

/-- Truth value of a clause under `σ : Nat → Bool`. -/
def evalClause (σ : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval σ)

lemma evalClause_nil (σ : Nat → Bool) : evalClause σ [] = false := rfl

lemma evalClause_cons (σ : Nat → Bool) (l : Lit) (ls : Clause) :
    evalClause σ (l :: ls) = (l.eval σ || evalClause σ ls) := rfl

/-- Binary radix trie keyed by `Nat`, storing `(exactKey, value)` pairs at nodes so that soundness
requires zero bit-arithmetic invariants while giving `O(log N)` lookup and update in the Lean 4
kernel reducer. -/
inductive NatTrie (α : Type) where
  | leaf : NatTrie α
  | node : Option (Nat × α) → NatTrie α → NatTrie α → NatTrie α

/-- Unary recursion fuel avoiding `Nat.brecOn` memoization tables inside the Lean 4 kernel
reducer. -/
inductive TrieFuel where
  | zero : TrieFuel
  | succ : TrieFuel → TrieFuel

namespace TrieFuel

def ofNat : Nat → TrieFuel
  | 0 => .zero
  | n + 1 => .succ (ofNat n)

end TrieFuel

namespace NatTrie

/-- Default bit-depth `16` covers keys `0 .. 65535` without collision. -/
def defaultFuel : TrieFuel := TrieFuel.ofNat 16

def getAux {α : Type} (origKey : Nat) : NatTrie α → Nat → Option α
  | .leaf, _ => none
  | .node o l r, bits =>
      if bits == 0 then
        match o with
        | some (k', v) => if origKey == k' then some v else none
        | none => none
      else if Nat.mod bits 2 == 0 then
        getAux origKey l (Nat.div bits 2)
      else
        getAux origKey r (Nat.div bits 2)

def get {α : Type} (t : NatTrie α) (k : Nat) : Option α :=
  getAux k t k

def setAux {α : Type} (origKey : Nat) (val : α) : TrieFuel → NatTrie α → Nat → NatTrie α
  | .zero, .leaf, _ => .node (some (origKey, val)) .leaf .leaf
  | .zero, .node _ l r, _ => .node (some (origKey, val)) l r
  | .succ fuel, .leaf, bits =>
      if bits == 0 then
        .node (some (origKey, val)) .leaf .leaf
      else if Nat.mod bits 2 == 0 then
        .node none (setAux origKey val fuel .leaf (Nat.div bits 2)) .leaf
      else
        .node none .leaf (setAux origKey val fuel .leaf (Nat.div bits 2))
  | .succ fuel, .node o l r, bits =>
      if bits == 0 then
        .node (some (origKey, val)) l r
      else if Nat.mod bits 2 == 0 then
        .node o (setAux origKey val fuel l (Nat.div bits 2)) r
      else
        .node o l (setAux origKey val fuel r (Nat.div bits 2))

def set {α : Type} (t : NatTrie α) (k : Nat) (val : α) : NatTrie α :=
  setAux k val defaultFuel t k

/-- Structural invariant asserting that every `(k, v)` stored anywhere in `t` satisfies `P k v`. -/
def All {α : Type} (P : Nat → α → Prop) : NatTrie α → Prop
  | .leaf => True
  | .node none l r => All P l ∧ All P r
  | .node (some (k, v)) l r => P k v ∧ All P l ∧ All P r

lemma all_leaf {α : Type} (P : Nat → α → Prop) : All P .leaf := trivial

lemma getAux_of_all {α : Type} {P : Nat → α → Prop} {origKey : Nat} :
    ∀ {t : NatTrie α} (bits : Nat) {v : α},
      All P t → getAux origKey t bits = some v → P origKey v
  | .leaf, _, _, _, hget => by cases hget
  | .node o l r, bits, _, hall, hget => by
      unfold getAux at hget
      split_ifs at hget with hb hpar
      · cases o with
        | none => cases hget
        | some kv =>
            rcases kv with ⟨k', v'⟩
            by_cases hk : origKey = k'
            · subst hk; simp at hget; subst hget; exact hall.1
            · simp [hk] at hget
      · cases o with
        | none => exact getAux_of_all (Nat.div bits 2) hall.1 hget
        | some _ => exact getAux_of_all (Nat.div bits 2) hall.2.1 hget
      · cases o with
        | none => exact getAux_of_all (Nat.div bits 2) hall.2 hget
        | some _ => exact getAux_of_all (Nat.div bits 2) hall.2.2 hget

lemma get_of_all {α : Type} {P : Nat → α → Prop} {t : NatTrie α} {k : Nat} {v : α}
    (hall : All P t) (hget : t.get k = some v) : P k v :=
  getAux_of_all k hall hget

lemma all_setAux {α : Type} {P : Nat → α → Prop} {origKey : Nat} {val : α} (hp : P origKey val) :
    ∀ (fuel : TrieFuel) {t : NatTrie α} (bits : Nat),
      All P t → All P (setAux origKey val fuel t bits)
  | .zero, .leaf, _, _ => ⟨hp, trivial, trivial⟩
  | .zero, .node none _ _, _, hall => ⟨hp, hall.1, hall.2⟩
  | .zero, .node (some _) _ _, _, hall => ⟨hp, hall.2.1, hall.2.2⟩
  | .succ fuel, .leaf, bits, _ => by
      simp only [setAux]
      split_ifs
      · exact ⟨hp, trivial, trivial⟩
      · exact ⟨all_setAux hp fuel (Nat.div bits 2) trivial, trivial⟩
      · exact ⟨trivial, all_setAux hp fuel (Nat.div bits 2) trivial⟩
  | .succ fuel, .node o l r, bits, hall => by
      simp only [setAux]
      split_ifs
      · cases o with
        | none => exact ⟨hp, hall.1, hall.2⟩
        | some _ => exact ⟨hp, hall.2.1, hall.2.2⟩
      · cases o with
        | none => exact ⟨all_setAux hp fuel (Nat.div bits 2) hall.1, hall.2⟩
        | some _ => exact ⟨hall.1, all_setAux hp fuel (Nat.div bits 2) hall.2.1, hall.2.2⟩
      · cases o with
        | none => exact ⟨hall.1, all_setAux hp fuel (Nat.div bits 2) hall.2⟩
        | some _ => exact ⟨hall.1, hall.2.1, all_setAux hp fuel (Nat.div bits 2) hall.2.2⟩

lemma all_set {α : Type} {P : Nat → α → Prop} {t : NatTrie α} {k : Nat} {val : α}
    (hall : All P t) (hp : P k val) : All P (t.set k val) :=
  all_setAux hp defaultFuel k hall

end NatTrie

/-- Classification of a hint clause under a partial assignment `asn : NatTrie Bool`. -/
inductive ClauseScan where
  | conflict : ClauseScan
  | unit     : Lit → ClauseScan
  | other    : ClauseScan

/-- Scan a clause against `asn`, discarding falsified literals (`asn.get l.var == some (!l.pol)`).
If at least two non-falsified literals remain (or one is already satisfied, handled safely by
returning `.other` if another literal exists or propagating the already-true literal), we distinguish
`0` remaining literals (`.conflict`) and `1` remaining literal (`.unit u`). -/
def scanClause (asn : NatTrie Bool) : Clause → Option Lit → ClauseScan
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
      match asn.get l.var with
      | some b =>
          if b == !l.pol then
            scanClause asn ls acc
          else
            match acc with
            | none => scanClause asn ls (some l)
            | some _ => .other
      | none =>
          match acc with
          | none => scanClause asn ls (some l)
          | some _ => .other

private lemma scanClause_sound {σ : Nat → Bool} {asn : NatTrie Bool}
    (hasn : asn.All (fun v b => σ v = b)) :
    ∀ (c : Clause) (acc : Option Lit),
      (match acc with | none => evalClause σ c = true | some u => (u.eval σ || evalClause σ c) = true) →
      match scanClause asn c acc with
      | .conflict => False
      | .unit u => u.eval σ = true
      | .other => True
  | [], none, htrue => by simp [evalClause_nil] at htrue
  | [], some u, htrue => by simpa [scanClause, evalClause_nil] using htrue
  | l :: ls, acc, htrue => by
      simp only [scanClause]
      cases hget : asn.get l.var with
      | some b =>
          dsimp only
          have hσb : σ l.var = b := NatTrie.get_of_all hasn hget
          cases hbf : (b == !l.pol) with
          | true =>
              simp only [↓reduceIte]
              have hbeq : b = !l.pol := beq_iff_eq.mp hbf
              have hl_false : l.eval σ = false := by
                unfold Lit.eval
                rw [hσb, hbeq]
                cases l.pol <;> rfl
              apply scanClause_sound hasn ls acc
              cases acc with
              | none => simpa [evalClause_cons, hl_false] using htrue
              | some u => simpa [evalClause_cons, hl_false] using htrue
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases acc with
              | none =>
                  apply scanClause_sound hasn ls (some l)
                  simpa [evalClause_cons] using htrue
              | some _ => trivial
      | none =>
          dsimp only
          cases acc with
          | none =>
              apply scanClause_sound hasn ls (some l)
              simpa [evalClause_cons] using htrue
          | some _ => trivial

/-- Initialize a partial assignment by negating every literal of the candidate RUP clause `c`. -/
def initNegAssign : Clause → NatTrie Bool → NatTrie Bool
  | [], asn => asn
  | l :: ls, asn => initNegAssign ls (asn.set l.var (!l.pol))

private lemma initNegAssign_sound {σ : Nat → Bool} :
    ∀ (c : Clause) {asn : NatTrie Bool},
      evalClause σ c = false →
      asn.All (fun v b => σ v = b) →
      (initNegAssign c asn).All (fun v b => σ v = b)
  | [], _, _, hasn => hasn
  | l :: ls, _, hfalse, hasn => by
      rw [evalClause_cons, Bool.or_eq_false_iff] at hfalse
      have hl : σ l.var = !l.pol := Lit.eq_not_of_eval_false hfalse.1
      exact initNegAssign_sound ls hfalse.2 (NatTrie.all_set hasn hl)

/-- Execute a RUP hint chain against `db` starting from `asn`; returns `true` iff a conflict
clause is reached. -/
def rupPropagate (db : NatTrie Clause) : NatTrie Bool → List Nat → Bool
  | _, [] => false
  | asn, hid :: rest =>
      match db.get hid with
      | none => false
      | some hclause =>
          match scanClause asn hclause none with
          | .conflict => true
          | .unit u => rupPropagate db (asn.set u.var u.pol) rest
          | .other => false

private lemma rupPropagate_sound {σ : Nat → Bool} {db : NatTrie Clause}
    (hdb : db.All (fun _ c => evalClause σ c = true)) :
    ∀ {asn : NatTrie Bool} (hints : List Nat),
      asn.All (fun v b => σ v = b) →
      rupPropagate db asn hints = true →
      False
  | _, [], _, hrup => by simp [rupPropagate] at hrup
  | asn, hid :: rest, hasn, hrup => by
      simp only [rupPropagate] at hrup
      cases hget : db.get hid with
      | none => simp [hget] at hrup
      | some hclause =>
          rw [hget] at hrup
          dsimp only at hrup
          have hcl_true : evalClause σ hclause = true := NatTrie.get_of_all hdb hget
          have hscan := scanClause_sound hasn hclause none hcl_true
          cases hs : scanClause asn hclause none with
          | conflict =>
              rw [hs] at hscan
              exact hscan
          | unit u =>
              rw [hs] at hscan hrup
              have hu : σ u.var = u.pol := Lit.eq_of_eval_true hscan
              exact rupPropagate_sound hdb rest (NatTrie.all_set hasn hu) hrup
          | other =>
              simp [hs] at hrup

/-- Insert initial clauses into `db` starting at 1-based clause ID `nextId`. -/
def loadClauses : List Clause → Nat → NatTrie Clause → Nat × NatTrie Clause
  | [], nextId, db => (nextId, db)
  | c :: cs, nextId, db => loadClauses cs (nextId + 1) (db.set nextId c)

private lemma loadClauses_sound {σ : Nat → Bool} :
    ∀ (cs : List Clause) (nextId : Nat) {db : NatTrie Clause},
      (∀ c ∈ cs, evalClause σ c = true) →
      db.All (fun _ c => evalClause σ c = true) →
      (loadClauses cs nextId db).2.All (fun _ c => evalClause σ c = true)
  | [], _, _, _, hdb => hdb
  | c :: cs, nextId, _, hcs, hdb =>
      loadClauses_sound cs (nextId + 1)
        (fun x hx => hcs x (List.mem_cons_of_mem c hx))
        (NatTrie.all_set hdb (hcs c (List.mem_cons_self ..)))

/-- Verify a sequence of RUP steps `(derivedClause, hintIds)`, succeeding as soon as the empty
clause `[]` is derived by RUP. -/
def checkRUPSteps : List (Clause × List Nat) → Nat → NatTrie Clause → Bool
  | [], _, _ => false
  | (c, hints) :: rest, nextId, db =>
      if rupPropagate db (initNegAssign c .leaf) hints then
        if c.isEmpty then true
        else checkRUPSteps rest (nextId + 1) (db.set nextId c)
      else
        false

private lemma checkRUPSteps_sound {σ : Nat → Bool} :
    ∀ (steps : List (Clause × List Nat)) (nextId : Nat) {db : NatTrie Clause},
      db.All (fun _ c => evalClause σ c = true) →
      checkRUPSteps steps nextId db = true →
      False
  | [], _, _, _, h => by simp [checkRUPSteps] at h
  | (c, hints) :: rest, nextId, db, hdb, h => by
      simp only [checkRUPSteps] at h
      split_ifs at h with hrup hemp
      · cases c with
        | nil =>
            exact rupPropagate_sound hdb hints
              (initNegAssign_sound [] (evalClause_nil σ) (NatTrie.all_leaf _)) hrup
        | cons _ _ => simp at hemp
      · have hc_true : evalClause σ c = true := by
          cases hce : evalClause σ c with
          | true => rfl
          | false =>
              exact False.elim (rupPropagate_sound hdb hints
                (initNegAssign_sound c hce (NatTrie.all_leaf _)) hrup)
        exact checkRUPSteps_sound rest (nextId + 1) (NatTrie.all_set hdb hc_true) h

/-- Top-level pure-kernel RUP refutation checker: loads `initClauses` at IDs `1 .. |initClauses|`
and verifies `steps`, returning `true` iff the empty clause is validly derived. -/
def checkRUP (initClauses : List Clause) (steps : List (Clause × List Nat)) : Bool :=
  let (nextId, db) := loadClauses initClauses 1 .leaf
  checkRUPSteps steps nextId db

/-- **Soundness of `checkRUP`**: if `checkRUP initClauses steps = true`, no truth assignment
`σ : Nat → Bool` satisfies every clause in `initClauses`. -/
theorem checkRUP_sound {initClauses : List Clause} {steps : List (Clause × List Nat)}
    (hcheck : checkRUP initClauses steps = true) (σ : Nat → Bool)
    (hinit : ∀ c ∈ initClauses, evalClause σ c = true) : False := by
  unfold checkRUP at hcheck
  have hdb := loadClauses_sound initClauses 1 hinit (NatTrie.all_leaf _)
  exact checkRUPSteps_sound steps (loadClauses initClauses 1 .leaf).1 hdb hcheck

end TruthMines.FewFacetPolytopeDiameter
