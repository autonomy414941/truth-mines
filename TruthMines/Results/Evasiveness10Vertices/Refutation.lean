module

@[expose] public section

/-!
# Finite systems of conditions on 0/1 values and their refutations

A system is a list of conditions on a function `x : Nat → Int` that takes the values 0 and 1.
`check S σ t` tests a refutation tree `t` against the system `S` and the partial assignment
`σ`. If the test succeeds, no solution of `S` agrees with `σ` (`no_solution_of_check`), and
`values_of_checkAll` reads forced values from trees that refute the other values.
-/

namespace TruthMines.Results.Evasiveness10Vertices

/-- `wsum x [(k₁, c₁), …, (kₙ, cₙ)]` is `k₁ * x c₁ + … + kₙ * x cₙ`. -/
def wsum (x : Nat → Int) : List (Int × Nat) → Int
  | [] => 0
  | (k, c) :: rest => k * x c + wsum x rest

/-- A condition on `x`. -/
inductive Cond where
  /-- `x a ≤ x b` -/
  | le (a b : Nat)
  /-- `wsum x terms = k` -/
  | eq (k : Int) (terms : List (Int × Nat))
  /-- `wsum x terms - k` is divisible by `q` -/
  | mod (q : Nat) (k : Int) (terms : List (Int × Nat))
  deriving DecidableEq

/-- What a condition says about `x`. -/
def Cond.Holds (x : Nat → Int) : Cond → Prop
  | .le a b => x a ≤ x b
  | .eq k terms => wsum x terms = k
  | .mod q k terms => (wsum x terms - k) % (q : Int) = 0

/-- `x` takes only the values 0 and 1 and satisfies every condition of `S`. -/
def Sat (S : List Cond) (x : Nat → Int) : Prop :=
  (∀ c, x c = 0 ∨ x c = 1) ∧ ∀ cond, cond ∈ S → cond.Holds x

/-- The number 1 for `true` and 0 for `false`. -/
def bit : Bool → Int
  | true => 1
  | false => 0

/-- A partial assignment: the variables with the value 1 and the variables with the value
0, each set as a number whose bit `c` says whether variable `c` is in it. -/
structure Partial where
  ones : Nat
  zeros : Nat

/-- The assignment without values. -/
def Partial.empty : Partial := ⟨0, 0⟩

/-- Adds the value `b` of the variable `c`. -/
def Partial.set (σ : Partial) (c : Nat) : Bool → Partial
  | true => ⟨σ.ones ||| 2 ^ c, σ.zeros⟩
  | false => ⟨σ.ones, σ.zeros ||| 2 ^ c⟩

/-- `x` has the values that `σ` prescribes. -/
def Agrees (σ : Partial) (x : Nat → Int) : Prop :=
  (∀ c, σ.ones.testBit c = true → x c = 1) ∧ (∀ c, σ.zeros.testBit c = true → x c = 0)

theorem agrees_empty (x : Nat → Int) : Agrees Partial.empty x := by
  constructor <;> intro c h <;> simp [Partial.empty] at h

theorem testBit_or_two_pow {m c d : Nat} (h : (m ||| 2 ^ c).testBit d = true) :
    m.testBit d = true ∨ c = d := by
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h

theorem agrees_set {σ : Partial} {x : Nat → Int} {c : Nat} {b : Bool} (h : Agrees σ x)
    (hc : x c = bit b) : Agrees (σ.set c b) x := by
  cases b with
  | true =>
    refine ⟨fun d hd => ?_, h.2⟩
    rcases testBit_or_two_pow hd with h1 | h1
    · exact h.1 d h1
    · rw [← h1]
      exact hc
  | false =>
    refine ⟨h.1, fun d hd => ?_⟩
    rcases testBit_or_two_pow hd with h1 | h1
    · exact h.2 d h1
    · rw [← h1]
      exact hc

/-- A lower bound for `wsum x l` when `x` agrees with `σ`. -/
def lo (σ : Partial) : List (Int × Nat) → Int
  | [] => 0
  | (k, c) :: rest =>
    (if σ.ones.testBit c = true then k else if σ.zeros.testBit c = true then 0
      else if k < 0 then k else 0) + lo σ rest

/-- An upper bound for `wsum x l` when `x` agrees with `σ`. -/
def hi (σ : Partial) : List (Int × Nat) → Int
  | [] => 0
  | (k, c) :: rest =>
    (if σ.ones.testBit c = true then k else if σ.zeros.testBit c = true then 0
      else if k < 0 then 0 else k) + hi σ rest

theorem lo_le_wsum_le_hi {σ : Partial} {x : Nat → Int} (hx : ∀ c, x c = 0 ∨ x c = 1)
    (hσ : Agrees σ x) : ∀ l : List (Int × Nat), lo σ l ≤ wsum x l ∧ wsum x l ≤ hi σ l
  | [] => by simp [lo, hi, wsum]
  | (k, c) :: rest => by
    have ih := lo_le_wsum_le_hi hx hσ rest
    simp only [lo, hi, wsum]
    split
    · next h1 =>
      rw [hσ.1 c h1, Int.mul_one]
      omega
    · split
      · next h0 =>
        rw [hσ.2 c h0, Int.mul_zero]
        omega
      · rcases hx c with h | h <;> rw [h] <;> simp only [Int.mul_zero, Int.mul_one] <;>
          constructor <;> split <;> omega

/-- A test that shows that no `x` that agrees with `σ` satisfies the condition. -/
def violated (σ : Partial) : Cond → Bool
  | .le a b => σ.ones.testBit a && σ.zeros.testBit b
  | .eq k terms => decide (k < lo σ terms) || decide (hi σ terms < k)
  | .mod q k terms =>
    decide (lo σ terms = hi σ terms) && decide ((lo σ terms - k) % (q : Int) ≠ 0)

theorem not_holds_of_violated {σ : Partial} {x : Nat → Int} (hx : ∀ c, x c = 0 ∨ x c = 1)
    (hσ : Agrees σ x) : ∀ cond : Cond, violated σ cond = true → ¬ cond.Holds x
  | .le a b, hv, hh => by
    simp only [violated, Bool.and_eq_true] at hv
    have ha := hσ.1 a hv.1
    have hb := hσ.2 b hv.2
    simp only [Cond.Holds] at hh
    omega
  | .eq k terms, hv, hh => by
    simp only [violated, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hp := lo_le_wsum_le_hi hx hσ terms
    simp only [Cond.Holds] at hh
    omega
  | .mod q k terms, hv, hh => by
    simp only [violated, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hp := lo_le_wsum_le_hi hx hσ terms
    simp only [Cond.Holds] at hh
    have e : wsum x terms = lo σ terms := by omega
    rw [e] at hh
    exact hv.2 hh

/-- A refutation tree.

* `leaf i`: condition number `i` is violated.
* `chain steps t`: every step `(c, b, i)` says that condition number `i` is violated when
  `x c` is not `b`; so `x c = b` is added, and `t` refutes what results after all steps.
* `node c t₁ t₀`: `t₁` refutes the case `x c = 1` and `t₀` the case `x c = 0`. -/
inductive Tree where
  | leaf (i : Nat)
  | chain (steps : List (Nat × Bool × Nat)) (t : Tree)
  | node (c : Nat) (t₁ t₀ : Tree)

/-- Runs the steps of a chain; `none` when a step fails. -/
def runSteps (S : List Cond) : Partial → List (Nat × Bool × Nat) → Option Partial
  | σ, [] => some σ
  | σ, (c, b, i) :: rest =>
    match S[i]? with
    | some cond => if violated (σ.set c (!b)) cond then runSteps S (σ.set c b) rest else none
    | none => none

/-- Tests a refutation tree. -/
def check (S : List Cond) : Partial → Tree → Bool
  | σ, .leaf i =>
    match S[i]? with
    | some cond => violated σ cond
    | none => false
  | σ, .chain steps t =>
    match runSteps S σ steps with
    | some τ => check S τ t
    | none => false
  | σ, .node c t₁ t₀ => check S (σ.set c true) t₁ && check S (σ.set c false) t₀

theorem bit_not_or (b : Bool) {v : Int} (h : v = 0 ∨ v = 1) : v = bit (!b) ∨ v = bit b := by
  cases b <;> rcases h with h | h <;> simp [bit, h]

theorem agrees_of_runSteps {S : List Cond} {x : Nat → Int} (h : Sat S x) :
    ∀ (steps : List (Nat × Bool × Nat)) (σ τ : Partial), runSteps S σ steps = some τ →
      Agrees σ x → Agrees τ x
  | [], σ, τ, hr, hσ => by
    simp only [runSteps, Option.some.injEq] at hr
    rw [← hr]
    exact hσ
  | (c, b, i) :: rest, σ, τ, hr, hσ => by
    simp only [runSteps] at hr
    cases hi : S[i]? with
    | none => simp [hi] at hr
    | some cond =>
      simp only [hi] at hr
      split at hr
      · next hv =>
        have hc : x c = bit b := by
          rcases bit_not_or b (h.1 c) with h0 | h1
          · exact absurd (h.2 cond (List.mem_of_getElem? hi))
              (not_holds_of_violated h.1 (agrees_set hσ h0) cond hv)
          · exact h1
        exact agrees_of_runSteps h rest (σ.set c b) τ hr (agrees_set hσ hc)
      · simp at hr

/-- If the test succeeds, no solution of the system agrees with the partial assignment. -/
theorem no_solution_of_check {S : List Cond} {x : Nat → Int} (h : Sat S x) :
    ∀ (t : Tree) (σ : Partial), check S σ t = true → ¬ Agrees σ x
  | .leaf i, σ, hc, hσ => by
    simp only [check] at hc
    cases hi : S[i]? with
    | none => simp [hi] at hc
    | some cond =>
      simp only [hi] at hc
      exact not_holds_of_violated h.1 hσ cond hc (h.2 cond (List.mem_of_getElem? hi))
  | .chain steps t, σ, hc, hσ => by
    simp only [check] at hc
    cases hr : runSteps S σ steps with
    | none => simp [hr] at hc
    | some τ =>
      simp only [hr] at hc
      exact no_solution_of_check h t τ hc (agrees_of_runSteps h steps σ τ hr hσ)
  | .node c t₁ t₀, σ, hc, hσ => by
    simp only [check, Bool.and_eq_true] at hc
    rcases h.1 c with h0 | h1
    · exact no_solution_of_check h t₀ (σ.set c false) hc.2 (agrees_set hσ h0)
    · exact no_solution_of_check h t₁ (σ.set c true) hc.1 (agrees_set hσ h1)

/-- Tests a list of entries `(c, b, t)` one after the other: the tree `t` refutes the value
of `x c` other than `b` under `σ`, and then `x c = b` joins `σ` for the entries that
follow. -/
def checkSeq (S : List Cond) : Partial → List (Nat × Bool × Tree) → Bool
  | _, [] => true
  | σ, (c, b, t) :: rest => check S (σ.set c (!b)) t && checkSeq S (σ.set c b) rest

theorem values_of_checkSeq {S : List Cond} {x : Nat → Int} (h : Sat S x) :
    ∀ (entries : List (Nat × Bool × Tree)) (σ : Partial), Agrees σ x →
      checkSeq S σ entries = true → ∀ e, e ∈ entries → x e.1 = bit e.2.1
  | [], _, _, _, e, he => by cases he
  | (c, b, t) :: rest, σ, hσ, hc, e, he => by
    simp only [checkSeq, Bool.and_eq_true] at hc
    have hv : x c = bit b := by
      rcases bit_not_or b (h.1 c) with h0 | h1
      · exact absurd (agrees_set hσ h0) (no_solution_of_check h t _ hc.1)
      · exact h1
    rcases List.mem_cons.mp he with he' | he'
    · rw [he']
      exact hv
    · exact values_of_checkSeq h rest (σ.set c b) (agrees_set hσ hv) hc.2 e he'

/-- Tests a list of entries, starting without values. -/
def checkAll (S : List Cond) (entries : List (Nat × Bool × Tree)) : Bool :=
  checkSeq S Partial.empty entries

/-- If the test succeeds, every solution has the listed values. -/
theorem values_of_checkAll {S : List Cond} {x : Nat → Int} (h : Sat S x)
    {entries : List (Nat × Bool × Tree)} (hc : checkAll S entries = true) :
    ∀ e, e ∈ entries → x e.1 = bit e.2.1 :=
  values_of_checkSeq h entries Partial.empty (agrees_empty x) hc

/-- A test of a condition on given values. -/
def Cond.test (x : Nat → Int) : Cond → Bool
  | .le a b => decide (x a ≤ x b)
  | .eq k terms => decide (wsum x terms = k)
  | .mod q k terms => decide ((wsum x terms - k) % (q : Int) = 0)

theorem Cond.holds_of_test {x : Nat → Int} : ∀ cond : Cond, cond.test x = true → cond.Holds x
  | .le a b, h => (of_decide_eq_true h : x a ≤ x b)
  | .eq k terms, h => (of_decide_eq_true h : wsum x terms = k)
  | .mod q k terms, h => (of_decide_eq_true h : (wsum x terms - k) % (q : Int) = 0)

/-- The 0/1 values of a list: `valuesOf l c` is 1 when entry `c` of `l` is `true`. -/
def valuesOf (l : List Bool) (c : Nat) : Int := bit (l.getD c false)

/-- A list of values that passes the test of every condition is a solution. -/
theorem sat_of_test {S : List Cond} {l : List Bool}
    (h : S.all (fun cond => cond.test (valuesOf l)) = true) : Sat S (valuesOf l) := by
  refine ⟨fun c => ?_, fun cond hc => Cond.holds_of_test cond (List.all_eq_true.mp h cond hc)⟩
  unfold valuesOf
  cases l.getD c false <;> simp [bit]

end TruthMines.Results.Evasiveness10Vertices
