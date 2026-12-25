module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.Set.Basic

/-!
# Definitions and Claims for Krajíček's Prefix-Exclusion Question (Problem 2.4)

Jan Krajíček, *A proof complexity conjecture and the Incompleteness theorem*,
JSL 90 (2025), 1206–1210, Problem 2.4, DOI 10.1017/jsl.2023.69.
-/

@[expose] public section

namespace TruthMines.Results.PrefixExclusions

abbrev Word := List Bool
abbrev Language := Set Word

/-- A single binary stack update. The transition table sees only the top. -/
inductive Edit where
  | stay
  | pop
  | push (bit : Bool)

def Edit.apply : Edit → Word → Word
  | .stay, x => x
  | .pop, x => x.tail
  | .push b, x => b :: x

/-- The first two stacks are the two output registers. -/
structure Registers (k : ℕ) (A : Type) where
  code : A
  tag : A
  aux : Fin k → A

variable {k : ℕ}

def Registers.read (s : Registers k Word) : Registers k (Option Bool) :=
  ⟨s.code.head?, s.tag.head?, fun i => (s.aux i).head?⟩

def Registers.step (s : Registers k Word) (d : Registers k Edit) : Registers k Word :=
  ⟨d.code.apply s.code, d.tag.apply s.tag, fun i => (d.aux i).apply (s.aux i)⟩

/-- Deterministic enumerator with finite control, finitely many binary stacks
and two designated output stacks. At a reporting state the contents of those
two stacks are a pair in the enumeration. The machine starts with empty stacks. -/
structure Printer where
  numAux : ℕ
  states : ℕ
  start : Fin states
  tick : Fin states → Registers numAux (Option Bool) → Fin states × Registers numAux Edit
  report : Fin states → Bool

def Printer.run (E : Printer) : ℕ → Fin E.states × Registers E.numAux Word
  | 0 => (E.start, ⟨[], [], fun _ => []⟩)
  | t + 1 =>
    let s := E.run t
    let a := E.tick s.1 s.2.read
    (a.1, s.2.step a.2)

/-- At most one pair is reported at each time. Repetitions are allowed. -/
def Printer.PrintsAt (E : Printer) (t : ℕ) (p w : Word) : Prop :=
  E.report (E.run t).1 = true ∧ (E.run t).2.code = p ∧ (E.run t).2.tag = w

def Printer.Prints (E : Printer) (p w : Word) : Prop :=
  ∃ t, E.PrintsAt t p w

/-- Finite control reads the top of the input and of the two output stacks.
Each read either consumes the current top or leaves that stack unchanged. -/
structure Reader where
  states : ℕ
  start : Bool → Fin states
  tick : Fin states → Option Bool → Option Bool → Option Bool →
    Fin states × Bool × Bool × Bool
  accept : Fin states → Bool

def consume (b : Bool) (s : Word) : Word := if b then s.tail else s

def Reader.run (R : Reader) : ℕ → Fin R.states → Word → Word → Word → Bool
  | 0, q, _, _, _ => R.accept q
  | t + 1, q, x, p, w =>
    let (r, a, b, c) := R.tick q x.head? p.head? w.head?
    R.run t r (consume a x) (consume b p) (consume c w)

/-- Choose one of the n+1 initial run lengths of the blank machine. Then
start a reader on the input and the two output stacks for exactly n+2 ticks.
The only information passed to the reader's initial control is the report bit. -/
def Recognizes (E : Printer) (R : Reader) (L : Language) : Prop :=
  ∀ x, x ∈ L ↔ ∃ t ≤ x.length,
    R.run (x.length + 2) (R.start (E.report (E.run t).1))
      x (E.run t).2.code (E.run t).2.tag = true

/-- The sentence of equation (1) at prefix w, in its standard semantics.
A length cutoff is equivalent to a finite initial segment of the natural numbers. -/
def Excluded (A : Language) (w : Word) : Prop :=
  ∃ n : ℕ, ∀ x : Word, n ≤ x.length → w <+: x → x ∉ A

/-- Any effective presentation of the relevant part of a sound theory.
The actual formulas can denote arbitrary languages. Only the two properties
of the enumeration used below are required. -/
structure Presentation where
  enum : Printer
  syntaxSet : Set Word
  meaning : Word → Language
  prefixFree : ∀ p ∈ syntaxSet, ∀ q ∈ syntaxSet, p <+: q → p = q
  valid : ∀ p w, enum.Prints p w → p ∈ syntaxSet
  sound : ∀ p w, enum.Prints p w → Excluded (meaning p) w

/-- The reserved cylinder for formula p has one extra bit. -/
def cone (p : Word) : Word := false :: p

/-- Agreement on whether a cylinder contains arbitrarily long members.
Equality of languages implies this, as does agreement off a finite set. -/
def SameExclusions (A B : Language) : Prop :=
  ∀ w, Excluded A w ↔ Excluded B w

/-- A problem-specific statement using the stronger, explicit time bound.
The length convention in Theorem 2.2 is the case of an empty extension. -/
def Counterexample (T : Presentation) (L : Language) : Prop :=
  (∃ R : Reader, Recognizes T.enum R L) ∧
  (∀ x : Word, true :: x ∈ L) ∧
  (∀ x y : Word, x ∈ L → x ++ y ∈ L) ∧
  ∀ p ∈ T.syntaxSet, SameExclusions (T.meaning p) L →
    ∀ v : Word, Excluded (T.meaning p) (cone p ++ v) ∧
      ¬ T.enum.Prints p (cone p ++ v)

/-- Every printer on a prefix-free syntax has one language that is a
counterexample to the proposed completeness of true prefix exclusions. -/
def NegativeAnswer : Prop :=
  ∀ T : Presentation, ∃ L : Language, Counterexample T L

/-- Even restricting the test languages to the concrete two-phase machines
and allowing a separate prefix length *chosen with each definition* cannot
make the proposed property hold. The case with fixed offset one is Problem
2.4 under the convention of Theorem 2.2. -/
def CoversInfiniteLanguages (T : Presentation) : Prop :=
  ∀ L : Language, (∃ E R, Recognizes E R L) →
    (∀ n : ℕ, ∃ x : Word, n ≤ x.length ∧ x ∈ L) →
    ∃ p ∈ T.syntaxSet, T.meaning p = L ∧ ∃ k : ℕ, p.length < k ∧
      ∀ w : Word, w.length = k → Excluded (T.meaning p) w → T.enum.Prints p w

/-- The same witness works for every definition, and for every extension
of the reserved prefix of length one more than the definition. -/
def Claim.negative_answer : Prop :=
  NegativeAnswer

/-- Krajíček's Problem 2.4 has a negative answer already on the indicated
subclass of infinite deterministic polynomial-time languages. -/
def Claim.problem_2_4 : Prop :=
  ¬ ∃ T : Presentation, CoversInfiniteLanguages T

end TruthMines.Results.PrefixExclusions
