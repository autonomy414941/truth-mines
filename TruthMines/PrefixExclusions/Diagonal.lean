import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Basic

/-!
# Prefix exclusions and the quantifier over definitions

Jan Krajíček, *A proof complexity conjecture and the Incompleteness theorem*,
JSL 90 (2025), 1206–1210, Problem 2.4, DOI 10.1017/jsl.2023.69.

The theory is presented by its enumeration of pairs (formula, excluded prefix).
A single language works against every definition in that presentation.
The membership test uses a blank computation and a finite-state
scan. It has only linearly many candidate stopping times.
-/

set_option autoImplicit false

namespace TruthMines.PrefixExclusions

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
  | t+1 =>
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
  | t+1, q, x, p, w =>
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


/-- Reported exclusions trigger their formula's whole cylinder, starting at
the time of the report. The opposite initial bit makes the language infinite. -/
def diagonal (E : Printer) : Language :=
  { x | x.head? = some true ∨ ∃ t ≤ x.length, ∃ p w,
    E.PrintsAt t p w ∧ cone p <+: x ∧ cone p <+: w }

theorem diagonal_inhabited (E : Printer) (x : Word) :
    true :: x ∈ diagonal E := Or.inl rfl

theorem diagonal_append (E : Printer) {x : Word} (h : x ∈ diagonal E) (y : Word) :
    x ++ y ∈ diagonal E := by
  rcases h with hx | ⟨t, ht, p, w, hp, hx, hw⟩
  · left
    cases x with
    | nil => simp at hx
    | cons b xs => exact hx
  · right
    exact ⟨t, by rw [List.length_append]; omega, p, w, hp, hx.trans (List.prefix_append x y), hw⟩

/-- Inside a reported cone every sufficiently long word is accepted. -/
theorem activated {E : Printer} {p w : Word} (hp : E.Prints p w)
    (hw : cone p <+: w) :
    ∃ n : ℕ, ∀ x : Word, n ≤ x.length → cone p <+: x → x ∈ diagonal E := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨t, fun _ hn hx => Or.inr ⟨t, hn, p, w, ht, hx, hw⟩⟩


/-- Every printer on a prefix-free syntax has one language that is a
counterexample to the proposed completeness of true prefix exclusions. -/
def NegativeAnswer : Prop :=
  ∀ T : Presentation, ∃ L : Language, Counterexample T L

/-- No report for a definition can concern any extension of its own cone. -/
theorem no_report (T : Presentation) (p : Word)
    (h : SameExclusions (T.meaning p) (diagonal T.enum))
    {w : Word} (hw : cone p <+: w) : ¬ T.enum.Prints p w := by
  intro hp
  obtain ⟨k, hk⟩ := (h w).mp (T.sound p w hp)
  obtain ⟨n, hn⟩ := activated hp hw
  let x := w ++ List.replicate (n + k) true
  have hl : x.length = w.length + (n + k) := by simp [x]
  have hx : w <+: x := List.prefix_append _ _
  exact hk x (by omega) hx (hn x (by omega) (hw.trans hx))

/-- Prefix freeness keeps all other reports out of this cone. -/
theorem empty_cone (T : Presentation) {p : Word} (hp : p ∈ T.syntaxSet)
    (h : SameExclusions (T.meaning p) (diagonal T.enum))
    {x : Word} (hx : cone p <+: x) : x ∉ diagonal T.enum := by
  rintro (htrue | ⟨t, _, q, w, ht, hq, hw⟩)
  · obtain ⟨tail, rfl⟩ := hx
    simp [cone] at htrue
  · have hv := T.valid q w ⟨t, ht⟩
    have he : p = q := by
      rcases List.prefix_or_prefix_of_prefix hx hq with a | a
      · exact T.prefixFree p hp q hv ((List.prefix_cons_inj false).mp a)
      · exact (T.prefixFree q hv p hp ((List.prefix_cons_inj false).mp a)).symm
    subst q
    exact no_report T p h hw ⟨t, ht⟩

theorem diagonal_counterexample (T : Presentation)
    (hr : ∃ R, Recognizes T.enum R (diagonal T.enum)) :
    Counterexample T (diagonal T.enum) := by
  refine ⟨hr, diagonal_inhabited T.enum, fun _ _ hx => diagonal_append T.enum hx _,
    fun p hp h v => ?_⟩
  have hv := List.prefix_append (cone p) v
  refine ⟨(h _).mpr ⟨0, fun x _ hx => ?_⟩, no_report T p h hv⟩
  exact empty_cone T hp h (hv.trans hx)


/- The five states are silent start, reporting start, comparison, yes, no.
On the first tick a report checks the two initial zeroes, leaving the code
in place. The comparison then consumes three bits at a time. -/

private def tick5 (q : Fin 5) (x p w : Option Bool) :
    Fin 5 × Bool × Bool × Bool :=
  if q = 2 then
    match p with
    | none => (3, false, false, false)
    | some b =>
      if x = some b ∧ w = some b then (2, true, true, true)
      else (4, false, false, false)
  else if q = 3 ∨ q = 4 then (q, false, false, false)
  else if x = some true then (3, false, false, false)
  else if q = 1 ∧ x = some false ∧ w = some false then (2, true, false, true)
  else (4, false, false, false)

def reader : Reader where
  states := 5
  start b := if b then 1 else 0
  tick := tick5
  accept q := decide (q = 3)

private theorem yes (n : ℕ) (x p w : Word) : reader.run n ⟨3, by decide⟩ x p w = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem no (n : ℕ) (x p w : Word) : reader.run n ⟨4, by decide⟩ x p w = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem compare_bits (n : ℕ) (x p w : Word) (hn : x.length < n) :
    reader.run n ⟨2, by decide⟩ x p w = true ↔ p <+: x ∧ p <+: w := by
  induction n generalizing x p w with
  | zero => omega
  | succ n ih =>
    cases p with
    | nil =>
      change reader.run n ⟨3, by decide⟩ x [] w = true ↔ _
      simp [yes]
    | cons b p =>
      cases x with
      | nil =>
        change reader.run n ⟨4, by decide⟩ [] (b :: p) w = true ↔ _
        simp [no]
      | cons a x =>
        cases w with
        | nil =>
          cases a <;> cases b <;>
            change reader.run n ⟨4, by decide⟩ _ _ [] = true ↔ _ <;> simp [no]
        | cons c w =>
          have hx : x.length < n := by simpa using hn
          have hs := ih x p w hx
          cases a <;> cases b <;> cases c <;>
            first
            | change reader.run n ⟨2, by decide⟩ x p w = true ↔ _
              simpa [List.cons_prefix_cons] using hs
            | change reader.run n ⟨4, by decide⟩ _ _ _ = true ↔ _
              simp [no, List.cons_prefix_cons]


/-- The reader accepts a fallback input or a simultaneous prefix match. -/
theorem reader_correct (x p w : Word) (b : Bool) :
    reader.run (x.length + 2) (reader.start b) x p w = true ↔
      x.head? = some true ∨ (b = true ∧ cone p <+: x ∧ cone p <+: w) := by
  cases x with
  | nil =>
    cases b <;> change reader.run 1 ⟨4, by decide⟩ [] p w = true ↔ _ <;> simp [no, cone]
  | cons a x =>
    cases a with
    | true =>
      cases b <;> change reader.run (x.length + 2) ⟨3, by decide⟩ (true :: x) p w =
        true ↔ _ <;> simp [yes]
    | false =>
      cases b with
      | false =>
        change reader.run (x.length + 2) ⟨4, by decide⟩ (false :: x) p w = true ↔ _
        simp [no]
      | true =>
        cases w with
        | nil =>
          change reader.run (x.length + 2) ⟨4, by decide⟩ (false :: x) p [] = true ↔ _
          simp [no, cone]
        | cons c w =>
          cases c with
          | true =>
            change reader.run (x.length + 2) ⟨4, by decide⟩ (false :: x) p
              (true :: w) = true ↔ _
            simp [no, cone, List.cons_prefix_cons]
          | false =>
            change reader.run (x.length + 2) ⟨2, by decide⟩ x p w = true ↔ _
            rw [compare_bits _ _ _ _ (by omega)]
            simp [cone, List.cons_prefix_cons]

/-- The t-index in Recognizes is the time of the report. Time zero also
works for the initial-1 cylinder, independently of the printer's state. -/
theorem recognizes_diagonal (E : Printer) : Recognizes E reader (diagonal E) := by
  intro x
  constructor
  · rintro (h | ⟨t, ht, p, w, ⟨hr, rfl, rfl⟩, hx, hw⟩)
    · exact ⟨0, Nat.zero_le _, (reader_correct _ _ _ _).mpr (.inl h)⟩
    · exact ⟨t, ht, (reader_correct _ _ _ _).mpr (.inr ⟨hr, hx, hw⟩)⟩
  · rintro ⟨t, ht, h⟩
    rcases (reader_correct _ _ _ _).mp h with hx | ⟨hr, hx, hw⟩
    · exact .inl hx
    · exact .inr ⟨t, ht, _, _, ⟨hr, rfl, rfl⟩, hx, hw⟩

/-- The same witness works for every definition, and for every extension
of the reserved prefix of length one more than the definition. -/
theorem negative_answer : NegativeAnswer :=
  fun T => ⟨diagonal T.enum, diagonal_counterexample T ⟨reader, recognizes_diagonal T.enum⟩⟩


/-- Even restricting the test languages to the concrete two-phase machines
and allowing a separate prefix length *chosen with each definition* cannot
make the proposed property hold. The case with fixed offset one is Problem
2.4 under the convention of Theorem 2.2. -/
def CoversInfiniteLanguages (T : Presentation) : Prop :=
  ∀ L : Language, (∃ E R, Recognizes E R L) →
    (∀ n : ℕ, ∃ x : Word, n ≤ x.length ∧ x ∈ L) →
    ∃ p ∈ T.syntaxSet, T.meaning p = L ∧ ∃ k : ℕ, p.length < k ∧
      ∀ w : Word, w.length = k → Excluded (T.meaning p) w → T.enum.Prints p w

/-- Krajíček's Problem 2.4 has a negative answer already on the indicated
subclass of infinite deterministic polynomial-time languages. -/
theorem problem_2_4 : ¬ ∃ T : Presentation, CoversInfiniteLanguages T := by
  rintro ⟨T, hT⟩
  obtain ⟨L, ⟨R, hr⟩, h1, _, hmiss⟩ := negative_answer T
  have hinf : ∀ n : ℕ, ∃ x : Word, n ≤ x.length ∧ x ∈ L := by
    intro n
    exact ⟨true :: List.replicate n false, by simp, h1 _⟩
  obtain ⟨p, hp, he, k, hk, hc⟩ := hT L ⟨T.enum, R, hr⟩ hinf
  let v := List.replicate (k - (p.length + 1)) false
  have hv : (cone p ++ v).length = k := by
    simp only [cone, v, List.length_append, List.length_cons, List.length_replicate]
    omega
  obtain ⟨hexc, hn⟩ := hmiss p hp (by rw [he]; exact fun _ => Iff.rfl) v
  exact hn (hc _ hv hexc)


end TruthMines.PrefixExclusions
