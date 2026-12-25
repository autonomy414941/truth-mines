module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Statements for Exponential Obstruction to Paired-Tree Component Cancellation

Declares matching models (`Model`, `Model.WordDecay`), finite populations and matchings
(`Valid`, `Matching`, `Population`, `Population.Enough`, `Population.exceptional`),
and the exponential cancellation obstruction (`Claim.rare_cancellation`).
-/

@[expose] public noncomputable section

open scoped Classical
open Finset

namespace TruthMines.Results.PairedTrees

/-- A generator with one of its two orientations. -/
abbrev Letter (T : Type) := Bool × T

/-- Reversal leaves the port index set unchanged. -/
abbrev rev {T : Type} (s : Letter T) : Letter T := (!s.1, s.2)

structure Model {T : Type} (A : Type) (P : T → Type) [Fintype A] where
  sees : A → (s : Letter T) → P s.2 → Prop
  thin (x : A) (s : Letter T) (i j : P s.2) : sees x s i → sees x s j → i = j
  mass : A → ℝ
  pos (x : A) : 0 < mass x
  total : ∑ x, mass x ^ 2 = 1
  width : (t : T) → P t → ℝ
  wide (t : T) (i : P t) : 0 < width t i
  balance (s : Letter T) (i : P s.2) :
    (∑ x, if sees x s i then mass x ^ 2 else 0) = width s.2 i ^ 2

namespace Model

variable {T A : Type} {P : T → Type} [Fintype A]

/-- Normalized port indicator. -/
def entry (a : Model A P) (s : Letter T) (x : A) (i : P s.2) : ℝ :=
  if a.sees x s i then a.mass x / a.width s.2 i else 0

/-- Cross `s` and continue via `u`, in normalized port coordinates. -/
def advance [∀ t, Fintype (P t)] (a : Model A P) (s u : Letter T)
    (r : P s.2 → ℝ) (k : P u.2) : ℝ :=
  ∑ x, ∑ i, r i * a.entry (rev s) x i * a.entry u x k

/-- Sum of squared word probabilities, starting with letter `s` and
the specified initial distribution on its ports. -/
def collision [Fintype T] [∀ t, Fintype (P t)] (a : Model A P) :
    ℕ → (s : Letter T) → (P s.2 → ℝ) → ℝ
  | 0, s, r => (∑ i, r i * a.width s.2 i) ^ 2
  | n + 1, s, r => ∑ u ∈ univ.erase (rev s), collision a n u (a.advance s u r)

/-- Finite total collision mass, letter by letter. -/
def WordDecay [Fintype T] [∀ t, Fintype (P t)] (a : Model A P) : Prop :=
  ∀ s : Letter T, Summable (fun n => a.collision n s (a.width s.2))

end Model

structure Valid {T A X : Type} {P : T → Type} [Fintype A]
    (a : Model A P) (τ : X → A) (m : X → Letter T → X) : Prop where
  back (x : X) (s : Letter T) (i : P s.2) : a.sees (τ x) s i →
    m (m x s) (rev s) = x
  meets (x : X) (s : Letter T) (i : P s.2) : a.sees (τ x) s i →
    a.sees (τ (m x s)) (rev s) i
  absent (x : X) (s : Letter T) : (∀ i, ¬ a.sees (τ x) s i) → m x s = x

abbrev Matching {T A X : Type} {P : T → Type} [Fintype A] (a : Model A P) (τ : X → A) :=
  {m : X → Letter T → X // Valid a τ m}

/-- Vertex types on the two finite populations. -/
structure Population {T A B : Type} {P S : T → Type} [Fintype A] [Fintype B]
    (a : Model A P) (b : Model B S) (X Y : Type) where
  left : X → A
  right : Y → B

namespace Population

variable {T A B X Y : Type} {P S : T → Type} [Fintype A] [Fintype B]
  {a : Model A P} {b : Model B S}

abbrev Config (d : Population a b X Y) := Matching a d.left × Matching b d.right

def carries (d : Population a b X Y) (x : X × Y) (s : Letter T)
    (i : P s.2) (j : S s.2) : Prop :=
  a.sees (d.left x.1) s i ∧ b.sees (d.right x.2) s j

def live (d : Population a b X Y) (x : X × Y) (s : Letter T) : Prop :=
  ∃ i j, d.carries x s i j

/-- An inactive query is deterministic and reveals nothing. -/
def query (d : Population a b X Y) (ω : d.Config) (q : (X × Y) × Letter T) : X × Y :=
  if d.live q.1 q.2 then (ω.1.val q.1.1 q.2, ω.2.val q.1.2 q.2) else q.1

/-- A reserve of `2 * L + 1` copies of every type beyond a fixed
positive proportion is sufficient for histories of length at most L. -/
def Stock {M N : Type} [Fintype M] (τ : M → N) (ρ : ℝ) (L : ℕ) : Prop :=
  ∀ c, ρ * Fintype.card M + (2 * (L : ℝ) + 1) ≤
    ((univ.filter fun x => τ x = c).card : ℝ)

def Enough [Fintype X] [Fintype Y] (d : Population a b X Y) (ρ : ℝ) (L : ℕ) : Prop :=
  Stock d.left ρ L ∧ Stock d.right ρ L

/-- Adjacency in the graph of simultaneous steps. -/
def edge (d : Population a b X Y) (ω : d.Config) (x y : X × Y) : Prop :=
  ∃ s, d.live x s ∧ d.query ω (x, s) = y

/-- The synchronized component of a pair of vertices. -/
def component [Fintype X] [Fintype Y] (d : Population a b X Y) (ω : d.Config)
    (x : X × Y) : Finset (X × Y) :=
  univ.filter (Relation.EqvGen (d.edge ω) x)

/-- Configurations admitting simultaneous-component cancellation.
The weights may have arbitrary zero entries and may depend on the draw. -/
def exceptional [Fintype T] [Fintype X] [Fintype Y] (d : Population a b X Y) :
    Finset d.Config :=
  univ.filter fun ω => ∃ (α : A → ℂ) (β : B → ℂ), α ≠ 0 ∧ β ≠ 0 ∧
    ∀ x, ∑ z ∈ d.component ω x, α (d.left z.1) * β (d.right z.2) = 0

end Population

/-- Index the tests by root pairs and port pairs. -/
abbrev Tests {T : Type} (A B : Type) (P S : T → Type) :=
  A × B ⊕ (Σ t, P t × S t)

/-- Exponential obstruction to characteristic-zero component cancellation on random
paired-letter matchings. -/
def Claim.rare_cancellation : Prop :=
  ∀ {T A B : Type} {P S : T → Type} [Fintype T] [Fintype A] [Fintype B]
    {a : Model A P} {b : Model B S} [∀ t, Fintype (P t)] [∀ t, Fintype (S t)],
    a.WordDecay → b.WordDecay →
    ∃ K : ℕ, 0 < K ∧
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (d : Population a b X Y) (ρ : ℝ) (m : ℕ), 0 < ρ → ρ ≤ 1 →
        d.Enough ρ (m * K) →
        (d.exceptional.card : ℝ) ≤
          Fintype.card (Tests A B P S) * ((1 - (ρ ^ 2) ^ K) ^ m * Fintype.card d.Config)

end TruthMines.Results.PairedTrees
