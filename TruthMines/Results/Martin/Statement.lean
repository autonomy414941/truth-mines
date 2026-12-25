module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Computability.TuringDegree
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Statements for Marks' Conjecture 3.15: `E_{∞T} ≰_B ≡_T^{2^ω}`

Formal specification of Borel reducibility, treeable countable Borel equivalence relations,
the free Bernoulli shift `F(F_2, 2)`, Turing equivalence on Cantor space `ℕ → Bool`, and
Marks' Conjecture 3.15 (A. S. Marks, *Uniformity, Universality, and Computability Theory*,
J. Math. Logic 17 (2017), 1750003; `arXiv:1606.01976`, Conjecture 3.15, p. 35).
-/

@[expose] public noncomputable section

open scoped Classical
open Set MeasureTheory Computability

namespace TruthMines.Results.Martin

/-- Indicator bit of a point in Cantor space `ℕ → Bool`. -/
def cantorBit (c : ℕ → Bool) (n : ℕ) : ℕ := if c n then 1 else 0

/-- Standard total oracle associated with `c : ℕ → Bool`. -/
def cantorOracle (c : ℕ → Bool) : ℕ →. ℕ := fun n => Part.some (cantorBit c n)

/-- Turing equivalence on standard Cantor space `ℕ → Bool`. -/
def turingEquivCantor (x y : ℕ → Bool) : Prop := cantorOracle x ≡ᵀ cantorOracle y

/-- Borel reducibility `E ≤_B F` between equivalence relations on measurable spaces. -/
def BorelReducible {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (E : α → α → Prop) (F : β → β → Prop) : Prop :=
  ∃ f : α → β, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

/-- A countable Borel equivalence relation (CBER) on a measurable space. -/
structure IsCBER {α : Type} [MeasurableSpace α] (E : α → α → Prop) : Prop where
  equiv : Equivalence E
  measurable : MeasurableSet {p : α × α | E p.1 p.2}
  countable_classes : ∀ x, {y | E x y}.Countable

/-- A treeable countable Borel equivalence relation: a CBER admitting an acyclic Borel
graphing whose connected components are precisely the `E`-classes. -/
structure IsTreeableCBER {α : Type} [MeasurableSpace α] (E : α → α → Prop) : Prop
    extends IsCBER E where
  treeable : ∃ G : SimpleGraph α,
    MeasurableSet {p : α × α | G.Adj p.1 p.2} ∧ G.IsAcyclic ∧
    ∀ x y, E x y ↔ G.Reachable x y

/-- Free part of the left Bernoulli shift of `F_2 = FreeGroup (Fin 2)` on `2^{F_2}`. -/
def FreeShiftF2Part : Set (FreeGroup (Fin 2) → Bool) :=
  {x | ∀ g : FreeGroup (Fin 2), g ≠ 1 → (fun h => x (g⁻¹ * h)) ≠ x}

/-- Standard Borel space of the free part of the Bernoulli shift of `F_2` on `2^{F_2}`. -/
abbrev FreeShiftF2Space := FreeShiftF2Part

/-- Left shift action of `F_2` on `FreeShiftF2Space`. -/
def freeShiftF2Action : FreeGroup (Fin 2) →* Equiv.Perm FreeShiftF2Space where
  toFun g := {
    toFun := fun x => ⟨fun h => x.val (g⁻¹ * h), by
      intro k hk heq
      have hconj : g⁻¹ * k * g ≠ 1 := by
        intro h1
        apply hk
        have := congrArg (fun z => g * z * g⁻¹) h1
        simpa [mul_assoc] using this
      apply x.property (g⁻¹ * k * g) hconj
      funext h
      have h' := congrFun heq (g * h)
      simpa [mul_assoc] using h'⟩
    invFun := fun x => ⟨fun h => x.val (g * h), by
      intro k hk heq
      have hconj : g * k * g⁻¹ ≠ 1 := by
        intro h1
        apply hk
        have := congrArg (fun z => g⁻¹ * z * g) h1
        simpa [mul_assoc] using this
      apply x.property (g * k * g⁻¹) hconj
      funext h
      have h' := congrFun heq (g⁻¹ * h)
      simpa [mul_assoc] using h'⟩
    left_inv := fun x => Subtype.ext (funext fun h => by simp)
    right_inv := fun x => Subtype.ext (funext fun h => by simp)
  }
  map_one' := by ext x h; simp
  map_mul' g k := by ext x h; simp [mul_assoc]

/-- Orbit equivalence relation `F(F_2, 2)` on `FreeShiftF2Space`. -/
def freeShiftF2Rel (x y : FreeShiftF2Space) : Prop :=
  ∃ g : FreeGroup (Fin 2), freeShiftF2Action g x = y

/-! ## Claims -/

/-- The free Bernoulli shift `F(F_2, 2)` is not Borel reducible to Turing equivalence on `ℕ → Bool`. -/
def Claim.freeShiftF2_not_borelReducible_turingCantor : Prop :=
  ¬ BorelReducible freeShiftF2Rel turingEquivCantor

/-- Proof of Marks' Conjecture 3.15 (A. S. Marks, *Uniformity, Universality, and Computability
Theory*, J. Math. Logic 17 (2017), 1750003; `arXiv:1606.01976`, Conjecture 3.15, p. 35): no
universal treeable countable Borel equivalence relation `E` on a standard Borel space is Borel
reducible to Turing equivalence on `ℕ → Bool`. -/
def Claim.marks_conjecture_3_15 : Prop :=
  ∀ {α : Type} [MeasurableSpace α] [StandardBorelSpace α]
    {E : α → α → Prop},
    (∀ (β : Type) [MeasurableSpace β] [StandardBorelSpace β] (F : β → β → Prop),
      IsTreeableCBER F → BorelReducible F E) →
    ¬ BorelReducible E turingEquivCantor

end TruthMines.Results.Martin
