module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod

/-!
# Finite and infinite graph spectrum: definitions

The bundled graphs use the distinguishability convention: edges represent distinguishable
pairs, comparison is a graph homomorphism, addition is join, and multiplication is OR
product. This supplies a common domain for spectral functions on arbitrary small or
continuum-bounded vertex types and the finite palettes used by those functions.
-/

@[expose] public noncomputable section

open Finset
open scoped Cardinal Classical

namespace TruthMines.Core.Combinatorics.GraphSpectrum

structure Graph where
  V : Type
  D : SimpleGraph V

namespace Graph

/-- Existence of a homomorphism between distinguishability graphs. -/
def Maps (G H : Graph) : Prop :=
  ∃ f : G.V → H.V, ∀ ⦃x y⦄, G.D.Adj x y → H.D.Adj (f x) (f y)

def clique (n : ℕ) : Graph := ⟨Fin n, ⊤⟩

/-- Join: disjoint confusability channels form a completely joined pair of distinguishability graphs. -/
def join (G H : Graph) : Graph where
  V := G.V ⊕ H.V
  D := {
    Adj := fun x y => match x, y with
      | .inl a, .inl b => G.D.Adj a b
      | .inr a, .inr b => H.D.Adj a b
      | _, _ => True
    symm := ⟨by
      rintro (_|_) (_|_) h
      · exact G.D.symm.symm _ _ h
      · trivial
      · trivial
      · exact H.D.symm.symm _ _ h⟩
    loopless := ⟨by
      rintro (a|b)
      · exact G.D.loopless.irrefl a
      · exact H.D.loopless.irrefl b⟩ }

/-- OR (disjunctive) graph product, using the native graph supremum and pullbacks. -/
def prod (G H : Graph) : Graph :=
  ⟨G.V × H.V, G.D.comap Prod.fst ⊔ H.D.comap Prod.snd⟩

def Small (G : Graph) : Prop := Finite G.V

/-- The cardinal bound and finite clique-cover condition in §4.2.
Mapping to any finite target suffices, as its vertices can be given distinct colours. -/
def Eligible (G : Graph) : Prop :=
  #G.V ≤ 𝔠 ∧ ∃ n, G.Maps (clique n)

end Graph

/-- The lexicographic product, in the distinguishability convention. -/
def lex (G H : Graph) : Graph where
  V := G.V × H.V
  D := {
    Adj := fun x y => G.D.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.D.Adj x.2 y.2)
    symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm (fun p => ⟨p.1.symm, p.2.symm⟩)⟩
    loopless := ⟨by
      rintro x (h|⟨_,h⟩)
      · exact h.ne rfl
      · exact h.ne rfl⟩ }

/-- Only values on the domain `P` are used or compared. -/
structure Spectral (P : Graph → Prop) (f : Graph → ℝ) : Prop where
  nonneg : ∀ {G}, P G → 0 ≤ f G
  norm : ∀ n, f (.clique n) = n
  mono : ∀ {G H}, P G → P H → G.Maps H → f G ≤ f H
  add : ∀ {G H}, P G → P H → f (G.join H) = f G + f H
  mul : ∀ {G H}, P G → P H → f (G.prod H) = f G * f H

/-- Values of finite homomorphic targets of a graph. -/
def targets (f : Graph → ℝ) (G : Graph) : Set ℝ :=
  {z | ∃ T : Graph, T.Small ∧ G.Maps T ∧ f T = z}

/-- Finite-target infimum extending a finite spectral point. -/
def upper (f : Graph → ℝ) (G : Graph) : ℝ := sInf (targets f G)

/-- Finite colour sets with positive multiplicity and disjoint assignments at distinguishable pairs. -/
structure Palette (G : Graph) where
  I : Type
  S : Finset I
  b : ℕ
  pos : 0 < b
  p : G.V → Finset I
  sub : ∀ x, p x ⊆ S
  many : ∀ x, b ≤ (p x).card
  sep : ∀ ⦃x y⦄, G.D.Adj x y → Disjoint (p x) (p y)

def Palette.cost {G : Graph} (P : Palette G) : ℝ := P.S.card / (P.b : ℝ)

def costs (G : Graph) : Set ℝ := Set.range (@Palette.cost G)

/-- Fractional colouring in the distinguishability convention, equivalently fractional clique cover of the confusability graph. -/
def frac (G : Graph) : ℝ := sInf (costs G)

/-- All spectral evaluations on a fixed graph, using precisely the
infinite-graph domain of finite clique cover and at most continuum size. -/
def values (G : Graph) : Set ℝ :=
  {z | ∃ F : Graph → ℝ, Spectral Graph.Eligible F ∧ F G = z}

end TruthMines.Core.Combinatorics.GraphSpectrum
