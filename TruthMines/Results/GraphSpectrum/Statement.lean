module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Prod

/-!
# Statements for the greatest point of the infinite graph spectrum

Declares the distinguishability-convention `Graph` model, `Graph.Maps`, `Graph.clique`,
`Graph.join`, `Graph.prod`, `Graph.Small`, `Graph.Eligible`, `Spectral`, `targets`,
`upper`, `Palette`, `Palette.cost`, `costs`, `frac`, `values`, and the headline claims
`Claim.greatest_extension` and `Claim.spectrum_maximum`.
-/

@[expose] public noncomputable section

open Finset
open scoped Cardinal Classical

namespace TruthMines.Results.GraphSpectrum

structure Graph where
  V : Type
  D : SimpleGraph V

namespace Graph

def Maps (G H : Graph) : Prop :=
  ∃ f : G.V → H.V, ∀ ⦃x y⦄, G.D.Adj x y → H.D.Adj (f x) (f y)

def clique (n : ℕ) : Graph := ⟨Fin n, ⊤⟩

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

def prod (G H : Graph) : Graph where
  V := G.V × H.V
  D := {
    Adj := fun x y => G.D.Adj x.1 y.1 ∨ H.D.Adj x.2 y.2
    symm := ⟨fun _ _ h => h.imp SimpleGraph.Adj.symm SimpleGraph.Adj.symm⟩
    loopless := ⟨fun _ => not_or.mpr ⟨G.D.loopless.irrefl _, H.D.loopless.irrefl _⟩⟩ }

def Small (G : Graph) : Prop := Finite G.V

/-- The cardinal bound and finite clique-cover condition in §4.2.
Mapping to any finite target suffices, as its vertices can be given distinct colours. -/
def Eligible (G : Graph) : Prop :=
  #G.V ≤ 𝔠 ∧ ∃ n, G.Maps (clique n)

end Graph

/-- Only values on the domain `P` are used or compared. -/
structure Spectral (P : Graph → Prop) (f : Graph → ℝ) : Prop where
  nonneg : ∀ {G}, P G → 0 ≤ f G
  norm : ∀ n, f (.clique n) = n
  mono : ∀ {G H}, P G → P H → G.Maps H → f G ≤ f H
  add : ∀ {G H}, P G → P H → f (G.join H) = f G + f H
  mul : ∀ {G H}, P G → P H → f (G.prod H) = f G * f H

def targets (f : Graph → ℝ) (G : Graph) : Set ℝ :=
  {z | ∃ T : Graph, T.Small ∧ G.Maps T ∧ f T = z}

def upper (f : Graph → ℝ) (G : Graph) : ℝ := sInf (targets f G)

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

def frac (G : Graph) : ℝ := sInf (costs G)

/-- All spectral evaluations on a fixed graph, using precisely the
infinite-graph domain of finite clique cover and at most continuum size. -/
def values (G : Graph) : Set ℝ :=
  {z | ∃ F : Graph → ℝ, Spectral Graph.Eligible F ∧ F G = z}

/-- A right adjoint to restriction. In particular every finite point
has a pointwise greatest extension, given by a single formula. -/
def Claim.greatest_extension : Prop :=
  ∀ {f : Graph → ℝ}, Spectral Graph.Small f →
    Spectral Graph.Eligible (upper f) ∧
    (∀ G : Graph, G.Small → upper f G = f G) ∧
    ∀ F : Graph → ℝ, Spectral Graph.Eligible F →
      ((∀ G : Graph, G.Eligible → F G ≤ upper f G) ↔
       (∀ G : Graph, G.Small → F G ≤ f G))

/-- **Remark 4.6.** The pointwise maximum belongs to the spectrum.
The witness `upper frac` works simultaneously at every eligible graph. -/
def Claim.spectrum_maximum : Prop :=
  Spectral Graph.Eligible (upper frac) ∧
  ∀ G : Graph, G.Eligible → upper frac G = frac G ∧ IsGreatest (values G) (upper frac G)

end TruthMines.Results.GraphSpectrum
