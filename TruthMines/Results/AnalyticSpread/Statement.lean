module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import TruthMines.Core.Combinatorics.StanleyDecomposition

/-!
# Statements for Stanley Depth and Analytic Spread (Seyed Fakhari's Conjecture 2.6)

Defines the Newton polyhedron vocabulary (`point`, `hull`, `newton`, `integralClosure`,
`CompactFace`, `spread`) and re-exports `Space` and `Decomposes` from
`TruthMines.Core.Combinatorics.StanleyDecomposition`, together with `Claim.fakhari`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AnalyticSpread

open Module

export TruthMines.Core.Combinatorics (Space Decomposes)

variable {W : Type}

/-- Real coordinates of a monomial exponent. -/
def point (x : W → ℕ) : W → ℝ := fun i => x i

def hull (G : Finset (W → ℕ)) : Set (W → ℝ) :=
  convexHull ℝ (point '' (G : Set (W → ℕ)))

def newton (G : Finset (W → ℕ)) : Set (W → ℝ) :=
  {v | ∃ u ∈ hull G, u ≤ v}

def integralClosure (G : Finset (W → ℕ)) : Set (W → ℕ) :=
  {x | point x ∈ newton G}

/-- A face in the segment sense, with nonemptiness and compactness. -/
structure CompactFace (P F : Set (W → ℝ)) : Prop where
  inhabited : F.Nonempty
  convex : Convex ℝ F
  extreme : IsExtreme ℝ P F
  compact : IsCompact F

def spread (G : Finset (W → ℕ)) : ℕ :=
  sSup {r | ∃ F, CompactFace (newton G) F ∧ r = finrank ℝ (vectorSpan ℝ F) + 1}

/-! ## Claims -/

/-- Seyed Fakhari's Conjecture 2.6: both Stanley depth bounds simultaneously in the fine
multigrading for the integral closure of any nonempty finite family of monomial generators. -/
def Claim.fakhari : Prop :=
  ∀ {W : Type} [Fintype W] (G : Finset (W → ℕ)), G.Nonempty →
    (∃ P, Decomposes (integralClosure G) P ∧
      ∀ p ∈ P, Fintype.card W + 1 ≤ p.free.card + spread G) ∧
    (∃ Q, Decomposes (integralClosure G)ᶜ Q ∧
      ∀ q ∈ Q, Fintype.card W ≤ q.free.card + spread G)

end TruthMines.Results.AnalyticSpread
