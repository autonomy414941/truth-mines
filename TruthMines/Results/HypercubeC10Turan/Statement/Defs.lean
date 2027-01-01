module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import TruthMines.Core.Combinatorics.Hypercube.Basic
public import TruthMines.Results.HypercubeC6Turan.Statement.Defs

/-!
# Core Definitions for Hypercube `C₁₀`-Free Subgraphs and Edge Turán Density

Reuses `QVert`, `hypercubeGraph`, and `edgeDensity` directly from
`TruthMines.Core.Combinatorics.Hypercube.Basic`, and imports the original C₆ predicate
for the downstream headline comparisons. It defines `HasC10`, `IsC10Free`,
`extremalEdgeDensity`, and `hypercubeTuranDensity`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.HypercubeC10Turan

open TruthMines.Core.Combinatorics.Hypercube

/-- A graph `G` on `Qₙ` contains a 10-cycle `C₁₀`. -/
def HasC10 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 10 ↪ QVert n, ∀ k : Fin 10, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₁₀`-free. -/
def IsC10Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC10 G

/-- Extremal edge density `ex(Qₙ, P) / e(Qₙ)` in dimension `n` for a hypercube subgraph property `P`. -/
noncomputable def extremalEdgeDensity (P : ∀ {n : ℕ}, SimpleGraph (QVert n) → Prop) (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ (G : SimpleGraph (QVert n)) (_ : DecidableRel G.Adj), P G ∧ d = edgeDensity G }

/-- Asymptotic hypercube edge Turán density `π_□(P) = limsup_{n → ∞} ex(Qₙ, P) / e(Qₙ)`. -/
noncomputable def hypercubeTuranDensity (P : ∀ {n : ℕ}, SimpleGraph (QVert n) → Prop) : ℝ :=
  Filter.limsup (extremalEdgeDensity P) Filter.atTop

end TruthMines.Results.HypercubeC10Turan
