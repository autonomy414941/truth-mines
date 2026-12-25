module

public import TruthMines.Core.Combinatorics.GraphDegeneracy
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Log

/-!
# Statements for Coloring Degenerate Graphs of Large Fixed Girth

Defines the explicit thresholds `threshold` and `logBase` and states the two headline
coloring bounds `Claim.sublinear` (girth `2k + 5`, `o(d)` colors) and `Claim.logarithmic`
(girth `2k + 7`, `O_k(d / log d)` colors) for `d`-degenerate graphs of order at most
`2^(d^k)`.
-/

@[expose] public section

open SimpleGraph TruthMines.Core.Combinatorics

namespace TruthMines.Results.HighGirthDegeneracy

/-- An explicit threshold for saving a factor of `l` at depth `k`. -/
def threshold (k l : ℕ) : ℕ :=
  let t := 192 * l * (4 * (k + 1) * l) ^ k
  4 * 2 ^ t * t

/-- Base of the logarithm in the iterated estimate for graphs of order `2^(d^k)`
or smaller. -/
def logBase (k : ℕ) : ℕ := 16 * (2 * (k + 1)) ^ (k + 1)

/-! ## Claims -/

/-- At girth at least `2k + 5` and order at most `2^(d^k)`, the chromatic number
is `o(d)` for fixed positive `k`. Any saving factor `l` is allowed above the threshold. -/
def Claim.sublinear.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {d k l : ℕ},
    0 < k → 0 < l → threshold k l ≤ d →
    Degenerate G d → (↑(2 * k + 5) : ℕ∞) ≤ G.egirth →
    Fintype.card V ≤ 2 ^ (d ^ k) → G.Colorable (d / l)

/-- At girth at least `2k + 7` and order at most `2^(d^k)`, the chromatic number
is `O_k(d / log d)`. The conclusion uses integer division and the floor logarithm. -/
def Claim.logarithmic.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {d k : ℕ},
    logBase k ≤ d →
    Degenerate G d → (↑(2 * k + 7) : ℕ∞) ≤ G.egirth →
    Fintype.card V ≤ 2 ^ (d ^ k) →
    G.Colorable (((192 * (2 * (k + 1)) ^ (k + 1) + 4) * d) / Nat.log (logBase k) d)

end TruthMines.Results.HighGirthDegeneracy
