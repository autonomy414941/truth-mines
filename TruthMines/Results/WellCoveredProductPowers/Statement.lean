module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import TruthMines.Core.Combinatorics.WellCoveredGraphs

/-!
# Definitions and Claims for Heterogeneous Well-Covered Product Powers

Defines finite-graph eccentricity `graphEcc`, diameter `graphDiam`, `IsSelfCentered`,
`MaVuZhangQuestion1_1`, `ReducedHeterogeneousWcpQuestion`, and all four proved claims advancing
Ma–Vu–Zhang (`arXiv:2611.03956v1`, Question 1.1) and Hartnell–Rall (2013).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.WellCoveredProductPowers

open TruthMines.Core.Combinatorics.WellCoveredGraphs

/-- Finite-graph vertex eccentricity `max_{v} dist(u, v)`. -/
noncomputable def graphEcc {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  Finset.univ.sup fun v => G.dist u v

/-- Finite-graph diameter `max_{u, v} dist(u, v)`. -/
noncomputable def graphDiam {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun p : V × V => G.dist p.1 p.2

/-- A finite graph is self-centered when every vertex has eccentricity equal to the diameter. -/
def IsSelfCentered {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ u : V, graphEcc G u = graphDiam G

/-- **Ma–Vu–Zhang (`arXiv:2611.03956`), Question 1.1** for connected nontrivial finite simple
graphs. -/
def MaVuZhangQuestion1_1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → HasWellCoveredPowers (G □ H) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-- **Strictly Reduced Remainder of Ma–Vu–Zhang Question 1.1**:
both factors are self-centered, have diameter at least `2` with product diameter at least `6`, are
not both triangle-free, satisfy first-power and penultimate-power factor inheritance, and admit no
isolatable vertex against a non-well-covered partner. -/
def ReducedHeterogeneousWcpQuestion : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    IsSelfCentered G → IsSelfCentered H →
    2 ≤ graphDiam G → 2 ≤ graphDiam H → 6 ≤ graphDiam (G □ H) →
    ¬(G.CliqueFree 3 ∧ H.CliqueFree 3) →
    (IsWellCovered G ∨ IsWellCovered H) →
    (IsWellCovered (distancePower G (graphDiam G - 1)) ∨
      IsWellCovered (distancePower H (graphDiam H - 1))) →
    (¬IsWellCovered H → ∀ u : V, ¬IsIsolatable G u) →
    (¬IsWellCovered G → ∀ w : W, ¬IsIsolatable H w) →
    HasWellCoveredPowers (G □ H) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-! ## Settled questions -/

/-- **Hartnell–Rall Factor Theorem for Well-Covered Cartesian Products**. -/
def HartnellRallWellCoveredBoxProdFactor : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    IsWellCovered (G □ H) → IsWellCovered G ∨ IsWellCovered H

/-- **Penultimate-Power Exact Spectrum and Factor Theorem for Cartesian Products**. -/
def PenultimatePowerBoxProdSpectrumAndFactor : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    (∀ k : ℕ,
      (∃ S : Finset (V × W),
        MaxIndepIn (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) Finset.univ S ∧
          S.card = k) ↔
      (∃ (IA : Finset V) (JB : Finset W),
        MaxIndepIn (distancePower G (graphDiam G - 1)) Finset.univ IA ∧
          MaxIndepIn (distancePower H (graphDiam H - 1)) Finset.univ JB ∧
          k = min IA.card JB.card)) ∧
    (IsWellCovered (distancePower (G □ H) (graphDiam G + graphDiam H - 1)) →
      IsWellCovered (distancePower G (graphDiam G - 1)) ∨
        IsWellCovered (distancePower H (graphDiam H - 1)))

/-- **Resolution of Ma–Vu–Zhang Question 1.1 for Triangle-Free Graphs and Diameter at Most Five**. -/
def MaVuZhangQuestion1_1TriangleFreeAndDiameter5 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected → HasWellCoveredPowers (G □ H) →
    ((G.CliqueFree 3 ∧ H.CliqueFree 3) ∨ graphDiam (G □ H) ≤ 5) →
      HasWellCoveredPowers G ∨ HasWellCoveredPowers H

/-- **Ma–Vu–Zhang Corollary 2.13 (Arbitrarily Large Diameter `wcp` Graphs) and Un-Weakened
Reduction of Question 1.1**. -/
def UnboundedDiameterWcpAndQuestion1_1Reduction : Prop :=
  (∀ D : ℕ, 1 ≤ D →
    ∃ (V : Type) (_ : Fintype V) (_ : Nontrivial V) (G : SimpleGraph V),
      G.Connected ∧ HasWellCoveredPowers G ∧ graphDiam G = D) ∧
  (MaVuZhangQuestion1_1 ↔ ReducedHeterogeneousWcpQuestion)

/-! ## Claims -/

def Claim.hartnellRallWellCoveredBoxProdFactor_proved : Prop :=
  HartnellRallWellCoveredBoxProdFactor

def Claim.penultimatePowerBoxProdSpectrumAndFactor_proved : Prop :=
  PenultimatePowerBoxProdSpectrumAndFactor

def Claim.maVuZhangQuestion1_1TriangleFreeAndDiameter5_proved : Prop :=
  MaVuZhangQuestion1_1TriangleFreeAndDiameter5

def Claim.unboundedDiameterWcpAndQuestion1_1Reduction_proved : Prop :=
  UnboundedDiameterWcpAndQuestion1_1Reduction

end TruthMines.Results.WellCoveredProductPowers
