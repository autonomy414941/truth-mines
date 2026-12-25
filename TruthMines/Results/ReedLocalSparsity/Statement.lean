/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Statements for Locally Sparse Graph Coloring (`O(σ²)` Second-Order Error)

Core local-sparsity definitions (`IsLocallySparse`, `IsLocallySparseSq`, `hjkSaving`,
`akDensityEnv`, `cherryCancelBranch`, `reedBarrierBranch`, `hjkPlusBranch`, `prioSaving`) and
closed `Claim.*` propositions for the `σ`-uniform quadratic small-sparsity coloring bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ReedLocalSparsity

/-- A finite simple graph `G` is locally `σ`-sparse (in the sense of Molloy–Reed 1997 and
Hurley–de Joannis de Verclos–Kang, `arXiv:2007.07874`, Section 1) if for every vertex `v`, the
subgraph induced by the open neighborhood `G.neighborSet v` has at most
`(1 - σ) * (Δ(G) * (Δ(G) - 1) / 2)` edges. -/
def IsLocallySparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / 2)

/-- The chromatic saving function `ε_HJK(σ) = σ / 2 - σ^(3/2) / 6` from Theorem 1.2 of Hurley,
de Joannis de Verclos, and Kang (`arXiv:2007.07874`). -/
noncomputable def hjkSaving (σ : ℝ) : ℝ :=
  σ / 2 - σ ^ ((3 : ℝ) / 2) / 6

/-- A finite simple graph `G` is locally `σ`-sparse under the `(1 - σ) * Δ(G)² / 2` convention
(Hurley–de Joannis de Verclos–Kang, `arXiv:2007.07874`, Theorem 1.2) if for every vertex `v`,
the subgraph induced by `G.neighborSet v` has at most `(1 - σ) * (Δ(G)² / 2)` edges. -/
def IsLocallySparseSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((G.maxDegree : ℝ) ^ 2 / 2)

/-- Normalized Ahlswede–Katona cherry-density envelope on `[0, 1]`. -/
noncomputable def akDensityEnv (σ : ℝ) : ℝ :=
  max (σ ^ ((3 : ℝ) / 2)) (2 * σ - 1 + (1 - σ) ^ ((3 : ℝ) / 2))

/-- First branch of `prioSaving`: cancellation of induced cherries via
`F(τ, ℓ) ≥ (1 / 3) * ℓ - (121 / 378) * τ²`, giving `(1 - (1 - σ)^(3/2)) / 3 - (121 / 756) * σ²`
for `σ ≤ 1 / 2` and improving the small-`σ` second-order error to `O(σ²)` as `σ → 0⁺`. -/
noncomputable def cherryCancelBranch (σ : ℝ) : ℝ :=
  (2 * σ - akDensityEnv σ) / 3 - (121 / 756 : ℝ) * σ ^ 2

/-- Second branch of `prioSaving`: closed-form parabolic lower bound from the rational quadratic
`Q_R(τ, ℓ) = (-13 + 138 * τ + 575 * ℓ - 371 * τ²) / 2000` and non-edge codegree deficit on
intermediate values of `σ`. -/
noncomputable def reedBarrierBranch (σ : ℝ) : ℝ :=
  (1281 / 2000 : ℝ) * σ - (371 / 4000 : ℝ) * σ ^ 2 -
    (3311 / 12000 : ℝ) * akDensityEnv σ - (19321 / 53424000 : ℝ) * (1 - σ)

/-- Third branch of `prioSaving`: Cauchy–Schwarz cherry boost over `hjkSaving σ` via
`F(τ, ℓ) ≥ (7 / 18) * ℓ²`, sustaining monotonicity and `σ / 2 - (1 / 3) * σ² ≤ prioSaving σ`
across `[1 / 2, 1]`. -/
noncomputable def hjkPlusBranch (σ : ℝ) : ℝ :=
  hjkSaving σ + (7 / 144 : ℝ) * (max 0 (σ - 2 * akDensityEnv σ + σ ^ ((3 : ℝ) / 2))) ^ 2

/-- Explicit closed-form local-sparsity chromatic saving function `prioSaving σ` achieved by
priority independent-set sampling. -/
noncomputable def prioSaving (σ : ℝ) : ℝ :=
  max (cherryCancelBranch σ) (max (reedBarrierBranch σ) (hjkPlusBranch σ))

/-! ## Claims -/

/-- **Quadratic `O(σ²)` Small-`σ` Chromatic Bound for Locally Sparse Graphs**:
For every `ι > 0`, there exists a `σ`-uniform maximum-degree threshold `Δ₀ : ℕ` such that for
every `σ ∈ [0, 1]` and every finite simple graph `G` with `Δ₀ ≤ Δ(G)`:
1. under `IsLocallySparseSq G σ` (`e(G[N(v)]) ≤ (1 - σ) * Δ(G)² / 2`, and hence also under
   `IsLocallySparse G σ`), `χ(G) ≤ ⌈(1 - σ / 2 + (1 / 3) * σ² + ι) * Δ(G)⌉`; and
2. under `IsLocallySparse G σ` with `σ ≤ 1 / 2`,
   `χ(G) ≤ ⌈(1 - σ / 2 + (431 / 1512) * σ² + (1 / 24) * σ³ + ι) * Δ(G)⌉`. -/
def Claim.localSparsityQuadraticSecondOrder_proved : Prop :=
  ∀ ι : ℝ, 0 < ι →
    ∃ Δ₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : ℝ),
      Δ₀ ≤ G.maxDegree →
      0 ≤ σ → σ ≤ 1 →
      (IsLocallySparseSq G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞)) ∧
      (IsLocallySparse G σ → σ ≤ 1 / 2 →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
            (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) : ℕ∞))

/-- Main `σ`-uniform colorability theorem under `IsLocallySparse`. -/
def Claim.colorable_of_isLocallySparse : Prop :=
  ∀ {ι : ℝ}, 0 < ι →
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.Colorable (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)))

/-- Main `σ`-uniform `chromaticNumber` upper bound under `IsLocallySparse`. -/
def Claim.chromaticNumber_le_of_isLocallySparse : Prop :=
  ∀ {ι : ℝ}, 0 < ι →
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.chromaticNumber ≤ (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) : ℕ∞)

/-- Quadratic small-`σ` coloring bound (`O(σ²)` second-order error) under `IsLocallySparse`. -/
def Claim.chromaticNumber_le_quadratic_of_isLocallySparse : Prop :=
  ∀ {ι : ℝ}, 0 < ι →
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparse G σ →
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞) ∧
        (σ ≤ 1 / 2 →
          G.chromaticNumber ≤
            (Nat.ceil ((1 - σ / 2 + (431 / 1512 : ℝ) * σ ^ 2 +
              (1 / 24 : ℝ) * σ ^ 3 + ι) * (G.maxDegree : ℝ)) : ℕ∞))

/-- Main `σ`-uniform colorability theorem under `IsLocallySparseSq`. -/
def Claim.colorable_of_isLocallySparseSq : Prop :=
  ∀ {ι : ℝ}, 0 < ι →
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparseSq G σ →
        G.Colorable (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)))

/-- `chromaticNumber` and quadratic small-`σ` bounds under `IsLocallySparseSq`. -/
def Claim.chromaticNumber_le_of_isLocallySparseSq : Prop :=
  ∀ {ι : ℝ}, 0 < ι →
    ∃ Δ₀ : ℕ, 16 ≤ Δ₀ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {σ : ℝ},
        Δ₀ ≤ G.maxDegree → 0 ≤ σ → σ ≤ 1 →
        IsLocallySparseSq G σ →
        G.chromaticNumber ≤ (Nat.ceil ((1 - prioSaving σ + ι) * (G.maxDegree : ℝ)) : ℕ∞) ∧
        G.chromaticNumber ≤
          (Nat.ceil ((1 - σ / 2 + (1 / 3 : ℝ) * σ ^ 2 + ι) * (G.maxDegree : ℝ)) : ℕ∞)

end TruthMines.Results.ReedLocalSparsity
