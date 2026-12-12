# Zilber–Pink Heights and Shimura Domains: Cartan Obstructions, Compact Models, Structural Discharges, and Mixed Unipotent Theory

Pure-kernel Lean 4 formalization of Levent Alpöge's December 7, 2026 open statements
`ZilberPinkHeights.lean` and `ZilberPinkConjecture.lean`, establishing unconditional Lie-algebraic
period-domain obstructions, complete `n ≤ 2` and arbitrary-dimension compact Lie-lattice
settlements (with an explicit non-abelian 3D `so(3, ℤ)` witness), cross-file structural discharges
from `PureShimuraBounds.ModelHeights` into `PureShimura.ZilberPink`, and the Mixed Shimura 3-step
unipotent weight-grading and Clause-2 hull dichotomy.

## Modules

- `CartanObstructionsAndCompactModels.lean`:
  - Verbatim Pure Shimura and `PureShimuraBounds` definitions from `ZilberPinkHeights.lean` and
    `ZilberPinkConjecture.lean`.
  - Bilinear Killing-trace identity `(ad(x) * ad(y)).trace = x ⬝ᵥ killingMatrix *ᵥ y`, Jacobi
    commutator identity `[ad(x), ad(y)] = ad(ad(x) y)`, and Cartan Killing-kernel obstruction
    `periodPoints_empty_of_killingMatrix_ker`.
  - Complete unconditional empty-domain proofs `periodPoints_fin_one_empty` (`L : LieLattice 1`)
    and `periodPoints_fin_two_empty` (`L : LieLattice 2`, via explicit `!![b^2, -ab; -ab, a^2]`
    Killing kernel vectors), settling all Pure Shimura height and conjecture clauses for `n ≤ 2`
    (`pureShimura_settled_le_dim_two`).
  - Arbitrary-dimension compact Lie-lattice collapse
    `periodPoints_eq_singleton_zero_of_neg_killing_posDef` (`(-killingMatrix L ℝ).PosDef →
    periodPoints L = {0}`), explicit non-abelian 3D cross-product lattice
    `so3LieLattice : LieLattice 3` (`killingMatrix so3LieLattice ℝ = diag(-2, -2, -2)`), and
    explicit 1-coordinate projective model `(r = 1, θ = 1, ζ = 0)` settling `ModelHeights`,
    `PureShimura.ZilberPink`, and `PureShimuraBounds.OptimalBound` on all compact Lie lattices
    (`pureShimura_modelHeights_of_neg_killing_posDef`, `pureShimura_modelHeights_so3_nonvacuous`).
- `HeightToConjectureAndMixedUnipotent.lean`:
  - Cross-file structural discharges from `ZilberPinkHeights.PureShimuraBounds.ModelHeights`:
    self-optimality `optimal_self_of_subvariety`, embedding of arbitrary arithmetic subgroups
    `Arithmetic L J₀ Γ` into `ForAllData` at `(M = 3, s)` (`exists_data_params_of_arithmetic`),
    unconditional discharge of Clause 4 of `PureShimura.WellDefined` (least special superset with
    bounded integer generator complexity) and `OptFinite`
    (`modelHeights_discharges_least_special_and_optFinite`), deduction of `AtypFinite` from
    `BddAbove (chains L J₀ Γ (hermitianDomain L J₀))` alone (Clause 3 only, without Clauses 1 or 2),
    and exact collapse of `PureShimura.ZilberPink` under `ModelHeights` to Clauses 1–3 of
    `WellDefined` (`modelHeights_reduces_pureShimura_zilberPink_to_three_base_clauses`).
  - Verbatim `OptimalSubvarieties`, `MixedShimura`, `MixedShimuraBounds`, and
    `MixedShimuraBounds.Models` definitions.
  - Complete 3-step Mixed Shimura weight decomposition (`mixed_weight_decomposition`,
    `gradedPart_direct_sum_zero`, `gradedPart_eq_zero_of_three_le` for `k ≥ 3`), Jacobi weight
    additivity (`gradedPart_mulVec_add`), weight-2 operator product vanishing
    `adjointMatrix_mul_eq_zero_of_gradedPart_two`, weight-1 cube-nilpotency
    `adjointMatrix_pow_three_eq_zero_of_gradedPart_one`, and exact unipotent Lie-automorphism
    conjugation `unipotent_gradedTwo_conj_adjoint`.
  - Proof of `Equivalence (OrbitEquivalent D Γ)` (`orbitEquivalent_equivalence`), invariance of
    `hermitianDomain D μ₀` via continuous real unipotent paths
    (`hermitianDomain_mem_of_unipotent_gradedTwo`, `hermitianDomain_mem_of_orbitEquivalent`),
    frame transport `isFrame_transport`, and the exact iff dichotomy
    `mixedShimura_closed_hull_invariance_iff` for Clause 2 (`hull (OrbitEquivalent D Γ) W = W`) of
    `OptimalSubvarieties.ZilberPinkHolds`.
- `Questions.lean`:
  - `#frontier` registrations of the three open propositions (`AlpogeZilberPinkHeightsConjecture`,
    `AlpogeZilberPinkShimuraConjecture`, `AlpogePureShimuraScaleSProjectiveModelQuestion`) and the
    four unconditionally settled structural theorems.
