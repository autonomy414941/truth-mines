# Permanental Stars: Direct-Sum Disproof, Edge Classification, and Permutation Isolation

This directory contains a complete, zero-`sorry`, zero-`native_decide` Lean 4 formalization of all four main theorems from `experiments/permanental-stars/README.md` directly over Mathlib's `Matrix.permanent` and `doublyStochastic ℝ (Fin n)`:

1. **Direct-sum disproof and minimality** (`directSum_disproof : DirectSumDisproofStatement`): every matrix in `Ω_1` and `Ω_2` is a permanental star; `I_m` is a star in every order `m` (proved via a pure finite-sum coupling); and for every `n ≥ 3`, `S(19/20) ∈ Ω_2` and `I_{n-2} ∈ Ω_{n-2}` are stars whose direct sum fails against `cycleEdge (1/25) ⊕ I_{n-3}` at `t = 1/2` with exact excess `1/200000`. This disproves Karuppan Chetty–Maria Arulraj (1998) Theorem 2.1 and Conjecture 4.1 and the sufficiency direction of Cheon–Wanless (2005) Conjecture 29′ (as documented in `experiments/permanental-stars/sources.md`, necessity of the block form in Conjecture 4.2 / Conjecture 29′ is not tested here).
2. **Central block star theorem** (`centralBlock_isPermanentalStar : CentralBlockStarStatement`): self-contained proof that `J_2 ⊕ [1] = transpositionEdge (1/2)` is a non-permutation star in `Ω_3`, independently recovering the disproof of Wang's (1979) conjecture.
3. **Sharp `Ω_3` transposition-edge classification** (`transpositionEdge_classification : TranspositionEdgeClassificationStatement`): for `x ∈ [0, 1]`, `S(x) ⊕ [1]` is a permanental star if and only if `x ∈ {0, 1} ∪ [1/16, 15/16]`. Sufficiency on `[1/16, 15/16]` is certified by a denominator-cleared integer Bernstein subdivision checker (`BernsteinCert.lean`) verifying all 172 leaves / 10,320 nonnegative coefficients from `experiments/permanental-stars/facet-trees.txt` directly in the Lean kernel via `decide` (no `native_decide`). As a corollary, `starSet 3` is not convex.
4. **Topological isolation in every order `n ≥ 3`** (`topological_isolation : TopologicalIsolationStatement`): every permutation matrix `σ.permMatrix ℝ` is an isolated point of `starSet n`, so `starSet n` is neither preconnected nor connected and is not star-shaped (`StarConvex`) about any of its points.

All proofs depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no `native_decide`, and no broad `import Mathlib`.

## Proof structure

1. `Statement.lean`: defines `IsPermanentalStar`, `starSet`, `blockDiag`, `twoByTwoEdge`, `transpositionEdge`, `cycleEdge`, and the five public `Claim.*` specifications (`Claim.directSum_disproof`, `Claim.centralBlock_isPermanentalStar`, `Claim.transpositionEdge_classification`, `Claim.topological_isolation`, and `Claim.permanentalStarsDirectSumClassificationAndIsolation_proved`).
2. `Defs.lean`: proves `permanent_blockDiag`, permutation invariance `isPermanentalStar_submatrix_iff`, and `permanent_fin3`.
3. `IdentityAndDirectSum.lean`: proves `isPermanentalStar_one` (finite-sum coupling), `isPermanentalStar_permMatrix`, `isPermanentalStar_of_order_one`, `isPermanentalStar_of_order_two`, `witness_midpoint_excess`, `transpositionEdge_not_star_of_outer`, and `directSum_disproof_aux`.
4. `CentralBlock.lean`: defines the `Ω_3` affine coordinates `(coordV, coordR, coordS, coordH)`, proves the general transposition-edge ray expansion `eight_mul_permanent_transpositionEdge_ray` and chord deficit `eight_mul_chord_deficit_on_ray`, and proves `centralBlock_isPermanentalStar_aux`.
5. `BernsteinCert.lean`: defines integer-scaled bidegree-`(3, 2)` Bernstein cells (`TripleCoeffs`, `Cell`, `Edge`, `CertTree`), proves soundness of `checkTree` (`evalCell_nonneg_of_checkTree`), kernel-verifies all four certificate trees (`4 + 76 + 88 + 4 = 172` leaves) via `decide`, and exports `endpointPoly_nonneg_face00`, `endpointPoly_nonneg_face01`, `endpointPoly_nonneg_face22`.
6. `EdgeClassification.lean`: combines Mathlib's Birkhoff theorem (`exists_eq_sum_perm_of_mem_doublyStochastic`), simultaneous `(0, 1)` swap symmetry, boundary ray extension (`exists_boundary_ray_extension`), and `BernsteinCert` to prove `transpositionEdge_classification_aux`.
7. `TopologicalIsolation.lean`: develops the polynomial expansion `permCoeff` of `t ↦ (B + t • D).permanent`, proves exact identity curvature `two_mul_permCoeff_two_one`, constructs `cycleDir` with exact negative curvature `permCoeff_two_one_cycleDir_neg`, extracts directed simple cycles (`exists_pos_directed_cycle`), and proves `topological_isolation_aux`.
8. `Solution.lean`: proves all five public `Claim.*` theorems (`directSum_disproof`, `centralBlock_isPermanentalStar`, `transpositionEdge_classification`, `topological_isolation`, `permanentalStarsDirectSumClassificationAndIsolation_proved`).

## Verification

```bash
lake build TruthMines.Results.PermanentalStars.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/PermanentalStars/*.lean
```
