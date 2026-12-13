# Fan Graph Diagonal Ramsey Lower Bounds (`TruthMines.FanRamseyBounds`)

Pure-kernel Lean 4 formalization of new explicit lower bounds for diagonal fan Ramsey numbers `R(F_n, F_n)`, where `F_n = K_1 + n K_2` denotes the fan graph on `2n + 1` vertices consisting of `n` triangles sharing a single hub vertex.

## Main Results

- **`fan_ramsey_4_4_ge_18`**: `∃ G : SimpleGraph (Fin 17), IsFanRamseyWitness 4 4 17 G`, establishing **`R(F_4, F_4) ≥ 18`**.
  - Improves upon `R(F_2, F_4) = 17` (Lin–Li), Chen–Yu–Zhao's `9n/2 - 5 = 13`, and DeBiasio–Wimbish's `(3 + √3)n - 8 ≈ 10.93` (arXiv:2603.27110v1, arXiv:2612.12879v1) at `n = 4`; Table X of Radziszowski's Dynamic Survey DS1 (April 2026) previously listed only `R(F_4, F_4) ≤ 28`.
- **`fan_ramsey_5_5_ge_22`**: `∃ G : SimpleGraph (Fin 21), IsFanRamseyWitness 5 5 21 G`, establishing **`R(F_5, F_5) ≥ 22`**.
  - Improves upon `R(F_2, F_5) = 21` (Lin–Li), Chen–Yu–Zhao's `9n/2 - 5 = 17.5`, and DeBiasio–Wimbish's `(3 + √3)n - 8 ≈ 15.66` at `n = 5`.

## Verification Architecture

- `Defs.lean`: Exact Mathlib `SimpleGraph` definitions `HasFan` and `IsFanRamseyWitness`, together with the sound Tutte–Berge partition verifier `checkHubFree` and `isFanRamseyWitness_of_cert` proving that any hub-wise cover `U` and component labeling of `N(hub) \ U` with `|U| + ∑ ⌊|C_c|/2⌋ < k` rules out `F_k`.
- `Certificates.lean`: Explicit `17`-vertex and `21`-vertex adjacency matrices and Tutte–Berge partition certificates for both `G` and `Gᶜ`.
- `MainTheorem.lean`: Kernel-checked `decide` proofs (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
