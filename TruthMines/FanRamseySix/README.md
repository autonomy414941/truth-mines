# Fan Graph Diagonal Ramsey Lower Bound for `n = 6` (`TruthMines.FanRamseySix`)

Pure-kernel Lean 4 formalization of a new explicit lower bound for the diagonal fan Ramsey number `R(F_6, F_6)`, where `F_6 = K_1 + 6 K_2` denotes the 13-vertex fan graph consisting of 6 triangles sharing a single hub vertex.

## Main Result

- **`fan_ramsey_6_6_ge_26`**: `∃ G : SimpleGraph (Fin 25), IsFanRamseyWitness 6 6 25 G`, establishing **`R(F_6, F_6) ≥ 26`**.
  - Improves upon `R(F_2, F_6) = 25` (Lin–Li, Radziszowski Dynamic Survey DS1 Section 5.7.b), Chen–Yu–Zhao's `9n/2 - 5 = 22` (DS1 Section 5.7.d), and DeBiasio–Wimbish's `(3 + √3)n - 8 ≈ 20.39` (arXiv:2603.27110v1, arXiv:2612.12879v1) at `n = 6`.

## Verification Architecture

- `Defs.lean`: Exact Mathlib `SimpleGraph` definitions `HasFan` and `IsFanRamseyWitness`, together with the sound Tutte–Berge partition verifier `checkHubFree` and `isFanRamseyWitness_of_cert`.
- `Certificates.lean`: Explicit `25`-vertex adjacency matrix and hub-wise Tutte–Berge partition certificates for both `G` and `Gᶜ`.
- `MainTheorem.lean`: Kernel-checked `decide` proof (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`).
