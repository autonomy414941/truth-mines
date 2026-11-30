# Spherical Soft-Packing Energy in the Orthoplex-Bound Range

For integers `M, n ≥ 1`, a spherical codebook `C = (c₁, …, c_M) ∈ (S^{n-1})^M` (unit vectors in `ℝ^n`), and an inverse-temperature parameter `t > 0`, define the zero-centered Gaussian soft-packing energy

```text
softPackingEnergy t C = ∑_{i ≠ h} exp (t * ⟨c_i, c_h⟩),
minSoftPackingEnergy M n t = inf_{C ∈ (S^{n-1})^M} softPackingEnergy t C.
```

Throughout the orthoplex-bound range `M = n + k` (`2 ≤ k ≤ n`), Rankin's optimal packing correlation is `ρ*_{n+k, n} = 0`, so `softPackingEnergy` matches the normalized soft-packing energy `G_γ` in Nikola Zlatanov, *Beyond Minimum Distance: The Optimal Leading Coefficient in the High-SNR Error-Probability Expansion for AWGN Spherical Codes* ([`arXiv:2608.25805v1`](https://arxiv.org/abs/2608.25805v1), August 2026, Conjecture 1 / Eq. 92) under `t = n γ / 4`. In the paper, Theorem 2 identifies the AWGN error-probability leading coefficient `K*_{n+k, n}` with `lim_{t → +∞} minSoftPackingEnergy (n + k) n t`; the formal Lean theorems proved in this directory directly establish that soft-packing energy limit `lim_{t → +∞} minSoftPackingEnergy (n + k) n t = 4 k (k - 1)` (the AWGN error-probability reduction itself remains Theorem 2 of Zlatanov v1). Zlatanov established both endpoints (`k = 2` giving `8`, `k = n` giving `4 n (n - 1)`) and constructed a multiscale family giving the upper bound `≤ 4 k (k - 1)` for `2 ≤ k < n`, leaving the matching lower bound in the intermediate range `n ≥ 4`, `3 ≤ k ≤ n - 1` as **Conjecture 1 (`K*_{n+k, n} = 4 k (k - 1)`)**.

This directory provides a complete, sorry-free, standard-axiom Lean 4 formalization resolving **Zlatanov's Conjecture 1 in full generality** for every fixed `n ≥ 4` and `3 ≤ k ≤ n - 1`, reproving both endpoints (`2 ≤ k ≤ n`) by the same method, and extracting two reusable standalone mathematical proof engines (`GramEnergy.lean` and `NegativeGram.lean`).

## Modules

- `TruthMines/SphericalSoftPacking/Defs.lean`: Core definitions (`innerProd`, `SphericalCode`, `softPackingEnergy`, `minSoftPackingEnergy`) and basic inner-product / Cauchy–Schwarz / infimum lemmas.
- `TruthMines/SphericalSoftPacking/GramEnergy.lean`: **Standalone reusable discrete-geometry theorem** (`convex_kernel_gram_energy_lower_bound`): for every `r + 1 ≤ s`, every `x : Fin s → (Fin r → ℝ)`, and every convex, monotone, nonnegative `f : ℝ → ℝ`,
  ```text
  ∑_{a ≠ b} f (⟨x a, x b⟩) ≥ f 0 * (s - r) * (s - r - 1),
  ```
  with ReLU (`relu_gram_energy_lower_bound`) and exponential (`exp_gram_energy_lower_bound`) specializations proved via minimum-norm optimality on the compact convex hull, Carathéodory's theorem, Jensen's inequality, and vertex-peeling induction.
- `TruthMines/SphericalSoftPacking/NegativeGram.lean`: **Standalone elementary Z-matrix nullity and balanced-component decomposition** (`component_ker_strict_sign`, `prob_coord_le_half_of_sum_zero`, `buildBalancedDecomposition`): classifies the kernel of any unit-vector family `u` with nonpositive off-diagonal Gram matrix (`⟨u_i, u_h⟩ ≤ 0`) without invoking Perron–Frobenius theory, producing `s ≥ M - n` disjoint balanced components `V_a` with strictly positive probability vectors `p_a` (`p_a i ≤ 1 / 2`) forming an orthogonal basis of `ker (w ↦ ∑ i, w i • u i)`.
- `TruthMines/SphericalSoftPacking/UpperBound.lean`: Explicit constructive upper bound (`eventually_minSoftPackingEnergy_le`) for all `2 ≤ k ≤ n`: the fixed cross-polytope `crossPolytope n` at `k = n`, and Zlatanov's multiscale family `multiscaleCode` with `q(t) = (√t · √(√t))⁻¹ = t^(-3/4)` for `2 ≤ k < n`.
- `TruthMines/SphericalSoftPacking/SubspacePeeling.lean`: Finite-dimensional orthonormal frames (`exists_orthonormal_frame`), elementary Gordan separation via minimum-norm projection on the simplex (`gordan_separation_on_finset`, avoiding Hahn–Banach imports), and the Case A vertex-peeling lemma (`caseA_vertex_peeling`).
- `TruthMines/SphericalSoftPacking/LowerBound.lean`: Full asymptotic converse (`eventually_le_minSoftPackingEnergy`) for all `2 ≤ k ≤ n` via sequential compactness, the four-line `δ`-perturbed blockwise-log cross-cut inequality (`BoostState.sign_consistent_implies_star`), Case B dimension boosting via adjoint preimages (`BoostState.caseB_dimension_boost`), and peeling induction terminating on `D.s - d`.
- `TruthMines/SphericalSoftPacking/SubspaceCrossCut.lean`: **Standalone unconditional subspace cross-cut log-energy theorem** (`subspace_crosscut_log_energy_lower_bound`, resolving `SubspaceCrossCutLogEnergyLowerBound` without spherical geometry, compactness, or Gordan separation): constructs a saturated vector `α ∈ U_I` (`α a ≤ 1`, at least `d` coordinates equal to `1`) via rank-nullity (`caseB_exists_saturated_vector`), proves the bilinear Case B peeling bound `d ≤ ∑_{a ∈ I.erase b*} W b* a` (`caseB_vertex_peeling_bilinear`) and the sharp Case B log-energy bound `d (d + 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)` (`subspace_crosscut_log_energy_lower_bound_caseB`), and combines with `caseA_vertex_peeling` to obtain `d (d - 1) ≤ ∑_{a ≠ b} exp (H a b)` unconditionally for all subspaces `U ≤ ℝ^s`.
- `TruthMines/SphericalSoftPacking/Questions.lean`: Main theorem `tendsto_minSoftPackingEnergy_orthoplex`, plus `@[open_question, search_keys ...]` frontier declarations:
  - Settled: `ZlatanovConjecture1`, `OrthoplexSoftPackingLimit`, `ConvexKernelGramEnergyLowerBound`, `SubspaceCrossCutLogEnergyLowerBound`.
  - Open next questions: `FiniteScaleOrthoplexInfLowerBound`.

## Proof architecture

The central difficulty in the intermediate range `3 ≤ k ≤ n - 1`—especially in the rank-drop regime `3 ≤ k ≤ n - 2` (first appearing at `(n, k) = (5, 3)`)—is that the limiting nonpositive-Gram packing `u` can have strictly more than `k` balanced components (`s > k`) and a limiting kernel subspace `U_0 ≤ ℝ^s` of dimension `d < s` that may contain no nonzero nonnegative vector on the active subset `I` (**Case B**).

1. **Limiting Z-matrix decomposition (`NegativeGram.lean`)**: Along any sequence `(t_j, C_j)` with bounded energy and `t_j → +∞`, compactness yields a common subsequence along which `C_j → u` with `⟨u_i, u_h⟩ ≤ 0` (`i ≠ h`) and `exp(t_j ⟨c_i^{(j)}, c_h^{(j)}⟩) → L_{ih} ≥ 0`. The strictly-negative-correlation graph splits `Fin (n + k)` into mutually orthogonal components whose dependent components carry unique strictly positive probability vectors `p_a` with `p_a i ≤ 1 / 2`.
2. **Finite-real `δ`-perturbed cross-cut inequality (`LowerBound.lean`, Step 3)**: For any `δ > 0`, define `H_δ(a, b) = log ((M_{ab} + δ) / 4)` where `M_{ab} = ∑_{i ∈ V_a, h ∈ V_b} L_{ih}`. For any sign-changing `α ∈ U_I`, lifting `w^{(j)} → ∑_a α_a p_a` gives `0 ≤ ∑_{i ≠ h} w_i^{(j)+} w_h^{(j)-} log (X_{ih}^{(j)} + δ / 4)` for large `j`; passing `j → ∞` and applying concavity of `log` inside each block `(a, b)` using `p_a(i) p_b(h) ≤ 1 / 4` yields `0 ≤ ∑_{a, b ∈ I} max(0, α_a) max(0, -α_b) H_δ(a, b)`.
3. **Case B dimension boost (`LowerBound.lean`, Step 4)**: Whenever `U_I` has no nonzero nonnegative vector, `gordan_separation_on_finset` applied directly to `U_0` produces `u_vec ∈ orthoComp U_0` strictly positive on `I`. Lifting `u_vec` to `z_new ∈ ker(C_0) ∩ U_0^⊥`, projecting onto `orthoComp(ker A_j)`, and pulling back via the surjective adjoint `A_j^* : range A_j → orthoComp(ker A_j)` extracts a new orthogonal direction `v_new^{(j)}` that raises `dim ker A_j` by `+1` while staying inside `ker(C_0)` (proved directly from `‖C_j w_j‖² = ∑_l (⟨w_j, z_{j,l}⟩ / σ_{j,l})² → 0`).
4. **Peeling induction (`SubspacePeeling.lean` & `LowerBound.lean`, Steps 5–6)**: Because `dim U_0 = d` increases by `+1` on every Case B boost and reaches Case A automatically at `d = s`, the inner loop terminates on `s - d`. Once in Case A, `caseA_vertex_peeling` selects a minimal-support nonnegative vector `λ ∈ U_I`, applies the cross-cut inequality to `R λ + α` (`R → ∞`) and Jensen on `exp` to peel an active vertex `a* ∈ I` contributing at least `dim(U_I) - 1` to the off-diagonal sum. Inducting on `r_rem = k` and letting `δ → 0+` gives `∑_{i ≠ h} L_{ih} ≥ ∑_{a ≠ b} M_{ab} ≥ 4 k (k - 1)`.

## Prior-art check

An independent prior-art audit was conducted on `2026-11-30` (UTC) across arXiv, OpenAlex, Crossref, InspireHEP, GitHub code/issues/PRs (`tools/check_prior_art.py` with authenticated GitHub access), Palomar Registry, `lefttosolve2/open-math-agents`, `rainwangphy/aftd-platform`, and web search using queries `"2608.25805"`, `"Zlatanov"`, `"4k(k-1)"`, `"orthoplex-bound"`, `"soft-packing"`, `"K^*_{n+k,n}"`, and `"convex kernel Gram energy"`:

- **Source paper status**: `arXiv:2608.25805` remains at `v1` (`2026-08-26`, 0 citations on OpenAlex `W7204451756`).
- **Partial prior art found (explicitly credited)**: Xiaojian Zeng's repository [`ArtificialZeng/AI-Has-Taste`](https://github.com/ArtificialZeng/AI-Has-Taste) (`reproducible_source_code/BigWIN2/BW2-B40-P04`, dated September 2026) contains an unformalized 5-page LaTeX/PDF proof of the **single smallest case `(n, k) = (4, 3)` (`K*_{7, 4} = 24`)**. As also noted in independent verification, the same full-rank / weighted AM–GM mechanism extends directly along the `k = n - 1` line (`M = 2k + 1`, where `⌊M / 2⌋ = k` forces `s = k` and full limiting rank `n`), but breaks down whenever the limiting packing drops rank (`3 ≤ k ≤ n - 2`, first occurring at `(n, k) = (5, 3)` via `±e₁, …, ±e₄` where `s = 4 > 3 = k`).
- **What goes beyond prior art**: The full intermediate range `n ≥ 4`, `3 ≤ k ≤ n - 1`—and in particular the entire rank-drop regime `3 ≤ k ≤ n - 2` beginning at `(n, k) = (5, 3)`—had **0 hits** for any general public proof or Lean 4 formalization across all checked registries, as did the standalone convex-kernel Gram energy theorem (`GramEnergy.lean`).
- **Scope disclaimer**: A zero-hit search across public registries checks only indexed public sources as of `2026-11-30` and does not prove global novelty against unpublished or unindexed work.

## Next open questions (`#frontier`)

- `TruthMines.SphericalSoftPacking.FiniteScaleOrthoplexInfLowerBound`: Does `4 k (k - 1) ≤ minSoftPackingEnergy (n + k) n t` hold for every finite `t > 0` across `2 ≤ k ≤ n`, not only in the `t → +∞` limit? (For `k = n`, Zlatanov `arXiv:2608.25805v1` Theorem 4, Eq. 78 gives the exact finite-`t` value `4 n (n - 1) + 2 n exp(-t)` via Cohn–Kumar universal optimality of the cross-polytope.)

## Recently settled

- `TruthMines.SphericalSoftPacking.SubspaceCrossCutLogEnergyLowerBound`: Proved unconditionally in `TruthMines/SphericalSoftPacking/SubspaceCrossCut.lean` via the Case B saturated-vector lemma and bilinear vertex peeling (yielding the sharp bound `d (d + 1) ≤ ∑_{a ≠ b ∈ I} exp (H a b)` in Case B and `d (d - 1) ≤ ∑_{a ≠ b} exp (H a b)` in general, without spherical geometry).

## Reproduce

```sh
lake build TruthMines
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/Defs.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/GramEnergy.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/NegativeGram.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/UpperBound.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/SubspacePeeling.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/LowerBound.lean
python3 tools/verify_lean.py --json TruthMines/SphericalSoftPacking/SubspaceCrossCut.lean
python3 tools/verify_lean.py --json --theorem TruthMines.SphericalSoftPacking.zlatanovConjecture1_proved TruthMines/SphericalSoftPacking/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.SphericalSoftPacking.orthoplexSoftPackingLimit_proved TruthMines/SphericalSoftPacking/Questions.lean
python3 tools/verify_lean.py --json --theorem TruthMines.SphericalSoftPacking.subspaceCrossCutLogEnergyLowerBound_proved TruthMines/SphericalSoftPacking/Questions.lean
printf "import TruthMines\n#frontier\n" > /tmp/frontier_check.lean && lake env lean /tmp/frontier_check.lean
```
