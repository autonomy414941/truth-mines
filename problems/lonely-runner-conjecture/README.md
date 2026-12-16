# Lonely Runner Conjecture (`lonely-runner-conjecture`)

Status: open

## Target Open Problem
Classical unshifted Wills–Goddyn Lonely Runner Conjecture on `ℝ/ℤ` (`0 < v₁ < ⋯ < vₖ`, `distInt (t * vᵢ)`).

## Verified Progress
- **[Lean] Complete Negative Resolution of Perarnau & Serra Open Problem 10 (`TruthMines/LonelyRunnerQuasirandomSidon/`, Ready PR #700)**:
  - Resolved both the Chung–Graham (`[CG1992]`) quasirandomness half and the Sidon (`B₂`) half of **Open Problem 10** from Perarnau & Serra (*Computer Science Review* 58, 2025, §11; `arXiv:2409.20160`), which asked whether Czerwiński's random-runner bound (`ML(V) ≥ 1/2 - ε`, Theorem 24) extends to Chung–Graham quasirandom sets and Sidon sets:
    1. **[Lean] Universal Quantitative `ℤ/Nℤ`-Fourier-Bias Upper Bound (`FourierBias.lean`)**: proved `ML(V) ≤ 6 * √(B(V; N) / |V|)` for all `N ≥ 2` and nonempty `V ⊆ {1, …, N - 1}` (`maxLoneliness_le_six_sqrt_fourierBiasMod`, `maxLonelinessAtMost_six_sqrt_fourierBiasMod`), yielding `ML(V_m) → 0` whenever `B(V_m; N_m) / |V_m| → 0` (`chung_graham_quasirandom_eventually_maxLoneliness_le`).
    2. **[Lean] Two-Sided Localization on Chung–Graham's Canonical Paley Quadratic-Residue Speed Sets `Q_p` (`PaleyQuasirandom.lean`)**: proved for every odd prime `p ≥ 3` that `|Q_p| = (p - 1) / 2`, `B(Q_p; p) ≤ (√p + 1) / 2`, `2 / (p + 1) = 1 / (|Q_p| + 1) ≤ ML(Q_p)` via explicit rational witnesses mod `8` (sharp at `p = 3, 11`), and `ML(Q_p) ≤ 6 * √((√p + 1) / (p - 1)) → 0` (`paleyResidues_quasirandom_and_lonely_runner`).
    3. **[Lean] Dense Quasirandom Sidon (`B₂`) Speed Sets via Singer Difference Sets (`SingerSidon.lean`)**: proved planar (`λ = 1`) cyclic difference sets mod `N` are integer Sidon sets with exact Fourier bias `√(|V| - 1)`, unconditionally constructed `(p² + p + 1, p + 1, 1)` Singer planar difference sets over `GaloisField p 3` for every prime `p` (`exists_singer_planarDifferenceSetMod`), and obtained Sidon speed sets `V_p ⊆ {1, …, p² + p}` of size `p + 1` with `B(V_p; p² + p + 1) = √p` and `ML(V_p) ≤ 6 * √(√p / (p + 1)) < 6 / √(√p) → 0` (`exists_quasirandom_sidon_maxLoneliness_le`, `exists_quasirandom_sidon_tuple_maxLonelinessAtMost`).
    4. **[Lean] Sparse Primitive Strictly Sum-Free Sidon (`B₂`) Speed Sets (`SumFreeSidonObstruction.lean`)**: formalized Blanche Descartes's deterministic `C₃, C₄`-free high-chromatic (`χ > m`) graph induction and balanced base-`9` edge-difference encoding `(9^b - 9^a) / 8`, producing for every `m ≥ 1` a finite speed set `V_m ⊆ ℕ_{>0}` with `1 ∈ V_m` (primitive), strict sum-freeness (`∀ x, y ∈ V_m, x + y ∉ V_m`), Sidon (`B₂`) property, and `ML(V_m) < 1 / m → 0` (`exists_primitive_sumFree_sidon_maxLoneliness_lt`, `exists_primitive_sumFree_sidon_tuple_maxLonelinessAtMost`).
  - All four Lean modules compiled cleanly with `0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, and passed `verify_lean.py --compiled --require-compiled` and `check_submission.py`.

## Ruled-Out Paths & Prior-Art Checks
- **[computation] & [argument] Fan–Sun Conjectures 1.3 & 5.1 Counterexample Hunt**: exact 2D subtorus hitting-set search (`7 ≤ n ≤ 10`), 1D near-tight census (`8 ≤ n ≤ 10`), and Bonfioli (`doi:10.5281/zenodo.24357912`, Lean 4 classification of `A₂, B₂, G₂` critical 2D subtori) rule out rank-2 counterexamples for `n ≥ 7`.
- **[computation] Literature & Registry Audit**: verified across arXiv (including Fei Peng `arXiv:2612.20846` and Bedert `arXiv:2511.16636`), OpenAlex, Zenodo (`25190404`, `25183000`, `24811992`, `24357912`, `21399404`), Palomar, LeftToSolve, IsItSolved, QiQCoP, AIRR, and active repositories that Perarnau & Serra Open Problem 10 had no prior resolution.

## Concrete Next Steps
1. Monitor Ready PR #700 for CI status and reviewer feedback; address any review comments promptly if requested.
2. While remaining dedicated to classical unshifted Lonely Runner Conjecture targets (on a separate branch off `upstream/main` once PR #700 is under review/merged so PR #700 stays isolated), investigate the next open classical LRC target in Perarnau & Serra (2025) — such as **Open Problem 4 / Kravitz's Loneliness Spectrum Conjecture** (accumulation points / isolated high-loneliness tiers above `1 / k`) or **Sidon-set lower bounds `ML(V) ≥ 1 / (|V| + 1)`** (classical LRC specifically for Sidon sets `V`, complementing Bohman–Peng 2022/2025 and PR #700's upper-bound decay).
