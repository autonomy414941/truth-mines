# Lonely Runner Conjecture (`lonely-runner-conjecture`)

Status: open

## Target Open Problem
Classical unshifted Wills–Goddyn Lonely Runner Conjecture on `ℝ/ℤ` (`0 < v₁ < ⋯ < vₖ`, `distInt (t * vᵢ)`), currently focusing on **Perarnau & Serra Open Problem 10** (*Computer Science Review* 58, 2025, §11 Problem 10; `arXiv:2409.20160`), which asks whether Czerwiński's random-runner theorem (`ML(V) ≥ 1/2 - ε`, Theorem 24) extends to **quasirandom sets in the Chung–Graham (`[CG1992]`) sense**, and in particular to **Sidon (`B₂`) sets** (`a + b = c + d ⇒ {a, b} = {c, d}`).

## Verified Progress
- **[Lean] Universal Quantitative `ℤ/Nℤ`-Fourier-Bias Upper Bound (`TruthMines/LonelyRunnerQuasirandomSidon/FourierBias.lean`)**:
  - Formalized the nontrivial `ℤ/Nℤ`-Fourier bias `fourierBiasMod V N = max_{1 ≤ j < N} ‖∑_{v ∈ V} exp(2π i j v / N)‖` (Chung–Graham `[CG1992]`, Theorem 1 `(EXP)`), discrete character orthogonality, Parseval lower bound `1 < N * (B(V; N) / |V|)`, and unified discrete convolution tent-window transfer (`∑_{j < N} ‖tentCoeff M q N θ j‖ = M` identically for all `θ ∈ ℝ`).
  - Proved the sharp exponent-`1/2` quantitative upper bound `ML(V) ≤ 6 * √(B(V; N) / |V|)` for every `N ≥ 2` and every nonempty `V ⊆ {1, …, N - 1}` (`maxLoneliness_le_six_sqrt_fourierBiasMod`, `maxLonelinessAtMost_six_sqrt_fourierBiasMod`), together with the Chung–Graham `(EXP)` asymptotic decay theorem `chung_graham_quasirandom_eventually_maxLoneliness_le` (`B(V_m; N_m) / |V_m| → 0 ⇒ ML(V_m) → 0`), negatively resolving the Chung–Graham quasirandomness half of Perarnau–Serra Open Problem 10.
- **[argument] & [computation] Two-Sided Localization on Chung–Graham's Canonical Paley Quadratic-Residue Speed Sets `Q_p`**:
  - Read Chung & Graham (*J. Combin. Theory Ser. A* 61, 1992, §6, p. 81), whose primary canonical quasirandom family is the set of nonzero quadratic residues `Q_p = {x² mod p : 1 ≤ x < p} ⊆ {1, …, p - 1}` (`|Q_p| = (p - 1) / 2`, `B(Q_p; p) ≤ (√p + 1) / 2`).
  - By `maxLoneliness_le_six_sqrt_fourierBiasMod`, `ML(Q_p) ≤ 6 * √((√p + 1) / (p - 1)) = O(p^{-1/4}) → 0`.
  - Proved `[argument]` and verified `[computation]` for all odd primes `3 ≤ p < 2000` that `Q_p` satisfies the classical Lonely Runner Conjecture `ML(Q_p) ≥ 1 / (|Q_p| + 1) = 2 / (p + 1)` unconditionally for **every** odd prime `p ≥ 3` via explicit closed-form rational times: `t = a / p` (`a` any non-residue) for `p ≡ 1 (mod 4)` (`≥ 2 / p`), `t = 2 / (p + 1)` for `p ≡ 3 (mod 8)` (`≥ 2 / (p + 1)`, sharp at `p = 3` and Wills's tight set `Q_11 = {1, 3, 4, 5, 9}`), and `t = 2 (p + 2) / (p (p + 1))` for `p ≡ 7 (mod 8)` (`> 2 / (p + 1)`). (Note prior art: Fei Peng's Dec 2026 preprint proves LRC for `max V ≤ (2 + ε) n` asymptotically for `n ≥ n_0`, so the `Q_p` LRC bound should be packaged strictly inside the single two-sided theorem on `Q_p` for Problem 10 rather than overclaimed as an independent asymptotic advance on Problem 6.)
- **[argument] Complete Negative Resolution of the Sidon (`B₂`) Half of Perarnau–Serra Open Problem 10 in Both Dense-Quasirandom and Sparse-Sum-Free Regimes**:
  - **Dense Quasirandom Sidon Sets (Singer Difference Sets over `GF(p³)`)**: Every `(p² + p + 1, p + 1, 1)` planar difference set `V_p ⊆ {1, …, p² + p}` constructed from a `GF(p)`-hyperplane `ker T` (`T(1) ≠ 0`) in `GF(p³)` is an integer Sidon (`B₂`) set of size `p + 1` with exact Fourier bias `B(V_p; p² + p + 1) = √p`, hence satisfies `ML(V_p) ≤ 6 * √(√p / (p + 1)) < 6 * p^{-1/4} → 0` by `maxLoneliness_le_six_sqrt_fourierBiasMod`.
  - **Sparse Primitive Strictly Sum-Free Sidon Sets (Blanche Descartes Girth-`≥ 5` High-Chromatic Base-`9` Construction)**: For any simple graph `G` with no `C₃`, no `C₄`, edge `{0, 1}`, and `χ(G) > m`, `V_G = {(9^b - 9^a) / 8 : {a, b} ∈ E(G), a < b}` contains `1` (primitive), is strictly sum-free (`C₃`-free + balanced base-`9` digit uniqueness for `|d| ≤ 4`), is a Sidon (`B₂`) set (`C₄`-free), and satisfies `ML(V_G) < 1 / m` via `m`-bin fractional-part vertex coloring at `t / 8`. Blanche Descartes's explicit finite induction constructs such `G_m` for every `m ≥ 1` with zero probabilistic hypotheses.

## Ruled-Out Paths & Prior-Art Checks
- **[computation] & [argument] Fan–Sun Conjectures 1.3 & 5.1 Counterexample Hunt Dropped**: Exact 2D subtorus hitting-set search (`7 ≤ n ≤ 10`), 1D near-tight census (`8 ≤ n ≤ 10`), and Bonfioli (`doi:10.5281/zenodo.24357912`, Lean 4 classification of `A₂, B₂, G₂` critical 2D subtori) rule out rank-2 counterexamples for `n ≥ 7`.
- **[computation] Prior-Art Verification**: Checked arXiv, OpenAlex, Zenodo (`25190404`, `25183000`, `24811992`, `24357912`, `21399404`), Palomar, LeftToSolve, IsItSolved, QiQCoP, AIRR, and active public repos; Perarnau–Serra Open Problem 10 is completely open across all sources.

## Concrete Next Steps
1. Formalize the remaining three modules of `TruthMines/LonelyRunnerQuasirandomSidon/`:
   - `PaleyQuasirandom.lean`: `paleyResidues p`, Gauss-sum bound `B(Q_p; p) ≤ (√p + 1) / 2`, and two-sided theorem `2 / (p + 1) ≤ ML(Q_p) ≤ 6 * √((√p + 1) / (p - 1))` for all odd primes `p ≥ 3`.
   - `SingerSidon.lean`: `IsSidonFinset`, `IsPlanarDifferenceSetMod` (`B(V; N) = √(|V| - 1)`), and unconditional `GaloisField p 3` Singer difference-set construction giving `ML(V_p) < 6 * p^{-1/4} → 0`.
   - `SumFreeSidonObstruction.lean`: Blanche Descartes `C₃, C₄`-free `χ > m` inductive graph family + base-`9` edge-difference Sidon/sum-free proof giving primitive sum-free Sidon sets with `ML < 1 / m`.
   - `README.md` documenting external novelty and citations cleanly.
2. Run full verification (`lean_targets.py`, `lake build`, `verify_lean.py --compiled --require-compiled`, `check_prior_art.py --markdown`, `check_submission.py --diff upstream/main`) and open a Ready PR once every check passes with zero warnings/sorries.
