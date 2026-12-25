# NavierStokes3DOrbitAndAPosteriori

The lattice and matrix results address Kiriukhin’s papers (arXiv:2603.23293v1 and
arXiv:2604.12188v1). The scalar estimates address Brunk, Giesselmann and Tscherpel
(arXiv:2509.25105v1).

## Main Results and Checked Scopes

1. **Affirmative Log-Free (`c = 0`) Settlement of Both Interpretations of Kiriukhin's Spherical
   Conjecture 13.5** (`OctahedralFourierLatticeAndSphericalConjecture.lean`):
   - Proves the exact closed-form octahedral orbit count `|O_N^cube| = Nat.choose (N + 3) 3 - 1`
     for all `N ≥ 0` (`card_orbitSet_cubicLattice`) and sharp orbit-size bounds `6 ≤ |O_h · k| ≤ 48`
     (`k ≠ 0`).
   - Resolves **both** statistics appearing in `arXiv:2603.23293v1` Conjecture 13.5 with cubic
     growth `Θ(N³)` (`c = 0`) across `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}` (`N ≥ 8`):
     * **Remark 11.1 / Table 6 maximum square-root row sum** (`maxOrbitTriadSqrtSum`, matching
       Table 6's `25.2` at `N = 2` where exact value is `25.21144...`):
       `(1 / 250) N³ ≤ maxOrbitTriadSqrtSum (sphericalLattice N) ≤ 30 N³`
       (`kiriukhin_conjecture_13_5_settled`), via `maxOrbitTriadSqrtSum D ≤ 20 (N + 1)³` on every
       `O_h`-invariant `D ⊆ Λ_N^cube` (`universal_octahedral_orbitTriadSqrtSum_le`).
     * **Remark 13.4 diagonal triad sum** (`diagonalOrbitTriadSum`, verified to equal `126` at
       `N = 2` in `diagonalOrbitTriadSum_sphericalLattice_radius_two`):
       `(1 / 170) N³ ≤ diagonalOrbitTriadSum (sphericalLattice N) ≤ 547 N³`
       (`kiriukhin_conjecture_diagonal_interpretation_settled`).

2. **Refutation of the Linear `O(N H)` Face-Patch Shell-Window Bound**
   (`FacePatchShellBarrierAndSymmetricStretching.lean`, `not_exists_linear_patchShellRadii_bound`):
   - Proves an elementary difference-of-squares / `gcd` lower bound on two-squares value diversity
     (`two_squares_diversity_lower_bound`) showing that Kiriukhin's verbatim normalized face patch
     `A_{r, (0, +1), 1}((0, 0, 1))` (`arXiv:2604.12188v1` Definition 4.2) spans at least
     `(N - 1)² / (5 (⌊log₂(2(N - 1))⌋ + 1)²) = Ω(N² / (log N)²)` distinct shell radii, strictly
     refuting the `#R_{f, H}(k) ≤ C (N H + 1)` claim in `arXiv:2603.23293v1` Proposition 3.12 and
     answering `arXiv:2604.12188v1` Remark 4.8 negatively.

3. **Uniform `s ≥ 1` Two-Sided Matrix Bounds, Remark 5.9, and Onsager `s = 1 / 3` Dichotomy for
   Kiriukhin's Printed Scalar-Dot Coefficient vs. Physical Fourier–Galerkin Convection**
   (`FacePatchShellBarrierAndSymmetricStretching.lean`):
   - For Kiriukhin's printed scalar-dot model triad coefficient
     `|k|² Re(conj(û_k) · [-i P(k)((k - p) (û_p · û_{k - p}))])` (`arXiv:2603.23293v1` §4.3;
     `arXiv:2604.12188v1` §5), proves `‖M_D(u)‖_∞ ≤ 2 M³`, `‖M_D(u)^T‖_∞ ≤ (7 / 3) M³`, and
     `ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (13 / 6) M³` for all `s ≥ 1` (`uniform_sobolev_ge_one_orbitStretching_bounds`),
     settles Remark 5.9 (`kiriukhin_remark_5_9_unit_enstrophy_worst_case_settled`), and proves
     `sup_{‖u‖_{H^s} ≤ M} ν_c*(N; u) = Θ(M³ N^(1 - 3s))` across `0 ≤ s ≤ 1`
     (`onsager_one_third_orbit_subcriticality_dichotomy`).
   - Separately formalizes the true physical Navier–Stokes convection tensor
     `-i P(k)[(û_p · (k - p)) û_{k - p}]` (`galerkinNavierStokesRHS`), and verifies on `{±e₁, ±e₂}`
     (`orthogonalCrossModeWitness`) that `galerkinNavierStokesRHS` evaluates to `-i e₃` at
     `k = e₁ + e₂` (`galerkinNavierStokesRHS_orthogonalCrossModeWitness`).

4. **Scalar Grönwall improvement**
   (`CriticalSpaceAPosterioriAndGlobalRestart.lean`):
   - Given the prefix stability inequality, under continuous `g₁, α ≥ 0` and integrable `g₂ ≥ 0` on `[0, T']` (noting that BGT Lemma 14
     allows integrable `g₂` and essentially bounded `α ∈ L^∞(0, T')`), proves the `2`-factor
     envelope-Grönwall stability estimate `sharpened_bgt_two_factor_criterion`, whose scalar
     left-hand side is `≤ 1 / 6` of BGT Condition (42) for positive A and M and `< 1 / 10` when `B₂ = 0 < B₁`
     (`bgt_condition42_strict_subsumption`).

Public specifications (`Claim.*`) live in [`Statement.lean`](Statement.lean) and their proved theorems (`kiriukhinSphericalIncidenceAndFacePatchResolution`, `deterministicOrbitStretchingAndOnsagerThreshold`, `sharpenedBGTConditionComparison`, and `sharpened_bgt_two_factor_criterion`) are exported in [`Solution.lean`](Solution.lean). Uniform finite-time Galerkin bounds for the physical Fourier–Galerkin ODE remain open.
