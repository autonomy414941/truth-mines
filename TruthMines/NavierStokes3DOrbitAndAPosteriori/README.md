# NavierStokes3DOrbitAndAPosteriori

Pure-kernel Lean 4 (`v4.35.0`, `0 sorry`, `0 native_decide`, standard axioms only) advances on the
3D incompressible Navier–Stokes equations (`navier-stokes-3d` and
`navier-stokes-3d-a-posteriori-strong-solutions`), settling open questions and tightening
quantitative thresholds across Oleg Kiriukhin's 2026 octahedral orbit-level Fourier–Galerkin
program (`arXiv:2603.23293v1`, `arXiv:2604.12188v1`), Aaron Brunk, Jan Giesselmann, and Tabea
Tscherpel's critical-`L³` a posteriori existence theory (`arXiv:2509.25105v1`), and discretely
self-similar 3D blowup profile analysis.

## Main New Results

1. **Affirmative Log-Free (`c = 0`) Settlement of Kiriukhin's Spherical-Truncation Conjecture 13.5**
   (`OctahedralFourierLatticeAndSphericalConjecture.lean`, `kiriukhin_conjecture_13_5_settled`):
   - Proves the exact closed-form octahedral orbit count `|O_N^cube| = Nat.choose (N + 3) 3 - 1`
     for all `N ≥ 0` (`card_orbitSet_cubicLattice`) and sharp orbit-size bounds `6 ≤ |O_h · k| ≤ 48`
     (`k ≠ 0`).
   - Establishes a universal global orbit-space Cauchy–Schwarz inequality
     `max_{α ∈ O(D)} ∑_{β ∈ O(D)} √Γ^D(α, β) ≤ 20 (N + 1)³` for **every** `O_h`-invariant finite
     truncation `D ⊆ Λ_N^cube` (`universal_octahedral_orbitTriadSqrtSum_le`), upgrading
     `arXiv:2604.12188v1` Proposition 4.9 from `O(N^(4 + ε))` to log-free `O(N³)` and proving
     `(1 / 250) N³ ≤ S^sph(N) ≤ 30 N³` for all `N ≥ 8` on `Λ_N^sph = {k ∈ ℤ³ \ {0} : |k|² ≤ N²}`.

2. **Refutation of the Linear `O(N H)` Face-Patch Shell-Window Bound**
   (`FacePatchShellBarrierAndSymmetricStretching.lean`, `not_exists_linear_patchShellRadii_bound`):
   - Proves an elementary difference-of-squares / `gcd` lower bound on two-squares value diversity
     (`two_squares_diversity_lower_bound`) showing that Kiriukhin's verbatim normalized face patch
     `A_{r, (0, +1), 1}((0, 0, 1))` (`arXiv:2604.12188v1` Definition 4.2) spans at least
     `(N - 1)² / (5 (⌊log₂(2(N - 1))⌋ + 1)²) = Ω(N² / (log N)²)` distinct shell radii, strictly
     refuting the `#R_{f, H}(k) ≤ C (N H + 1)` claim in `arXiv:2603.23293v1` Proposition 3.12 and
     answering `arXiv:2604.12188v1` Remark 4.8 negatively.

3. **Exact Leray-Depleted Uniform `s ≥ 1` Two-Sided Stretching Bounds, Settlement of Remark 5.9,
   and Exact Onsager `s = 1 / 3` Deterministic Subcriticality Threshold**
   (`FacePatchShellBarrierAndSymmetricStretching.lean`):
   - Exploiting `conj(û_k) · P(k)[q (û_p · û_q)] = -(conj(û_k) · p)(û_p · û_q)` (`k · û_k = 0`,
     `q = k - p`), `ℓ²` convolution AM-GM, and `6 ≤ |α| ≤ 48`, proves uniform-in-`N` and
     uniform-in-`s` bounds `‖M_D(u)‖_∞ ≤ 2 M³`, `‖M_D(u)^T‖_∞ ≤ (7 / 3) M³`, and
     `ρ(V_D(u)) ≤ ‖V_D(u)‖_∞ ≤ (13 / 6) M³` for **all `s ≥ 1`** on **every** `O_h`-invariant `D`
     (`uniform_sobolev_ge_one_orbitStretching_bounds`), lowering the uniform Sobolev threshold by a
     full derivative from `s > 2` to `s = 1`, removing the `s < 3` cap of `arXiv:2604.12188v1`
     Remark 6.4, closing the column-sum / symmetric-part problem of Remarks 5.3 & 6.6, and settling
     `arXiv:2603.23293v1` Remark 5.9 (`kiriukhin_remark_5_9_unit_enstrophy_worst_case_settled`).
   - Across `0 ≤ s ≤ 1`, constructs an explicit 6-mode divergence-free, Hermitian reality-symmetric
     field proving `sup_{‖u‖_{H^s} ≤ M} ν_c*(N; u) = Θ(M³ N^(1 - 3s))`, identifying the exact
     Onsager exponent `s > 1 / 3` as necessary and sufficient for deterministic orbit-level
     subcriticality (`onsager_one_third_orbit_subcriticality_dichotomy`, improving `s > 3 / 2`).

4. **Sharpened (`> 10×`) Critical-`L³` A Posteriori Criterion & Multi-Window Globalisation Without
   Smallness** (`CriticalSpaceAPosterioriAndGlobalRestart.lean`):
   - Replaces Brunk–Giesselmann–Tscherpel Condition (42) (`arXiv:2509.25105v1` Theorem 15, factor `8`)
     with an exact envelope-Grönwall `2`-factor criterion (`sharpened_bgt_two_factor_criterion`)
     whose threshold is `≤ 1 / 6` of BGT Condition (42) universally and `< 1 / 10` in the pure
     critical-`L³` regime (`bgt_condition42_strict_subsumption`), and couples multi-window
     restarting across the Leray dissipation horizon `T_hor > E₀ / (ν ε_crit)` to certify global
     strong existence on `[0, ∞)` without initial-data smallness
     (`multiwindow_aposteriori_global_strong_solution`, `aposteriori_enstrophy_handover_certificate`).

5. **Exact `L²(ℝ³)` Dichotomy for `Λ`-Periodic Discretely Self-Similar Profiles & Minimum Forcing
   Barrier** (`SelfSimilarProfileScalingDichotomy.lean`):
   - Proves exact `λ^(p - 3)` Lebesgue scaling on `ℝ³` (`p = 3` unique scale-invariant norm),
     forcing `∫_{ℝ³} |u(t_n, x)|² dx = exp(-(τ₀ + n Λ)) ∫_{ℝ³} |U(τ₀, y)|² dy` along epochs
     `t_n = T* - exp(-2(τ₀ + n Λ))`, ancient bounded-energy vanishing (`n → -∞`), total forward
     kinetic-energy extinction (`n → +∞`), and `∫_0^{T*} ‖f(s)‖_{L²}² ds ≥ 2 ν ε_crit` from rest.
