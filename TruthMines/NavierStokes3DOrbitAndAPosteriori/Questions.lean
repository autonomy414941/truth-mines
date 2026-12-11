import TruthMines.Frontier
import TruthMines.NavierStokes3DOrbitAndAPosteriori.OctahedralFourierLatticeAndSphericalConjecture
import TruthMines.NavierStokes3DOrbitAndAPosteriori.FacePatchShellBarrierAndSymmetricStretching
import TruthMines.NavierStokes3DOrbitAndAPosteriori.CriticalSpaceAPosterioriAndGlobalRestart
import TruthMines.NavierStokes3DOrbitAndAPosteriori.SelfSimilarProfileScalingDichotomy

/-!
# Named Questions and Frontier for 3D Navier–Stokes Orbit Stretching and A Posteriori Strong Solutions

This module registers for `#frontier` both the settled pure-kernel advances/obstructions and the
remaining open frontier questions for the 3D incompressible Navier–Stokes equations (`navier-stokes-3d`
and `navier-stokes-3d-a-posteriori-strong-solutions`).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokes3DOrbitAndAPosteriori

/-! ## Settled conjectures, threshold upgrades, and methodological obstructions -/

/-- **Log-Free (`c = 0`) Settlement of Kiriukhin's Spherical-Truncation Conjecture 13.5 and
Refutation of the Linear `O(N H)` Face-Patch Shell-Window Bound**:
1. For the spherical 3D Navier–Stokes truncation `Λ_N^sph` (`N ≥ 8`),
   `(1 / 250) N³ ≤ S^sph(N) ≤ 30 N³` (`arXiv:2603.23293v1` Conjecture 13.5 settled with `c = 0`),
   and `|O_N^cube| = Nat.choose (N + 3) 3 - 1` for all `N ≥ 0`;
2. No linear shell-window bound `#R_{f, H}(k) ≤ C (N H + 1)` holds across `Λ_N^cube`
   (refuting the `Lemma A.4` step of `arXiv:2603.23293v1` Proposition 3.12 and answering
   `arXiv:2604.12188v1` Remark 4.8 negatively). -/
@[open_question, search_keys "Navier-Stokes" "Kiriukhin" "2603.23293" "2604.12188" "Conjecture 13.5" "octahedral orbit"]
def KiriukhinSphericalIncidenceAndFacePatchResolution : Prop :=
  (∀ N : ℕ, (orbitSet (cubicLattice N)).card = Nat.choose (N + 3) 3 - 1) ∧
  (∀ N : ℕ, 8 ≤ N →
    ((1 : ℝ) / 250) * (N : ℝ) ^ 3 ≤ maxOrbitTriadSqrtSum (sphericalLattice N) ∧
    maxOrbitTriadSqrtSum (sphericalLattice N) ≤ 30 * (N : ℝ) ^ 3) ∧
  (¬ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ k ∈ cubicLattice N, ∀ f : BoxFace, ∀ j : ℕ, 2 ^ j ≤ N →
      ((activePatchShellRadii N k f (2 ^ j)).card : ℝ) ≤
        C * ((N * (2 ^ j) + 1 : ℕ) : ℝ))

theorem kiriukhinSphericalIncidenceAndFacePatchResolution_proved :
    KiriukhinSphericalIncidenceAndFacePatchResolution :=
  ⟨card_orbitSet_cubicLattice,
   fun _ hN => kiriukhin_conjecture_13_5_settled hN,
   not_exists_linear_patchShellRadii_bound⟩

/-- **Uniform `s ≥ 1` Two-Sided Symmetrized Stretching Bounds, Settlement of Remark 5.9, and Exact
Onsager `s = 1 / 3` Deterministic Orbit-Subcriticality Dichotomy**
(`arXiv:2604.12188v1` Theorem 6.5, Remarks 5.3, 6.4 & 6.6; `arXiv:2603.23293v1` Theorem 7.2 &
Remark 5.9). -/
@[open_question, search_keys "Navier-Stokes" "orbit stretching matrix" "2603.23293" "2604.12188" "Onsager exponent" "Leray depletion"]
def DeterministicOrbitStretchingAndOnsagerThreshold : Prop :=
  (∀ (D : Finset Wavevector), IsOctahedralTruncation D →
    ∀ (s M : ℝ), 1 ≤ s → 0 ≤ M →
    ∀ (u : FourierVelocity), IsDivergenceFree D u → sobolevNormSq D s u ≤ M ^ 2 →
      orbitMatrixInfNorm D (rawOrbitTransfer D u) ≤ 2 * M ^ 3 ∧
      orbitColumnInfNorm D (rawOrbitTransfer D u) ≤ (7 / 3) * M ^ 3 ∧
      orbitMatrixInfNorm D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3 ∧
      orbitSymSpectralRadius D (symOrbitStretching D u) ≤ (13 / 6) * M ^ 3) ∧
  ((∀ N : ℕ, 1 ≤ N → ∀ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u → totalEnstrophy (cubicLattice N) u ≤ 1 →
      orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) u) ≤
        (13 / 3) * Real.sqrt 2 ∧
      criticalThresholdRatio N (cubicLattice N) u ≤ ((13 / 3) * Real.sqrt 2) / ((N : ℝ) ^ 2)) ∧
   (∀ N : ℕ, 2 ≤ N → ∃ u : FourierVelocity,
      IsDivergenceFree (cubicLattice N) u ∧ IsRealitySymmetric (cubicLattice N) u ∧
      totalEnstrophy (cubicLattice N) u ≤ 1 ∧
      Real.sqrt 2 / 10500 ≤
        orbitSymSpectralRadius (cubicLattice N) (symOrbitStretching (cubicLattice N) u))) ∧
  (∀ (N : ℕ), 2 ≤ N → ∀ (s M : ℝ), 0 ≤ s → s ≤ 1 → 0 ≤ M →
    (∀ u : FourierVelocity, IsDivergenceFree (cubicLattice N) u →
      sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 →
      criticalThresholdRatio N (cubicLattice N) u ≤
        (52 / 3) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s))) ∧
    (∃ u : FourierVelocity, IsDivergenceFree (cubicLattice N) u ∧
      IsRealitySymmetric (cubicLattice N) u ∧ sobolevNormSq (cubicLattice N) s u ≤ M ^ 2 ∧
      (1 / 21000) * M ^ 3 * ((N : ℝ) ^ (1 - 3 * s)) ≤
        criticalThresholdRatio N (cubicLattice N) u))

theorem deterministicOrbitStretchingAndOnsagerThreshold_proved :
    DeterministicOrbitStretchingAndOnsagerThreshold :=
  ⟨fun _ hD _ _ hs hM _ hdiv hsob =>
     uniform_sobolev_ge_one_orbitStretching_bounds hD hs hM hdiv hsob,
   kiriukhin_remark_5_9_unit_enstrophy_worst_case_settled,
   fun _ hN _ _ hs0 hs1 hM =>
     onsager_one_third_orbit_subcriticality_dichotomy hN hs0 hs1 hM⟩

/-- **Sharpened (`> 10×`) Critical-`L³` A Posteriori Criterion, Multi-Window Global Strong
Existence Without Smallness, and Discretely Self-Similar `L²(ℝ³)` Energy Dichotomy**
(`arXiv:2509.25105v1` Condition (42); unforced discretely self-similar profile barrier). -/
@[open_question, search_keys "Navier-Stokes" "2509.25105" "Brunk Giesselmann Tscherpel" "a posteriori strong solutions" "discrete self-similar"]
def SharpenedCriticalL3APosterioriAndSelfSimilarDichotomy : Prop :=
  (∀ (T' B₁ B₂ A M : ℝ), 0 ≤ T' → 0 ≤ B₁ → 0 ≤ B₂ → 0 < A → 0 < M →
    sharpenedBGTConditionLHS T' B₁ B₂ A M ≤ ((1 : ℝ) / 6) * bgtCondition42LHS T' B₁ B₂ A M ∧
    (B₂ = 0 → 0 < B₁ →
      sharpenedBGTConditionLHS T' B₁ 0 A M < ((1 : ℝ) / 10) * bgtCondition42LHS T' B₁ 0 A M)) ∧
  (∀ (traj : UnforcedPeriodicNSTrajectory) (K : ℕ) (hK : 1 ≤ K)
      (W : Fin K → SharpenedAPosterioriWindow traj),
    (W ⟨0, by omega⟩).t₀ = 0 →
    (∀ (k : ℕ) (hk : k + 1 < K),
      (W ⟨k + 1, hk⟩).t₀ ≤ (W ⟨k, Nat.lt_of_succ_lt hk⟩).t₁) →
    traj.E₀ / (traj.ν * traj.ε_crit) < (W ⟨K - 1, by omega⟩).t₁ →
    ∀ T : ℝ, 0 ≤ T → traj.IsStrongUpTo T) ∧
  (∀ (TStar τ₀ Λ E_max : ℝ) (U : ℝ → Space3D → Space3D),
    0 < Λ → (∀ τ : ℝ, U (τ + Λ) = U τ) →
    (∀ n : ℤ,
      (∫ x : Space3D,
        euclidNormSq3D (discreteSelfSimilarVelocity TStar U (selfSimilarEpoch TStar τ₀ Λ n) x)) ≤
          E_max) →
    (∫ y : Space3D, euclidNormSq3D (U τ₀ y)) = 0)

theorem sharpenedCriticalL3APosterioriAndSelfSimilarDichotomy_proved :
    SharpenedCriticalL3APosterioriAndSelfSimilarDichotomy :=
  ⟨fun _ _ _ _ _ hT' hB₁ hB₂ hA hM => bgt_condition42_strict_subsumption hT' hB₁ hB₂ hA hM,
   fun traj _ hK W hstart hchain hhor =>
     multiwindow_aposteriori_global_strong_solution traj hK W hstart hchain hhor,
   fun _ _ _ _ _ hΛ hper hbound =>
     ancient_bounded_energy_discrete_selfSimilar_zero hΛ hper hbound⟩

/-! ## Open frontier questions -/

/-- **Unforced 3D Periodic Navier–Stokes Uniform-in-`N` Galerkin Enstrophy and Orbit-Stretching
Boundedness Problem** (`arXiv:2603.23293v1` Theorem 10.2 & Remark 10.6; `arXiv:2604.12188v1` §5–6;
Millennium unforced periodic smooth regularity in the `O_h`-reduced Fourier–Galerkin ODE
formulation):
For every viscosity `ν > 0`, every finite horizon `T > 0`, and every smooth (`H^m(𝕋³)` for all
`m ∈ ℕ`), mean-zero, divergence-free, Hermitian reality-symmetric initial Fourier velocity field
`u₀` on `𝕋³`, does there exist a uniform bound `B : ℝ` (independent of the cutoff `N ≥ 1`) such
that every cubic Fourier–Galerkin Navier–Stokes ODE trajectory `u_N : ℝ → FourierVelocity` on
`[0, T]` starting from the truncated initial field `P_N u₀` satisfies
`totalEnstrophy (cubicLattice N) (u_N t) ≤ B` and
`orbitMatrixInfNorm (cubicLattice N) (symOrbitStretching (cubicLattice N) (u_N t)) ≤ B`
for all `t ∈ [0, T]`? -/
@[open_question, search_keys "3D Navier-Stokes" "global regularity" "Millennium problem" "orbit-level continuation" "2603.23293"]
def NavierStokes3DUniformOrbitStretchingIntegrabilityQuestion : Prop :=
  ∀ (ν T : ℝ), 0 < ν → 0 < T →
    ∀ (u₀ : FourierVelocity),
      u₀ 0 = 0 →
      (∀ k : Wavevector, k ≠ 0 → ∑ j : Fin 3, (k j : ℂ) * u₀ k j = 0) →
      (∀ (k : Wavevector) (j : Fin 3), u₀ (-k) j = starRingEnd ℂ (u₀ k j)) →
      (∀ m : ℕ, ∃ C : ℝ, ∀ N : ℕ, sobolevNormSq (cubicLattice N) (m : ℝ) u₀ ≤ C) →
      ∃ B : ℝ, ∀ (N : ℕ), 1 ≤ N →
        ∀ (u_N : ℝ → FourierVelocity),
          (∀ (k : Wavevector) (j : Fin 3),
            u_N 0 k j = if k ∈ cubicLattice N then u₀ k j else 0) →
          (∀ t ∈ Set.Icc 0 T, ∀ (k : Wavevector) (j : Fin 3),
            HasDerivAt (fun s : ℝ => (u_N s k j).re)
              (galerkinNavierStokesRHS ν (cubicLattice N) (u_N t) k j).re t ∧
            HasDerivAt (fun s : ℝ => (u_N s k j).im)
              (galerkinNavierStokesRHS ν (cubicLattice N) (u_N t) k j).im t) →
          ∀ t ∈ Set.Icc 0 T,
            totalEnstrophy (cubicLattice N) (u_N t) ≤ B ∧
            orbitMatrixInfNorm (cubicLattice N)
              (symOrbitStretching (cubicLattice N) (u_N t)) ≤ B

/-- **Unconditional Multi-Window A Posteriori Certifiability for Large-Data Unforced 3D
Navier–Stokes** (`arXiv:2509.25105v1`, frontier ID `navier-stokes-3d-a-posteriori-strong-solutions`):
Does every unforced 3D periodic Navier–Stokes trajectory `traj` with arbitrary finite initial
kinetic energy `E₀ ≥ 0` admit a finite chain of `K ≥ 1` computable `SharpenedAPosterioriWindow`
certificates reaching beyond the Leray dissipation horizon `E₀ / (ν · ε_crit)`? -/
@[open_question, search_keys "Navier-Stokes" "a posteriori strong solutions" "2509.25105" "large initial data" "multi-window certificate"]
def NavierStokes3DLargeDataMultiWindowCertifiabilityQuestion : Prop :=
  ∀ (traj : UnforcedPeriodicNSTrajectory),
    ∃ (K : ℕ) (hK : 1 ≤ K) (W : Fin K → SharpenedAPosterioriWindow traj),
      (W ⟨0, by omega⟩).t₀ = 0 ∧
      (∀ (k : ℕ) (hk : k + 1 < K),
        (W ⟨k + 1, hk⟩).t₀ ≤ (W ⟨k, Nat.lt_of_succ_lt hk⟩).t₁) ∧
      traj.E₀ / (traj.ν * traj.ε_crit) < (W ⟨K - 1, by omega⟩).t₁

end TruthMines.NavierStokes3DOrbitAndAPosteriori
