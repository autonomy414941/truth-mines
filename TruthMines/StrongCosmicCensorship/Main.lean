module

public import TruthMines.StrongCosmicCensorship.PolarizedSzekeresVacuum

/-!
# Future Sobolev Extension Spectra of Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum Metrics in Szekeres Form and Polarized Double-Null Curvature Obstructions (`2 < p < ∞`)

Main entry point for `TruthMines.StrongCosmicCensorship`, determining exact half-open `[1, p_*)`
(`p_* ∈ (2, ∞)`) and closed `[1, p_*]` (`p_* ∈ [2, ∞)`, including `[1, 2]` at `p_* = 2`) future
continuous Sobolev extension spectra for four-dimensional expanding polarized `G₂`-symmetric pure
Einstein vacuum (`IsVacuum`) metrics in local Szekeres double-null coordinate form with trivial
lowered Riemann bivector kernel and zero parallel or curvature-kernel tangent vectors, supported by
a polarized double-null tidal curvature blow-up obstruction to future `C⁰ ∩ W^{1,p}_{loc}`
Lorentzian extensions across `2 < p < ∞` under dual-exponent `L^{p/(p-1)}` covariant frame
connection bounds (`p / (p - 1) ∈ (1, 2)`).

## Summary of Main Theorems

1. **Main Theorems 1A & 1B — Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum
   Metrics in Szekeres Form Realizing `[1, p_*)` (`p_* > 2`) and `[1, p_*]` (`p_* ≥ 2`, Including
   `[1, 2]` at `p_* = 2`)
   (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`,
   `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`)**:
   Via Euler–Poisson–Darboux kernel superpositions on `futureHorizonDomain4`
   `(-1, +∞)_u × (-1, 0)_v × ℝ²`, for every `p_* ∈ (2, ∞)` (half-open `Set.Ico 1 p_star`, `α = 0`)
   and every `p_* ∈ [2, ∞)` (closed `Set.Icc 1 p_star`, `α = 2 / p_*`, yielding `Set.Icc 1 2` at
   `p_* = 2`), `(futureHorizonDomain4, polarizedSzekeresVacuumMetric4 p_star α h)` is an exact
   four-dimensional pure Einstein vacuum (`IsVacuum`) spacetime matching the local Szekeres
   double-null coordinate matrix `polarizedSzekeresMetric4`
   (`-4 e^{2η} du dv + (3 + u + v)(e^{-2ψ} dx² + e^{2ψ} dy²)`), whose `6 × 6` lowered Riemann
   bivector operator at `szekeresRefPoint4 = (0, -1/2, 0, 0)` has trivial kernel and whose
   intrinsic Levi-Civita curvature operator at `szekeresRefPoint4` annihilates no nonzero tangent
   vector (so no nonzero parallel vector field or parallel 2-form exists near `szekeresRefPoint4`,
   excluding the parallel-null-vector Rosen plane-wave class `-2 du dV + γ_{ij}(V) dx^i dx^j` of
   Y. Li, `hexagon:2612.02652v1`, Theorem 1.2, p. 2), and whose future continuous Sobolev extension
   spectrum across the maximal `C^∞` atlas equals `Set.Ico 1 p_star` (respectively
   `Set.Icc 1 p_star`). With the future time orientation `∂_u + ∂_v`, the transverse area factor
   `3 + u + v` increases strictly to the future in both null directions on `u ∈ (-1, +∞)` (timelike
   area gradient), so these are expanding polarized `G₂`-symmetric vacuum regions (polarized
   Gowdy-type) with two
   commuting spatial Killing fields `∂_x, ∂_y`, not focusing colliding-plane-wave spacetimes.
   Along `v ↑ 0`, the `v`-derivatives of the spatial Killing-field metric coefficients obey
   `O((-v)^{-1/p_*})` in the half-open `α = 0` branch and
   `O((-v)^{-1/p_*} (4 - log(-v))^{-2/p_*}) = o((-v)^{-1/p_*})` in the closed `α = 2 / p_*` branch.
   Every model in this family contains `2` in its spectrum (hence is future
   `C⁰ ∩ W^{1,2}_{loc}`-extendible and future `C⁰ ∩ W^{1,p}_{loc}`-inextendible for `p > p_*`, or
   `p ≥ p_*` when `α = 0`).

2. **Main Theorem 2 — Polarized Double-Null Tidal Curvature Obstruction Across `2 < p < ∞` Under
   Dual-Exponent `L^{p/(p-1)}` Connection Bounds
   (`polarized_double_null_curvature_obstruction_W1p`,
   `not_isFutureC0W1pLocExtendible4_of_tidalBlowUp`)**:
   Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold satisfying
   `HasCompactCausalDiamonds4 g T` and equipped with an
   `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))` (`2 < p < ∞`, dual exponent
   `p / (p - 1) ∈ (1, 2)`): global double-null optical functions `V_opt ∈ (-V_max, 0)` (with
   `dV_opt > 0` on future-timelike vectors, `hdV_pos_on_future`) and `U_aff > 0` with
   `w₀ = -lam_lapse dU_aff` (`hw₀_collinear`) and positive lapse bounded above by a continuous
   function of `U_aff` (`0 < lam_lapse p ≤ Φ_lapse (U_aff p)`, `hlam_pos`, `hlam_le`), future
   completeness along bounded-speed curves away from `{V_opt = 0}` (`hfuture_complete`, excluding a
   finite future `u` boundary face), ray-ODE bounds (`hray_ode_U`, `hray_ode_V`) controlled by
   `H_opt ∈ L^1(-V_max, 0)` and `C_opt ≥ 0` (with `(C_opt / U_aff^2) dU_aff(X)` and
   `C_opt dU_aff(X)` cross-terms), `U_aff`-band-uniform `L^{p/(p-1)}(-V_max, 0)` covariant coframe
   connection bounds (`hconn_band`, `hH_conn_lq`), and a polarized 8-term semi-orthonormal lowered
   Riemann decomposition (`hR_decomp`, with traceless incoming tidal block `R₁₂₁₂ = -R₁₃₁₃`,
   vanishing cross-polarization `R₁₂₁₃ = 0`, `L^1(-V_max, 0)` non-principal curvature remainder
   `H_rem`, and a continuous nonnegative lower envelope `R_low ≥ 0` satisfying the one-signed band
   lower bound `c_low_band * R_low (V_opt p) ≤ R₁₃₁₃`, so oscillating tidal curvature is not
   covered). If for every `δ ∈ (0, V_max)` the truncated incoming tidal curvature integral
   `σ ↦ ∫_{v ∈ (-δ, -σ)} R_low(v) dv` fails to lie in `L^p(0, δ)`, then `(M, g, T)` admits **no**
   future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extension into any connected Hausdorff smooth
   four-manifold `(M_ext, g_ext)` (with no symmetry and no field equation imposed on
   `(M_ext, g_ext)`). (Although Main Theorem 2 allows `H_conn ∈ L^{p/(p-1)} \ L^2`, the examples
   in Main Theorems 1A–1B have `H_conn ∈ L^2` via `memLp_envVSzek_two`, so that extra generality is
   not exercised by those examples.)

   J. Sbierski, *Invent. Math.* **243** (2026), 961–991 (`arXiv:2409.18838v2`, pp. 3–4), poses
   *"the problem of how to capture geometrically the 'rate of the blow up' of the connection, i.e.,
   an inextendibility statement in `C⁰ ∩ W^{1,p}_{loc}`, `1 < p < ∞`"* as *"a challenging open
   problem"*. Y. Li, `hexagon:2612.01346v1` (Theorem 1.1, Corollary 1.2, Theorem 1.3, Theorem 4.2,
   and Remark 4.3, p. 11), settles this in Luk's 4D bifurcate vacuum characteristic class under
   two-sided initial shear `L^2`- or `L^p`-energy divergence (`1 < p ≤ 2`, extending to `p ≤ s ≤ ∞`
   by finite-volume `L^s ⊆ L^p` inclusion, while Remark 4.3 notes that its off-tube `q ∈ L^1` bound
   does not yield an analogous `p > 2` local shear-transfer statement). Here we take a
   curvature-driven specialization across the super-quadratic range `2 < p < ∞`, covering 4D
   pure-vacuum spacetimes without parallel vectors whose connection is locally square-integrable
   (`H_conn ∈ L^2`, hence future `C⁰ ∩ W^{1,2}_{loc}`-extendible and outside Li's `1 < p ≤ 2`
   shear-divergence hypotheses) yet fails `L^p` above a prescribed threshold `p_* ≥ 2`. Separately,
   for `p = 2` (`C⁰ ∩ W^{1,2}_{loc}`), Sbierski's Remark 3.38 (p. 20) proposes squaring and
   integrating his Step 3 curvature estimate and identifies the Step 2 obstacle that below Lipschitz
   regularity the boundary chart identification map need not extend as a `C¹` diffeomorphism to the
   boundary; while `C⁰ ∩ W^{1,2}_{loc}` inextendibility is proved via shear energy in Li's
   `hexagon:2612.01346v1` (Theorem 1.1) and generically near a fixed two-ended rotating subextremal
   Kerr bridge in OpenAI's `doi:10.83295/42jj-ered`, Sbierski's curvature-based `p = 2` route is not
   resolved here: Main Theorem 2 is scoped to `2 < p < ∞` (at `p = 2` its dual exponent
   `p / (p - 1) = 2` requires `H_conn ∈ L^2(-V_max, 0)`, and all models in Main Theorems 1A–1B have
   `H_conn ∈ L^2` and contain `2` in their spectrum).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- **Main Theorem 1A (Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum
Metrics in Szekeres Form with Exact Half-Open Future Sobolev Spectrum `[1, p_*)` for Every
`p_* ∈ (2, ∞)`):**
For every `p_* ∈ (2, ∞)`, `(futureHorizonDomain4, polarizedSzekeresVacuumMetric4 p_star 0 h)` is an
exact four-dimensional expanding polarized `G₂`-symmetric pure Einstein vacuum spacetime in local
Szekeres coordinate form `polarizedSzekeresMetric4`, with trivial lowered Riemann bivector kernel
at `szekeresRefPoint4`, zero curvature-kernel tangent vectors at `szekeresRefPoint4`, and exact
future continuous Sobolev extension spectrum `Set.Ico 1 p_star`. -/
theorem nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let h : ValidEpdParams p_star 0 := Or.inl ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩
    (polarizedSzekeresVacuumMetric4 p_star 0 h).IsVacuum ∧
    (∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      (polarizedSzekeresVacuumExpData4 p_star 0 h).toDiag.field z =
        polarizedSzekeresMetric4
          (fun u v => etaEpd p_star 0 u v + (1 / 2 : ℝ) * Real.log 2)
          (fun u v => -psiEpd p_star 0 u v) z) ∧
    futureSobolevSpectrum4
      (polarizedSzekeresVacuumMetric4 p_star 0 h)
      (polarizedSzekeresVacuumTimeOrient4 p_star 0 h) =
      Set.Ico 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (polarizedSzekeresVacuumExpData4 p_star 0 h).toDiag.field
            szekeresRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg : (polarizedSzekeresVacuumMetric4 p_star 0 h).toPseudoRiemannianMetric.Compatible D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            (polarizedSzekeresVacuumMetric4 p_star 0 h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  intro h p₀
  obtain ⟨hvac, hspec, hker⟩ := futureSobolevSpectrum4_polarizedSzekeresVacuum_Ico p_star hp_star
  exact ⟨hvac,
    fun _z hz => polarizedSzekeresVacuumField_eq_polarizedSzekeresMetric4 p_star 0 h hz,
    hspec, hker,
    fun D hg ht v hv => polarizedSzekeresVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- **Main Theorem 1B (Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum
Metrics in Szekeres Form with Exact Closed Future Sobolev Spectrum `[1, p_*]` for Every
`p_* ∈ [2, ∞)`, Including `[1, 2]` at `p_* = 2`):**
For every `p_* ∈ [2, ∞)`,
`(futureHorizonDomain4, polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h)` is an exact
four-dimensional expanding polarized `G₂`-symmetric pure Einstein vacuum spacetime in local
Szekeres coordinate form `polarizedSzekeresMetric4`, with trivial lowered Riemann bivector kernel
at `szekeresRefPoint4`, zero curvature-kernel tangent vectors at `szekeresRefPoint4`, and exact
closed future continuous Sobolev extension spectrum `Set.Icc 1 p_star` (in particular `Set.Icc 1 2`
at `p_* = 2`). -/
theorem nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc
    (p_star : ℝ) (hp_star : 2 ≤ p_star) :
    let h : ValidEpdParams p_star (2 / p_star) := Or.inr ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩
    (polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h).IsVacuum ∧
    (∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      (polarizedSzekeresVacuumExpData4 p_star (2 / p_star) h).toDiag.field z =
        polarizedSzekeresMetric4
          (fun u v => etaEpd p_star (2 / p_star) u v + (1 / 2 : ℝ) * Real.log 2)
          (fun u v => -psiEpd p_star (2 / p_star) u v) z) ∧
    futureSobolevSpectrum4
      (polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h)
      (polarizedSzekeresVacuumTimeOrient4 p_star (2 / p_star) h) =
      Set.Icc 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (polarizedSzekeresVacuumExpData4 p_star (2 / p_star) h).toDiag.field
            szekeresRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg :
         (polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h).toPseudoRiemannianMetric.Compatible
           D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            (polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  intro h p₀
  obtain ⟨hvac, hspec, hker⟩ := futureSobolevSpectrum4_polarizedSzekeresVacuum_Icc p_star hp_star
  exact ⟨hvac,
    fun _z hz => polarizedSzekeresVacuumField_eq_polarizedSzekeresMetric4 p_star (2 / p_star) h hz,
    hspec, hker,
    fun D hg ht v hv => polarizedSzekeresVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- **Main Theorem 2 (Polarized Double-Null Tidal Curvature Obstruction to Future
`C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions Across `2 < p < ∞` Under Dual-Exponent `L^{p/(p-1)}`
Connection Bounds):**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold with compact causal
diamonds (`HasCompactCausalDiamonds4 g T`) equipped with an
`IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))` (`2 < p < ∞`, dual exponent
`p / (p - 1) ∈ (1, 2)`). If for the nonnegative one-signed tidal lower envelope `S.R_low ≥ 0` the
truncated incoming null integral `σ ↦ ∫_{v ∈ (-δ, -σ)} S.R_low v` fails to lie in `L^p(0, δ)` for
every `δ ∈ (0, S.V_max)`, then `(M, g, T)` is future `C⁰ ∩ W^{1,p}_{loc}`-inextendible. -/
theorem polarized_double_null_curvature_obstruction_W1p
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    {p : ℝ} (S : IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1)))
    (hp_gt2 : 2 < p)
    (h_blowup : ∀ δ ∈ Set.Ioo (0 : ℝ) S.V_max,
      ¬ MemLp (fun σ : ℝ => ∫ v in Set.Ioo (-δ) (-σ), S.R_low v)
          (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ))) :
    ¬ IsFutureC0W1pLocExtendible4 g T p :=
  not_isFutureC0W1pLocExtendible4_of_tidalBlowUp hdiam S hp_gt2 h_blowup

end TruthMines.StrongCosmicCensorship
