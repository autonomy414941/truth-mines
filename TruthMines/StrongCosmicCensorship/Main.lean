module

public import TruthMines.StrongCosmicCensorship.CollidingWaveVacuum

/-!
# Future Sobolev Extension Spectra of Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves and Polarized Double-Null Curvature Obstructions (`2 < p < ∞`)

Main entry point for `TruthMines.StrongCosmicCensorship`, determining exact half-open `[1, p_*)`
(`p_* ∈ (2, ∞)`) and closed `[1, p_*]` (`p_* ∈ [2, ∞)`, including `[1, 2]`) future continuous
Sobolev extension spectra for four-dimensional pure Einstein vacuum (`IsVacuum`) colliding-plane-wave
spacetimes with trivial lowered Riemann bivector kernel and zero parallel or curvature-kernel
tangent vectors, supported by a general polarized double-null tidal curvature blow-up obstruction
to future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions across all `2 < p < ∞` under dual-exponent
`L^{p/(p-1)}` covariant frame connection bounds (`p / (p - 1) ∈ (1, 2)`).

## Summary of Main Theorems

1. **Main Theorems 1A & 1B — Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves Realizing
   `[1, p_*)` (`p_* > 2`) and `[1, p_*]` (`p_* ≥ 2`, Including `[1, 2]`)
   (`nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico`,
   `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc`,
   `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two`)**:
   Via Euler–Poisson–Darboux kernel superpositions on `futureHorizonDomain4`
   `(-1, +∞)_u × (-1, 0)_v × ℝ²`, for every `p_* ∈ (2, ∞)` (half-open `Set.Ico 1 p_star`, `α = 0`)
   and every `p_* ∈ [2, ∞)` (closed `Set.Icc 1 p_star`, `α = 2 / p_*`, including `Set.Icc 1 2` at
   `p_* = 2`), `(futureHorizonDomain4, collidingVacuumMetric4 p_star α h)` is an exact
   four-dimensional pure Einstein vacuum (`IsVacuum`) colliding-plane-wave spacetime in Szekeres
   coordinate form `collidingWaveMetric4` whose `6 × 6` lowered Riemann bivector operator at
   `collidingRefPoint4 = (0, -1/2, 0, 0)` has trivial kernel and whose intrinsic Levi-Civita
   curvature operator at `collidingRefPoint4` annihilates no nonzero tangent vector (so no nonzero
   parallel vector field or parallel 2-form exists near `collidingRefPoint4`, strictly excluding the
   parallel-null-vector Rosen plane-wave class `-2 du dV + γ_{ij}(V) dx^i dx^j` of
   Y. Li, `hexagon:2612.02652v1`, Theorem 1.2), and whose future continuous Sobolev extension
   spectrum across the maximal `C^∞` atlas equals `Set.Ico 1 p_star` (respectively
   `Set.Icc 1 p_star`). Note that every model in this family has `2` in its spectrum (hence is
   future `C⁰ ∩ W^{1,2}_{loc}`-extendible and future `C⁰ ∩ W^{1,p}_{loc}`-inextendible above `p_*`,
   or for `p ≥ p_*` in the half-open `p_* > 2` family) and retains two commuting spatial translation
   symmetries `∂_x, ∂_y`.

2. **Main Theorem 2 — Polarized Double-Null Tidal Curvature Obstruction Across `2 < p < ∞` Under
   Dual-Exponent `L^{p/(p-1)}` Connection Bounds
   (`polarized_double_null_curvature_obstruction_W1p`,
   `not_isFutureC0W1pLocExtendible4_of_tidalBlowUp`)**:
   Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold satisfying
   `HasCompactCausalDiamonds4 g T` and equipped with an
   `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))` (`2 < p < ∞`, dual exponent
   `p / (p - 1) ∈ (1, 2)`): global double-null optical functions `V_opt ∈ (-V_max, 0)` and
   `U_aff > 0` with future completeness along bounded-speed curves away from `{V_opt = 0}`
   (`hfuture_complete`, excluding a finite future `u` boundary face), `L^1(-V_max, 0)` ray-ODE
   envelopes (`hray_ode_U`, `hray_ode_V`), `U_aff`-band-uniform `L^{p/(p-1)}(-V_max, 0)` covariant
   coframe connection bounds (`hconn_band`, `hH_conn_lq`, admitting reference connections outside
   `L^2` whenever `p > 2`), and a polarized 8-term semi-orthonormal lowered Riemann decomposition
   (`hR_decomp`, with traceless incoming tidal block `R₁₂₁₂ = -R₁₃₁₃`, vanishing cross-polarization
   `R₁₂₁₃ = 0`, and `L^1(-V_max, 0)` non-principal curvature remainder `H_rem`). If for every
   `δ ∈ (0, V_max)` the truncated incoming tidal curvature integral
   `σ ↦ ∫_{v ∈ (-δ, -σ)} R_low(v) dv` fails to lie in `L^p(0, δ)`, then `(M, g, T)` admits **no**
   future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extension into any connected Hausdorff smooth
   four-manifold `(M_ext, g_ext)` (with no symmetry and no field equation imposed on `(M_ext, g_ext)`).
   This covers the super-quadratic range `2 < p < ∞` (where Y. Li, `hexagon:2612.01346v1`,
   Remark 4.3 notes that local first-order shear `p`-energy transfer breaks down due to off-tube
   `q ∈ L^1`), while the critical `p = 2` (`W^{1,2}_{loc}`) curvature-obstruction problem without
   `L^2` connection bounds in J. Sbierski, *Invent. Math.* **243** (2026), 961–991, Remark 3.38
   remains open.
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

/-- **Main Theorem 1A (Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves with Exact
Half-Open Future Sobolev Spectrum `[1, p_*)` for Every `p_* ∈ (2, ∞)`):**
For every `p_* ∈ (2, ∞)`, `(futureHorizonDomain4, collidingVacuumMetric4 p_star 0 h)` is an exact
four-dimensional pure Einstein vacuum colliding-plane-wave spacetime in Szekeres coordinate form
`collidingWaveMetric4`, with trivial lowered Riemann bivector kernel at `collidingRefPoint4`, zero
curvature-kernel tangent vectors at `collidingRefPoint4`, and exact future continuous Sobolev
extension spectrum `Set.Ico 1 p_star`. -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let h : ValidEpdParams p_star 0 := Or.inl ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 p_star 0 h).IsVacuum ∧
    (∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      (collidingVacuumExpData4 p_star 0 h).toDiag.field z =
        collidingWaveMetric4
          (fun u v => etaEpd p_star 0 u v + (1 / 2 : ℝ) * Real.log 2)
          (fun u v => -psiEpd p_star 0 u v) z) ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 p_star 0 h) (collidingVacuumTimeOrient4 p_star 0 h) =
      Set.Ico 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 p_star 0 h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg : (collidingVacuumMetric4 p_star 0 h).toPseudoRiemannianMetric.Compatible D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            (collidingVacuumMetric4 p_star 0 h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  intro h p₀
  obtain ⟨hvac, hspec, hker⟩ := futureSobolevSpectrum4_collidingVacuum_Ico p_star hp_star
  exact ⟨hvac, fun _z hz => collidingVacuumField_eq_collidingWaveMetric4 p_star 0 h hz,
    hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- **Main Theorem 1B (Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves with Exact
Closed Future Sobolev Spectrum `[1, p_*]` for Every `p_* ∈ [2, ∞)`, Including `[1, 2]`):**
For every `p_* ∈ [2, ∞)`, `(futureHorizonDomain4, collidingVacuumMetric4 p_star (2 / p_star) h)` is
an exact four-dimensional pure Einstein vacuum colliding-plane-wave spacetime in Szekeres
coordinate form `collidingWaveMetric4`, with trivial lowered Riemann bivector kernel at
`collidingRefPoint4`, zero curvature-kernel tangent vectors at `collidingRefPoint4`, and exact
closed future continuous Sobolev extension spectrum `Set.Icc 1 p_star`. -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc
    (p_star : ℝ) (hp_star : 2 ≤ p_star) :
    let h : ValidEpdParams p_star (2 / p_star) := Or.inr ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 p_star (2 / p_star) h).IsVacuum ∧
    (∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      (collidingVacuumExpData4 p_star (2 / p_star) h).toDiag.field z =
        collidingWaveMetric4
          (fun u v => etaEpd p_star (2 / p_star) u v + (1 / 2 : ℝ) * Real.log 2)
          (fun u v => -psiEpd p_star (2 / p_star) u v) z) ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 p_star (2 / p_star) h)
      (collidingVacuumTimeOrient4 p_star (2 / p_star) h) =
      Set.Icc 1 p_star ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 p_star (2 / p_star) h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg : (collidingVacuumMetric4 p_star (2 / p_star) h).toPseudoRiemannianMetric.Compatible D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            (collidingVacuumMetric4 p_star (2 / p_star) h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  intro h p₀
  obtain ⟨hvac, hspec, hker⟩ := futureSobolevSpectrum4_collidingVacuum_Icc p_star hp_star
  exact ⟨hvac, fun _z hz => collidingVacuumField_eq_collidingWaveMetric4 p_star (2 / p_star) h hz,
    hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- `p_* = 2` specialization of Main Theorem 1B: non-special-holonomy four-dimensional pure
Einstein vacuum colliding-plane-wave spacetime with exact closed future continuous Sobolev
extension spectrum `Set.Icc 1 2` (future `C⁰ ∩ W^{1,p}_{loc}`-extendible for `1 ≤ p ≤ 2` and
future `C⁰ ∩ W^{1,p}_{loc}`-inextendible for all `p > 2`). -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two :
    let h : ValidEpdParams 2 1 := Or.inr ⟨le_rfl, by norm_num⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 2 1 h).IsVacuum ∧
    (∀ z ∈ (futureHorizonDomain4 : Set Vec4),
      (collidingVacuumExpData4 2 1 h).toDiag.field z =
        collidingWaveMetric4
          (fun u v => etaEpd 2 1 u v + (1 / 2 : ℝ) * Real.log 2)
          (fun u v => -psiEpd 2 1 u v) z) ∧
    futureSobolevSpectrum4
      (collidingVacuumMetric4 2 1 h) (collidingVacuumTimeOrient4 2 1 h) =
      Set.Icc 1 2 ∧
    (∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ c d : Fin 4, B d c = -B c d) →
      (∀ a b : Fin 4,
        ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 (collidingVacuumExpData4 2 1 h).toDiag.field
            collidingRefPoint4 a b c d * B c d = 0) →
      B = 0) ∧
    (∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
       (hg : (collidingVacuumMetric4 2 1 h).toPseudoRiemannianMetric.Compatible D)
       (ht : D.torsion = 0)
       (v : TangentSpace I₄ p₀),
      (∀ a b : TangentSpace I₄ p₀,
        curvatureTensor D
          (leviCivita_contMDiffOn
            (collidingVacuumMetric4 2 1 h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0) := by
  intro h p₀
  obtain ⟨hvac, hspec, hker⟩ := futureSobolevSpectrum4_collidingVacuum_Icc_two
  exact ⟨hvac, fun _z hz => collidingVacuumField_eq_collidingWaveMetric4 2 1 h hz,
    hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- **Main Theorem 2 (Polarized Double-Null Tidal Curvature Obstruction to Future
`C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions Across `2 < p < ∞` Under Dual-Exponent `L^{p/(p-1)}`
Connection Bounds):**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold with compact causal
diamonds (`HasCompactCausalDiamonds4 g T`) equipped with an
`IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))` (`2 < p < ∞`, dual exponent
`p / (p - 1) ∈ (1, 2)`). If the truncated incoming null integral
`σ ↦ ∫_{v ∈ (-δ, -σ)} S.R_low v` fails to lie in `L^p(0, δ)` for every `δ ∈ (0, S.V_max)`, then
`(M, g, T)` is future `C⁰ ∩ W^{1,p}_{loc}`-inextendible. -/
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
