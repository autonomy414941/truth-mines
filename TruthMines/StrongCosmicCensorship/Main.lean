module

public import TruthMines.StrongCosmicCensorship.CollidingWaveVacuum

/-!
# Intrinsic Double-Null Curvature Obstructions to `C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions (`2 ≤ p < ∞`) and Non-Special-Holonomy 4D Pure-Vacuum Sobolev Spectra

Main entry point for `TruthMines.StrongCosmicCensorship`, establishing an intrinsic curvature
blow-up obstruction to future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions across all `2 ≤ p < ∞`
without parallel bivectors or special Lorentz holonomy (answering the question posed in
J. Sbierski, *Invent. Math.* **243** (2026), 961–991, `arXiv:2409.18838v2`, Remark 3.38) and
applying it, together with a maximal-atlas even-reflection extension theorem, to determine exact
half-open `[1, p_*)` and closed `[1, p_*]` (including critical `[1, 2]`) future continuous Sobolev
extension spectra in four-dimensional pure Einstein vacuum (`IsVacuum`) beyond pp-wave / special
holonomy symmetry.

## Summary of Main Theorems

1. **Main Theorem I — Intrinsic Double-Null Tidal Curvature Obstruction
   (`intrinsic_double_null_curvature_obstruction_W1p`,
   `not_isFutureC0W1pLocExtendible4_of_tidalBlowUp`)**:
   Let `(M, g, T)` be any smooth four-dimensional time-oriented Lorentzian manifold satisfying
   `HasCompactCausalDiamonds4 g T` and equipped with an `IntrinsicDoubleNullTidalStructure4 g T`
   whose covariant frame connection coefficients lie in `L^2` (`H_conn ∈ L^2(-V_max, 0)`) and whose
   principal incoming semi-orthonormal tidal curvature component `R₁₃₁₃` satisfies the truncated
   null-integral non-`L^p` blow-up condition (`2 ≤ p < ∞`)
   `∀ δ ∈ (0, V_max), (σ ↦ ∫_{v ∈ (-δ, -σ)} R_low(v) dv) ∉ L^p(0, δ)`.
   Then `(M, g, T)` admits **no** future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extension into any
   connected Hausdorff smooth four-manifold `(M_ext, g_ext)` (with no symmetry and no field equation
   imposed on the extension).

2. **Main Theorem II — Closed-Form Anisotropic Pure-Vacuum Warped-Product Realization of `[1, p_*)`
   (`pure_vacuum_warped_product_futureSobolevSpectrum4_Ico`,
   `futureSobolevSpectrum4_warpedVacuum`)**:
   For every `β ∈ (1/2, 1)` (equivalently every `p_* = 1 / (1 - β) ∈ (2, ∞)`), the elementary
   closed-form four-dimensional pure Einstein vacuum (`IsVacuum`) anisotropic Rosen plane-wave
   warped product `(futureHorizonDomain4, warpedVacuumMetric4 β hβ, warpedVacuumTimeOrient4 β hβ)`
   has exact future continuous Sobolev extension spectrum `[1, 1 / (1 - β))`, providing an explicit
   pure-vacuum anisotropic realization of the super-quadratic warped-product regime studied for
   isotropic non-vacuum warped products in Y. Li (`hexagon:2612.01346v1`, Proposition 4.8 and
   Corollary 4.9; cf. `hexagon:2612.02652v1`, Theorem 1.2 for Brinkmann pp-waves).

3. **Main Theorem III — Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves Realizing
   `[1, p_*)` (`p_* > 2`) and `[1, p_*]` (`p_* ≥ 2`, Including Critical `[1, 2]`)
   (`nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico`,
   `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc`,
   `nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two`)**:
   Via Euler–Poisson–Darboux kernel superpositions on `futureHorizonDomain4`, for every
   `p_* ∈ (2, ∞)` (half-open `[1, p_*)`, `α = 0`) and every `p_* ∈ [2, ∞)` (closed `[1, p_*]`,
   `α = 2 / p_*`, including the critical Christodoulou exponent `p_* = 2`), there exists an exact
   four-dimensional pure Einstein vacuum (`IsVacuum`) colliding-plane-wave spacetime whose `6 × 6`
   lowered Riemann bivector operator at `collidingRefPoint4 = (0, -1/2, 0, 0)` has trivial kernel
   (hence zero parallel or curvature-kernel tangent vectors, strictly excluding all pp-wave / Rosen
   special-holonomy spacetimes) and whose future continuous Sobolev extension spectrum equals
   `Set.Ico 1 p_star` (respectively `Set.Icc 1 p_star`).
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

/-- **Main Theorem I (Intrinsic Double-Null Tidal Curvature Obstruction to Future
`C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions for All `2 ≤ p < ∞`):**
On any smooth four-dimensional time-oriented Lorentzian manifold `(M, g, T)` with compact causal
diamonds (`HasCompactCausalDiamonds4 g T`) and an `IntrinsicDoubleNullTidalStructure4 g T`, if the
truncated incoming null integral `σ ↦ ∫_{v ∈ (-δ, -σ)} S.R_low v` fails to lie in `L^p(0, δ)` for
every `δ ∈ (0, S.V_max)` where `2 ≤ p < ∞`, then `(M, g, T)` is future
`C⁰ ∩ W^{1,p}_{loc}`-inextendible. -/
theorem intrinsic_double_null_curvature_obstruction_W1p
    {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (S : IntrinsicDoubleNullTidalStructure4 g T)
    {p : ℝ} (hp2 : 2 ≤ p)
    (h_blowup : ∀ δ ∈ Set.Ioo (0 : ℝ) S.V_max,
      ¬ MemLp (fun σ : ℝ => ∫ v in Set.Ioo (-δ) (-σ), S.R_low v)
          (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ))) :
    ¬ IsFutureC0W1pLocExtendible4 g T p :=
  not_isFutureC0W1pLocExtendible4_of_tidalBlowUp hdiam S hp2 h_blowup

/-- **Main Theorem II (Closed-Form Anisotropic 4D Pure-Vacuum Warped-Product Realization of
`[1, p_*)` for Every `p_* ∈ (2, ∞)`):**
For every `p_* ∈ (2, ∞)`, setting `β = 1 - 1 / p_* ∈ (1/2, 1)` yields a closed-form
four-dimensional pure Einstein vacuum (`IsVacuum`) anisotropic Rosen warped-product metric on
`futureHorizonDomain4` whose future continuous Sobolev extension spectrum is `Set.Ico 1 p_star`. -/
theorem pure_vacuum_warped_product_futureSobolevSpectrum4_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let β : ℝ := 1 - 1 / p_star
    ∃ hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (warpedVacuumMetric4 β hβ).IsVacuum ∧
      futureSobolevSpectrum4 (warpedVacuumMetric4 β hβ) (warpedVacuumTimeOrient4 β hβ) =
        Set.Ico 1 p_star :=
  exists_pureVacuum_futureSobolevSpectrum4_Ico p_star hp_star

/-- **Main Theorem III-A (Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves with Exact
Half-Open Future Sobolev Spectrum `[1, p_*)` for Every `p_* ∈ (2, ∞)`):**
For every `p_* ∈ (2, ∞)`, `(futureHorizonDomain4, collidingVacuumMetric4 p_star 0 h)` is an exact
four-dimensional pure Einstein vacuum colliding-plane-wave spacetime with trivial Riemann bivector
kernel at `collidingRefPoint4`, zero curvature-kernel tangent vectors at `collidingRefPoint4`, and
exact future continuous Sobolev extension spectrum `Set.Ico 1 p_star`. -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Ico
    (p_star : ℝ) (hp_star : 2 < p_star) :
    let h : ValidEpdParams p_star 0 := Or.inl ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 p_star 0 h).IsVacuum ∧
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
  exact ⟨hvac, hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- **Main Theorem III-B (Non-Special-Holonomy 4D Pure-Vacuum Colliding Plane Waves with Exact
Closed Future Sobolev Spectrum `[1, p_*]` for Every `p_* ∈ [2, ∞)`, Including `[1, 2]`):**
For every `p_* ∈ [2, ∞)`, `(futureHorizonDomain4, collidingVacuumMetric4 p_star (2 / p_star) h)` is
an exact four-dimensional pure Einstein vacuum colliding-plane-wave spacetime with trivial Riemann
bivector kernel at `collidingRefPoint4`, zero curvature-kernel tangent vectors at
`collidingRefPoint4`, and exact closed future continuous Sobolev extension spectrum
`Set.Icc 1 p_star`. -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc
    (p_star : ℝ) (hp_star : 2 ≤ p_star) :
    let h : ValidEpdParams p_star (2 / p_star) := Or.inr ⟨hp_star, rfl⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 p_star (2 / p_star) h).IsVacuum ∧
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
  exact ⟨hvac, hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

/-- Critical `p_* = 2` specialization of Main Theorem III-B: non-special-holonomy four-dimensional
pure Einstein vacuum colliding-plane-wave spacetime with exact critical closed future continuous
Sobolev extension spectrum `Set.Icc 1 2`. -/
theorem nonspecial_holonomy_colliding_vacuum_futureSobolevSpectrum4_Icc_two :
    let h : ValidEpdParams 2 1 := Or.inr ⟨le_rfl, by norm_num⟩
    let p₀ : futureHorizonDomain4 := ⟨collidingRefPoint4, collidingRefPoint4_mem⟩
    (collidingVacuumMetric4 2 1 h).IsVacuum ∧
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
  exact ⟨hvac, hspec, hker,
    fun D hg ht v hv => collidingVacuum_no_curvatureKernel_tangent h D hg ht v hv⟩

end TruthMines.StrongCosmicCensorship
