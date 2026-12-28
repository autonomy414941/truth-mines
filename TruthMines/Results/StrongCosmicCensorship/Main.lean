module

public import TruthMines.Results.StrongCosmicCensorship.PolarizedSzekeresVacuum
public import TruthMines.Results.StrongCosmicCensorship.OneSidedCauchyHorizonVacuum

/-!
# One-Sided Unpolarized Cauchy-Horizon Curvature Obstructions in `C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`, Including `s = 2`) and Future Sobolev Extension Spectra in Non-Special-Holonomy 4D Pure Vacuum

Main entry point for `TruthMines.StrongCosmicCensorship`:

1. **One-Sided Unpolarized Cauchy-Horizon Curvature-Driven `C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`,
   Including `s = 2`) Inextendibility Without `L^q` (`q > 1`) Transverse Shear/Lapse Envelope Bounds
   (`cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp`,
   `not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon`,
   `one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp`,
   `one_sided_cauchy_horizon_curvature_inextendibility_W1s`)**:
   On any smooth four-dimensional time-oriented Lorentzian manifold `(M, g, T)` with compact causal
   diamonds (`HasCompactCausalDiamonds4 g T`) equipped with a one-sided unpolarized Cauchy-horizon
   collar `H : OneSidedCauchyHorizonCollar4 g T` (`-4 Ω_ch² du dV + γ_AB(dθ^A - b^A du)(dθ^B - b^B du)`
   with outgoing generator `P = ∂_u + b^A ∂_{θ^A}`, bounded tangential derivatives of `Ω_ch` and
   `γ` on compact `(u, θ)` strips, uniform `L^∞` bounded torsion and angular shift derivatives
   `∑_A (|∂_V b^A| + |∂_θ b^A|) ≤ C_K`, singular transverse envelope bounds
   `|∂_V Ω_ch| + |∂_V γ| + |∂_{θ¹} ∂_V γ| + |∂_{θ²} ∂_V γ| ≤ C_K M_V(V)` with
   `M_V ∈ C⁰(-V_0, 0) ∩ L¹(-V_0, 0)`, `M_V ≥ 1`, `∫_{-V_0}^0 (-V) M_V(V)² dV < ∞`, and
   `sup_{(-V_0, 0)} (-V) M_V(V) < ∞`—requiring no `L^q`, `q > 1`, integrability bound on `M_V` and
   no polarization or Killing symmetry—and cross-transport bound
   `|(∂_u + b^A ∂_{θ^A})(∂_V γ)| ≤ C_K(1 + |∂_V γ|)`) and exponentially redshifted
   polynomial-tail tidal curvature blow-up `HasRedshiftCurvatureTailBlowUp4 H` (bounded redshifted
   spin rotation `|Ω_ch² e^{-2 κ_- u̲} ω_spin| ≤ C_ω`, bounded `f_LS` and `∂_{u̲} f_LS`, and
   `∫_{u̲₀}^∞ u̲^{q_pow} ‖f_LS(u₀, u̲, θ)‖² du̲ = ∞` along a.e. angular generator):
   - **Local neighborhood-confined collar obstruction (`one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp`)**:
     combining our unpolarized tidal curvature-to-shear `L^p_V` bridge (`UnpolarizedTidalPropagation.lean`,
     `collar_shear_Lp_blowup_of_curvatureBlowUp`) with an adaptation of Y. Li's local one-face
     optical energy transfer (`hexagon:2612.01346v1`, Theorem 4.2 & Corollary 4.4), the
     neighborhood-confined Cauchy-horizon future boundary `cauchyHorizonFutureBoundary4 g T H g_ext ι`
     (points of `futureBoundary4 g T g_ext ι` admitting an open ambient neighborhood `U_ext` whose
     entire pullback `ι ⁻¹' U_ext` lies in a compact interior `(u, θ)` sub-strip of `H`) is empty in
     every proper `C⁰ ∩ W^{1,s}_{loc}` Lorentzian extension `(M_ext, g_ext)` for every `1 < s < ∞`
     (including `s = 2`, `C⁰ ∩ W^{1,2}_{loc}`);
   - **Single-chart planar-screen global future inextendibility (`one_sided_cauchy_horizon_curvature_inextendibility_W1s`)**:
     under `IsGlobalOneSidedCauchyHorizon4 H` (a single global collar chart `H.c_ch.source = Set.univ`
     with `H.I_u = (u_min, ∞)`, planar screen `H.W_ang = ℝ²`—excluding compact `S²` sections—a `C²`
     outgoing profile `U_aff(u) → ∞` with `0 < U_aff' ≤ C_global`, and the uniform global ray,
     shift, lapse, and screen bounds of `hglobal_ray`), `(M, g, T)` is globally future
     `C⁰ ∩ W^{1,s}_{loc}`-inextendible for every `1 < s < ∞` (including `s = 2`).

2. **Non-Special-Holonomy 4D Pure-Vacuum Non-Vacuity and Sharp `s = 1` Endpoint Witness
   (`nonspecial_holonomy_vacuum_oneSidedCauchyHorizon_witness`)**:
   Explicit four-dimensional pure Einstein vacuum (`IsVacuum`) spacetime
   `(futureHorizonDomain4, redshiftSzekeresVacuumMetric4, redshiftSzekeresVacuumTimeOrient4)` with
   trivial `6 × 6` lowered Riemann bivector kernel and zero curvature-kernel / parallel tangent
   vectors at `szekeresRefPoint4 = (0, -1/2, 0, 0)`, directly inhabiting
   `OneSidedCauchyHorizonCollar4`, `IsGlobalOneSidedCauchyHorizon4`, and
   `HasRedshiftCurvatureTailBlowUp4` (hence future `C⁰ ∩ W^{1,s}_{loc}`-inextendible for all
   `s > 1`, including `s = 2`), while admitting an explicit even-reflection future
   `C⁰ ∩ W^{1,1}_{loc}` Lorentzian extension (`futureSobolevSpectrum4 = {1}`).

3. **Super-Quadratic (`2 < p < ∞`) Polarized Double-Null Tidal Curvature Obstruction and `[1, p_*)`
   / `[1, p_*]` Future Sobolev Extension Spectra in Non-Special-Holonomy Expanding Polarized
   `G₂`-Symmetric 4D Pure Vacuum
   (`nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico`,
   `nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc`,
   `polarized_double_null_curvature_obstruction_W1p`)**:
   Exact half-open `[1, p_*)` (`p_* > 2`) and closed `[1, p_*]` (`p_* ≥ 2`, including `[1, 2]` at
   `p_* = 2`) future continuous Sobolev extension spectra for expanding polarized `G₂`-symmetric 4D
   pure-vacuum metrics in Szekeres double-null form without parallel vectors, paired with the
   dual-exponent `L^{p/(p-1)}` (`2 < p < ∞`) polarized double-null curvature obstruction.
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

/-- **Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum Metrics in Szekeres
Form with Exact Half-Open Future Sobolev Spectrum `[1, p_*)` for Every `p_* ∈ (2, ∞)`:**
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

/-- **Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum Metrics in Szekeres
Form with Exact Closed Future Sobolev Spectrum `[1, p_*]` for Every `p_* ∈ [2, ∞)` (Including
`[1, 2]` at `p_* = 2`):**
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

/-- **Polarized Double-Null Tidal Curvature Obstruction to Future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian
Extensions Across `2 < p < ∞` Under Dual-Exponent `L^{p/(p-1)}` Connection Bounds:**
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

/-- **One-Sided Unpolarized Cauchy-Horizon Neighborhood-Confined Local Future-Boundary Obstruction in
`C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`, Including `s = 2`) From Redshifted Tidal Curvature Blow-Up:**
On any smooth four-dimensional time-oriented Lorentzian manifold `(M, g, T)` with compact causal
diamonds (`HasCompactCausalDiamonds4 g T`) equipped with a one-sided unpolarized Cauchy-horizon
collar `H : OneSidedCauchyHorizonCollar4 g T` (assuming uniform `L^∞` bounded torsion
`∑_A (|∂_V b^A| + |∂_θ b^A|) ≤ C_K` and tangential strip bounds while controlling `∂_V Ω_ch`,
`∂_V γ`, and `∂_θ ∂_V γ` by `M_V ∈ C⁰(-H.V_0, 0) ∩ L¹(-H.V_0, 0)` with `M_V ≥ 1`,
`∫ (-V) M_V(V)² dV < ∞`, and `sup (-V) M_V(V) < ∞`, requiring no `L^q`, `q > 1`, bound on `M_V` and
no polarization symmetry) and exponentially redshifted polynomial-tail tidal curvature
blow-up `HasRedshiftCurvatureTailBlowUp4 H` (with bounded redshifted spin rotation, bounded `f_LS`
and `∂_{u̲} f_LS`, and `∫ u̲^{q_pow} ‖f_LS‖² du̲ = ∞`), the neighborhood-confined Cauchy-horizon future boundary
`cauchyHorizonFutureBoundary4 g T H g_ext ι` (consisting of points `p_ext ∈ futureBoundary4 g T g_ext ι`
that admit an open ambient neighborhood `U_ext` whose pullback `ι ⁻¹' U_ext` lies in a compact
longitudinal-angular sub-strip `K_u × (-H.V_0, 0) × K_ang` of `H`) is empty in every proper
`C⁰ ∩ W^{1,s}_{loc}` Lorentzian extension `(M_ext, g_ext)` (`1 < s < ∞`, in particular `s = 2`). -/
theorem one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hext : IsProperC0W1pLocExtension4 g s g_ext ι) :
    cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅ :=
  cauchyHorizonFutureBoundary4_empty_of_curvatureBlowUp hdiam H hblow hs_gt1 hext

/-- **Single-Chart Planar-Screen Global One-Sided Unpolarized Cauchy-Horizon Future
`C⁰ ∩ W^{1,s}_{loc}` (`1 < s < ∞`, Including `s = 2`) Inextendibility From Redshifted Tidal
Curvature Blow-Up:**
If `(M, g, T)` satisfies `HasCompactCausalDiamonds4 g T` and carries a single-chart planar-screen
globally confined one-sided unpolarized Cauchy-horizon collar (`IsGlobalOneSidedCauchyHorizon4 H`:
`H.c_ch.source = Set.univ`, `H.I_u = Set.Ioi u_min`, `H.W_ang = Set.univ`, a `C²` profile
`U_aff(u) → ∞` with `0 < U_aff' ≤ C_global`, and the uniform global ray, angular-lapse/transverse-shift
decay, shift, lapse, and screen bounds of `hglobal_ray`, covering single-chart planar-screen
spacetimes rather than compact `S²` horizon sections) satisfying `HasRedshiftCurvatureTailBlowUp4 H`,
then `(M, g, T)` admits no future `C⁰ ∩ W^{1,s}_{loc}` Lorentzian extension for any `1 < s < ∞`
(specifically `s = 2`, `¬ IsFutureC0W1pLocExtendible4 g T 2`), with no symmetry and no field
equation imposed on `(M_ext, g_ext)`. -/
theorem one_sided_cauchy_horizon_curvature_inextendibility_W1s
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (hglob : IsGlobalOneSidedCauchyHorizon4 H)
    (hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (hs_gt1 : 1 < s) :
    ¬ IsFutureC0W1pLocExtendible4 g T s :=
  not_isFutureC0W1pLocExtendible4_of_globalOneSidedCauchyHorizon hdiam H hglob hblow hs_gt1

end TruthMines.StrongCosmicCensorship
