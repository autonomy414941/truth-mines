module

public import TruthMines.Results.StrongCosmicCensorship.Statement.Defs

/-!
# Statements for Strong Cosmic Censorship and Cauchy-Horizon Inextendibility

Declares the 5 headline claims extracted verbatim from `Main.lean`.
-/

@[expose] public section

set_option autoImplicit false

open Set Bundle MeasureTheory
open scoped Manifold ContDiff

namespace TruthMines.Results.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.StrongCosmicCensorship

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- **Non-Special-Holonomy Expanding Polarized `G₂`-Symmetric 4D Pure-Vacuum Metrics in Szekeres
Form with Exact Half-Open Future Sobolev Spectrum `[1, p_*)` for Every `p_* ∈ (2, ∞)`:**
For every `p_* ∈ (2, ∞)`, `(futureHorizonDomain4, polarizedSzekeresVacuumMetric4 p_star 0 h)` is an
exact four-dimensional expanding polarized `G₂`-symmetric pure Einstein vacuum spacetime in local
Szekeres coordinate form `polarizedSzekeresMetric4`, with trivial lowered Riemann bivector kernel
at `szekeresRefPoint4`, zero curvature-kernel tangent vectors at `szekeresRefPoint4`, and exact
future continuous Sobolev extension spectrum `Set.Ico 1 p_star`. -/
def Claim.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Ico : Prop :=
  ∀ (p_star : ℝ) (hp_star : 2 < p_star),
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
          (PseudoRiemannianMetric.compatible_torsionFree_smooth
            (polarizedSzekeresVacuumMetric4 p_star 0 h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0)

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
def Claim.nonspecial_holonomy_polarized_szekeres_vacuum_futureSobolevSpectrum4_Icc : Prop :=
  ∀ (p_star : ℝ) (hp_star : 2 ≤ p_star),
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
          (PseudoRiemannianMetric.compatible_torsionFree_smooth
            (polarizedSzekeresVacuumMetric4 p_star (2 / p_star) h).toPseudoRiemannianMetric D hg ht)
          ht p₀ a b v = 0) →
      v = 0)

/-- **Polarized Double-Null Tidal Curvature Obstruction to Future `C⁰ ∩ W^{1,p}_{loc}` Lorentzian
Extensions Across `2 < p < ∞` Under Dual-Exponent `L^{p/(p-1)}` Connection Bounds:**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold with compact causal
diamonds (`HasCompactCausalDiamonds4 g T`) equipped with an
`IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))` (`2 < p < ∞`, dual exponent
`p / (p - 1) ∈ (1, 2)`). If for the nonnegative one-signed tidal lower envelope `S.R_low ≥ 0` the
truncated incoming null integral `σ ↦ ∫_{v ∈ (-δ, -σ)} S.R_low v` fails to lie in `L^p(0, δ)` for
every `δ ∈ (0, S.V_max)`, then `(M, g, T)` is future `C⁰ ∩ W^{1,p}_{loc}`-inextendible. -/
def Claim.polarized_double_null_curvature_obstruction_W1p : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (_hdiam : HasCompactCausalDiamonds4 g T)
    {p : ℝ} (S : IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1)))
    (_hp_gt2 : 2 < p)
    (_h_blowup : ∀ δ ∈ Set.Ioo (0 : ℝ) S.V_max,
      ¬ MemLp (fun σ : ℝ => ∫ v in Set.Ioo (-δ) (-σ), S.R_low v)
          (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ))),
    ¬ IsFutureC0W1pLocExtendible4 g T p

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
def Claim.one_sided_cauchy_horizon_futureBoundary_empty_of_curvatureBlowUp.{u_1, u_2} : Prop :=
  ∀ {M : Type u_1} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (_hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (_hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (_hs_gt1 : 1 < s)
    {M_ext : Type u_2} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (_hext : IsProperC0W1pLocExtension4 g s g_ext ι),
    cauchyHorizonFutureBoundary4 g T H g_ext ι = ∅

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
def Claim.one_sided_cauchy_horizon_curvature_inextendibility_W1s.{u_1} : Prop :=
  ∀ {M : Type u_1} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (_hdiam : HasCompactCausalDiamonds4 g T)
    (H : OneSidedCauchyHorizonCollar4 g T)
    (_hglob : IsGlobalOneSidedCauchyHorizon4 H)
    (_hblow : HasRedshiftCurvatureTailBlowUp4 H)
    {s : ℝ} (_hs_gt1 : 1 < s),
    ¬ IsFutureC0W1pLocExtendible4 g T s

end TruthMines.Results.StrongCosmicCensorship
