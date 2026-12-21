module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.YangMills4DMassGap.PositiveCouplingPatchShellPerturbationAndUnifiedBridge

/-!
# Doob–Lyapunov Positive Ground-State Drift Criterion (`172419Z` §2) and Sweep-Free Arbitrary-Density / Taylor-Polynomial Finite-Model Enclosure (`172419Z` §4, `170946Z` §§1–2) for Joint Patch-Shell Coercivity `(J)`

Formalizes two complementary non-perturbative pathways to establishing `HasJointPatchShellCoercivity`
(`(J)`) on arbitrary 4D tori without sweep-length penalties or denominator-floor assumptions:

1. **Doob–Lyapunov Positive Ground-State Drift Inequality & Shell Healing Criterion (`172419Z` §2)**
   (`regionGibbsProject_sq_le_lyapunov_ratio`,
   `regionGibbsProject_sq_residual_ge_lyapunov_drift`,
   `activePatchLinks`, `shellLyapunovDrift`,
   `hasJointPatchShellCoercivity_of_positive_lyapunov`):
   - Proves for every region `S ⊆ R ⊆ Link4D L`, coupling `β ∈ ℝ`, continuous observable `u`, and
     strictly positive continuous Lyapunov function `φ > 0` the conditional ground-state inequality
     `P_{R, β}((1 - P_{S, β} φ / φ) · u²) ≤ P_{R, β}((Q_{S, β} u)²)`;
   - Applies this inequality across all `4,380` radius-6 shell blocks `r(j - z) = 6` to prove that
     whenever an `(activePatchLinks L k z)ᶜ`-measurable inner-patch quotient `c_z(U)` bounds the
     inner active patch `(X_z f)² + (1 / 1000) ⟨f, X_z f⟩ ≥ c_z ⟨f, Y_z f⟩` under `P_{A_z, β}` and
     a strictly positive continuous test function `φ_z > 0` satisfies
     `θ ≤ c_z(U) + (5922871 / 8682000) ∑_{r(j - z) = 6} (1 - P_{B_j, β} φ_z(U) / φ_z(U))`
     pointwise, `HasJointPatchShellCoercivity N L k β θ` holds unconditionally (charging bad
     shell configurations for their tendency to heal under conditional shell Gibbs updates).

2. **Arbitrary-Density Conditional Variational Calculus & Sweep-Free Multiplicative Enclosure
   (`172419Z` §4, `170946Z` §1)**
   (`weightedRegionProject`, `weightedRegionResidual`,
   `weightedRegionProject_sq_residual_le_of_compl`,
   `weightedRegionProject_sq_doubleResidual_le_of_comm`,
   `sweepFreePatchShellFactor`,
   `hasJointPatchShellCoercivity_of_weightedModel_enclosure`,
   `jointPatchShellGap_sweepFree_oneMicro_pos`,
   `hasCenteredGaugeInvariantSlabCovarianceDecay_of_weightedModel_oneMicro`):
   - Generalizes conditional region expectations to arbitrary strictly positive continuous weights
     `W : GaugeConfig N L → ℝ` (`∀ U, 0 < W U`), proving both the single-block variational identity
     `P_R^W((Q_S^W f)²) = min_{u missing S} P_R^W((f - u)²)` and the commuting-pair double-residual
     variational identity `P_R^W((Q_{S_2}^W Q_{S_1}^W f)²) = min_{u missing S_1, v missing S_2} P_R^W((f - u - v)²)`
     on measure-independent complement subspaces;
   - Deduces that if `W` commutes on plaquette-disjoint active/shell block pairs (`r(i - z) ≤ 4`,
     `r(j - z) = 6`) and satisfies the conditional Radon–Nikodym log-density ratio bound `lam ≥ 0`
     relative to `boltzmannWeight β` on `patchShellLinks L k z`, then `patchQuadX`, `patchQuadY`,
     and `patchShellMixedQuad` compare multiplicatively by `exp(±lam)` **even when denominators are
     arbitrarily small**, transferring `(J)` from `W` at threshold `θ_fin ≥ 0` to the exact 4D
     `SU(N)` Wilson measure at threshold
     `sweepFreePatchShellFactor lam * θ_fin` where
     `sweepFreePatchShellFactor lam = exp(-2 lam) / (1 + √579100 · (exp(lam) - 1))²`;
   - Certifies that at `lam = 10⁻⁶` and `θ_fin = 57 / 1000`,
     `sweepFreePatchShellFactor (1 / 1000000) * (57 / 1000) > 44455583 / 788232500`
     (`0 < jointPatchShellGap ...`), yielding unconditional 4D bulk slab exponential decay.

3. **Strictly Positive Shifted-Plaquette Taylor Polynomial Truncation & Volume-Free Error Budget
   (`170946Z` §2)**
   (`truncExpPoly`, `truncExpPoly_pos`, `one_sub_truncExpPoly_mul_exp_neg_le`,
   `patchTaylorBoltzmannWeight`, `patchTaylorBoltzmannWeight_pos`,
   `patchTaylorBoltzmannWeight_ratio_bounds`):
   - Constructs the strictly positive degree-`m` Taylor plaquette polynomial
     `T_m(x) = ∑_{j = 0}^m x^j / j!` on shifted non-negative plaquette weights
     `x_p(U) = β (1 + Re Tr(U_p) / N) ∈ [0, 2 β]` (`β ≥ 0`), proves `0 ≤ 1 - T_m(x) e^{-x} ≤ x^{m+1} / (m+1)!`,
     and establishes the 4D-volume-independent patch+shell Radon–Nikodym ratio enclosure depending
     only on `(regionIncidentPlaquettes (patchShellLinks L k z)).card ≤ 280900224 * b ^ 4`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Filter Topology

/-! ## Section 1: Doob–Lyapunov Positive Ground-State Drift Inequality & Shell Healing Criterion -/

/-- Conditional weighted Cauchy–Schwarz / Doob ground-state inequality:
for any `S ⊆ Link4D L`, `β ∈ ℝ`, continuous `u`, and strictly positive continuous `φ > 0`,
`(P_{S, β} u(U))² ≤ P_{S, β}(u² · (P_{S, β} φ / φ))(U)`. -/
theorem regionGibbsProject_sq_le_lyapunov_ratio
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ)
    {u φ : GaugeConfig N L → ℝ} (hu : Continuous u) (hφ : Continuous φ)
    (hφ_pos : ∀ U', 0 < φ U') (U : GaugeConfig N L) :
    (regionGibbsProject S β u U) ^ 2 ≤
      regionGibbsProject S β
        (fun U' => (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U')) U := by
  have hφ_ne : ∀ U', φ U' ≠ 0 := fun U' => ne_of_gt (hφ_pos U')
  have hu2_div_cont : Continuous (fun U' => (u U') ^ 2 / φ U') :=
    (hu.pow 2).div hφ hφ_ne
  -- Step 1: For every `U'`, `2 u(U') P_S u(U') ≤ (u(U')² / φ(U')) P_S φ(U') + φ(U') P_S(u² / φ)(U')`
  have hpt : ∀ U' : GaugeConfig N L,
      (2 : ℝ) * (regionGibbsProject S β u U' * u U') ≤
        regionGibbsProject S β φ U' * ((u U') ^ 2 / φ U') +
          regionGibbsProject S β (fun W => (u W) ^ 2 / φ W) U' * φ U' := by
    intro U'
    have hφU' : 0 < φ U' := hφ_pos U'
    have hsplice_le : ∀ v : RegionSub S → SUN N,
        ((2 : ℝ) * u U') * u (spliceRegionCfg S U' v) ≤
          ((u U') ^ 2 / φ U') * φ (spliceRegionCfg S U' v) +
            φ U' * ((u (spliceRegionCfg S U' v)) ^ 2 / φ (spliceRegionCfg S U' v)) := by
      intro v
      set Uv := spliceRegionCfg S U' v
      have hφv : 0 < φ Uv := hφ_pos Uv
      have hsq : 0 ≤ φ U' * φ Uv * (u U' / φ U' - u Uv / φ Uv) ^ 2 :=
        mul_nonneg (mul_nonneg (le_of_lt hφU') (le_of_lt hφv)) (sq_nonneg _)
      have hid :
          φ U' * φ Uv * (u U' / φ U' - u Uv / φ Uv) ^ 2 =
            ((u U') ^ 2 / φ U') * φ Uv + φ U' * ((u Uv) ^ 2 / φ Uv) -
              ((2 : ℝ) * u U') * u Uv := by
        have h1 : φ U' ≠ 0 := ne_of_gt hφU'
        have h2 : φ Uv ≠ 0 := ne_of_gt hφv
        field_simp [h1, h2]
        ring
      linarith
    have hc_lhs : Continuous (fun W => ((2 : ℝ) * u U') * u W) :=
      continuous_const.mul hu
    have hc_t1 : Continuous (fun W => ((u U') ^ 2 / φ U') * φ W) :=
      continuous_const.mul hφ
    have hc_t2 : Continuous (fun W => φ U' * ((u W) ^ 2 / φ W)) :=
      continuous_const.mul hu2_div_cont
    have hmono := regionGibbsProject_mono S β
      (f := fun W => ((2 : ℝ) * u U') * u W)
      (g := fun W => ((u U') ^ 2 / φ U') * φ W + φ U' * ((u W) ^ 2 / φ W))
      hc_lhs (hc_t1.add hc_t2) U' hsplice_le
    rw [regionGibbsProject_const_mul,
      regionGibbsProject_add S β
        (f := fun W => ((u U') ^ 2 / φ U') * φ W)
        (g := fun W => φ U' * ((u W) ^ 2 / φ W))
        hc_t1 hc_t2 U',
      regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
    linarith
  -- Step 2: Integrate `hpt` under `P_{S, β}(·)(U)` and pull out `Sᶜ`-measurable projections!
  have hPu_cont : Continuous (regionGibbsProject S β u) := continuous_regionGibbsProject S β hu
  have hPφ_cont : Continuous (regionGibbsProject S β φ) := continuous_regionGibbsProject S β hφ
  have hPq_cont : Continuous (regionGibbsProject S β (fun W => (u W) ^ 2 / φ W)) :=
    continuous_regionGibbsProject S β hu2_div_cont
  have hc_L : Continuous (fun U' => (2 : ℝ) * (regionGibbsProject S β u U' * u U')) :=
    continuous_const.mul (hPu_cont.mul hu)
  have hc_R1 : Continuous (fun U' => regionGibbsProject S β φ U' * ((u U') ^ 2 / φ U')) :=
    hPφ_cont.mul hu2_div_cont
  have hc_R2 : Continuous (fun U' =>
      regionGibbsProject S β (fun W => (u W) ^ 2 / φ W) U' * φ U') :=
    hPq_cont.mul hφ
  have hint := regionGibbsProject_mono S β
    (f := fun U' => (2 : ℝ) * (regionGibbsProject S β u U' * u U'))
    (g := fun U' =>
      regionGibbsProject S β φ U' * ((u U') ^ 2 / φ U') +
        regionGibbsProject S β (fun W => (u W) ^ 2 / φ W) U' * φ U')
    hc_L (hc_R1.add hc_R2) U fun v => hpt _
  rw [regionGibbsProject_const_mul,
    regionGibbsProject_mul_left_of_compl S β u
      (fun _ _ heq => regionGibbsProject_congr_compl S β u heq) U,
    regionGibbsProject_add S β
      (f := fun U' => regionGibbsProject S β φ U' * ((u U') ^ 2 / φ U'))
      (g := fun U' => regionGibbsProject S β (fun W => (u W) ^ 2 / φ W) U' * φ U')
      hc_R1 hc_R2 U,
    regionGibbsProject_mul_left_of_compl S β (fun W => (u W) ^ 2 / φ W)
      (fun _ _ heq => regionGibbsProject_congr_compl S β φ heq) U,
    regionGibbsProject_mul_left_of_compl S β φ
      (fun _ _ heq => regionGibbsProject_congr_compl S β (fun W => (u W) ^ 2 / φ W) heq) U] at hint
  have hrhs_eq :
      regionGibbsProject S β
          (fun U' => (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U')) U =
        regionGibbsProject S β φ U *
          regionGibbsProject S β (fun W => (u W) ^ 2 / φ W) U := by
    have hrew :
        (fun U' : GaugeConfig N L => (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U')) =
          fun U' => regionGibbsProject S β φ U' * ((u U') ^ 2 / φ U') := by
      funext U'; ring
    rw [hrew,
      regionGibbsProject_mul_left_of_compl S β (fun W => (u W) ^ 2 / φ W)
        (fun _ _ heq => regionGibbsProject_congr_compl S β φ heq) U]
  rw [hrhs_eq]
  linarith

/-- **Doob–Lyapunov Conditional Residual Drift Lower Bound (`172419Z` §2)**:
For any `S ⊆ R ⊆ Link4D L`, `β ∈ ℝ`, continuous `u`, and strictly positive continuous `φ > 0`,
`P_{R, β}((1 - P_{S, β} φ / φ) · u²)(U) ≤ P_{R, β}((Q_{S, β} u)²)(U)`. -/
theorem regionGibbsProject_sq_residual_ge_lyapunov_drift
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {S R : Finset (Link4D L)} (hsub : S ⊆ R) (β : ℝ)
    {u φ : GaugeConfig N L → ℝ} (hu : Continuous u) (hφ : Continuous φ)
    (hφ_pos : ∀ U', 0 < φ U') (U : GaugeConfig N L) :
    regionGibbsProject R β
        (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) U ≤
      regionGibbsProject R β (fun U' => (regionGibbsResidual S β u U') ^ 2) U := by
  have hφ_ne : ∀ U', φ U' ≠ 0 := fun U' => ne_of_gt (hφ_pos U')
  have hPφ_cont : Continuous (regionGibbsProject S β φ) := continuous_regionGibbsProject S β hφ
  have hPu_cont : Continuous (regionGibbsProject S β u) := continuous_regionGibbsProject S β hu
  have hdrift_cont :
      Continuous (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) :=
    (continuous_const.sub (hPφ_cont.div hφ hφ_ne)).mul (hu.pow 2)
  have hq_cont : Continuous (fun U' => (regionGibbsResidual S β u U') ^ 2) :=
    (continuous_regionGibbsResidual S β hu).pow 2
  have hS_le : ∀ U₀ : GaugeConfig N L,
      regionGibbsProject S β
          (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) U₀ ≤
        regionGibbsProject S β (fun U' => (regionGibbsResidual S β u U') ^ 2) U₀ := by
    intro U₀
    have hpyth :
        regionGibbsProject S β (fun U' => (regionGibbsResidual S β u U') ^ 2) U₀ =
          regionGibbsProject S β (fun U' => (u U') ^ 2) U₀ -
            (regionGibbsProject S β u U₀) ^ 2 := by
      have hexp : (fun U' : GaugeConfig N L => (regionGibbsResidual S β u U') ^ 2) =
          fun U' =>
            ((u U') ^ 2 + ((-2 : ℝ) * (regionGibbsProject S β u U' * u U'))) +
              (regionGibbsProject S β u U') ^ 2 := by
        funext U'; unfold regionGibbsResidual; ring
      rw [hexp,
        regionGibbsProject_add S β
          (f := fun U' => (u U') ^ 2 + (-2 : ℝ) * (regionGibbsProject S β u U' * u U'))
          (g := fun U' => (regionGibbsProject S β u U') ^ 2)
          ((hu.pow 2).add (continuous_const.mul (hPu_cont.mul hu))) (hPu_cont.pow 2) U₀,
        regionGibbsProject_add S β
          (f := fun U' => (u U') ^ 2)
          (g := fun U' => (-2 : ℝ) * (regionGibbsProject S β u U' * u U'))
          (hu.pow 2) (continuous_const.mul (hPu_cont.mul hu)) U₀,
        regionGibbsProject_const_mul,
        regionGibbsProject_mul_left_of_compl S β u
          (fun _ _ heq => regionGibbsProject_congr_compl S β u heq) U₀,
        regionGibbsProject_of_compl S β
          (g := fun U' => (regionGibbsProject S β u U') ^ 2)
          (fun _ _ heq => by rw [regionGibbsProject_congr_compl S β u heq]) U₀]
      ring
    have hsplit :
        regionGibbsProject S β
            (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) U₀ =
          regionGibbsProject S β (fun U' => (u U') ^ 2) U₀ -
            regionGibbsProject S β
              (fun U' => (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U')) U₀ := by
      have hrew :
          (fun U' : GaugeConfig N L =>
            (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) =
            fun U' => (u U') ^ 2 - (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U') := by
        funext U'; ring
      rw [hrew,
        regionGibbsProject_sub S β
          (f := fun U' => (u U') ^ 2)
          (g := fun U' => (u U') ^ 2 * (regionGibbsProject S β φ U' / φ U'))
          (hu.pow 2) ((hu.pow 2).mul (hPφ_cont.div hφ hφ_ne)) U₀]
    rw [hpyth, hsplit]
    linarith [regionGibbsProject_sq_le_lyapunov_ratio S β hu hφ hφ_pos U₀]
  calc
    regionGibbsProject R β
        (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2) U
        = regionGibbsProject R β
            (regionGibbsProject S β
              (fun U' => (1 - regionGibbsProject S β φ U' / φ U') * (u U') ^ 2)) U :=
          (regionGibbsProject_subset_right hsub β hdrift_cont U).symm
    _ ≤ regionGibbsProject R β
          (regionGibbsProject S β (fun U' => (regionGibbsResidual S β u U') ^ 2)) U :=
          regionGibbsProject_mono R β
            (continuous_regionGibbsProject S β hdrift_cont)
            (continuous_regionGibbsProject S β hq_cont) U fun v => hS_le _
    _ = regionGibbsProject R β (fun U' => (regionGibbsResidual S β u U') ^ 2) U :=
          regionGibbsProject_subset_right hsub β hq_cont U

/-- Union of all `4,651` active radius-5 blocks `r(i - z) ≤ 5` around center `z` (`A_z ⊆ R_z`). -/
noncomputable def activePatchLinks (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (z : BlockGrid4D k) : Finset (Link4D L) := by
  classical
  exact (Finset.univ.filter (fun u : BlockGrid4D k => gridRangeDist (u - z) ≤ 5)).biUnion
    (fun u => overlapBlockLinks L k u)

theorem subset_activePatchLinks {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {z u : BlockGrid4D k} (hu : gridRangeDist (u - z) ≤ 5) :
    overlapBlockLinks L k u ⊆ activePatchLinks L k z := by
  classical
  intro e he
  unfold activePatchLinks
  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, he⟩

theorem activePatchLinks_subset_patchShellLinks
    {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)] (z : BlockGrid4D k) :
    activePatchLinks L k z ⊆ patchShellLinks L k z := by
  classical
  intro e he
  unfold activePatchLinks at he
  rcases Finset.mem_biUnion.mp he with ⟨u, hu_mem, heu⟩
  have hu5 : gridRangeDist (u - z) ≤ 5 := (Finset.mem_filter.mp hu_mem).2
  exact subset_patchShellLinks (by omega) heu

/-- Shell Lyapunov drift potential
`(5922871 / 8682000) * ∑_{r(j - z) = 6} (1 - P_{B_j, β} φ(U) / φ(U))` (`172419Z` §2). -/
noncomputable def shellLyapunovDrift
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) (φ : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  ((5922871 : ℝ) / 8682000) *
    ∑ j : BlockGrid4D k,
      if gridRangeDist (j - z) = 6 then
        1 - regionGibbsProject (overlapBlockLinks L k j) β φ U / φ U
      else 0

theorem continuous_shellLyapunovDrift
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (β : ℝ) (z : BlockGrid4D k) {φ : GaugeConfig N L → ℝ}
    (hφ : Continuous φ) (hφ_pos : ∀ U', 0 < φ U') :
    Continuous (shellLyapunovDrift L k β z φ) := by
  unfold shellLyapunovDrift
  refine continuous_const.mul (continuous_finsetSum _ fun j _ => ?_)
  by_cases hj : gridRangeDist (j - z) = 6
  · simp only [hj, ↓reduceIte]
    exact continuous_const.sub
      ((continuous_regionGibbsProject (overlapBlockLinks L k j) β hφ).div hφ
        (fun U' => ne_of_gt (hφ_pos U')))
  · simp only [hj, ↓reduceIte]; exact continuous_const

/-- **Doob–Lyapunov Positive Test-Function Sufficient Criterion for `(J)` (`172419Z` §2)**:
Suppose for each patch center `z : BlockGrid4D k` there exist:
1. An `(activePatchLinks L k z)ᶜ`-measurable continuous inner-patch quotient `c_z` satisfying
   `c_z(U) · P_{A_z, β}(patchQuadY f)(U) ≤ P_{A_z, β}((patchOpX f)² + (1/1000) patchQuadX f)(U)`
   for every continuous gauge-invariant `f` and configuration `U`;
2. A strictly positive continuous Lyapunov function `φ_z > 0` satisfying
   `θ ≤ c_z(U) + shellLyapunovDrift L k β z φ_z U` for every `U`.
Then `HasJointPatchShellCoercivity N L k β θ` holds! -/
theorem hasJointPatchShellCoercivity_of_positive_lyapunov
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {β θ : ℝ}
    (c : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hc_cont : ∀ z, Continuous (c z))
    (hc_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ activePatchLinks L k z → U₁ e = U₂ e) → c z U₁ = c z U₂)
    (hc_inner : ∀ (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ),
      Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ U' : GaugeConfig N L,
        c z U' * regionGibbsProject (activePatchLinks L k z) β (patchQuadY L k β z f) U' ≤
          regionGibbsProject (activePatchLinks L k z) β
            (fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W) U')
    (φ : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hφ_cont : ∀ z, Continuous (φ z))
    (hφ_pos : ∀ z U', 0 < φ z U')
    (hdrift_ge : ∀ z U', θ ≤ c z U' + shellLyapunovDrift L k β z (φ z) U') :
    HasJointPatchShellCoercivity N L k β θ := by
  classical
  intro f hf hfg z U
  set Rz := patchShellLinks L k z
  set Az := activePatchLinks L k z
  have hAz_sub : Az ⊆ Rz := activePatchLinks_subset_patchShellLinks z
  have hY_cont : Continuous (patchQuadY L k β z f) := continuous_patchQuadY L k β z hf
  let innerFn : GaugeConfig N L → ℝ :=
    fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W
  let cYFn : GaugeConfig N L → ℝ := fun U' => c z U' * patchQuadY L k β z f U'
  have hcY_cont : Continuous cYFn := (hc_cont z).mul hY_cont
  have hinner_cont : Continuous innerFn :=
    ((continuous_patchOpX L k β z hf).pow 2).add
      (continuous_const.mul (continuous_patchQuadX L k β z hf))
  -- 1) Inner disintegration: `P_{Rz, β}(c_z · patchQuadY f) ≤ P_{Rz, β}((patchOpX f)² + (1/1000) patchQuadX f)`
  have hinner_Rz :
      regionGibbsProject Rz β cYFn U ≤ regionGibbsProject Rz β innerFn U := by
    have hpull_Az : ∀ U₀ : GaugeConfig N L,
        regionGibbsProject Az β cYFn U₀ =
          c z U₀ * regionGibbsProject Az β (patchQuadY L k β z f) U₀ :=
      fun U₀ => regionGibbsProject_mul_left_of_compl Az β (patchQuadY L k β z f) (hc_compl z) U₀
    calc
      regionGibbsProject Rz β cYFn U
          = regionGibbsProject Rz β (regionGibbsProject Az β cYFn) U :=
            (regionGibbsProject_subset_right hAz_sub β hcY_cont U).symm
      _ ≤ regionGibbsProject Rz β (regionGibbsProject Az β innerFn) U := by
            refine regionGibbsProject_mono Rz β
              (continuous_regionGibbsProject Az β hcY_cont)
              (continuous_regionGibbsProject Az β hinner_cont) U fun v => ?_
            rw [hpull_Az]
            exact hc_inner z f hf hfg _
      _ = regionGibbsProject Rz β innerFn U :=
            regionGibbsProject_subset_right hAz_sub β hinner_cont U
  -- 2) Shell Lyapunov bound: `P_{Rz, β}(shellLyapunovDrift · patchQuadY f) ≤ (5922871/8682000) P_{Rz, β}(patchShellMixedQuad f)`
  have hshell_Rz :
      regionGibbsProject Rz β
          (fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') U ≤
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    have hrew :
        (fun U' : GaugeConfig N L =>
          shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') =
          fun U' => ((5922871 : ℝ) / 8682000) *
            ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
                  (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) := by
      funext U'
      unfold shellLyapunovDrift patchQuadY
      rw [mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hj : gridRangeDist (j - z) = 6
      · simp [hj]; ring
      · simp [hj]
    have hφ_ne : ∀ U', φ z U' ≠ 0 := fun U' => ne_of_gt (hφ_pos z U')
    have hterm_cont : ∀ (i j : BlockGrid4D k), Continuous
        (fun U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)) := by
      intro i j
      exact continuous_const.mul
        ((continuous_const.sub
          ((continuous_regionGibbsProject _ β (hφ_cont z)).div (hφ_cont z) hφ_ne)).mul
          ((continuous_regionGibbsResidual _ β hf).pow 2))
    rw [hrew, regionGibbsProject_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold patchShellMixedQuad
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => ∑ j : BlockGrid4D k,
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
                (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2))
          (fun i _ => continuous_finsetSum _ fun j _ => hterm_cont i j) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => ∑ j : BlockGrid4D k,
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
        (fun i _ => continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β
            (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [regionGibbsProject_finsetSum Rz β Finset.univ
          (fun j U' =>
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              ((1 - regionGibbsProject (overlapBlockLinks L k j) β (φ z) U' / φ z U') *
                (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2))
          (fun j _ => hterm_cont i j) U,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun j U' =>
          (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
            (regionGibbsResidual (overlapBlockLinks L k j) β
              (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
        (fun j _ =>
          continuous_const.mul ((continuous_regionGibbsResidual _ β
            (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
    by_cases hj : gridRangeDist (j - z) = 6
    · simp only [hj, ↓reduceIte]
      have hsub_j : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
      exact mul_le_mul_of_nonneg_left
        (regionGibbsProject_sq_residual_ge_lyapunov_drift hsub_j β
          (continuous_regionGibbsResidual _ β hf) (hφ_cont z) (hφ_pos z) U)
        (rad6WeightY_nonneg _)
    · simp only [hj, ↓reduceIte, zero_mul, le_refl]
  -- 3) Sum `hinner_Rz` and `hshell_Rz` and apply `θ ≤ c_z + shellLyapunovDrift`!
  have hdrift_cont : Continuous (shellLyapunovDrift L k β z (φ z)) :=
    continuous_shellLyapunovDrift L k β z (hφ_cont z) (hφ_pos z)
  have hθ_le :
      θ * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        regionGibbsProject Rz β (fun U' => c z U' * patchQuadY L k β z f U') U +
          regionGibbsProject Rz β
            (fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U') U := by
    have hpt : ∀ U' : GaugeConfig N L,
        θ * patchQuadY L k β z f U' ≤
          c z U' * patchQuadY L k β z f U' +
            shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U' := by
      intro U'
      have hY_nn : 0 ≤ patchQuadY L k β z f U' :=
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
      have hge := mul_le_mul_of_nonneg_right (hdrift_ge z U') hY_nn
      linarith
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => θ * patchQuadY L k β z f U')
      (g := fun U' =>
        c z U' * patchQuadY L k β z f U' +
          shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U')
      (continuous_const.mul hY_cont)
      (((hc_cont z).mul hY_cont).add (hdrift_cont.mul hY_cont)) U fun v => hpt _
    rw [regionGibbsProject_const_mul,
      regionGibbsProject_add Rz β
        (f := fun U' => c z U' * patchQuadY L k β z f U')
        (g := fun U' => shellLyapunovDrift L k β z (φ z) U' * patchQuadY L k β z f U')
        ((hc_cont z).mul hY_cont) (hdrift_cont.mul hY_cont) U] at hmono
    exact hmono
  have hRHS_split :
      regionGibbsProject Rz β
        (fun U' =>
          (patchOpX L k β z f U') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U') U =
      regionGibbsProject Rz β
        (fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W) U +
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    rw [regionGibbsProject_add Rz β
          (f := fun W => (patchOpX L k β z f W) ^ 2 + ((1 : ℝ) / 1000) * patchQuadX L k β z f W)
          (g := fun W => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f W)
          hinner_cont (continuous_const.mul (continuous_patchShellMixedQuad L k β z hf)) U,
      regionGibbsProject_const_mul]
  rw [hRHS_split]
  linarith [hθ_le, hinner_Rz, hshell_Rz]

/-! ## Section 2: Arbitrary-Density Conditional Variational Calculus & Sweep-Free Multiplicative
Enclosure for `HasJointPatchShellCoercivity` (`172419Z` §4, `170946Z` §1) -/

/-- `regionGibbsProject S 0` is normalized product-Haar conditional integration on `S`. -/
private theorem regionGibbsProject_zero_pos_of_pos
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) {W : GaugeConfig N L → ℝ}
    (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U') (U : GaugeConfig N L) :
    0 < regionGibbsProject S 0 W U := by
  unfold regionGibbsProject
  have hden_pos : 0 < regionGibbsDenom S 0 U := regionGibbsDenom_pos S 0 U
  let g : (RegionSub S → SUN N) → ℝ := fun v =>
    W (spliceRegionCfg S U v) * boltzmannWeight 0 (spliceRegionCfg S U v)
  have hg_cont : Continuous g :=
    (hW_cont.comp (continuous_spliceRegionCfg_right S U)).mul
      ((continuous_boltzmannWeight 0).comp (continuous_spliceRegionCfg_right S U))
  have hg_nn : 0 ≤ g := fun v =>
    mul_nonneg (le_of_lt (hW_pos _)) (le_of_lt (boltzmannWeight_pos 0 _))
  have hg_ne : g (fun _ => 1) ≠ 0 :=
    ne_of_gt (mul_pos (hW_pos _) (boltzmannWeight_pos 0 _))
  have hnum_pos : 0 < ∫ v, g v ∂(regionHaar N S) :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hg_nn hg_ne
  exact div_pos hnum_pos hden_pos

/-- **Arbitrary-Density Conditional Region Projection (`P_S^W = weightedRegionProject W S`)**:
Expressed directly in Bayes–Kallianpur–Striebel ratio form
`P_{S, 0}(f · W) / P_{S, 0}(W)` so continuity, tower absorption, and complementmeasurability
inherit immediately from `regionGibbsProject S 0`. -/
noncomputable def weightedRegionProject
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  regionGibbsProject S 0 (fun U' => f U' * W U') U /
    regionGibbsProject S 0 W U

/-- **Arbitrary-Density Conditional Fluctuation Residual (`Q_S^W = I - P_S^W`)**. -/
noncomputable def weightedRegionResidual
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f U - weightedRegionProject W S f U

/-- For `W = boltzmannWeight β`, `weightedRegionProject` coincides identically with
`regionGibbsProject S β`. -/
theorem weightedRegionProject_boltzmannWeight_eq
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (S : Finset (Link4D L)) (β : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    weightedRegionProject (boltzmannWeight β) S f U = regionGibbsProject S β f U := by
  unfold weightedRegionProject regionGibbsProject regionGibbsDenom
  have hbw0 : ∀ U' : GaugeConfig N L, boltzmannWeight 0 U' = 1 := fun U' => by
    unfold boltzmannWeight wilsonAction; simp
  simp only [hbw0, mul_one]
  have hd0 : (∫ _v : RegionSub S → SUN N, (1 : ℝ) ∂(regionHaar N S)) ≠ 0 := by
    have hp := regionGibbsDenom_pos S 0 U
    unfold regionGibbsDenom at hp
    simp only [hbw0] at hp
    exact ne_of_gt hp
  have hdβ : (∫ v : RegionSub S → SUN N,
      boltzmannWeight β (spliceRegionCfg S U v) ∂(regionHaar N S)) ≠ 0 :=
    ne_of_gt (regionGibbsDenom_pos S β U)
  field_simp [hd0, hdβ]

theorem continuous_weightedRegionProject
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (weightedRegionProject W S f) :=
  (continuous_regionGibbsProject S 0 (hf.mul hW_cont)).div
    (continuous_regionGibbsProject S 0 hW_cont)
    (fun U => ne_of_gt (regionGibbsProject_zero_pos_of_pos S hW_cont hW_pos U))

theorem continuous_weightedRegionResidual
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (weightedRegionResidual W S f) :=
  hf.sub (continuous_weightedRegionProject hW_cont hW_pos S hf)

theorem weightedRegionProject_congr_compl
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L)) (f : GaugeConfig N L → ℝ)
    {U₁ U₂ : GaugeConfig N L} (heq : ∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) :
    weightedRegionProject W S f U₁ = weightedRegionProject W S f U₂ := by
  unfold weightedRegionProject
  rw [regionGibbsProject_congr_compl S 0 (fun U' => f U' * W U') heq,
    regionGibbsProject_congr_compl S 0 W heq]

theorem weightedRegionProject_const
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) (c : ℝ) (U : GaugeConfig N L) :
    weightedRegionProject W S (fun _ => c) U = c := by
  unfold weightedRegionProject
  rw [regionGibbsProject_const_mul]
  exact mul_div_cancel_right₀ c
    (ne_of_gt (regionGibbsProject_zero_pos_of_pos S hW_cont hW_pos U))

theorem weightedRegionProject_const_mul
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    (c : ℝ) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    weightedRegionProject W S (fun U' => c * f U') U = c * weightedRegionProject W S f U := by
  unfold weightedRegionProject
  have hrew : (fun U' => (c * f U') * W U') = fun U' => c * (f U' * W U') := by
    funext U'; ring
  rw [hrew, regionGibbsProject_const_mul, mul_div_assoc]

theorem weightedRegionProject_add
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W)
    (S : Finset (Link4D L)) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    weightedRegionProject W S (fun U' => f U' + g U') U =
      weightedRegionProject W S f U + weightedRegionProject W S g U := by
  unfold weightedRegionProject
  have hrew : (fun U' => (f U' + g U') * W U') = fun U' => f U' * W U' + g U' * W U' := by
    funext U'; ring
  rw [hrew,
    regionGibbsProject_add S 0
      (f := fun U' => f U' * W U') (g := fun U' => g U' * W U')
      (hf.mul hW_cont) (hg.mul hW_cont) U,
    add_div]

theorem weightedRegionProject_sub
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W)
    (S : Finset (Link4D L)) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L) :
    weightedRegionProject W S (fun U' => f U' - g U') U =
      weightedRegionProject W S f U - weightedRegionProject W S g U := by
  unfold weightedRegionProject
  have hrew : (fun U' => (f U' - g U') * W U') = fun U' => f U' * W U' - g U' * W U' := by
    funext U'; ring
  rw [hrew,
    regionGibbsProject_sub S 0
      (f := fun U' => f U' * W U') (g := fun U' => g U' * W U')
      (hf.mul hW_cont) (hg.mul hW_cont) U,
    sub_div]

theorem weightedRegionProject_finsetSum
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {ι : Type*} (s : Finset ι)
    (f : ι → GaugeConfig N L → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (U : GaugeConfig N L) :
    weightedRegionProject W S (fun U' => ∑ i ∈ s, f i U') U =
      ∑ i ∈ s, weightedRegionProject W S (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact weightedRegionProject_const hW_cont hW_pos S 0 U
  | @insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : Continuous (fun U' => ∑ i ∈ s, f i U') :=
        continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hrew : (fun U' => ∑ i ∈ insert a s, f i U') =
          fun U' => f a U' + ∑ i ∈ s, f i U' := by
        funext U'; exact Finset.sum_insert ha
      rw [hrew, weightedRegionProject_add hW_cont S hfa hfs U,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

theorem weightedRegionProject_nonneg
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {f : GaugeConfig N L → ℝ}
    (hnn : ∀ U', 0 ≤ f U') (U : GaugeConfig N L) :
    0 ≤ weightedRegionProject W S f U := by
  unfold weightedRegionProject
  exact div_nonneg
    (regionGibbsProject_nonneg S 0 U fun _ => mul_nonneg (hnn _) (le_of_lt (hW_pos _)))
    (le_of_lt (regionGibbsProject_zero_pos_of_pos S hW_cont hW_pos U))

theorem weightedRegionProject_mono
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {f g : GaugeConfig N L → ℝ}
    (hf : Continuous f) (hg : Continuous g) (U : GaugeConfig N L)
    (hle : ∀ U', f U' ≤ g U') :
    weightedRegionProject W S f U ≤ weightedRegionProject W S g U := by
  have hnn : 0 ≤ weightedRegionProject W S (fun U' => g U' - f U') U :=
    weightedRegionProject_nonneg hW_cont hW_pos S (fun U' => sub_nonneg.mpr (hle U')) U
  rw [weightedRegionProject_sub hW_cont S hg hf U] at hnn
  linarith

theorem weightedRegionProject_mul_left_of_compl
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (W : GaugeConfig N L → ℝ) (S : Finset (Link4D L))
    {g : GaugeConfig N L → ℝ} (f : GaugeConfig N L → ℝ)
    (hg_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → g U₁ = g U₂)
    (U : GaugeConfig N L) :
    weightedRegionProject W S (fun U' => g U' * f U') U =
      g U * weightedRegionProject W S f U := by
  unfold weightedRegionProject
  have hrew : (fun U' => (g U' * f U') * W U') = fun U' => g U' * (f U' * W U') := by
    funext U'; ring
  rw [hrew, regionGibbsProject_mul_left_of_compl S 0 (fun U' => f U' * W U') hg_compl U,
    mul_div_assoc]

theorem weightedRegionProject_of_compl
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {g : GaugeConfig N L → ℝ}
    (hg_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → g U₁ = g U₂)
    (U : GaugeConfig N L) :
    weightedRegionProject W S g U = g U := by
  have h1 : weightedRegionProject W S g U =
      weightedRegionProject W S (fun U' => g U' * (1 : ℝ)) U := by
    congr 1; funext _; ring
  rw [h1, weightedRegionProject_mul_left_of_compl W S (fun _ => 1) hg_compl U,
    weightedRegionProject_const hW_cont hW_pos S 1 U, mul_one]

theorem weightedRegionResidual_of_compl
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    (S : Finset (Link4D L)) {g : GaugeConfig N L → ℝ}
    (hg_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → g U₁ = g U₂)
    (U : GaugeConfig N L) :
    weightedRegionResidual W S g U = 0 := by
  unfold weightedRegionResidual
  rw [weightedRegionProject_of_compl hW_cont hW_pos S hg_compl U, sub_self]

/-- **Bayes–Kallianpur–Striebel Subset Tower Absorption (`P_{S₂}^W (P_{S₁}^W f) = P_{S₂}^W f`)**. -/
theorem weightedRegionProject_subset_right
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    {S₁ S₂ : Finset (Link4D L)} (hsub : S₁ ⊆ S₂)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    weightedRegionProject W S₂ (weightedRegionProject W S₁ f) U =
      weightedRegionProject W S₂ f U := by
  have hP1_cont : Continuous (weightedRegionProject W S₁ f) :=
    continuous_weightedRegionProject hW_cont hW_pos S₁ hf
  unfold weightedRegionProject
  congr 1
  calc
    regionGibbsProject S₂ 0 (fun U' =>
        (regionGibbsProject S₁ 0 (fun U'' => f U'' * W U'') U' /
          regionGibbsProject S₁ 0 W U') * W U') U
        = regionGibbsProject S₂ 0
            (regionGibbsProject S₁ 0
              (fun U' => (weightedRegionProject W S₁ f U') * W U')) U :=
          (regionGibbsProject_subset_right hsub 0 (hP1_cont.mul hW_cont) U).symm
    _ = regionGibbsProject S₂ 0 (regionGibbsProject S₁ 0 (fun U'' => f U'' * W U'')) U := by
          congr 1; funext U₀
          rw [regionGibbsProject_mul_left_of_compl S₁ 0 W
            (fun _ _ heq => weightedRegionProject_congr_compl W S₁ f heq) U₀]
          unfold weightedRegionProject
          exact div_mul_cancel₀ _
            (ne_of_gt (regionGibbsProject_zero_pos_of_pos S₁ hW_cont hW_pos U₀))
    _ = regionGibbsProject S₂ 0 (fun U' => f U' * W U') U :=
          regionGibbsProject_subset_right hsub 0 (hf.mul hW_cont) U

/-- Conditional variance contraction `P_R^W((Q_S^W h)²) ≤ P_R^W(h²)` for `S ⊆ R`. -/
theorem weightedRegionProject_superset_sq_residual_le
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    {S R : Finset (Link4D L)} (hsub : S ⊆ R)
    {h : GaugeConfig N L → ℝ} (hh : Continuous h) (U : GaugeConfig N L) :
    weightedRegionProject W R (fun U' => (weightedRegionResidual W S h U') ^ 2) U ≤
      weightedRegionProject W R (fun U' => (h U') ^ 2) U := by
  have hPh : Continuous (weightedRegionProject W S h) :=
    continuous_weightedRegionProject hW_cont hW_pos S hh
  have hc_h2_top : Continuous (fun U' => (h U') ^ 2) := hh.pow 2
  have hQh : Continuous (fun U' => (weightedRegionResidual W S h U') ^ 2) :=
    (continuous_weightedRegionResidual hW_cont hW_pos S hh).pow 2
  have hS_le : ∀ U₀ : GaugeConfig N L,
      weightedRegionProject W S (fun U' => (weightedRegionResidual W S h U') ^ 2) U₀ ≤
        weightedRegionProject W S (fun U' => (h U') ^ 2) U₀ := by
    intro U₀
    have hexp : (fun U' : GaugeConfig N L => (weightedRegionResidual W S h U') ^ 2) =
        fun U' =>
          ((h U') ^ 2 + ((-2 : ℝ) * (weightedRegionProject W S h U' * h U'))) +
            (weightedRegionProject W S h U') ^ 2 := by
      funext U'; unfold weightedRegionResidual; ring
    have hc_h2 : Continuous (fun U' => (h U') ^ 2) := hh.pow 2
    have hc_m2 : Continuous (fun U' => (-2 : ℝ) * (weightedRegionProject W S h U' * h U')) :=
      continuous_const.mul (hPh.mul hh)
    have hc_Ph2 : Continuous (fun U' => (weightedRegionProject W S h U') ^ 2) := hPh.pow 2
    rw [hexp,
      weightedRegionProject_add hW_cont S
        (f := fun U' => (h U') ^ 2 + (-2 : ℝ) * (weightedRegionProject W S h U' * h U'))
        (g := fun U' => (weightedRegionProject W S h U') ^ 2)
        (hc_h2.add hc_m2) hc_Ph2 U₀,
      weightedRegionProject_add hW_cont S
        (f := fun U' => (h U') ^ 2)
        (g := fun U' => (-2 : ℝ) * (weightedRegionProject W S h U' * h U'))
        hc_h2 hc_m2 U₀,
      weightedRegionProject_const_mul,
      weightedRegionProject_mul_left_of_compl W S h
        (fun _ _ heq => weightedRegionProject_congr_compl W S h heq) U₀,
      weightedRegionProject_of_compl hW_cont hW_pos S
        (g := fun U' => (weightedRegionProject W S h U') ^ 2)
        (fun _ _ heq => by rw [weightedRegionProject_congr_compl W S h heq]) U₀]
    have hmul_sq : weightedRegionProject W S h U₀ * weightedRegionProject W S h U₀ =
        (weightedRegionProject W S h U₀) ^ 2 := (sq _).symm
    rw [hmul_sq]
    have hsq_nn : 0 ≤ (weightedRegionProject W S h U₀) ^ 2 := sq_nonneg _
    linarith
  calc
    weightedRegionProject W R (fun U' => (weightedRegionResidual W S h U') ^ 2) U
        = weightedRegionProject W R
            (weightedRegionProject W S (fun U' => (weightedRegionResidual W S h U') ^ 2)) U :=
          (weightedRegionProject_subset_right hW_cont hW_pos hsub hQh U).symm
    _ ≤ weightedRegionProject W R (weightedRegionProject W S (fun U' => (h U') ^ 2)) U :=
          weightedRegionProject_mono hW_cont hW_pos R
            (continuous_weightedRegionProject hW_cont hW_pos S hQh)
            (continuous_weightedRegionProject hW_cont hW_pos S hc_h2_top) U hS_le
    _ = weightedRegionProject W R (fun U' => (h U') ^ 2) U :=
          weightedRegionProject_subset_right hW_cont hW_pos hsub hc_h2_top U

/-- **Single-Block Variational Minimum Principle (`170946Z` §1)**:
For any `S ⊆ R` and any `Sᶜ`-measurable continuous `u`,
`P_R^W((Q_S^W f)²)(U) ≤ P_R^W((f - u)²)(U)`. -/
theorem weightedRegionProject_sq_residual_le_of_compl
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    {S R : Finset (Link4D L)} (hsub : S ⊆ R)
    {f u : GaugeConfig N L → ℝ} (hf : Continuous f) (hu : Continuous u)
    (hu_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → u U₁ = u U₂)
    (U : GaugeConfig N L) :
    weightedRegionProject W R (fun U' => (weightedRegionResidual W S f U') ^ 2) U ≤
      weightedRegionProject W R (fun U' => (f U' - u U') ^ 2) U := by
  have hQ_eq : weightedRegionResidual W S (fun U' => f U' - u U') =
      weightedRegionResidual W S f := by
    funext U'
    unfold weightedRegionResidual
    rw [weightedRegionProject_sub hW_cont S hf hu U',
      weightedRegionProject_of_compl hW_cont hW_pos S hu_compl U']
    ring
  rw [← hQ_eq]
  exact weightedRegionProject_superset_sq_residual_le hW_cont hW_pos hsub (hf.sub hu) U

/-- **Commuting-Pair Double-Residual Variational Minimum Principle (`172419Z` §4)**:
Whenever `S₁, S₂ ⊆ R` have commuting weighted projections `P_{S₁}^W ∘ P_{S₂}^W = P_{S₂}^W ∘ P_{S₁}^W`,
for every continuous `f`, `S₁ᶜ`-measurable `u`, and `S₂ᶜ`-measurable `v`,
`P_R^W((Q_{S₂}^W (Q_{S₁}^W f))²)(U) ≤ P_R^W((f - u - v)²)(U)`. -/
theorem weightedRegionProject_sq_doubleResidual_le_of_comm
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    {S₁ S₂ R : Finset (Link4D L)} (hsub₁ : S₁ ⊆ R) (hsub₂ : S₂ ⊆ R)
    (hcomm : ∀ g : GaugeConfig N L → ℝ, Continuous g → ∀ U',
      weightedRegionProject W S₁ (weightedRegionProject W S₂ g) U' =
        weightedRegionProject W S₂ (weightedRegionProject W S₁ g) U')
    {f u v : GaugeConfig N L → ℝ} (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (hu_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S₁ → U₁ e = U₂ e) → u U₁ = u U₂)
    (hv_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S₂ → U₁ e = U₂ e) → v U₁ = v U₂)
    (U : GaugeConfig N L) :
    weightedRegionProject W R
        (fun U' => (weightedRegionResidual W S₂ (weightedRegionResidual W S₁ f) U') ^ 2) U ≤
      weightedRegionProject W R (fun U' => (f U' - u U' - v U') ^ 2) U := by
  have hQ₁_sub : ∀ (a b : GaugeConfig N L → ℝ), Continuous a → Continuous b →
      weightedRegionResidual W S₁ (fun U' => a U' - b U') =
        fun U' => weightedRegionResidual W S₁ a U' - weightedRegionResidual W S₁ b U' := by
    intro a b ha hb; funext U'; unfold weightedRegionResidual
    rw [weightedRegionProject_sub hW_cont S₁ ha hb U']; ring
  have hQ₂_sub : ∀ (a b : GaugeConfig N L → ℝ), Continuous a → Continuous b →
      weightedRegionResidual W S₂ (fun U' => a U' - b U') =
        fun U' => weightedRegionResidual W S₂ a U' - weightedRegionResidual W S₂ b U' := by
    intro a b ha hb; funext U'; unfold weightedRegionResidual
    rw [weightedRegionProject_sub hW_cont S₂ ha hb U']; ring
  have hQ₂Q₁_v :
      weightedRegionResidual W S₂ (weightedRegionResidual W S₁ v) = fun _ => 0 := by
    funext U'
    have hcomm_res :
        weightedRegionResidual W S₂ (weightedRegionResidual W S₁ v) U' =
          weightedRegionResidual W S₁ (weightedRegionResidual W S₂ v) U' := by
      unfold weightedRegionResidual
      rw [weightedRegionProject_sub hW_cont S₂ hv
            (continuous_weightedRegionProject hW_cont hW_pos S₁ hv) U',
        weightedRegionProject_sub hW_cont S₁ hv
          (continuous_weightedRegionProject hW_cont hW_pos S₂ hv) U',
        hcomm v hv U']
      ring
    rw [hcomm_res]
    have hQ₂v : weightedRegionResidual W S₂ v = fun _ => 0 := by
      funext W'; exact weightedRegionResidual_of_compl hW_cont hW_pos S₂ hv_compl W'
    rw [hQ₂v]
    unfold weightedRegionResidual
    rw [weightedRegionProject_const hW_cont hW_pos S₁ 0 U', sub_self]
  have hQ_eq :
      weightedRegionResidual W S₂
          (weightedRegionResidual W S₁ (fun U' => f U' - u U' - v U')) =
        weightedRegionResidual W S₂ (weightedRegionResidual W S₁ f) := by
    rw [hQ₁_sub (fun U' => f U' - u U') v (hf.sub hu) hv,
      hQ₁_sub f u hf hu]
    have hQ₁u : weightedRegionResidual W S₁ u = fun _ => 0 := by
      funext W'; exact weightedRegionResidual_of_compl hW_cont hW_pos S₁ hu_compl W'
    have hsimpl :
        (fun U' => (weightedRegionResidual W S₁ f U' - weightedRegionResidual W S₁ u U') -
          weightedRegionResidual W S₁ v U') =
        fun U' => weightedRegionResidual W S₁ f U' - weightedRegionResidual W S₁ v U' := by
      rw [hQ₁u]; funext U'; ring
    rw [hsimpl,
      hQ₂_sub (weightedRegionResidual W S₁ f) (weightedRegionResidual W S₁ v)
        (continuous_weightedRegionResidual hW_cont hW_pos S₁ hf)
        (continuous_weightedRegionResidual hW_cont hW_pos S₁ hv),
      hQ₂Q₁_v]
    funext U'; ring
  rw [← hQ_eq]
  exact le_trans
    (weightedRegionProject_superset_sq_residual_le hW_cont hW_pos hsub₂
      (continuous_weightedRegionResidual hW_cont hW_pos S₁ ((hf.sub hu).sub hv)) U)
    (weightedRegionProject_superset_sq_residual_le hW_cont hW_pos hsub₁
      ((hf.sub hu).sub hv) U)

/-- Weighted counterparts of `patchOpX`, `patchQuadX`, `patchQuadY`, and `patchShellMixedQuad`
for an arbitrary positive continuous weight `W`. -/
noncomputable def weightedPatchOpX
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (W : GaugeConfig N L → ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightW (gridRangeDist (i - z)) *
      weightedRegionResidual W (overlapBlockLinks L k i) f U

noncomputable def weightedPatchQuadX
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (W : GaugeConfig N L → ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightW (gridRangeDist (i - z)) *
      (weightedRegionResidual W (overlapBlockLinks L k i) f U) ^ 2

noncomputable def weightedPatchQuadY
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (W : GaugeConfig N L → ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k,
    rad6WeightY (gridRangeDist (i - z)) *
      (weightedRegionResidual W (overlapBlockLinks L k i) f U) ^ 2

noncomputable def weightedPatchShellMixedQuad
    {N : ℕ} (L k : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (W : GaugeConfig N L → ℝ) (z : BlockGrid4D k) (f : GaugeConfig N L → ℝ)
    (U : GaugeConfig N L) : ℝ :=
  ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
    (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
      (weightedRegionResidual W (overlapBlockLinks L k j)
        (weightedRegionResidual W (overlapBlockLinks L k i) f) U) ^ 2

/-- **Sweep-Free Radius-6 Relative Quotient Factor (`172419Z` §4, `170946Z` §1)**:
`r_0(lam) := exp(-2 lam) / (1 + √579100 · (exp(lam) - 1))²`, using the exact radius-6 weight sum
`∑ w_i = 5791 / 10` (`sum_rad6WeightW_eq`) and `η = 1 / 1000` (`(∑ w_i) / η = 579100`). -/
noncomputable def sweepFreePatchShellFactor (lam : ℝ) : ℝ :=
  Real.exp (-2 * lam) / (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2

theorem sweepFreePatchShellFactor_pos {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < sweepFreePatchShellFactor lam := by
  unfold sweepFreePatchShellFactor
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp lam := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hlam
  have hden_pos : 0 < 1 + Real.sqrt 579100 * (Real.exp lam - 1) := by
    have hnn : 0 ≤ Real.sqrt 579100 * (Real.exp lam - 1) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  exact div_pos (Real.exp_pos _) (sq_pos_of_pos hden_pos)

/-- Radon–Nikodym sandwich between `weightedRegionProject W S` and `regionGibbsProject S β`
when `c_z(U') exp(-lam / 2) bw_β(U') ≤ W(U') ≤ c_z(U') exp(lam / 2) bw_β(U')` with `c_z`
constant along `S`-splices (`S ⊆ R_z`). -/
private theorem weightedRegionProject_radonNikodym_bounds
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {W c_z : GaugeConfig N L → ℝ} (hW_cont : Continuous W) (hW_pos : ∀ U', 0 < W U')
    {S : Finset (Link4D L)} {β lam : ℝ}
    (hc_pos : ∀ U', 0 < c_z U')
    (hc_compl : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, e ∉ S → U₁ e = U₂ e) → c_z U₁ = c_z U₂)
    (hW_bounds : ∀ U',
      c_z U' * Real.exp (-lam / 2) * boltzmannWeight β U' ≤ W U' ∧
        W U' ≤ c_z U' * Real.exp (lam / 2) * boltzmannWeight β U')
    {g : GaugeConfig N L → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ U', 0 ≤ g U')
    (U : GaugeConfig N L) :
    Real.exp (-lam) * regionGibbsProject S β g U ≤ weightedRegionProject W S g U ∧
      weightedRegionProject W S g U ≤ Real.exp lam * regionGibbsProject S β g U := by
  have hcU_pos : 0 < c_z U := hc_pos U
  have hcU_ne : c_z U ≠ 0 := ne_of_gt hcU_pos
  have hden_β_pos : 0 < regionGibbsProject S 0 (boltzmannWeight β) U :=
    regionGibbsProject_zero_pos_of_pos S (continuous_boltzmannWeight β) (boltzmannWeight_pos β) U
  have hden_W_pos : 0 < regionGibbsProject S 0 W U :=
    regionGibbsProject_zero_pos_of_pos S hW_cont hW_pos U
  have hβ_eq : regionGibbsProject S β g U =
      regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U /
        regionGibbsProject S 0 (boltzmannWeight β) U := by
    rw [← weightedRegionProject_boltzmannWeight_eq S β g U]
    rfl
  -- Bounds on numerator `P_{S, 0}(g · W)(U)` and denominator `P_{S, 0}(W)(U)`
  have hnum_ub :
      regionGibbsProject S 0 (fun U' => g U' * W U') U ≤
        (c_z U * Real.exp (lam / 2)) *
          regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U := by
    have hmono := regionGibbsProject_mono S 0
      (f := fun U' => g U' * W U')
      (g := fun U' => (c_z U * Real.exp (lam / 2)) * (g U' * boltzmannWeight β U'))
      (hg_cont.mul hW_cont)
      (continuous_const.mul (hg_cont.mul (continuous_boltzmannWeight β))) U fun v => by
        set Uv := spliceRegionCfg S U v
        have hcv : c_z Uv = c_z U :=
          hc_compl Uv U fun e he => spliceRegionCfg_apply_not_mem S U v he
        have hw := (hW_bounds Uv).2
        rw [hcv] at hw
        have hmul := mul_le_mul_of_nonneg_left hw (hg_nn Uv)
        linarith
    rwa [regionGibbsProject_const_mul] at hmono
  have hnum_lb :
      (c_z U * Real.exp (-lam / 2)) *
          regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U ≤
        regionGibbsProject S 0 (fun U' => g U' * W U') U := by
    have hmono := regionGibbsProject_mono S 0
      (f := fun U' => (c_z U * Real.exp (-lam / 2)) * (g U' * boltzmannWeight β U'))
      (g := fun U' => g U' * W U')
      (continuous_const.mul (hg_cont.mul (continuous_boltzmannWeight β)))
      (hg_cont.mul hW_cont) U fun v => by
        set Uv := spliceRegionCfg S U v
        have hcv : c_z Uv = c_z U :=
          hc_compl Uv U fun e he => spliceRegionCfg_apply_not_mem S U v he
        have hw := (hW_bounds Uv).1
        rw [hcv] at hw
        have hmul := mul_le_mul_of_nonneg_left hw (hg_nn Uv)
        linarith
    rwa [regionGibbsProject_const_mul] at hmono
  have hden_ub :
      regionGibbsProject S 0 W U ≤
        (c_z U * Real.exp (lam / 2)) * regionGibbsProject S 0 (boltzmannWeight β) U := by
    have hmono := regionGibbsProject_mono S 0
      (f := W)
      (g := fun U' => (c_z U * Real.exp (lam / 2)) * boltzmannWeight β U')
      hW_cont (continuous_const.mul (continuous_boltzmannWeight β)) U fun v => by
        set Uv := spliceRegionCfg S U v
        have hcv : c_z Uv = c_z U :=
          hc_compl Uv U fun e he => spliceRegionCfg_apply_not_mem S U v he
        have hw := (hW_bounds Uv).2
        rwa [hcv] at hw
    rwa [regionGibbsProject_const_mul] at hmono
  have hden_lb :
      (c_z U * Real.exp (-lam / 2)) * regionGibbsProject S 0 (boltzmannWeight β) U ≤
        regionGibbsProject S 0 W U := by
    have hmono := regionGibbsProject_mono S 0
      (f := fun U' => (c_z U * Real.exp (-lam / 2)) * boltzmannWeight β U')
      (g := W)
      (continuous_const.mul (continuous_boltzmannWeight β)) hW_cont U fun v => by
        set Uv := spliceRegionCfg S U v
        have hcv : c_z Uv = c_z U :=
          hc_compl Uv U fun e he => spliceRegionCfg_apply_not_mem S U v he
        have hw := (hW_bounds Uv).1
        rwa [hcv] at hw
    rwa [regionGibbsProject_const_mul] at hmono
  have hnum_β_nn : 0 ≤ regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U :=
    regionGibbsProject_nonneg S 0 U fun _ =>
      mul_nonneg (hg_nn _) (le_of_lt (boltzmannWeight_pos β _))
  unfold weightedRegionProject
  rw [hβ_eq]
  refine ⟨?_, ?_⟩
  · calc
      Real.exp (-lam) *
          (regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U /
            regionGibbsProject S 0 (boltzmannWeight β) U)
          = ((c_z U * Real.exp (-lam / 2)) *
              regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U) /
            ((c_z U * Real.exp (lam / 2)) *
              regionGibbsProject S 0 (boltzmannWeight β) U) := by
            have he_eq : Real.exp (-lam) = Real.exp (-lam / 2) / Real.exp (lam / 2) := by
              rw [← Real.exp_sub]; congr 1; ring
            rw [he_eq]
            have he_ne : Real.exp (lam / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
            have hd_ne : regionGibbsProject S 0 (boltzmannWeight β) U ≠ 0 := ne_of_gt hden_β_pos
            field_simp [hcU_ne, he_ne, hd_ne]
      _ ≤ regionGibbsProject S 0 (fun U' => g U' * W U') U /
            regionGibbsProject S 0 W U :=
            div_le_div₀ (regionGibbsProject_nonneg S 0 U fun _ =>
              mul_nonneg (hg_nn _) (le_of_lt (hW_pos _)))
              hnum_lb hden_W_pos hden_ub
  · calc
      regionGibbsProject S 0 (fun U' => g U' * W U') U / regionGibbsProject S 0 W U
          ≤ ((c_z U * Real.exp (lam / 2)) *
              regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U) /
            ((c_z U * Real.exp (-lam / 2)) *
              regionGibbsProject S 0 (boltzmannWeight β) U) :=
            div_le_div₀
              (mul_nonneg (mul_nonneg (le_of_lt hcU_pos) (le_of_lt (Real.exp_pos _))) hnum_β_nn)
              hnum_ub
              (mul_pos (mul_pos hcU_pos (Real.exp_pos _)) hden_β_pos)
              hden_lb
      _ = Real.exp lam *
            (regionGibbsProject S 0 (fun U' => g U' * boltzmannWeight β U') U /
              regionGibbsProject S 0 (boltzmannWeight β) U) := by
            have he_eq : Real.exp lam = Real.exp (lam / 2) / Real.exp (-lam / 2) := by
              rw [← Real.exp_sub]; congr 1; ring
            rw [he_eq]
            have he_ne : Real.exp (-lam / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
            have hd_ne : regionGibbsProject S 0 (boltzmannWeight β) U ≠ 0 := ne_of_gt hden_β_pos
            field_simp [hcU_ne, he_ne, hd_ne]

set_option maxHeartbeats 600000 in
/-- **Sweep-Free Arbitrary-Density / Finite-Model Relative Enclosure Theorem for `(J)`
(`172419Z` §4, `170946Z` §1)**:
Let `40 ≤ k μ` (`∑ w_i = 5791 / 10`) and suppose for every patch center `z : BlockGrid4D k` there
exists a strictly positive continuous comparison weight `W_z : GaugeConfig N L → ℝ` such that:
1. `W_z` commutes on active-core / shell block pairs `(i, j)` (`r(i - z) ≤ 4`, `r(j - z) = 6`);
2. `W_z` satisfies the log-density sandwich `c_z exp(-lam / 2) bw_β ≤ W_z ≤ c_z exp(lam / 2) bw_β`
   (`lam ≥ 0`) with `(patchShellLinks L k z)ᶜ`-measurable `c_z > 0`;
3. `W_z` satisfies the Joint Patch-Shell inequality `(J)` at threshold `θ_fin ≥ 0`.
Then the **exact 4D `SU(N)` Wilson law** satisfies
`HasJointPatchShellCoercivity N L k β (sweepFreePatchShellFactor lam * θ_fin)` **with no sweep
length penalty and no denominator floor assumption**. -/
theorem hasJointPatchShellCoercivity_of_weightedModel_enclosure
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (hk : ∀ μ : Fin 4, 40 ≤ k μ)
    {β lam θ_fin : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ_fin)
    (W : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hW_cont : ∀ z, Continuous (W z))
    (hW_pos : ∀ z U', 0 < W z U')
    (hW_comm : ∀ (z i j : BlockGrid4D k),
      gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
      ∀ g : GaugeConfig N L → ℝ, Continuous g → ∀ U',
        weightedRegionProject (W z) (overlapBlockLinks L k i)
          (weightedRegionProject (W z) (overlapBlockLinks L k j) g) U' =
        weightedRegionProject (W z) (overlapBlockLinks L k j)
          (weightedRegionProject (W z) (overlapBlockLinks L k i) g) U')
    (c : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hc_pos : ∀ z U', 0 < c z U')
    (hc_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ patchShellLinks L k z → U₁ e = U₂ e) → c z U₁ = c z U₂)
    (hW_bounds : ∀ z U',
      c z U' * Real.exp (-lam / 2) * boltzmannWeight β U' ≤ W z U' ∧
        W z U' ≤ c z U' * Real.exp (lam / 2) * boltzmannWeight β U')
    (hJ_W : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ (z : BlockGrid4D k) (U' : GaugeConfig N L),
        θ_fin *
          weightedRegionProject (W z) (patchShellLinks L k z)
            (weightedPatchQuadY L k (W z) z f) U' ≤
        weightedRegionProject (W z) (patchShellLinks L k z)
          (fun U'' =>
            (weightedPatchOpX L k (W z) z f U'') ^ 2 +
              ((1 : ℝ) / 1000) * weightedPatchQuadX L k (W z) z f U'' +
              ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k (W z) z f U'') U') :
    HasJointPatchShellCoercivity N L k β (sweepFreePatchShellFactor lam * θ_fin) := by
  classical
  intro f hf hfg z U
  set Rz := patchShellLinks L k z
  set Wz := W z
  have hWz_cont : Continuous Wz := hW_cont z
  have hWz_pos : ∀ U', 0 < Wz U' := hW_pos z
  -- Helper: `c z` is also `Sᶜ`-measurable for every `S ⊆ Rz`
  have hc_sub : ∀ {S : Finset (Link4D L)}, S ⊆ Rz →
      ∀ U₁ U₂ : GaugeConfig N L, (∀ e ∉ S, U₁ e = U₂ e) → c z U₁ = c z U₂ :=
    fun hsub U₁ U₂ heq => hc_compl z U₁ U₂ fun e he => heq e fun hs => he (hsub hs)
  -- 1) Variational lower bound on `P_{Rz}^{Wz}(weightedPatchQuadY)`:
  --    `exp(-lam) * P_{Rz, β}(patchQuadY β) ≤ P_{Rz}^{Wz}(weightedPatchQuadY Wz)`
  have hY_lb :
      Real.exp (-lam) * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        weightedRegionProject Wz Rz (weightedPatchQuadY L k Wz z f) U := by
    have hY_W_cont : Continuous (weightedPatchQuadY L k Wz z f) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul
          ((continuous_weightedRegionResidual hWz_cont hWz_pos _ hf).pow 2)
    have hY_W_nn : ∀ U', 0 ≤ weightedPatchQuadY L k Wz z f U' := fun _ =>
      Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightY_nonneg _) (sq_nonneg _)
    have hrn := (weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
      (hc_pos z) (hc_compl z) (hW_bounds z) hY_W_cont hY_W_nn U).1
    have hvar : regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        regionGibbsProject Rz β (weightedPatchQuadY L k Wz z f) U := by
      unfold patchQuadY weightedPatchQuadY
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
            (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hf).pow 2)) U,
        regionGibbsProject_finsetSum Rz β Finset.univ
          (fun i U' => rad6WeightY (gridRangeDist (i - z)) *
            (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2)
          (fun i _ => continuous_const.mul
            ((continuous_weightedRegionResidual hWz_cont hWz_pos _ hf).pow 2)) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi4 : gridRangeDist (i - z) ≤ 4
      · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
        have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
        have hbw_cont : Continuous (boltzmannWeight β : GaugeConfig N L → ℝ) :=
          continuous_boltzmannWeight β
        have h1 := weightedRegionProject_sq_residual_le_of_compl
          hbw_cont (boltzmannWeight_pos β) hsub_i hf
          (continuous_weightedRegionProject hWz_cont hWz_pos (overlapBlockLinks L k i) hf)
          (fun _ _ heq => weightedRegionProject_congr_compl Wz (overlapBlockLinks L k i) f heq) U
        have hL_eq :
            weightedRegionProject (boltzmannWeight β) Rz
              (fun U' => (weightedRegionResidual (boltzmannWeight β)
                (overlapBlockLinks L k i) f U') ^ 2) U =
            regionGibbsProject Rz β
              (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
          rw [weightedRegionProject_boltzmannWeight_eq]
          congr 1; funext U'
          unfold weightedRegionResidual regionGibbsResidual
          rw [weightedRegionProject_boltzmannWeight_eq]
        have hR_eq :
            weightedRegionProject (boltzmannWeight β) Rz
              (fun U' => (f U' - weightedRegionProject Wz (overlapBlockLinks L k i) f U') ^ 2) U =
            regionGibbsProject Rz β
              (fun U' => (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2) U := by
          rw [weightedRegionProject_boltzmannWeight_eq]
          rfl
        rwa [hL_eq, hR_eq] at h1
      · rw [rad6WeightY_eq_zero_of_ge_five (by omega)]; simp
    exact le_trans (mul_le_mul_of_nonneg_left hvar (le_of_lt (Real.exp_pos _))) hrn
  -- 2) Variational upper bounds on `P_{Rz}^{Wz}(weightedPatchQuadX)` and `P_{Rz}^{Wz}(weightedPatchShellMixedQuad)`
  have hQX_ub :
      weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    have hvar : weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
        weightedRegionProject Wz Rz (patchQuadX L k β z f) U := by
      unfold weightedPatchQuadX patchQuadX
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
              (weightedRegionResidual Wz (overlapBlockLinks L k i) f U') ^ 2)
            (fun i _ => continuous_const.mul
              ((continuous_weightedRegionResidual hWz_cont hWz_pos _ hf).pow 2)) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
            (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
          (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hf).pow 2)) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [weightedRegionProject_const_mul, weightedRegionProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightW_nonneg _)
        have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
        exact weightedRegionProject_sq_residual_le_of_compl hWz_cont hWz_pos hsub_i hf
          (continuous_regionGibbsProject _ β hf)
          (fun _ _ heq => regionGibbsProject_congr_compl _ β f heq) U
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
    have hrn := (weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
      (hc_pos z) (hc_compl z) (hW_bounds z) (continuous_patchQuadX L k β z hf)
      (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)) U).2
    exact le_trans hvar hrn
  have hMix_ub :
      weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U ≤
        Real.exp lam * regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    have hvar : weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U ≤
        weightedRegionProject Wz Rz (patchShellMixedQuad L k β z f) U := by
      unfold weightedPatchShellMixedQuad patchShellMixedQuad
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun i U' => ∑ j : BlockGrid4D k,
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual Wz (overlapBlockLinks L k j)
                  (weightedRegionResidual Wz (overlapBlockLinks L k i) f) U') ^ 2)
            (fun i _ => continuous_finsetSum _ fun j _ =>
              continuous_const.mul ((continuous_weightedRegionResidual hWz_cont hWz_pos _
                (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)).pow 2)) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun i U' => ∑ j : BlockGrid4D k,
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
          (fun i _ => continuous_finsetSum _ fun j _ =>
            continuous_const.mul ((continuous_regionGibbsResidual _ β
              (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
            (fun j U' =>
              (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
                (weightedRegionResidual Wz (overlapBlockLinks L k j)
                  (weightedRegionResidual Wz (overlapBlockLinks L k i) f) U') ^ 2)
            (fun j _ =>
              continuous_const.mul ((continuous_weightedRegionResidual hWz_cont hWz_pos _
                (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)).pow 2)) U,
        weightedRegionProject_finsetSum hWz_cont hWz_pos Rz Finset.univ
          (fun j U' =>
            (if gridRangeDist (j - z) = 6 then rad6WeightY (gridRangeDist (i - z)) else 0) *
              (regionGibbsResidual (overlapBlockLinks L k j) β
                (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2)
          (fun j _ =>
            continuous_const.mul ((continuous_regionGibbsResidual _ β
              (continuous_regionGibbsResidual _ β hf)).pow 2)) U]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [weightedRegionProject_const_mul, weightedRegionProject_const_mul]
      by_cases hj6 : gridRangeDist (j - z) = 6
      · simp only [hj6, ↓reduceIte]
        by_cases hi4 : gridRangeDist (i - z) ≤ 4
        · refine mul_le_mul_of_nonneg_left ?_ (rad6WeightY_nonneg _)
          have hsub_i : overlapBlockLinks L k i ⊆ Rz := subset_patchShellLinks (by omega)
          have hsub_j : overlapBlockLinks L k j ⊆ Rz := subset_patchShellLinks (by omega)
          have hdouble := weightedRegionProject_sq_doubleResidual_le_of_comm
            hWz_cont hWz_pos hsub_i hsub_j (hW_comm z i j hi4 hj6) hf
            (continuous_regionGibbsProject (overlapBlockLinks L k i) β hf)
            (continuous_regionGibbsProject (overlapBlockLinks L k j) β
              (continuous_regionGibbsResidual (overlapBlockLinks L k i) β hf))
            (fun _ _ heq => regionGibbsProject_congr_compl _ β f heq)
            (fun _ _ heq => regionGibbsProject_congr_compl _ β _ heq) U
          have heq_res :
              (fun U' =>
                (f U' - regionGibbsProject (overlapBlockLinks L k i) β f U' -
                  regionGibbsProject (overlapBlockLinks L k j) β
                    (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2) =
              fun U' =>
                (regionGibbsResidual (overlapBlockLinks L k j) β
                  (regionGibbsResidual (overlapBlockLinks L k i) β f) U') ^ 2 := by
            funext U'; unfold regionGibbsResidual; ring
          rwa [heq_res] at hdouble
        · rw [rad6WeightY_eq_zero_of_ge_five (by omega)]; simp
      · simp only [hj6, ↓reduceIte, zero_mul, le_refl]
    have hrn := (weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
      (hc_pos z) (hc_compl z) (hW_bounds z) (continuous_patchShellMixedQuad L k β z hf)
      (fun _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by split_ifs; exact rad6WeightY_nonneg _; exact le_refl 0) (sq_nonneg _)) U).2
    exact le_trans hvar hrn
  -- 3) Relative comparison of `(weightedPatchOpX)²` via `(P_i^{Wz} - P_{i, β}) f = P_i^{Wz}(Q_{i, β} f)`
  have hd_le : ∀ i : BlockGrid4D k, gridRangeDist (i - z) ≤ 5 →
      regionGibbsProject Rz β
          (fun U' => (weightedRegionResidual Wz (overlapBlockLinks L k i) f U' -
            regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U ≤
        (Real.exp lam - 1) ^ 2 *
          regionGibbsProject Rz β
            (fun U' => (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2) U := by
    intro i hi5
    set Si := overlapBlockLinks L k i
    have hsub_i : Si ⊆ Rz := subset_patchShellLinks (by omega)
    let g : GaugeConfig N L → ℝ := regionGibbsResidual Si β f
    have hg : Continuous g := continuous_regionGibbsResidual Si β hf
    let gPos : GaugeConfig N L → ℝ := fun U' => max (g U') 0
    let gNeg : GaugeConfig N L → ℝ := fun U' => max (-g U') 0
    have hgPos : Continuous gPos := hg.max continuous_const
    have hgNeg : Continuous gNeg := hg.neg.max continuous_const
    have hg_sub : g = fun U' => gPos U' - gNeg U' := by
      funext U'; dsimp only [gPos, gNeg]
      rcases le_total 0 (g U') with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hg_abs : (fun U' => |g U'|) = fun U' => gPos U' + gNeg U' := by
      funext U'; dsimp only [gPos, gNeg]
      rcases le_total 0 (g U') with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    have hpt_i : ∀ U' : GaugeConfig N L,
        (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2 ≤
          (Real.exp lam - 1) ^ 2 *
            regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U' := by
      intro U'
      have hrel : weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U' =
          -weightedRegionProject Wz Si g U' := by
        have hdecomp : f = fun W' => g W' + regionGibbsProject Si β f W' := by
          funext W'; dsimp only [g]; unfold regionGibbsResidual; ring
        have hfix : weightedRegionProject Wz Si (regionGibbsProject Si β f) U' =
            regionGibbsProject Si β f U' :=
          weightedRegionProject_of_compl hWz_cont hWz_pos Si
            (fun _ _ heq => regionGibbsProject_congr_compl Si β f heq) U'
        have hadd := weightedRegionProject_add hWz_cont Si hg
          (continuous_regionGibbsProject Si β hf) U'
        have hfeq : weightedRegionProject Wz Si f U' =
            weightedRegionProject Wz Si (fun W' => g W' + regionGibbsProject Si β f W') U' := by
          congr 1
        unfold weightedRegionResidual regionGibbsResidual
        rw [hfeq, hadd, hfix]; ring
      have hmean0 : regionGibbsProject Si β g U' = 0 :=
        regionGibbsProject_residual_eq_zero Si β hf U'
      have hpn_eq : regionGibbsProject Si β gPos U' = regionGibbsProject Si β gNeg U' := by
        have hsub := regionGibbsProject_sub Si β hgPos hgNeg U'
        rw [← hg_sub] at hsub
        linarith
      have habs_eq : regionGibbsProject Si β (fun W' => |g W'|) U' =
          2 * regionGibbsProject Si β gPos U' := by
        have hadd := regionGibbsProject_add Si β (f := gPos) (g := gNeg) hgPos hgNeg U'
        have heq_p : regionGibbsProject Si β (fun W' => |g W'|) U' =
            regionGibbsProject Si β (fun W' => gPos W' + gNeg W') U' := by congr 1
        rw [heq_p, hadd, hpn_eq]; ring
      have hrn_pos := weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
        (hc_pos z) (hc_sub hsub_i) (hW_bounds z) hgPos (fun _ => le_max_right _ _) U'
      have hrn_neg := weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
        (hc_pos z) (hc_sub hsub_i) (hW_bounds z) hgNeg (fun _ => le_max_right _ _) U'
      have hPW_sub : weightedRegionProject Wz Si g U' =
          weightedRegionProject Wz Si gPos U' - weightedRegionProject Wz Si gNeg U' := by
        have heq_g : weightedRegionProject Wz Si g U' =
            weightedRegionProject Wz Si (fun W' => gPos W' - gNeg W') U' := by congr 1
        rw [heq_g, weightedRegionProject_sub hWz_cont Si hgPos hgNeg U']
      have hhalf_le : (Real.exp lam - Real.exp (-lam)) / 2 ≤ Real.exp lam - 1 := by
        have he_pos : 0 < Real.exp lam := Real.exp_pos _
        have hinv : Real.exp (-lam) = (Real.exp lam)⁻¹ := Real.exp_neg lam
        rw [hinv]
        have hsq : 0 ≤ (Real.exp lam - 1) ^ 2 / (2 * Real.exp lam) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have hid : (Real.exp lam - 1) - (Real.exp lam - (Real.exp lam)⁻¹) / 2 =
            (Real.exp lam - 1) ^ 2 / (2 * Real.exp lam) := by
          field_simp [ne_of_gt he_pos]; ring
        linarith
      have hp_nn : 0 ≤ regionGibbsProject Si β gPos U' :=
        regionGibbsProject_nonneg Si β U' fun _ => le_max_right _ _
      have habs_PW : |weightedRegionProject Wz Si g U'| ≤
          (Real.exp lam - 1) * regionGibbsProject Si β (fun W' => |g W'|) U' := by
        rw [hPW_sub] at *
        rw [← hpn_eq] at hrn_neg
        have habs1 : |weightedRegionProject Wz Si gPos U' - weightedRegionProject Wz Si gNeg U'| ≤
            ((Real.exp lam - Real.exp (-lam)) / 2) *
              regionGibbsProject Si β (fun W' => |g W'|) U' := by
          rw [habs_eq]
          exact abs_le.mpr ⟨by linarith [hrn_pos.1, hrn_neg.2], by linarith [hrn_pos.2, hrn_neg.1]⟩
        exact le_trans habs1 (mul_le_mul_of_nonneg_right hhalf_le (by linarith))
      rw [hrel, neg_sq, ← sq_abs]
      calc
        |weightedRegionProject Wz Si g U'| ^ 2
            ≤ ((Real.exp lam - 1) * regionGibbsProject Si β (fun W' => |g W'|) U') ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs_PW 2
        _ = (Real.exp lam - 1) ^ 2 * (regionGibbsProject Si β (fun W' => |g W'|) U') ^ 2 := by ring
        _ ≤ (Real.exp lam - 1) ^ 2 * regionGibbsProject Si β (fun W' => (g W') ^ 2) U' := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have hj := sq_regionGibbsProject_le Si β (h := fun W' => |g W'|) hg.abs U'
              simpa only [sq_abs] using hj
    have hc_diff : Continuous (fun U' =>
        (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2) :=
      ((continuous_weightedRegionResidual hWz_cont hWz_pos Si hf).sub hg).pow 2
    have hc_g2 : Continuous (fun U'' => (g U'') ^ 2) := hg.pow 2
    calc
      regionGibbsProject Rz β
          (fun U' => (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2) U
          ≤ regionGibbsProject Rz β
              (fun U' => (Real.exp lam - 1) ^ 2 *
                regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U') U :=
            regionGibbsProject_mono Rz β
              (f := fun U' => (weightedRegionResidual Wz Si f U' - regionGibbsResidual Si β f U') ^ 2)
              (g := fun U' => (Real.exp lam - 1) ^ 2 *
                regionGibbsProject Si β (fun U'' => (g U'') ^ 2) U')
              hc_diff
              (continuous_const.mul (continuous_regionGibbsProject Si β hc_g2)) U
              fun v => hpt_i _
      _ = (Real.exp lam - 1) ^ 2 *
            regionGibbsProject Rz β (fun U' => (g U') ^ 2) U := by
            rw [regionGibbsProject_const_mul, regionGibbsProject_subset_right hsub_i β hc_g2 U]
  -- Bound `P_{Rz, β}((weightedPatchOpX - patchOpX)²) ≤ (5791/10) (exp lam - 1)² P_{Rz, β}(patchQuadX β)`
  have hsum_w : (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) = (5791 : ℝ) / 10 := by
    have hbij :
        (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) =
          ∑ h : BlockGrid4D k, rad6WeightW (gridRangeDist h) := by
      refine Finset.sum_bij (fun i _ => i - z)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => sub_left_injective h)
        (fun h _ => ⟨h + z, Finset.mem_univ _, add_sub_cancel_right h z⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_rad6WeightW_eq hk]
  have hXdiff_le :
      regionGibbsProject Rz β
          (fun U' => (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2) U ≤
        ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2 *
          regionGibbsProject Rz β (patchQuadX L k β z f) U := by
    let d (i : BlockGrid4D k) (U' : GaugeConfig N L) : ℝ :=
      weightedRegionResidual Wz (overlapBlockLinks L k i) f U' -
        regionGibbsResidual (overlapBlockLinks L k i) β f U'
    have hd_cont : ∀ i, Continuous (d i) := fun i =>
      (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf).sub
        (continuous_regionGibbsResidual _ β hf)
    have hpt : ∀ U' : GaugeConfig N L,
        (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2 ≤
          ((5791 : ℝ) / 10) *
            ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2 := by
      intro U'
      have hsub_sum : weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U' =
          ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U' := by
        unfold weightedPatchOpX patchOpX
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp only [d]; ring
      rw [hsub_sum, ← hsum_w]
      -- Inline Cauchy-Schwarz `(∑ w_i d_i)² ≤ (∑ w_i) (∑ w_i d_i²)`
      have hlag : 0 ≤ ∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
          rad6WeightW (gridRangeDist (i - z)) *
            rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (rad6WeightW_nonneg _) (rad6WeightW_nonneg _)) (sq_nonneg _)
      have hexp_cs :
          (∑ i : BlockGrid4D k, ∑ j : BlockGrid4D k,
            rad6WeightW (gridRangeDist (i - z)) *
              rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2) =
            2 * ((∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z))) *
              (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              (∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * d i U') ^ 2) := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (BlockGrid4D k)),
            (∑ j : BlockGrid4D k,
              rad6WeightW (gridRangeDist (i - z)) *
                rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2) =
              (rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z))) +
              rad6WeightW (gridRangeDist (i - z)) *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              2 * (rad6WeightW (gridRangeDist (i - z)) * d i U') *
                (∑ j : BlockGrid4D k, rad6WeightW (gridRangeDist (j - z)) * d j U') := by
          intro i _
          have ht : ∀ j : BlockGrid4D k,
              rad6WeightW (gridRangeDist (i - z)) *
                rad6WeightW (gridRangeDist (j - z)) * (d i U' - d j U') ^ 2 =
              (rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) *
                rad6WeightW (gridRangeDist (j - z)) +
              rad6WeightW (gridRangeDist (i - z)) *
                (rad6WeightW (gridRangeDist (j - z)) * (d j U') ^ 2) -
              2 * (rad6WeightW (gridRangeDist (i - z)) * d i U') *
                (rad6WeightW (gridRangeDist (j - z)) * d j U') := fun _ => by ring
          simp_rw [ht]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith
    have hc_wx : Continuous (weightedPatchOpX L k Wz z f) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)
    have hc_sumd : Continuous (fun U' => ∑ i : BlockGrid4D k,
        rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul ((hd_cont i).pow 2)
    have hmono := regionGibbsProject_mono Rz β
      (f := fun U' => (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
      (g := fun U' => ((5791 : ℝ) / 10) *
        ∑ i : BlockGrid4D k, rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
      ((hc_wx.sub (continuous_patchOpX L k β z hf)).pow 2)
      (continuous_const.mul hc_sumd) U fun v => hpt _
    rw [regionGibbsProject_const_mul,
      regionGibbsProject_finsetSum Rz β Finset.univ
        (fun i U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2)
        (fun i _ => continuous_const.mul ((hd_cont i).pow 2)) U] at hmono
    have hsum_le :
        (∑ i : BlockGrid4D k,
          regionGibbsProject Rz β
            (fun U' => rad6WeightW (gridRangeDist (i - z)) * (d i U') ^ 2) U) ≤
        (Real.exp lam - 1) ^ 2 * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
      unfold patchQuadX
      rw [regionGibbsProject_finsetSum Rz β Finset.univ
            (fun i U' => rad6WeightW (gridRangeDist (i - z)) *
              (regionGibbsResidual (overlapBlockLinks L k i) β f U') ^ 2)
            (fun i _ => continuous_const.mul ((continuous_regionGibbsResidual _ β hf).pow 2)) U,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [regionGibbsProject_const_mul, regionGibbsProject_const_mul]
      by_cases hi5 : gridRangeDist (i - z) ≤ 5
      · have hdi := mul_le_mul_of_nonneg_left (hd_le i hi5)
          (rad6WeightW_nonneg (gridRangeDist (i - z)))
        linarith
      · rw [rad6WeightW_eq_zero_of_ge_six (by omega)]; simp
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 5791 / 10)
    linarith
  -- 4) Combine `P_{Rz}^{Wz}((weightedPatchOpX)² + (1/1000) weightedPatchQuadX)` via `s = √579100 (exp lam - 1)`
  set s : ℝ := Real.sqrt 579100 * (Real.exp lam - 1)
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    have : (1 : ℝ) ≤ Real.exp lam := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hlam
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hXW_sq_ub :
      weightedRegionProject Wz Rz (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U +
        ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
      Real.exp lam * (1 + s) ^ 2 *
        (regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
          ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) := by
    have hc_wx : Continuous (weightedPatchOpX L k Wz z f) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul (continuous_weightedRegionResidual hWz_cont hWz_pos _ hf)
    have hrn_x := (weightedRegionProject_radonNikodym_bounds hWz_cont hWz_pos
      (hc_pos z) (hc_compl z) (hW_bounds z) (hc_wx.pow 2) (fun _ => sq_nonneg _) U).2
    have hPβ_wx_le :
        regionGibbsProject Rz β (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U ≤
          (1 + s) * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
            (s + s ^ 2) * ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U := by
      by_cases hs_pos : 0 < s
      · have hpt : ∀ U' : GaugeConfig N L,
            (weightedPatchOpX L k Wz z f U') ^ 2 ≤
              (1 + s) * (patchOpX L k β z f U') ^ 2 +
                ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2 := by
          intro U'
          have hdiff :
              ((1 + s) * (patchOpX L k β z f U') ^ 2 +
                ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2) -
              (weightedPatchOpX L k Wz z f U') ^ 2 =
              (s * patchOpX L k β z f U' -
                (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U')) ^ 2 / s := by
            field_simp [ne_of_gt hs_pos]; ring
          have hnn : 0 ≤ (s * patchOpX L k β z f U' -
              (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U')) ^ 2 / s :=
            div_nonneg (sq_nonneg _) (le_of_lt hs_pos)
          linarith
        have hc_x1 := (continuous_patchOpX L k β z hf).pow 2
        have hc_xd := (hc_wx.sub (continuous_patchOpX L k β z hf)).pow 2
        have hmono := regionGibbsProject_mono Rz β
          (f := fun U' => (weightedPatchOpX L k Wz z f U') ^ 2)
          (g := fun U' =>
            (1 + s) * (patchOpX L k β z f U') ^ 2 +
              ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
          (hc_wx.pow 2)
          ((continuous_const.mul hc_x1).add (continuous_const.mul hc_xd)) U fun v => hpt _
        rw [regionGibbsProject_add Rz β
              (f := fun U' => (1 + s) * (patchOpX L k β z f U') ^ 2)
              (g := fun U' =>
                ((1 + s) / s) * (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2)
              (continuous_const.mul hc_x1) (continuous_const.mul hc_xd) U,
          regionGibbsProject_const_mul, regionGibbsProject_const_mul] at hmono
        have hs_sq_eq : ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2 = s ^ 2 * ((1 : ℝ) / 1000) := by
          dsimp only [s]
          have hsq5 : (Real.sqrt 579100) ^ 2 = 579100 := Real.sq_sqrt (by norm_num)
          calc ((5791 : ℝ) / 10) * (Real.exp lam - 1) ^ 2
              = (579100 * (Real.exp lam - 1) ^ 2) * ((1 : ℝ) / 1000) := by ring
            _ = ((Real.sqrt 579100) ^ 2 * (Real.exp lam - 1) ^ 2) * ((1 : ℝ) / 1000) := by rw [hsq5]
            _ = (Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 * ((1 : ℝ) / 1000) := by ring
        rw [hs_sq_eq] at hXdiff_le
        have hmul := mul_le_mul_of_nonneg_left hXdiff_le (show 0 ≤ (1 + s) / s by positivity)
        have hcancel : ((1 + s) / s) * (s ^ 2 * ((1 : ℝ) / 1000) *
            regionGibbsProject Rz β (patchQuadX L k β z f) U) =
          (s + s ^ 2) * ((1 : ℝ) / 1000) *
            regionGibbsProject Rz β (patchQuadX L k β z f) U := by
          have hs_ne : s ≠ 0 := ne_of_gt hs_pos
          field_simp [hs_ne]
        rw [hcancel] at hmul
        linarith
      · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs_pos) hs_nn
        have he1 : Real.exp lam - 1 = 0 := by
          have hrt_pos : 0 < Real.sqrt 579100 := Real.sqrt_pos.mpr (by norm_num)
          dsimp only [s] at hs0
          exact (mul_eq_zero.mp hs0).resolve_left (ne_of_gt hrt_pos)
        rw [he1] at hXdiff_le
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_mul] at hXdiff_le
        -- `(a - b)² ≤ 0` under `P_{Rz, β}` implies `P_{Rz, β}(a²) = P_{Rz, β}(b²)`!
        have hdiff_zero :
            regionGibbsProject Rz β
              (fun U' => (weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U') ^ 2) U = 0 :=
          le_antisymm hXdiff_le (regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _)
        -- Pointwise `(a + d)² ≤ 2 a² + 2 d²`? Even simpler: for all `ϵ > 0`, `(x + d)² ≤ (1 + ϵ) x² + (1 + 1/ϵ) d²`!
        -- With `P(d²) = 0` and `ϵ → 0`? Even faster: `(a)² - (b)²`: by Cauchy-Schwarz `(P((a - b) b))² ≤ P((a - b)²) P(b²) = 0`, so `P((a - b) b) = 0`, so `P(a²) = P((b + (a - b))²) = P(b²) + 2 P((a - b) b) + P((a - b)²) = P(b²)`!
        set dX : GaugeConfig N L → ℝ :=
          fun U' => weightedPatchOpX L k Wz z f U' - patchOpX L k β z f U'
        have hdX_cont : Continuous dX := hc_wx.sub (continuous_patchOpX L k β z hf)
        have hcross0 :
            regionGibbsProject Rz β (fun U' => patchOpX L k β z f U' * dX U') U = 0 := by
          -- For every `t ∈ ℝ`, `0 ≤ P_{Rz, β}((dX + t · X₁)²) = P(dX²) + 2 t P(X₁ dX) + t² P(X₁²)`?
          -- Or for every `m : ℕ`, `2 |P(X₁ dX)| ≤ (1 / (m + 1)) P(X₁²) + (m + 1) P(dX²) = (1 / (m + 1)) P(X₁²)`!
          by_contra hne
          set c_cr := |regionGibbsProject Rz β (fun U' => patchOpX L k β z f U' * dX U') U|
          have hc_pos_cr : 0 < c_cr := abs_pos.mpr hne
          set B_x := regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U + 1
          have hBx_pos : 0 < B_x := by
            have := regionGibbsProject_nonneg Rz β (f := fun U' => (patchOpX L k β z f U') ^ 2)
              U (fun _ => sq_nonneg _)
            dsimp only [B_x]; linarith
          set η_t : ℝ := c_cr / B_x
          have hη_pos : 0 < η_t := div_pos hc_pos_cr hBx_pos
          have hsq1 :
              0 ≤ regionGibbsProject Rz β
                (fun U' => (η_t * patchOpX L k β z f U' - dX U') ^ 2) U :=
            regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
          have hsq2 :
              0 ≤ regionGibbsProject Rz β
                (fun U' => (η_t * patchOpX L k β z f U' + dX U') ^ 2) U :=
            regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
          have hexp1 :
              (fun U' => (η_t * patchOpX L k β z f U' - dX U') ^ 2) =
                fun U' => (η_t ^ 2 * (patchOpX L k β z f U') ^ 2 +
                  (-2 * η_t) * (patchOpX L k β z f U' * dX U')) + (dX U') ^ 2 := by
            funext _; ring
          have hexp2 :
              (fun U' => (η_t * patchOpX L k β z f U' + dX U') ^ 2) =
                fun U' => (η_t ^ 2 * (patchOpX L k β z f U') ^ 2 +
                  (2 * η_t) * (patchOpX L k β z f U' * dX U')) + (dX U') ^ 2 := by
            funext _; ring
          have hc_x1 := continuous_patchOpX L k β z hf
          rw [hexp1,
            regionGibbsProject_add Rz β
              (f := fun U' => η_t ^ 2 * (patchOpX L k β z f U') ^ 2 +
                (-2 * η_t) * (patchOpX L k β z f U' * dX U'))
              (g := fun U' => (dX U') ^ 2)
              ((continuous_const.mul (hc_x1.pow 2)).add (continuous_const.mul (hc_x1.mul hdX_cont)))
              (hdX_cont.pow 2) U,
            regionGibbsProject_add Rz β
              (f := fun U' => η_t ^ 2 * (patchOpX L k β z f U') ^ 2)
              (g := fun U' => (-2 * η_t) * (patchOpX L k β z f U' * dX U'))
              (continuous_const.mul (hc_x1.pow 2))
              (continuous_const.mul (hc_x1.mul hdX_cont)) U,
            regionGibbsProject_const_mul, regionGibbsProject_const_mul, hdiff_zero] at hsq1
          rw [hexp2,
            regionGibbsProject_add Rz β
              (f := fun U' => η_t ^ 2 * (patchOpX L k β z f U') ^ 2 +
                (2 * η_t) * (patchOpX L k β z f U' * dX U'))
              (g := fun U' => (dX U') ^ 2)
              ((continuous_const.mul (hc_x1.pow 2)).add (continuous_const.mul (hc_x1.mul hdX_cont)))
              (hdX_cont.pow 2) U,
            regionGibbsProject_add Rz β
              (f := fun U' => η_t ^ 2 * (patchOpX L k β z f U') ^ 2)
              (g := fun U' => (2 * η_t) * (patchOpX L k β z f U' * dX U'))
              (continuous_const.mul (hc_x1.pow 2))
              (continuous_const.mul (hc_x1.mul hdX_cont)) U,
            regionGibbsProject_const_mul, regionGibbsProject_const_mul, hdiff_zero] at hsq2
          have habs_le : 2 * η_t * c_cr ≤
              η_t ^ 2 * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U := by
            dsimp only [c_cr]
            rcases le_total 0
              (regionGibbsProject Rz β (fun U' => patchOpX L k β z f U' * dX U') U) with h | h
            · rw [abs_of_nonneg h]; linarith
            · rw [abs_of_nonpos h]; linarith
          have hlt : η_t ^ 2 * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U <
              η_t ^ 2 * B_x := by
            dsimp only [B_x]
            have : 0 < η_t ^ 2 := sq_pos_of_pos hη_pos
            linarith
          have heq_η : η_t ^ 2 * B_x = η_t * c_cr := by
            dsimp only [η_t]; field_simp [ne_of_gt hBx_pos]
          have hpos_prod : 0 < η_t * c_cr := mul_pos hη_pos hc_pos_cr
          linarith
        have hexp_wx :
            (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) =
              fun U' => ((patchOpX L k β z f U') ^ 2 +
                (2 : ℝ) * (patchOpX L k β z f U' * dX U')) + (dX U') ^ 2 := by
          funext U'; dsimp only [dX]; ring
        have hc_x1 := continuous_patchOpX L k β z hf
        rw [hexp_wx,
          regionGibbsProject_add Rz β
            (f := fun U' => (patchOpX L k β z f U') ^ 2 +
              (2 : ℝ) * (patchOpX L k β z f U' * dX U'))
            (g := fun U' => (dX U') ^ 2)
            ((hc_x1.pow 2).add (continuous_const.mul (hc_x1.mul hdX_cont)))
            (hdX_cont.pow 2) U,
          regionGibbsProject_add Rz β
            (f := fun U' => (patchOpX L k β z f U') ^ 2)
            (g := fun U' => (2 : ℝ) * (patchOpX L k β z f U' * dX U'))
            (hc_x1.pow 2) (continuous_const.mul (hc_x1.mul hdX_cont)) U,
          regionGibbsProject_const_mul, hcross0, hdiff_zero, hs0]
        linarith
    have hX1_nn : 0 ≤ regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U :=
      regionGibbsProject_nonneg Rz β U fun _ => sq_nonneg _
    have hQX1_nn : 0 ≤ regionGibbsProject Rz β (patchQuadX L k β z f) U :=
      regionGibbsProject_nonneg Rz β U fun _ =>
        Finset.sum_nonneg fun i _ => mul_nonneg (rad6WeightW_nonneg _) (sq_nonneg _)
    have he_pos : 0 < Real.exp lam := Real.exp_pos _
    have h1 : weightedRegionProject Wz Rz (fun U' => (weightedPatchOpX L k Wz z f U') ^ 2) U ≤
        Real.exp lam *
          ((1 + s) * regionGibbsProject Rz β (fun U' => (patchOpX L k β z f U') ^ 2) U +
            (s + s ^ 2) * ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) :=
      le_trans hrn_x (mul_le_mul_of_nonneg_left hPβ_wx_le (le_of_lt he_pos))
    have h2 : ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U ≤
        Real.exp lam * (((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U) := by
      have hm := mul_le_mul_of_nonneg_left hQX_ub (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      linarith
    have hc1_le : 1 + s ≤ (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
    have hc2_le : 1 + s + s ^ 2 ≤ (1 + s) ^ 2 := by nlinarith
    have hm1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc1_le hX1_nn) (le_of_lt he_pos)
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc2_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) hQX1_nn))
      (le_of_lt he_pos)
    linarith
  -- 5) Assemble the full `(J)` inequality!
  have hJW_z := hJ_W f hf hfg z U
  have hc_wop : Continuous (weightedPatchOpX L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_weightedRegionResidual hWz_cont hWz_pos
        (overlapBlockLinks L k i) hf)
  have hc_wqx : Continuous (weightedPatchQuadX L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul ((continuous_weightedRegionResidual hWz_cont hWz_pos
        (overlapBlockLinks L k i) hf).pow 2)
  have hc_wmix : Continuous (weightedPatchShellMixedQuad L k Wz z f) :=
    continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_weightedRegionResidual hWz_cont hWz_pos
          (overlapBlockLinks L k j)
          (continuous_weightedRegionResidual hWz_cont hWz_pos (overlapBlockLinks L k i) hf)).pow 2)
  have hJW_split :
      weightedRegionProject Wz Rz
        (fun U'' =>
          (weightedPatchOpX L k Wz z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'' +
            ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k Wz z f U'') U =
      weightedRegionProject Wz Rz (fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2) U +
        ((1 : ℝ) / 1000) * weightedRegionProject Wz Rz (weightedPatchQuadX L k Wz z f) U +
        ((5922871 : ℝ) / 8682000) *
          weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U := by
    rw [weightedRegionProject_add hWz_cont Rz
          (f := fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'')
          (g := fun U'' =>
            ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k Wz z f U'')
          ((hc_wop.pow 2).add (continuous_const.mul hc_wqx))
          (continuous_const.mul hc_wmix) U,
      weightedRegionProject_add hWz_cont Rz
        (f := fun U'' => (weightedPatchOpX L k Wz z f U'') ^ 2)
        (g := fun U'' => ((1 : ℝ) / 1000) * weightedPatchQuadX L k Wz z f U'')
        (hc_wop.pow 2) (continuous_const.mul hc_wqx) U,
      weightedRegionProject_const_mul, weightedRegionProject_const_mul]
  have hJβ_split :
      regionGibbsProject Rz β
        (fun U'' =>
          (patchOpX L k β z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U'' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'') U =
      regionGibbsProject Rz β (fun U'' => (patchOpX L k β z f U'') ^ 2) U +
        ((1 : ℝ) / 1000) * regionGibbsProject Rz β (patchQuadX L k β z f) U +
        ((5922871 : ℝ) / 8682000) *
          regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U := by
    rw [regionGibbsProject_add Rz β
          (f := fun U'' => (patchOpX L k β z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U'')
          (g := fun U'' => ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'')
          (((continuous_patchOpX L k β z hf).pow 2).add
            (continuous_const.mul (continuous_patchQuadX L k β z hf)))
          (continuous_const.mul (continuous_patchShellMixedQuad L k β z hf)) U,
      regionGibbsProject_add Rz β
        (f := fun U'' => (patchOpX L k β z f U'') ^ 2)
        (g := fun U'' => ((1 : ℝ) / 1000) * patchQuadX L k β z f U'')
        ((continuous_patchOpX L k β z hf).pow 2)
        (continuous_const.mul (continuous_patchQuadX L k β z hf)) U,
      regionGibbsProject_const_mul, regionGibbsProject_const_mul]
  have hMix1_nn : 0 ≤ regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U :=
    regionGibbsProject_nonneg Rz β U fun _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (by split_ifs; exact rad6WeightY_nonneg _; exact le_refl 0) (sq_nonneg _)
  have h1s_ge1 : (1 : ℝ) ≤ (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
  have hMix_scaled :
      ((5922871 : ℝ) / 8682000) *
          weightedRegionProject Wz Rz (weightedPatchShellMixedQuad L k Wz z f) U ≤
        Real.exp lam * (1 + s) ^ 2 *
          (((5922871 : ℝ) / 8682000) *
            regionGibbsProject Rz β (patchShellMixedQuad L k β z f) U) := by
    have hm1 := mul_le_mul_of_nonneg_left hMix_ub (by norm_num : (0 : ℝ) ≤ 5922871 / 8682000)
    have hm2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h1s_ge1
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5922871 / 8682000) hMix1_nn))
      (le_of_lt (Real.exp_pos lam))
    linarith
  have hchain :
      θ_fin * Real.exp (-lam) * regionGibbsProject Rz β (patchQuadY L k β z f) U ≤
        Real.exp lam * (1 + s) ^ 2 *
          regionGibbsProject Rz β
            (fun U'' =>
              (patchOpX L k β z f U'') ^ 2 +
                ((1 : ℝ) / 1000) * patchQuadX L k β z f U'' +
                ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'') U := by
    have hθ_mul := mul_le_mul_of_nonneg_left hY_lb hθ
    rw [hJW_split] at hJW_z
    rw [hJβ_split]
    linarith [hθ_mul, hJW_z, hXW_sq_ub, hMix_scaled]
  have hden_pos : 0 < Real.exp lam * (1 + s) ^ 2 :=
    mul_pos (Real.exp_pos _) (sq_pos_of_pos (by linarith))
  have hdiv := div_le_div_of_nonneg_right hchain (le_of_lt hden_pos)
  have hleft_eq :
      (θ_fin * Real.exp (-lam) * regionGibbsProject Rz β (patchQuadY L k β z f) U) /
          (Real.exp lam * (1 + s) ^ 2) =
        (sweepFreePatchShellFactor lam * θ_fin) *
          regionGibbsProject Rz β (patchQuadY L k β z f) U := by
    unfold sweepFreePatchShellFactor
    dsimp only [s]
    have he2 : Real.exp (-2 * lam) = Real.exp (-lam) / Real.exp lam := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [he2]
    have he_ne : Real.exp lam ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hs_ne : (1 + Real.sqrt 579100 * (Real.exp lam - 1)) ^ 2 ≠ 0 :=
      ne_of_gt (sq_pos_of_pos (by dsimp only [s] at hs_nn; linarith))
    field_simp [he_ne, hs_ne]
  have hright_eq :
      (Real.exp lam * (1 + s) ^ 2 *
        regionGibbsProject Rz β
          (fun U'' =>
            (patchOpX L k β z f U'') ^ 2 +
              ((1 : ℝ) / 1000) * patchQuadX L k β z f U'' +
              ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'') U) /
        (Real.exp lam * (1 + s) ^ 2) =
      regionGibbsProject Rz β
        (fun U'' =>
          (patchOpX L k β z f U'') ^ 2 +
            ((1 : ℝ) / 1000) * patchQuadX L k β z f U'' +
            ((5922871 : ℝ) / 8682000) * patchShellMixedQuad L k β z f U'') U :=
    mul_div_cancel_left₀ _ (ne_of_gt hden_pos)
  rwa [hleft_eq, hright_eq] at hdiv

/-- **Certified Positive Auxiliary Gap at Tolerance `lam = 10⁻⁶` and `θ_fin = 57 / 1000`
(`172419Z` §4)**:
`sweepFreePatchShellFactor (1 / 1000000) > 998 / 1000`, so
`sweepFreePatchShellFactor (1 / 1000000) * (57 / 1000) > 56886 / 1000000 > d_0 = 44455583 / 788232500`,
giving `0 < jointPatchShellGap (sweepFreePatchShellFactor (1 / 1000000) * (57 / 1000))`. -/
theorem sweepFreePatchShellFactor_oneMicro_gt :
    (998 : ℝ) / 1000 < sweepFreePatchShellFactor ((1 : ℝ) / 1000000) := by
  unfold sweepFreePatchShellFactor
  -- Elementary rational enclosures:
  -- `1 - 2 / 1000000 ≤ exp(-2 / 1000000)` (`1 + x ≤ exp x`),
  -- `exp(1 / 1000000) - 1 ≤ 2 / 1000000` (`exp x ≤ (1 - x)⁻¹` for `x < 1`),
  -- and `√579100 ≤ 761` (`579100 ≤ 761² = 579121`)!
  have hexp_neg_ge : 1 - (2 : ℝ) / 1000000 ≤ Real.exp (-2 * ((1 : ℝ) / 1000000)) := by
    have h := Real.add_one_le_exp (-2 * ((1 : ℝ) / 1000000))
    linarith
  have hexp_pos_le : Real.exp ((1 : ℝ) / 1000000) - 1 ≤ (1 : ℝ) / 999999 := by
    have hinv : Real.exp ((1 : ℝ) / 1000000) ≤ (1 - (1 : ℝ) / 1000000)⁻¹ := by
      have h1 : 1 - (1 : ℝ) / 1000000 ≤ Real.exp (-((1 : ℝ) / 1000000)) := by
        have := Real.add_one_le_exp (-((1 : ℝ) / 1000000)); linarith
      have h2 : Real.exp (-((1 : ℝ) / 1000000)) = (Real.exp ((1 : ℝ) / 1000000))⁻¹ :=
        Real.exp_neg _
      rw [h2] at h1
      exact (le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1
    linarith [show ((1 : ℝ) - (1 : ℝ) / 1000000)⁻¹ = 1 + (1 : ℝ) / 999999 by norm_num]
  have hsqrt_le : Real.sqrt 579100 ≤ 761 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 761)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hexp_sub_nn : 0 ≤ Real.exp ((1 : ℝ) / 1000000) - 1 := by
    have : (1 : ℝ) ≤ Real.exp ((1 : ℝ) / 1000000) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hbase_pos : 0 < 1 + Real.sqrt 579100 * (Real.exp ((1 : ℝ) / 1000000) - 1) := by
    have hnn := mul_nonneg (Real.sqrt_nonneg 579100) hexp_sub_nn
    linarith
  have hden_le :
      (1 + Real.sqrt 579100 * (Real.exp ((1 : ℝ) / 1000000) - 1)) ^ 2 ≤
        (1 + 761 * ((1 : ℝ) / 999999)) ^ 2 := by
    have hmul : Real.sqrt 579100 * (Real.exp ((1 : ℝ) / 1000000) - 1) ≤
        761 * ((1 : ℝ) / 999999) :=
      mul_le_mul hsqrt_le hexp_pos_le hexp_sub_nn (by norm_num)
    exact pow_le_pow_left₀ (le_of_lt hbase_pos) (by linarith) 2
  have hden_pos : 0 < (1 + Real.sqrt 579100 * (Real.exp ((1 : ℝ) / 1000000) - 1)) ^ 2 :=
    sq_pos_of_pos hbase_pos
  calc
    (998 : ℝ) / 1000
        < (1 - (2 : ℝ) / 1000000) / (1 + 761 * ((1 : ℝ) / 999999)) ^ 2 := by norm_num
    _ ≤ Real.exp (-2 * ((1 : ℝ) / 1000000)) /
          (1 + Real.sqrt 579100 * (Real.exp ((1 : ℝ) / 1000000) - 1)) ^ 2 :=
          div_le_div₀ (le_of_lt (Real.exp_pos _)) hexp_neg_ge hden_pos hden_le

theorem jointPatchShellGap_sweepFree_oneMicro_pos :
    0 < jointPatchShellGap
      (sweepFreePatchShellFactor ((1 : ℝ) / 1000000) * ((57 : ℝ) / 1000)) := by
  have hθ_gt : (56886 : ℝ) / 1000000 <
      sweepFreePatchShellFactor ((1 : ℝ) / 1000000) * ((57 : ℝ) / 1000) := by
    have h1 := sweepFreePatchShellFactor_oneMicro_gt
    linarith
  unfold jointPatchShellGap rad6ConstD0 rad6ConstB rad6ConstS
  linarith

/-- **Direct 4D Bulk Slab Exponential Contraction from a `10⁻⁶`-Accurate Weighted Comparison Model
(`172419Z` §4)**:
Whenever a positive comparison model `W` satisfies `(J)` at `θ_fin = 57 / 1000` within log-density
ratio tolerance `lam = 10⁻⁶` on `patchShellLinks`, exact continuous 4D `SU(N)` Wilson theory
satisfies `HasCenteredGaugeInvariantSlabCovarianceDecay` with contraction factor
`jointPatchShellCollarContraction (sweepFreePatchShellFactor (1 / 1000000) * (57 / 1000)) < 1`. -/
theorem hasCenteredGaugeInvariantSlabCovarianceDecay_of_weightedModel_oneMicro
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    {M ℓ : ℕ} (heven : L 0 = 2 * M) (hℓ : 2 ≤ ℓ)
    (hsep : 9 * L 0 < 5 * k 0 * ℓ)
    (hk : ∀ μ : Fin 4, 40 ≤ k μ) (hdvd : ∀ μ : Fin 4, 5 ∣ k μ)
    (hscale : ∀ μ : Fin 4, 20 * k μ ≤ L μ)
    {β : ℝ}
    (W : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hW_cont : ∀ z, Continuous (W z))
    (hW_pos : ∀ z U', 0 < W z U')
    (hW_comm : ∀ (z i j : BlockGrid4D k),
      gridRangeDist (i - z) ≤ 4 → gridRangeDist (j - z) = 6 →
      ∀ g : GaugeConfig N L → ℝ, Continuous g → ∀ U',
        weightedRegionProject (W z) (overlapBlockLinks L k i)
          (weightedRegionProject (W z) (overlapBlockLinks L k j) g) U' =
        weightedRegionProject (W z) (overlapBlockLinks L k j)
          (weightedRegionProject (W z) (overlapBlockLinks L k i) g) U')
    (c : BlockGrid4D k → GaugeConfig N L → ℝ)
    (hc_pos : ∀ z U', 0 < c z U')
    (hc_compl : ∀ z U₁ U₂,
      (∀ e : Link4D L, e ∉ patchShellLinks L k z → U₁ e = U₂ e) → c z U₁ = c z U₂)
    (hW_bounds : ∀ z U',
      c z U' * Real.exp (-((1 : ℝ) / 1000000) / 2) * boltzmannWeight β U' ≤ W z U' ∧
        W z U' ≤ c z U' * Real.exp (((1 : ℝ) / 1000000) / 2) * boltzmannWeight β U')
    (hJ_W : ∀ (f : GaugeConfig N L → ℝ), Continuous f →
      (∀ (γ : Site4D L → SUN N) (U' : GaugeConfig N L), f (gaugeTransform γ U') = f U') →
      ∀ (z : BlockGrid4D k) (U' : GaugeConfig N L),
        ((57 : ℝ) / 1000) *
          weightedRegionProject (W z) (patchShellLinks L k z)
            (weightedPatchQuadY L k (W z) z f) U' ≤
        weightedRegionProject (W z) (patchShellLinks L k z)
          (fun U'' =>
            (weightedPatchOpX L k (W z) z f U'') ^ 2 +
              ((1 : ℝ) / 1000) * weightedPatchQuadX L k (W z) z f U'' +
              ((5922871 : ℝ) / 8682000) * weightedPatchShellMixedQuad L k (W z) z f U'') U') :
    HasCenteredGaugeInvariantSlabCovarianceDecay N L M ℓ β
      (jointPatchShellCollarContraction
        (sweepFreePatchShellFactor ((1 : ℝ) / 1000000) * ((57 : ℝ) / 1000))) :=
  hasCenteredGaugeInvariantSlabCovarianceDecay_of_jointPatchShell
    heven hℓ hsep hk hdvd hscale
    (hasJointPatchShellCoercivity_of_weightedModel_enclosure hk
      (by norm_num) (by norm_num) W hW_cont hW_pos hW_comm c hc_pos hc_compl hW_bounds hJ_W)
    jointPatchShellGap_sweepFree_oneMicro_pos

/-! ## Section 3: Strictly Positive Shifted-Plaquette Taylor Polynomial Truncation (`170946Z` §2) -/

/-- Truncated exponential polynomial `T_m(x) = ∑_{j = 0}^m x^j / j!` (`170946Z` §2). -/
noncomputable def truncExpPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), x ^ j / (Nat.factorial j : ℝ)

theorem continuous_truncExpPoly (m : ℕ) : Continuous (truncExpPoly m) := by
  unfold truncExpPoly
  exact continuous_finsetSum _ fun j _ => (continuous_id.pow j).div_const _

/-- `1 ≤ T_m(x)` (hence `0 < T_m(x)`) for all `m : ℕ` and `x ≥ 0`. -/
theorem one_le_truncExpPoly (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ truncExpPoly m x := by
  unfold truncExpPoly
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hnn : 0 ≤ ∑ k ∈ Finset.range m, x ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  linarith

theorem truncExpPoly_pos (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < truncExpPoly m x :=
  lt_of_lt_of_le zero_lt_one (one_le_truncExpPoly m hx)

/-- **Uniform Relative Taylor Remainder Sandwich (`170946Z` §2)**:
For every `m : ℕ` and `x ≥ 0`,
`0 ≤ 1 - truncExpPoly m x * exp(-x) ≤ x ^ (m + 1) / (m + 1)!`. -/
theorem one_sub_truncExpPoly_mul_exp_neg_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - truncExpPoly m x * Real.exp (-x) ∧
      1 - truncExpPoly m x * Real.exp (-x) ≤
        x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
  have hsum_le : truncExpPoly m x ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx (m + 1)
  have h1 : truncExpPoly m x * Real.exp (-x) ≤ 1 := by
    calc
      truncExpPoly m x * Real.exp (-x)
          ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hsum_le (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨by linarith, ?_⟩
  -- Induct on `m` or integrate `t^m e^{-t} / m!` on `[0, x]` via Mean Value / `HasDerivAt`!
  -- Consider `g(t) := 1 - truncExpPoly m t * exp(-t) - t^(m + 1) / (m + 1)!`:
  -- `g(0) = 0` and `g'(t) = (t^m / m!) * exp(-t) - t^m / m! ≤ 0` for `t ≥ 0`!
  let g (t : ℝ) : ℝ :=
    1 - truncExpPoly m t * Real.exp (-t) - t ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    unfold truncExpPoly
    rw [Finset.sum_range_succ']
    simp
  have hderiv : ∀ t : ℝ, HasDerivAt g
      ((t ^ m / (Nat.factorial m : ℝ)) * (Real.exp (-t) - 1)) t := by
    intro t
    have hpoly_d : HasDerivAt (truncExpPoly m)
        (∑ j ∈ Finset.range m, t ^ j / (Nat.factorial j : ℝ)) t := by
      unfold truncExpPoly
      rw [show (∑ j ∈ Finset.range m, t ^ j / (Nat.factorial j : ℝ)) =
          0 + ∑ j ∈ Finset.range m, t ^ j / (Nat.factorial j : ℝ) by ring]
      have hfn : (fun s => ∑ j ∈ Finset.range (m + 1), s ^ j / (Nat.factorial j : ℝ)) =
          fun s => (1 : ℝ) + ∑ j ∈ Finset.range m, s ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) := by
        funext s; rw [Finset.sum_range_succ']; simp [add_comm]
      rw [hfn]
      refine (hasDerivAt_const t (1 : ℝ)).fun_add (HasDerivAt.fun_sum fun j _ => ?_)
      have hd1 : HasDerivAt (fun s : ℝ => s ^ (j + 1) / (Nat.factorial (j + 1) : ℝ))
          (((j + 1 : ℕ) : ℝ) * t ^ j / (Nat.factorial (j + 1) : ℝ)) t := by
        simpa using (hasDerivAt_pow (j + 1) t).div_const (Nat.factorial (j + 1) : ℝ)
      have hfac : ((j + 1 : ℕ) : ℝ) * t ^ j / (Nat.factorial (j + 1) : ℝ) =
          t ^ j / (Nat.factorial j : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        field_simp [hj1_ne]
      rwa [hfac] at hd1
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have hd := (hasDerivAt_neg t).exp
      simpa only [mul_neg, mul_one] using hd
    have hprod_d := hpoly_d.fun_mul hexp_d
    have hpow_d : HasDerivAt (fun s : ℝ => s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
        (t ^ m / (Nat.factorial m : ℝ)) t := by
      have hd1 : HasDerivAt (fun s : ℝ => s ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))
          (((m + 1 : ℕ) : ℝ) * t ^ m / (Nat.factorial (m + 1) : ℝ)) t := by
        simpa using (hasDerivAt_pow (m + 1) t).div_const (Nat.factorial (m + 1) : ℝ)
      have hfac : ((m + 1 : ℕ) : ℝ) * t ^ m / (Nat.factorial (m + 1) : ℝ) =
          t ^ m / (Nat.factorial m : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1_ne]
      rwa [hfac] at hd1
    have htele :
        0 - ((∑ j ∈ Finset.range m, t ^ j / (Nat.factorial j : ℝ)) * Real.exp (-t) +
          truncExpPoly m t * (-Real.exp (-t))) - (t ^ m / (Nat.factorial m : ℝ)) =
        (t ^ m / (Nat.factorial m : ℝ)) * (Real.exp (-t) - 1) := by
      unfold truncExpPoly
      rw [Finset.sum_range_succ]
      ring
    have hg_d := ((hasDerivAt_const t (1 : ℝ)).fun_sub hprod_d).fun_sub hpow_d
    rwa [htele] at hg_d
  have hanti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hderiv t).deriv]
    have ht_nn : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    have htm_nn : 0 ≤ t ^ m / (Nat.factorial m : ℝ) :=
      div_nonneg (pow_nonneg ht_nn m) (Nat.cast_nonneg _)
    have hexp_le1 : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos htm_nn (by linarith)
  have hgx_le : g x ≤ g 0 := hanti (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  rw [hg0] at hgx_le
  dsimp only [g] at hgx_le
  linarith

/-- Shifted non-negative single-plaquette variable
`x_p(U) = β * (1 + Re Tr(U_p) / N) ∈ [0, 2 β]` (`β ≥ 0`, `170946Z` §2). -/
noncomputable def shiftedPlaquetteArg {N : ℕ} {L : Fin 4 → ℕ}
    (β : ℝ) (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  β * (1 + ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem shiftedPlaquetteArg_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N L) (p : Plaquette4D L) :
    0 ≤ shiftedPlaquetteArg β U p ∧ shiftedPlaquetteArg β U p ≤ 2 * β := by
  unfold shiftedPlaquetteArg
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs : |((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    exact abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨mul_nonneg hβ (by linarith), by nlinarith⟩

/-- **Patch+Shell Degree-`m` Taylor-Truncated Positive Plaquette Comparison Weight (`170946Z` §2)**:
Replaces `exp(x_p(U))` on plaquettes incident to `patchShellLinks L k z` by the strictly positive
degree-`m` polynomial `truncExpPoly m (x_p(U))` (multiplying by `exp(-2 β)` per incident plaquette
to match `exp(-β (1 - Re Tr(U_p)/N)) = exp(-2 β) exp(x_p(U))`), while retaining the exact exterior
factor off `regionIncidentPlaquettes (patchShellLinks L k z)` so exterior ratios cancel with
**zero 4D total-volume dependence**! -/
noncomputable def patchTaylorBoltzmannWeight
    {N : ℕ} {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (m : ℕ) (β : ℝ) (z : BlockGrid4D k) (U : GaugeConfig N L) : ℝ :=
  (∏ p ∈ regionIncidentPlaquettes (patchShellLinks L k z),
      Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p)) *
    Real.exp (-(β * ∑ p ∈ Finset.univ.filter
        (fun p : Plaquette4D L => p ∉ regionIncidentPlaquettes (patchShellLinks L k z)),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))))

theorem patchTaylorBoltzmannWeight_pos
    {N : ℕ} (hN : 1 ≤ N) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) (z : BlockGrid4D k) (U : GaugeConfig N L) :
    0 < patchTaylorBoltzmannWeight m β z U := by
  unfold patchTaylorBoltzmannWeight
  refine mul_pos (Finset.prod_pos fun p _ => ?_) (Real.exp_pos _)
  exact mul_pos (Real.exp_pos _)
    (truncExpPoly_pos m (shiftedPlaquetteArg_bounds hN hβ U p).1)

/-- **4D-Volume-Independent Radon–Nikodym Ratio Bounds for `patchTaylorBoltzmannWeight`
(`170946Z` §2)**:
Whenever `1 - δ_p ≤ truncExpPoly m (2 β) * exp(-(2 β))` (`0 ≤ δ_p < 1`, e.g.
`δ_p = (2 β)^(m + 1) / (m + 1)!`), for every `U` and `z`:
`(1 - δ_p) ^ |regionIncidentPlaquettes R_z| · boltzmannWeight β U ≤ patchTaylorBoltzmannWeight m β z U ≤ boltzmannWeight β U`,
depending ONLY on `(regionIncidentPlaquettes (patchShellLinks L k z)).card ≤ 280900224 * b ^ 4`
and never on the total 4D torus volume `L`! -/
theorem patchTaylorBoltzmannWeight_ratio_bounds
    {N : ℕ} (hN : 1 ≤ N) {L k : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] [∀ μ, NeZero (k μ)]
    (m : ℕ) {β δ_p : ℝ} (hβ : 0 ≤ β)
    (hδ_lt1 : δ_p < 1)
    (hrem : (2 * β) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ δ_p)
    (z : BlockGrid4D k) (U : GaugeConfig N L) :
    ((1 - δ_p) ^ (regionIncidentPlaquettes (patchShellLinks L k z)).card) *
        boltzmannWeight β U ≤
      patchTaylorBoltzmannWeight m β z U ∧
      patchTaylorBoltzmannWeight m β z U ≤ boltzmannWeight β U := by
  classical
  set Pz := regionIncidentPlaquettes (patchShellLinks L k z)
  have h1mδ_pos : 0 < 1 - δ_p := by linarith
  -- Factor `boltzmannWeight β U` into `(∏_{p ∈ Pz} exp(-2 β + x_p(U))) * extFactor`
  let extFactor : ℝ :=
    Real.exp (-(β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ Pz),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))))
  have hbw_fac :
      boltzmannWeight β U =
        (∏ p ∈ Pz, (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p))) * extFactor := by
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Plaquette4D L))
        (fun p => p ∈ Pz)
        (fun p => (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))).symm
    have hin : Finset.univ.filter (fun p : Plaquette4D L => p ∈ Pz) = Pz := by ext p; simp
    have hprod_exp :
        (∏ p ∈ Pz, (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p))) =
          Real.exp (-(β * ∑ p ∈ Pz, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))) := by
      have hterm : ∀ p ∈ Pz,
          Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p) =
            Real.exp (-(β * (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))) := by
        intro p _
        rw [← Real.exp_add]
        congr 1; unfold shiftedPlaquetteArg; ring
      rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    unfold boltzmannWeight wilsonAction
    rw [hprod_exp]
    dsimp only [extFactor]
    rw [← Real.exp_add, hsplit, hin]
    congr 1; ring
  have hplaq_bounds : ∀ p ∈ Pz,
      (1 - δ_p) * (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p)) ≤
          Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p) ∧
        Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p) ≤
          Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p) := by
    intro p _
    rcases shiftedPlaquetteArg_bounds hN hβ U p with ⟨hx_nn, hx_le⟩
    rcases one_sub_truncExpPoly_mul_exp_neg_bounds m hx_nn with ⟨_, hub_rem⟩
    have hpow_le : (shiftedPlaquetteArg β U p) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤ δ_p :=
      le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le _) (Nat.cast_nonneg _))
        hrem
    have hratio_ge : 1 - δ_p ≤
        truncExpPoly m (shiftedPlaquetteArg β U p) *
          Real.exp (-shiftedPlaquetteArg β U p) := by linarith
    have hratio_le : truncExpPoly m (shiftedPlaquetteArg β U p) ≤
        Real.exp (shiftedPlaquetteArg β U p) :=
      Real.sum_le_exp_of_nonneg hx_nn (m + 1)
    refine ⟨?_, mul_le_mul_of_nonneg_left hratio_le (le_of_lt (Real.exp_pos _))⟩
    have hmul_exp := mul_le_mul_of_nonneg_right hratio_ge
      (le_of_lt (Real.exp_pos (shiftedPlaquetteArg β U p)))
    have hcancel :
        (truncExpPoly m (shiftedPlaquetteArg β U p) *
          Real.exp (-shiftedPlaquetteArg β U p)) *
          Real.exp (shiftedPlaquetteArg β U p) =
        truncExpPoly m (shiftedPlaquetteArg β U p) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel] at hmul_exp
    have hm2 := mul_le_mul_of_nonneg_left hmul_exp (le_of_lt (Real.exp_pos (-2 * β)))
    linarith
  unfold patchTaylorBoltzmannWeight
  change (1 - δ_p) ^ Pz.card * boltzmannWeight β U ≤
      (∏ p ∈ Pz, (Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p))) * extFactor ∧
    (∏ p ∈ Pz, (Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p))) * extFactor ≤
      boltzmannWeight β U
  rw [hbw_fac]
  have hext_nn : 0 ≤ extFactor := le_of_lt (Real.exp_pos _)
  refine ⟨?_, mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun p _ => mul_nonneg (le_of_lt (Real.exp_pos _))
      (le_of_lt (truncExpPoly_pos m (shiftedPlaquetteArg_bounds hN hβ U p).1)))
      fun p hp => (hplaq_bounds p hp).2) hext_nn⟩
  have hprod_lb :
      (∏ p ∈ Pz, ((1 - δ_p) * (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p)))) ≤
        ∏ p ∈ Pz, (Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p)) :=
    Finset.prod_le_prod₀
      (fun p _ => mul_nonneg (le_of_lt h1mδ_pos)
        (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))))
      fun p hp => (hplaq_bounds p hp).1
  rw [Finset.prod_mul_distrib, Finset.prod_const] at hprod_lb
  calc
    (1 - δ_p) ^ Pz.card *
        ((∏ p ∈ Pz, (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p))) * extFactor)
        = ((1 - δ_p) ^ Pz.card *
            ∏ p ∈ Pz, (Real.exp (-2 * β) * Real.exp (shiftedPlaquetteArg β U p))) * extFactor := by
          ring
    _ ≤ (∏ p ∈ Pz, (Real.exp (-2 * β) * truncExpPoly m (shiftedPlaquetteArg β U p))) * extFactor :=
          mul_le_mul_of_nonneg_right hprod_lb hext_nn

end TruthMines.YangMills4DMassGap
