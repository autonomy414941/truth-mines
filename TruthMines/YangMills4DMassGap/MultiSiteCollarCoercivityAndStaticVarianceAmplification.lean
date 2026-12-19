module

public import TruthMines.YangMills4DMassGap.ConstructiveIntermediateDirichletAndCollarCoercivity

/-!
# Direct-Trace Cylinder-Wall `O_N(4^m · 16^r / β)` Temporal Smoothness, Multi-Spoke Static Coarse Variance Amplification, Arbitrary-Coefficient Multi-Site & Joint Two-Slice Collar Coercivity, Schur `|S|`-Free Spatial Clustering, and `8^k / β`-Threshold Continuum Mass-Gap Bridge

Builds directly upon `ConstructiveIntermediateDirichletAndCollarCoercivity` (Module #52),
`MultiscaleRGSemigroupAndCylinderWallSmoothness` (Module #51),
`PhysicalScaleRGCollarContractionAndDimensionalTransmutation` (Module #50),
`CoarseEffectiveRGSusceptibilityAndOSQuotientBridge` (Module #49),
`CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity` (Module #47),
`CenterNeutralClusterGap` (Module #17), `HypercubicSymmetryAndRungCoercivity` (Module #14), and
`ActionSusceptibilityAndThermodynamics` (Module #11) to advance constructive static coarse `0^{++}`
variance lower bounds, Stokes-area-free cylinder-wall temporal Dirichlet ceilings, and arbitrary
multi-site, joint two-slice intermediate-scale `2^r` fine-collar conditional-variance ratio
coercivity:

1. **Direct Matrix Trace–Frobenius Inequality, Stokes-Area-Free `N`-Cancelled
   `O_N((R² + S²) / β)` Cylinder-Wall Loop Smoothness, Unified UV–IR
   `min(O_N(64^m · 256^r / β²), O_N(4^m · 16^r / β))` Intermediate-Scale Dirichlet Envelope, and
   Full 4-Edge / 3-Spoke / 6-Spoke (`2×` / `3×` / `6×`) Static Coarse Variance & Collar
   Amplification**
   (`directTraceCylinderWall_and_multiSpoke_staticVariance_amplification`):
   - Proves the universal complex matrix trace–Frobenius inequality
     `(X.trace.re - Y.trace.re)² ≤ N · frobNormSq (X - Y)` and, for `1 ≤ N`,
     `(X.trace.re / N - Y.trace.re / N)² ≤ frobNormSq (X - Y) / N`, bypassing the `(R S)² = 16^k`
     2D Stokes surface factor in `(frobNormSq X - frobNormSq Y)²` completely;
   - Combines `frobNormSq (X - Y) / N` with 3D cylinder-wall parallel transport and first-order
     `12 N exp(c₁(N)/6) / β` plaquette curvature scaling (`N` cancelling identically!) to prove
     the **Stokes-area-free, `N`-cancelled** single-step loop smoothness bound
     `𝔼_β[(W_{R × S}(U) - W_{R × S}(timeShiftConfig 1 U))²] ≤ (96 · (R² + S²) · exp(c₁(N)/6)) / β`
     and intermediate-scale coarse temporal Dirichlet ceiling
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m) ≤ (192 · 4^m · 16^r · exp(c₁(N)/6)) / β`
     across all `(m, r : ℕ)`, yielding the unified UV–IR `min` envelope with Module #52's
     `4608 · 64^m · 256^r · exp(c₁(N)/6) / β²` bound;
   - Constructs pairwise plaquette-disjoint **full 4-edge (`4 · (2^k - 2)` links, `2 ≤ k`)**,
     **3-spoke cubic (`3 · (2^k - 1)` links, `1 ≤ k`)**, and **6-spoke 3D octahedral
     (`6 · (2^k - 1)` links across `±e_1, ±e_2, ±e_3`, `1 ≤ k`)** Dyson–Schwinger Casimir families,
     establishing structural equal-time (`t = 0`) static coarse variance bounds on **arbitrary**
     (even or odd `M 0`!) 4D tori (`∀ α, 3 ≤ M α`) as well as **`2×`, `3×`, and `6×` sharpened**
     weak-coupling coarse static variance bounds and `β`-free `blockFoldedTransfer` contraction
     factors (`sharpenedSpatialPlaquetteCollarContractionFactor`,
     `sharpenedCubicGlueballCollarContractionFactor`,
     `sharpenedOctahedralGlueballCollarContractionFactor`).

2. **Constructive Arbitrary-Coefficient (`∀ c⁺, c⁻`), Multi-Site, Joint Two-Slice
   (`{x_0 = k₀, x_0 = 2 M_fine - k₀}`) Intermediate-Scale `2^r` Collar Conditional-Variance Ratio
   Coercivity and `|S|`-Free, 4D-Volume-Uniform Schur `ℓ² → ℓ²` Spatial-Clustering Upgrade**
   (`multiSiteAndTwoSliceCollar_betaFree_varianceRatio_and_schurClustering`):
   - Proves exact fine-torus plaquette disjointness and cross-site update independence across any
     coarse `L^∞`-separated (`IsCoarseLInfSeparated`) spatial sublattice `S` (`d = 2` for
     `zeroSliceSpatialPlaquette` / `zeroSliceCubicScalarPlaquette`, `d = 3` for
     `zeroSliceOctahedralScalarPlaquette`, together with explicit periodic sublattice witnesses of
     extensive size `(M_1 / d) (M_2 / d) (M_3 / d)`);
   - Combines `sharedIncidentPlaquettes_empty_of_foldedBoundarySlices` (`1 ≤ k₀ < M_fine`),
     multi-site 6-spoke / 3-spoke / 4-edge Casimir orthogonality, and
     `pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct` to prove **sign-cancellation-free**
     orthogonal sum-of-squares fluctuation floors
     `(∑_{z ∈ S} ((c⁺_z)² + (c⁻_z)²)) · (c_fluct(N, r) / β²) ≤ 𝔼_β[(H - blockFoldedTransfer M_fine k₀ β ℓ H)²]`
     for **every** signed/oscillating joint two-slice multi-site observable `H` supported on
     `IsFoldedBoundarySpatialLink M_fine k₀` across all `1 ≤ k₀ < M_fine` and `1 ≤ ℓ ≤ M_fine - k₀`
     (plus single-slice `k₀ = 0`), cancelling both `β^{-2}` and `∑ ((c⁺_z)² + (c⁻_z)²)` identically
     (`multiSiteTwoSliceCollarContractionFactor`);
   - Applies Schur's `ℓ² → ℓ²` bilinear test and the universal 3D periodic `L¹` geometric-sum bound
     `∑_{w ∈ V_{3,c}} q_sp^{torusSpatialL1Dist w} ≤ ((1 + q_sp)/(1 - q_sp))³` under equal-time
     spatial clustering to **eliminate `|S|` completely**, establishing a **`|S|`-independent,
     4D-volume-uniform, `(c⁺, c⁻)`-independent, `(k₀, ℓ)`-independent, `β`-independent**
     conditional-variance ratio floor (`schurClusteredTwoSliceCollarContractionFactor`).

3. **`16^{k_n} / β_n`-Sharpened `O_N(8^{k_n} / (d_RG · β_n))` Static Equal-Time Variance Threshold,
   Diverging `Ω_N(32^{k_n} / β_n) → +∞` Headroom, and Dynamic-Hypothesis-Free Continuum Mass-Gap
   Closure**
   (`sharpened8PowStaticVariance_and_fineCollar_continuum_massGap_bridge`):
   - Upgrades `staticGlueballVarianceDirichletFloor` to the unified UV–IR `min` static variance
     threshold `sharpenedStaticGlueballVarianceFloor`, bounded at `r' = 0` along any continuum
     trajectory `(βseq → +∞)` by
     `V_sharp_floor(n) = (192 · 8^{k_n} · exp(c₁(N)/6)) / (K_phys · d_RG · β_n)`;
   - Proves from 2-loop asymptotic freedom (`k_n / β_n → 12 π² / (11 N² ln 2) > 0`) that
     `V_dRG_floor(n) / V_sharp_floor(n) = (24 · 16^{k_n}) / β_n → +∞` and
     `V_ceil(n) / V_sharp_floor(n) = ((K_phys · d_RG · exp((5/6) c₁(N))) / 96) · (32^{k_n} / β_n) → +∞`;
   - Closes the 96-element `O_h × ℤ_2^C`-invariant continuous-time `H_cont` + multi-channel
     `OSQuotientSpace hΓ` limit (`osChannelClass hΓ none ≠ 0`, `‖[O_{0^{++}}]‖² = 1`) and unified
     physical continuum mass-gap sandwich
     `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys` under this
     `16^{k_n} / β_n`-weaker static equal-time (`t = 0`) coarse `0^{++}` variance condition and
     intermediate-scale fine-collar coercivity.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology
open scoped BigOperators

/-! ## Public Multi-Spoke Contraction Factors, Coarse `L^∞` Separation, Multi-Site / Schur Collar
Contraction Factors, and `8^k / β`-Sharpened Static-Variance Threshold -/

/-- `2×`-sharpened `(M, β, ℓ)`-independent conditional-transfer contraction factor
`0 < q_sp♯(N, k) < 1` (`2 ≤ N`, `2 ≤ k`) for `zeroSliceSpatialPlaquette y ∘ pureRGDecimate k`
from full 4-edge (`4 · (2^k - 2)` links) Casimir perimeter summation. -/
noncomputable def sharpenedSpatialPlaquetteCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)))

/-- `3×`-sharpened `(M, β, ℓ)`-independent conditional-transfer contraction factor
`0 < q_cub♯(N, k) < 1` (`2 ≤ N`, `1 ≤ k`) for `zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k`
from 3-spoke (`3 · (2^k - 1)` links along `+e_1, +e_2, +e_3`) coherent Casimir summation. -/
noncomputable def sharpenedCubicGlueballCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)))

/-- `6×`-sharpened `(M, β, ℓ)`-independent conditional-transfer contraction factor
`0 < q_oct♯(N, k) < 1` (`2 ≤ N`, `1 ≤ k`) for
`zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k` from full 6-spoke
(`6 · (2^k - 1)` links along `±e_1, ±e_2, ±e_3`) coherent 3D octahedral Casimir summation. -/
noncomputable def sharpenedOctahedralGlueballCollarContractionFactor (N k : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (3456 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)))

/-- Pairwise periodic `L^∞` spatial separation `≥ d` on the 3D coarse spatial torus
`ZMod (M 1) × ZMod (M 2) × ZMod (M 3)`: any two distinct sites in `S` lie at periodic cycle
distance `≥ d` along at least one spatial coordinate axis `{1, 2, 3}`. -/
def IsCoarseLInfSeparated (d : ℕ) {M : Fin 4 → ℕ}
    (S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3))) : Prop :=
  ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
    d ≤ torusAxisDist (z₁.1 - z₂.1) ∨
    d ≤ torusAxisDist (z₁.2.1 - z₂.2.1) ∨
    d ≤ torusAxisDist (z₁.2.2 - z₂.2.2)

/-- Unconditional `(M, β, k₀, ℓ, c⁺, c⁻)`-independent conditional-transfer contraction factor
`0 < q_multi(N, r, |S|) < 1` (`2 ≤ N`, `1 ≤ r`) for arbitrary signed/oscillating multi-site, joint
two-slice (`{x_0 = k₀, x_0 = 2 M_fine - k₀}`) `2^r`-block `0^{++}` octahedral glueball
superpositions supported on `IsFoldedBoundarySpatialLink M_fine k₀`. -/
noncomputable def multiSiteTwoSliceCollarContractionFactor (N r cardS : ℕ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (6912 * ((max 1 cardS : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
          Real.exp (stage1CancelRate N)))

/-- **`|S|`-Independent, 4D-Volume-Uniform, `(c⁺, c⁻, k₀, ℓ, β)`-Independent** conditional-transfer
contraction factor `0 < q_schur(N, r, C_sp, q_sp) < 1` (`2 ≤ N`, `1 ≤ r`) for arbitrary multi-site,
joint two-slice `2^r`-block `0^{++}` octahedral glueball superpositions on
`IsFoldedBoundarySpatialLink M_fine k₀` under equal-time spatial `L¹`-exponential clustering
`(C_sp, q_sp)`. -/
noncomputable def schurClusteredTwoSliceCollarContractionFactor
    (N r : ℕ) (C_sp q_sp : ℝ) : ℝ :=
  Real.sqrt
    (1 -
      (((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
        (6912 * max 1 (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3) * (N : ℝ) ^ 2 *
          ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)))

/-- Unified UV–IR static equal-time (`t = 0`) coarse `0^{++}` variance threshold
`min (staticGlueballVarianceDirichletFloor N k r' K_phys a β) ((96 · 4^k · 2^{r'} · exp(c₁(N)/6)) / (K_phys · a · β))`,
combining Module #52's deep-UV `O(1/β²)` unitary quadratic smoothness with Section 1's
Stokes-area-free `O(4^k / β)` direct-trace cylinder-wall smoothness (`O_N(8^{k_n} / (d_RG · β_n))`
at `r' = 0`, reducing the static variance threshold by a diverging factor of `24 · 16^{k_n} / β_n → +∞`). -/
noncomputable def sharpenedStaticGlueballVarianceFloor
    (N k r' : ℕ) (K_phys a β : ℝ) : ℝ :=
  min (staticGlueballVarianceDirichletFloor N k r' K_phys a β)
    ((96 * ((4 : ℝ) ^ k) * ((2 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) /
      (K_phys * a * β))

/-! ## Section 1: Direct Matrix Trace–Frobenius Inequality, Stokes-Area-Free `N`-Cancelled
`O_N((R² + S²) / β)` Cylinder-Wall Loop Smoothness, Unified UV–IR
`min(O_N(64^m · 256^r / β²), O_N(4^m · 16^r / β))` Dirichlet Envelope, and Full 4-Edge / 3-Spoke /
6-Spoke (`2×` / `3×` / `6×`) Static Coarse Variance & Collar Amplification -/

private theorem sq_sum_finset_le_card_mul_sum_sq_m53
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith only [h]

private theorem complex_re_sum_m53 {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

private theorem complex_re_sq_le_norm_sq_m53 (z : ℂ) :
    (z.re) ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have him : 0 ≤ z.im * z.im := mul_self_nonneg z.im
  have hre : (z.re) ^ 2 = z.re * z.re := sq z.re
  linarith only [him, hre]

private theorem matrix_trace_re_sub_sq_le_dim_mul_frobNormSq_m53
    {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (X.trace.re - Y.trace.re) ^ 2 ≤ (N : ℝ) * frobNormSq (X - Y) := by
  let Z : Matrix (Fin N) (Fin N) ℂ := X - Y
  have htr : X.trace.re - Y.trace.re = ∑ i : Fin N, (Z i i).re := by
    have hsub : Z.trace = X.trace - Y.trace := Matrix.trace_sub X Y
    have hre : Z.trace.re = X.trace.re - Y.trace.re := by
      rw [hsub, Complex.sub_re]
    rw [← hre]
    unfold Matrix.trace Matrix.diag
    exact complex_re_sum_m53 Finset.univ (fun i : Fin N => Z i i)
  rw [htr]
  have hcs := sq_sum_finset_le_card_mul_sum_sq_m53 (Finset.univ : Finset (Fin N))
    (fun i : Fin N => (Z i i).re)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hdiag : (∑ i : Fin N, ((Z i i).re) ^ 2) ≤ frobNormSq Z := by
    unfold frobNormSq
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (complex_re_sq_le_norm_sq_m53 (Z i i))
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖Z i j‖) (Finset.mem_univ i))
  exact le_trans hcs (mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg N))

private theorem matrix_normTrace_re_sub_sq_le_frobNormSq_div_m53
    {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (X.trace.re / (N : ℝ) - Y.trace.re / (N : ℝ)) ^ 2 ≤ frobNormSq (X - Y) / (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [frobNormSq]
  · have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have h1 := matrix_trace_re_sub_sq_le_dim_mul_frobNormSq_m53 X Y
    have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg (N : ℝ))
    have hlhs :
        (X.trace.re / (N : ℝ) - Y.trace.re / (N : ℝ)) ^ 2 =
          (X.trace.re - Y.trace.re) ^ 2 / (N : ℝ) ^ 2 := by
      rw [← sub_div, div_pow]
    have hrhs : ((N : ℝ) * frobNormSq (X - Y)) / (N : ℝ) ^ 2 = frobNormSq (X - Y) / (N : ℝ) := by
      field_simp [hNr_ne]
    rwa [← hlhs, hrhs] at hdiv

private theorem sun_conj_trace_eq_m53 {N : ℕ} (g w : SUN N) :
    (g * w * g⁻¹).1.trace = w.1.trace := by
  change (g.1 * w.1 * (g⁻¹).1).trace = w.1.trace
  rw [Matrix.trace_mul_cycle]
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = (1 : SUN N).1
    rw [inv_mul_cancel]
  rw [hinv, Matrix.one_mul]

private theorem timeShiftSite_natCast_eq_shiftSiteN_m53
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (t : ℕ) (z : Site4D L) :
    timeShiftSite ((t : ℕ) : ZMod (L 0)) z = shiftSiteN z 0 t := by
  induction t with
  | zero =>
      ext α
      by_cases hα : α = 0
      · subst hα; simp [timeShiftSite, shiftSiteN]
      · simp [timeShiftSite, shiftSiteN, Function.update_of_ne hα]
  | succ t ih =>
      ext α
      by_cases hα : α = 0
      · subst hα
        have hih0 : timeShiftSite ((t : ℕ) : ZMod (L 0)) z 0 = shiftSiteN z 0 t 0 :=
          congrFun ih 0
        simp only [timeShiftSite, Function.update_self, shiftSiteN, shiftSite] at hih0 ⊢
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hih0]
      · have hihα : timeShiftSite ((t : ℕ) : ZMod (L 0)) z α = shiftSiteN z 0 t α :=
          congrFun ih α
        simp only [timeShiftSite, shiftSiteN, shiftSite, Function.update_of_ne hα] at hihα ⊢
        exact hihα

private theorem lineHolonomy_timeShiftConfig_nat_m53 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) (ρ : Fin 4) (m t : ℕ) (U : GaugeConfig N L) :
    lineHolonomy z ρ m (timeShiftConfig ((t : ℕ) : ZMod (L 0)) U) =
      lineHolonomy (shiftSiteN z 0 t) ρ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [lineHolonomy]
      rw [ih, timeShiftConfig_apply, timeShiftSite_natCast_eq_shiftSiteN_m53,
        shiftSiteN_comm z 0 ρ t m]

private theorem planarRectLoopHolonomy_timeShiftConfig_nat_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) (μ ν : Fin 4) (R S t : ℕ) (U : GaugeConfig N L) :
    planarRectLoopHolonomy x₀ μ ν R S (timeShiftConfig ((t : ℕ) : ZMod (L 0)) U) =
      planarRectLoopHolonomy (shiftSiteN x₀ 0 t) μ ν R S U := by
  have h1 : shiftSiteN (shiftSiteN x₀ μ R) 0 t = shiftSiteN (shiftSiteN x₀ 0 t) μ R :=
    (shiftSiteN_comm x₀ 0 μ t R).symm
  have h2 : shiftSiteN (shiftSiteN x₀ ν S) 0 t = shiftSiteN (shiftSiteN x₀ 0 t) ν S :=
    (shiftSiteN_comm x₀ 0 ν t S).symm
  unfold planarRectLoopHolonomy
  rw [lineHolonomy_timeShiftConfig_nat_m53 x₀ μ R t U,
    lineHolonomy_timeShiftConfig_nat_m53 (shiftSiteN x₀ μ R) ν S t U,
    lineHolonomy_timeShiftConfig_nat_m53 (shiftSiteN x₀ ν S) μ R t U,
    lineHolonomy_timeShiftConfig_nat_m53 x₀ ν S t U, h1, h2]

private theorem planarRectWilsonLoopRe_timeShiftConfig_nat_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) (μ ν : Fin 4) (R S t : ℕ) (U : GaugeConfig N L) :
    planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig ((t : ℕ) : ZMod (L 0)) U) =
      planarRectWilsonLoopRe (shiftSiteN x₀ 0 t) μ ν R S U := by
  unfold planarRectWilsonLoopRe
  rw [planarRectLoopHolonomy_timeShiftConfig_nat_m53]

private theorem wilsonExpectation_zero_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) :
    wilsonExpectation N L β (fun _ => (0 : ℝ)) = 0 := by
  have hfn : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun U => (0 : ℝ) * (1 : ℝ) := by
    funext _; ring
  rw [hfn, wilsonExpectation_const_mul, zero_mul]

private theorem wilsonExpectation_mono_cont_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ U : GaugeConfig N L, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  have hnn : 0 ≤ wilsonExpectation N L β (fun U => g U - f U) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (sub_nonneg.mpr (hle U)) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hrew : g = fun U => f U + (g U - f U) := by
    funext U; ring
  have hsum :
      wilsonExpectation N L β g =
        wilsonExpectation N L β f + wilsonExpectation N L β (fun U => g U - f U) := by
    conv_lhs => rw [hrew]
    exact wilsonExpectation_add β hf (hg.sub hf)
  linarith only [hnn, hsum]

private theorem wilsonExpectation_sum_finset_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact wilsonExpectation_zero_m53 β
  | @insert a s ha ih =>
      have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : Continuous (fun U => ∑ i ∈ s, f i U) :=
        continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfn : (fun U : GaugeConfig N L => ∑ i ∈ insert a s, f i U) =
          fun U => f a U + ∑ i ∈ s, f i U := by
        funext U; exact Finset.sum_insert ha
      rw [hfn, wilsonExpectation_add β hfa hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem continuous_frobNormSq_plaquette_sub_one_m53
    {N : ℕ} {L : Fin 4 → ℕ} (q : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
  unfold frobNormSq
  refine continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => ?_
  have hmat : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U q).1 - 1) i j) := by
    have hsub : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U q).1 - 1) :=
      (continuous_plaquetteHolonomy q).subtype_val.sub continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hsub)
  exact (continuous_norm.comp hmat).pow 2

private theorem fine_plaquette_first_moment_le_m53
    {N : ℕ} (hN : 2 ≤ N) {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α) (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β) (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (q : Plaquette4D L) :
    wilsonExpectation N L β
      (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤
        (12 * (N : ℝ) * Real.exp (stage1CancelRate N / 6)) / β := by
  classical
  have hm1 := joint_plaquette_frobNormSq_moment_le hN heven hM2 hβ hlogLs ({q} : Finset _) 1
  simp only [Finset.prod_singleton, Finset.card_singleton, mul_one, pow_one,
    Nat.factorial_one, Nat.cast_one, one_mul] at hm1
  exact le_trans hm1 (le_of_eq (by ring))

private theorem planarRectWilsonLoopRe_directTrace_unitTimeShift_diff_sq_le_m53
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) (R S : ℕ) :
    wilsonExpectation N L β
        (fun U =>
          (planarRectWilsonLoopRe x₀ μ ν R S U -
            planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) ≤
      (96 * ((R : ℝ) ^ 2 + (S : ℝ) ^ 2) * Real.exp (stage1CancelRate N / 6)) / β := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hcyl :=
    (cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich (N := N)).1.2.2.1
      x₀ hμ hν R S
  let B₁ : ℝ := (12 * (N : ℝ) * Real.exp (stage1CancelRate N / 6)) / β
  let wallFn : GaugeConfig N L → ℝ := fun U =>
    (4 / (N : ℝ)) *
      ((R : ℝ) *
          (∑ i ∈ Finset.range R,
            frobNormSq
              ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)).1 - 1)) +
        (S : ℝ) *
          (∑ j ∈ Finset.range S,
            frobNormSq
              ((plaquetteHolonomy U
                  (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν)).1 - 1)) +
        (R : ℝ) *
          (∑ i ∈ Finset.range R,
            frobNormSq
              ((plaquetteHolonomy U
                  (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ)).1 - 1)) +
        (S : ℝ) *
          (∑ j ∈ Finset.range S,
            frobNormSq
              ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)).1 - 1)))
  have hpt : ∀ U : GaugeConfig N L,
      (planarRectWilsonLoopRe x₀ μ ν R S U -
        planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2 ≤
      wallFn U := by
    intro U
    have hts :
        planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U) =
          planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U := by
      simpa only [Nat.cast_one, shiftSiteN] using
        planarRectWilsonLoopRe_timeShiftConfig_nat_m53 x₀ μ ν R S 1 U
    rw [hts]
    unfold planarRectWilsonLoopRe
    have hconj :
        (planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U).1.trace =
          (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
            (U (x₀, 0))⁻¹).1.trace :=
      (sun_conj_trace_eq_m53 (U (x₀, 0))
        (planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U)).symm
    rw [hconj]
    have htf := matrix_normTrace_re_sub_sq_le_frobNormSq_div_m53
      (planarRectLoopHolonomy x₀ μ ν R S U).1
      (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U * (U (x₀, 0))⁻¹).1
    have hsym :
        frobNormSq
          ((planarRectLoopHolonomy x₀ μ ν R S U).1 -
            (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
              (U (x₀, 0))⁻¹).1) =
        frobNormSq
          ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
              (U (x₀, 0))⁻¹).1 -
            (planarRectLoopHolonomy x₀ μ ν R S U).1) := by
      unfold frobNormSq
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hneg :
          ((planarRectLoopHolonomy x₀ μ ν R S U).1 -
              (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                (U (x₀, 0))⁻¹).1) i j =
            -(((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                (U (x₀, 0))⁻¹).1 -
              (planarRectLoopHolonomy x₀ μ ν R S U).1) i j) := by
        simp [Matrix.sub_apply]
      rw [hneg, norm_neg]
    rw [hsym] at htf
    have hdiv := div_le_div_of_nonneg_right (hcyl U) (le_of_lt hNr_pos)
    refine le_trans htf (le_trans hdiv (le_of_eq ?_))
    dsimp only [wallFn]
    ring
  have hlhs_cont :
      Continuous (fun U : GaugeConfig N L =>
        (planarRectWilsonLoopRe x₀ μ ν R S U -
          planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) :=
    ((continuous_planarRectWilsonLoopRe x₀ μ ν R S).sub
      ((continuous_planarRectWilsonLoopRe x₀ μ ν R S).comp
        (continuous_timeShiftConfig _))).pow 2
  have hwall_cont : Continuous wallFn := by
    dsimp only [wallFn]
    exact continuous_const.mul
      ((((continuous_const.mul
          (continuous_finsetSum (Finset.range R) fun i _ =>
            continuous_frobNormSq_plaquette_sub_one_m53 _)).add
        (continuous_const.mul
          (continuous_finsetSum (Finset.range S) fun j _ =>
            continuous_frobNormSq_plaquette_sub_one_m53 _))).add
        (continuous_const.mul
          (continuous_finsetSum (Finset.range R) fun i _ =>
            continuous_frobNormSq_plaquette_sub_one_m53 _))).add
        (continuous_const.mul
          (continuous_finsetSum (Finset.range S) fun j _ =>
            continuous_frobNormSq_plaquette_sub_one_m53 _)))
  have hmono := wilsonExpectation_mono_cont_m53 β hlhs_cont hwall_cont hpt
  have hsum_bound : ∀ (K : ℕ) (P : ℕ → Plaquette4D L),
      wilsonExpectation N L β
        (fun U => (K : ℝ) * ∑ i ∈ Finset.range K,
          frobNormSq ((plaquetteHolonomy U (P i)).1 - 1)) ≤
      ((K : ℝ) ^ 2) * B₁ := by
    intro K P
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_sum_finset_m53 β (Finset.range K)
        (fun i U => frobNormSq ((plaquetteHolonomy U (P i)).1 - 1))
        (fun i _ => continuous_frobNormSq_plaquette_sub_one_m53 (P i))]
    have hle :
        (∑ i ∈ Finset.range K,
          wilsonExpectation N L β
            (fun U => frobNormSq ((plaquetteHolonomy U (P i)).1 - 1))) ≤
        ∑ _i ∈ Finset.range K, B₁ :=
      Finset.sum_le_sum fun i _ =>
        fine_plaquette_first_moment_le_m53 hN heven hM2 hβ hlogLs (P i)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    calc (K : ℝ) *
          (∑ i ∈ Finset.range K,
            wilsonExpectation N L β
              (fun U => frobNormSq ((plaquetteHolonomy U (P i)).1 - 1)))
        ≤ (K : ℝ) * ((K : ℝ) * B₁) := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg K)
      _ = ((K : ℝ) ^ 2) * B₁ := by ring
  let f1 : GaugeConfig N L → ℝ := fun U =>
    (R : ℝ) * ∑ i ∈ Finset.range R,
      frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)).1 - 1)
  let f2 : GaugeConfig N L → ℝ := fun U =>
    (S : ℝ) * ∑ j ∈ Finset.range S,
      frobNormSq
        ((plaquetteHolonomy U
            (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν)).1 - 1)
  let f3 : GaugeConfig N L → ℝ := fun U =>
    (R : ℝ) * ∑ i ∈ Finset.range R,
      frobNormSq
        ((plaquetteHolonomy U
            (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ)).1 - 1)
  let f4 : GaugeConfig N L → ℝ := fun U =>
    (S : ℝ) * ∑ j ∈ Finset.range S,
      frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)).1 - 1)
  have hc1 : Continuous f1 :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_frobNormSq_plaquette_sub_one_m53 _)
  have hc2 : Continuous f2 :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_frobNormSq_plaquette_sub_one_m53 _)
  have hc3 : Continuous f3 :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_frobNormSq_plaquette_sub_one_m53 _)
  have hc4 : Continuous f4 :=
    continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      continuous_frobNormSq_plaquette_sub_one_m53 _)
  have hwall_exp :
      wilsonExpectation N L β wallFn ≤
        (4 / (N : ℝ)) * (((R : ℝ) ^ 2 * B₁ + (S : ℝ) ^ 2 * B₁ +
          (R : ℝ) ^ 2 * B₁ + (S : ℝ) ^ 2 * B₁)) := by
    have hwall_eq : wallFn = fun U => (4 / (N : ℝ)) * (((f1 U + f2 U) + f3 U) + f4 U) := rfl
    rw [hwall_eq, wilsonExpectation_const_mul,
      wilsonExpectation_add β (f := fun U => (f1 U + f2 U) + f3 U) (g := f4)
        ((hc1.add hc2).add hc3) hc4,
      wilsonExpectation_add β (f := fun U => f1 U + f2 U) (g := f3) (hc1.add hc2) hc3,
      wilsonExpectation_add β (f := f1) (g := f2) hc1 hc2]
    exact mul_le_mul_of_nonneg_left
      (add_le_add
        (add_le_add
          (add_le_add (hsum_bound R _) (hsum_bound S _))
          (hsum_bound R _))
        (hsum_bound S _))
      (by positivity)
  have halg :
      (4 / (N : ℝ)) * (((R : ℝ) ^ 2 * B₁ + (S : ℝ) ^ 2 * B₁ +
          (R : ℝ) ^ 2 * B₁ + (S : ℝ) ^ 2 * B₁)) =
        (96 * ((R : ℝ) ^ 2 + (S : ℝ) ^ 2) * Real.exp (stage1CancelRate N / 6)) / β := by
    dsimp only [B₁]
    field_simp [hNr_ne, ne_of_gt hβ_pos]
    ring
  exact le_trans hmono (by rwa [halg] at hwall_exp)

private theorem rgScaleLattice_even_lift_m53 (k : ℕ) {M M_half : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α) :
    (∀ α : Fin 4, rgScaleLattice k M α = 2 * rgScaleLattice k M_half α) ∧
    (∀ α : Fin 4, 2 ≤ rgScaleLattice k M_half α) := by
  induction k with
  | zero => exact ⟨heven, hM2⟩
  | succ k ih =>
      refine ⟨fun α => ?_, fun α => ?_⟩
      · change 2 * rgScaleLattice k M α = 2 * (2 * rgScaleLattice k M_half α)
        rw [ih.1 α]
      · change 2 ≤ 2 * rgScaleLattice k M_half α
        have := ih.2 α
        omega

private theorem coarseSpatialPlaquetteAverage_directTrace_fineUnitStep_le_m53
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (P : ι → Plaquette4D M) (hP_sp : ∀ c ∈ s, (P c).1.2.1 ≠ 0) :
    let Lk := rgScaleLattice k M
    let O : GaugeConfig N M → ℝ :=
      fun V => (∑ c ∈ s, (plaquetteHolonomy V (P c)).1.trace.re / (N : ℝ)) / (s.card : ℝ)
    wilsonExpectation N Lk β
        (fun U =>
          (O (pureRGDecimate k U) -
            O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤
      (192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := by
  intro Lk O
  rcases rgScaleLattice_even_lift_m53 k heven hM2 with ⟨heven_Lk, hM2_Lk⟩
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hpure_cont : Continuous (pureRGDecimate (N := N) (M := M) k) :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.1
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k |>.2.2.1
  let d : ι → GaugeConfig N Lk → ℝ := fun c U =>
    planarRectWilsonLoopRe (embedRGScaleSite k (P c).1.1) (P c).1.2.1 (P c).1.2.2
        (2 ^ k) (2 ^ k) U -
      planarRectWilsonLoopRe (embedRGScaleSite k (P c).1.1) (P c).1.2.1 (P c).1.2.2
        (2 ^ k) (2 ^ k) (timeShiftConfig (1 : ZMod (Lk 0)) U)
  have hd_cont : ∀ c : ι, Continuous (d c) := fun c =>
    (continuous_planarRectWilsonLoopRe _ _ _ _ _).sub
      ((continuous_planarRectWilsonLoopRe _ _ _ _ _).comp (continuous_timeShiftConfig _))
  have hO_cont : Continuous O :=
    (continuous_finsetSum s fun c _ =>
      (Complex.continuous_re.comp
        (continuous_plaquetteHolonomy (P c)).subtype_val.matrix_trace).div_const _).div_const _
  have hpt : ∀ U : GaugeConfig N Lk,
      (O (pureRGDecimate k U) -
          O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2 ≤
        (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2 := by
    intro U
    have hdiff :
        O (pureRGDecimate k U) -
            O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U)) =
          (∑ c ∈ s, d c U) / (s.card : ℝ) := by
      dsimp only [O, d]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hplaq_pull (P c) U, hplaq_pull (P c) (timeShiftConfig (1 : ZMod (Lk 0)) U)]
    rw [hdiff, div_pow]
    have hcs := sq_sum_finset_le_card_mul_sum_sq_m53 s (fun c => d c U)
    have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (s.card : ℝ))
    calc (∑ c ∈ s, d c U) ^ 2 / (s.card : ℝ) ^ 2
        ≤ ((s.card : ℝ) * ∑ c ∈ s, (d c U) ^ 2) / (s.card : ℝ) ^ 2 := hdiv
      _ = (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2 := by
          field_simp [hcard_ne]
  have hlhs_cont :
      Continuous (fun U : GaugeConfig N Lk =>
        (O (pureRGDecimate k U) -
          O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) :=
    ((hO_cont.comp hpure_cont).sub
      ((hO_cont.comp hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hrhs_cont :
      Continuous (fun U : GaugeConfig N Lk => (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2) :=
    continuous_const.mul (continuous_finsetSum s fun c _ => (hd_cont c).pow 2)
  have hmono := wilsonExpectation_mono_cont_m53 β hlhs_cont hrhs_cont hpt
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_sum_finset_m53 β s (fun c U => (d c U) ^ 2)
      (fun c _ => (hd_cont c).pow 2)] at hmono
  have hdyad_alg :
      (96 * (((2 ^ k : ℕ) : ℝ) ^ 2 + ((2 ^ k : ℕ) : ℝ) ^ 2) *
          Real.exp (stage1CancelRate N / 6)) / β =
        (192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := by
    have hpow : (((2 ^ k : ℕ) : ℝ) ^ 2) = (4 : ℝ) ^ k := by
      push_cast
      calc ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ = (4 : ℝ) ^ k := by norm_num
    rw [hpow]
    ring
  have hterm_le : ∀ c ∈ s,
      wilsonExpectation N Lk β (fun U => (d c U) ^ 2) ≤
        (192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := by
    intro c hc
    have hμ0 : (P c).1.2.1 ≠ 0 := hP_sp c hc
    have hν0 : (P c).1.2.2 ≠ 0 := by
      have hlt : (P c).1.2.1 < (P c).1.2.2 := (P c).2
      intro h0
      rw [h0] at hlt
      exact absurd hlt (Fin.not_lt_zero _)
    have h1 := planarRectWilsonLoopRe_directTrace_unitTimeShift_diff_sq_le_m53
      hN heven_Lk hM2_Lk hβ hlogLs (embedRGScaleSite k (P c).1.1) hμ0 hν0 (2 ^ k) (2 ^ k)
    rwa [hdyad_alg] at h1
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  calc wilsonExpectation N Lk β
          (fun U =>
            (O (pureRGDecimate k U) -
              O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2)
      ≤ (1 / (s.card : ℝ)) *
          ((s.card : ℝ) * ((192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β)) :=
        le_trans hmono (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β := by
        field_simp [hcard_ne]

private theorem canonical_directTrace_fineUnitStep_le_m53
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (y : Site4D M) :
    let Lk := rgScaleLattice k M
    let B4 : ℝ := (192 * ((4 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β
    wilsonExpectation N Lk β
      (fun U =>
        (zeroSliceSpatialPlaquette y (pureRGDecimate k U) -
          zeroSliceSpatialPlaquette y
            (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B4 ∧
    wilsonExpectation N Lk β
      (fun U =>
        (zeroSliceCubicScalarPlaquette y (pureRGDecimate k U) -
          zeroSliceCubicScalarPlaquette y
            (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B4 ∧
    wilsonExpectation N Lk β
      (fun U =>
        (zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) -
          zeroSliceOctahedralScalarPlaquette y
            (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B4 := by
  classical
  intro Lk B4
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := coarseSpatialPlaquetteAverage_directTrace_fineUnitStep_le_m53
      hN k heven hM2 hβ hlogLs ({()} : Finset Unit) (Finset.singleton_nonempty ())
      (fun _ => zeroSlicePlaquette12 y) (fun _ _ => show (1 : Fin 4) ≠ 0 by decide)
    have hfn :
        (fun V : GaugeConfig N M =>
          (∑ _c ∈ ({()} : Finset Unit),
            (plaquetteHolonomy V (zeroSlicePlaquette12 y)).1.trace.re / (N : ℝ)) /
          (({()} : Finset Unit).card : ℝ)) =
        zeroSliceSpatialPlaquette y := by
      funext V
      unfold zeroSliceSpatialPlaquette
      simp
    rwa [hfn] at h1
  · let S_cub : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } := Finset.univ
    have hcard_cub : (S_cub.card : ℝ) = 3 := by
      have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
      dsimp only [S_cub]; rw [Finset.card_univ, hc]; norm_num
    have hne_cub : S_cub.Nonempty := Finset.card_pos.mp (by
      have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
      dsimp only [S_cub]; rw [Finset.card_univ, hc]; decide)
    have h2 := coarseSpatialPlaquetteAverage_directTrace_fineUnitStep_le_m53
      hN k heven hM2 hβ hlogLs S_cub hne_cub
      (fun q => zeroSliceSpatialPlanePlaquette y q)
      (fun q _ => Fin.succ_ne_zero q.1.1)
    have hfn :
        (fun V : GaugeConfig N M =>
          (∑ q ∈ S_cub,
            (plaquetteHolonomy V (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) /
          (S_cub.card : ℝ)) =
        zeroSliceCubicScalarPlaquette y := by
      funext V
      unfold zeroSliceCubicScalarPlaquette
      dsimp only [S_cub]
      rw [hcard_cub, ← Finset.sum_div]
      field_simp [hNr_ne]
    rwa [hfn] at h2
  · let S_oct : Finset CloverIdx := Finset.univ
    have hcard_oct : (S_oct.card : ℝ) = 12 := by
      dsimp only [S_oct]; rw [Finset.card_univ, card_cloverIdx]; norm_num
    have hne_oct : S_oct.Nonempty := Finset.card_pos.mp (by
      dsimp only [S_oct]; rw [Finset.card_univ, card_cloverIdx]; decide)
    have h3 := coarseSpatialPlaquetteAverage_directTrace_fineUnitStep_le_m53
      hN k heven hM2 hβ hlogLs S_oct hne_oct
      (fun c => zeroSliceCloverPlaquette y c)
      (fun c _ => Fin.succ_ne_zero c.1.1.1)
    have hfn :
        (fun V : GaugeConfig N M =>
          (∑ c ∈ S_oct,
            (plaquetteHolonomy V (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) /
          (S_oct.card : ℝ)) =
        zeroSliceOctahedralScalarPlaquette y := by
      funext V
      unfold zeroSliceOctahedralScalarPlaquette
      dsimp only [S_oct]
      rw [hcard_oct, ← Finset.sum_div]
      field_simp [hNr_ne]
    rwa [hfn] at h3

private theorem sliceZeroMomentumOctahedralClover_zero_eq_sum_m53
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) V =
      (1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) *
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z) V := by
  unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
  simp only [timeShiftConfig_zero]

private theorem continuous_sliceZeroMomentumOctahedralClover_zero_m53
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Continuous (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))) :=
  (continuous_const.mul
    (continuous_finsetSum Finset.univ fun z _ =>
      continuous_zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z))).congr
    fun V => (sliceZeroMomentumOctahedralClover_zero_eq_sum_m53 V).symm

private theorem pow_four_mul_pow_four_add_eq_m53 (m r : ℕ) :
    ((4 : ℝ) ^ r) * ((4 : ℝ) ^ (m + r)) = ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r) := by
  rw [pow_add (4 : ℝ) m r]
  calc ((4 : ℝ) ^ r) * (((4 : ℝ) ^ m) * ((4 : ℝ) ^ r))
      = ((4 : ℝ) ^ m) * (((4 : ℝ) ^ r) * ((4 : ℝ) ^ r)) := by ring
    _ = ((4 : ℝ) ^ m) * ((4 * 4 : ℝ) ^ r) := by rw [← mul_pow]
    _ = ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r) := by norm_num

private theorem intermediateScale_directTrace_and_min_dirichlet_le_m53
    {N : ℕ} (hN : 2 ≤ N) (m r : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ1 : 1 ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (m + r) M i.succ : ℕ) : ℝ)) :
    let M_m := rgScaleLattice m M
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    let B_quad : ℝ :=
      (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
    let B_tr : ℝ :=
      (192 * ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r) * Real.exp (stage1CancelRate N / 6)) / β
    let B_env : ℝ := min B_quad B_tr
    (∀ y : Site4D M,
      coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤ B_env ∧
      coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
        B_env ∧
      coarseUnitStepDirichletEnergy w_r
        (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_env) ∧
    coarseUnitStepDirichletEnergy w_r
      (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘ pureRGDecimate m) ≤
      V3_c * B_env := by
  classical
  intro M_m w_r V3_c B_quad B_tr B_env
  let L_k := rgScaleLattice (m + r) M
  let B4 : ℝ := (192 * ((4 : ℝ) ^ (m + r)) * Real.exp (stage1CancelRate N / 6)) / β
  have hB_eq : ((4 : ℝ) ^ r) * B4 = B_tr := by
    dsimp only [B4, B_tr]
    have hp := pow_four_mul_pow_four_add_eq_m53 m r
    calc ((4 : ℝ) ^ r) * ((192 * ((4 : ℝ) ^ (m + r)) * Real.exp (stage1CancelRate N / 6)) / β)
        = (192 * (((4 : ℝ) ^ r) * ((4 : ℝ) ^ (m + r))) *
            Real.exp (stage1CancelRate N / 6)) / β := by ring
      _ = (192 * (((4 : ℝ) ^ m) * ((16 : ℝ) ^ r)) *
            Real.exp (stage1CancelRate N / 6)) / β := by rw [hp]
      _ = (192 * ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r) *
            Real.exp (stage1CancelRate N / 6)) / β := by ring
  have hm52_quad :=
    (constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich (N := N)).2.1.1
      hN m r heven hM2 hβ1 hlog
  have htele : ∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m) ≤
        ((4 : ℝ) ^ r) *
          wilsonExpectation N L_k β
            (fun U =>
              (O (pureRGDecimate (m + r) U) -
                O (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2) :=
    fun hO =>
      ((constructiveIntermediateScale_dirichletSmoothness_and_subHorizon_sandwich
        (N := N)).1.2 m r (M := M) β hO).2
  have h4_nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
  have hlocal :
      ∀ y : Site4D M,
        coarseUnitStepDirichletEnergy w_r (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤
          B_env ∧
        coarseUnitStepDirichletEnergy w_r (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤
          B_env ∧
        coarseUnitStepDirichletEnergy w_r
          (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_env := by
    intro y
    rcases canonical_directTrace_fineUnitStep_le_m53 hN (m + r) heven hM2 hβ1 hlog y with
      ⟨hsp1, hcub1, hoct1⟩
    rcases hm52_quad.1 y with ⟨hq_sp, hq_cub, hq_oct⟩
    refine ⟨le_min hq_sp ?_, le_min hq_cub ?_, le_min hq_oct ?_⟩
    · exact (htele (continuous_zeroSliceSpatialPlaquette (N := N) y)).trans
        ((mul_le_mul_of_nonneg_left hsp1 h4_nn).trans_eq hB_eq)
    · exact (htele (continuous_zeroSliceCubicScalarPlaquette (N := N) y)).trans
        ((mul_le_mul_of_nonneg_left hcub1 h4_nn).trans_eq hB_eq)
    · exact (htele (continuous_zeroSliceOctahedralScalarPlaquette (N := N) y)).trans
        ((mul_le_mul_of_nonneg_left hoct1 h4_nn).trans_eq hB_eq)
  refine ⟨hlocal, ?_⟩
  let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
  have hOzm_cont : Continuous O_zm :=
    continuous_sliceZeroMomentumOctahedralClover_zero_m53 (N := N) (M := M)
  have ht_zm := htele hOzm_cont
  have hM2_c : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven α; have := hM2 α; omega
  have hV3_pos : 0 < V3_c := by
    dsimp only [V3_c]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by have := hM2_c 1; omega)
      (by have := hM2_c 2; omega)) (by have := hM2_c 3; omega))
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hsq_sqrt : (Real.sqrt V3_c) ^ 2 = V3_c := Real.sq_sqrt (le_of_lt hV3_pos)
  let S3 := ZMod (M 1) × ZMod (M 2) × ZMod (M 3)
  have hcard_S3 : ((Finset.univ : Finset S3).card : ℝ) = V3_c := by
    dsimp only [S3, V3_c]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast; ring
  have hpure_cont :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (m + r) (M := M)).1.2.1
  let d_z : S3 → GaugeConfig N L_k → ℝ := fun z U =>
    (zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z)
        (pureRGDecimate (m + r) U) -
      zeroSliceOctahedralScalarPlaquette (N := N) (embedZeroSliceSite z)
        (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2
  have hdz_cont : ∀ z : S3, Continuous (d_z z) := fun z =>
    (((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp hpure_cont).sub
      (((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp
        hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hzm_diff_cont :
      Continuous (fun U : GaugeConfig N L_k =>
        (O_zm (pureRGDecimate (m + r) U) -
          O_zm (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2) :=
    ((hOzm_cont.comp hpure_cont).sub
      ((hOzm_cont.comp hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hsum_cont : Continuous (fun U : GaugeConfig N L_k => ∑ z ∈ (Finset.univ : Finset S3), d_z z U) :=
    continuous_finsetSum Finset.univ fun z _ => hdz_cont z
  have hpt_zm : ∀ U : GaugeConfig N L_k,
      (O_zm (pureRGDecimate (m + r) U) -
        O_zm (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2 ≤
      ∑ z ∈ (Finset.univ : Finset S3), d_z z U := by
    intro U
    dsimp only [O_zm]
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_m53,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_m53]
    have hpull_fac :
        ((1 / Real.sqrt V3_c) *
            ∑ z : S3, zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
              (pureRGDecimate (m + r) U) -
          (1 / Real.sqrt V3_c) *
            ∑ z : S3, zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
              (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U))) ^ 2 =
        (1 / V3_c) *
          (∑ z ∈ (Finset.univ : Finset S3),
            (zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
                (pureRGDecimate (m + r) U) -
              zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
                (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U)))) ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_pow, one_div, inv_pow, hsq_sqrt, ← one_div]
    rw [hpull_fac]
    have hcs := sq_sum_finset_le_card_mul_sum_sq_m53 (Finset.univ : Finset S3)
      (fun z =>
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z) (pureRGDecimate (m + r) U) -
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
            (pureRGDecimate (m + r) (timeShiftConfig (1 : ZMod (L_k 0)) U)))
    rw [hcard_S3] at hcs
    have hm1 := mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 1 / V3_c)
    have hcancel :
        (1 / V3_c) * (V3_c * ∑ z ∈ (Finset.univ : Finset S3), d_z z U) =
          ∑ z ∈ (Finset.univ : Finset S3), d_z z U := by
      dsimp only [d_z]
      field_simp [hV3_ne]
    exact hm1.trans_eq hcancel
  have hmono_zm := wilsonExpectation_mono_cont_m53 β hzm_diff_cont hsum_cont hpt_zm
  rw [wilsonExpectation_sum_finset_m53 β (Finset.univ : Finset S3) d_z (fun z _ => hdz_cont z)]
    at hmono_zm
  have hsum_le :
      (∑ z ∈ (Finset.univ : Finset S3), wilsonExpectation N L_k β (d_z z)) ≤
        ∑ _z ∈ (Finset.univ : Finset S3), B4 :=
    Finset.sum_le_sum fun z _ =>
      (canonical_directTrace_fineUnitStep_le_m53 hN (m + r) heven hM2 hβ1 hlog
        (embedZeroSliceSite z)).2.2
  rw [Finset.sum_const, nsmul_eq_mul, hcard_S3] at hsum_le
  have htr_zm :
      coarseUnitStepDirichletEnergy w_r (O_zm ∘ pureRGDecimate m) ≤ V3_c * B_tr :=
    ht_zm.trans
      ((mul_le_mul_of_nonneg_left (hmono_zm.trans hsum_le) h4_nn).trans_eq
        (by rw [← hB_eq]; ring))
  have hmin_mul : V3_c * B_env = min (V3_c * B_quad) (V3_c * B_tr) :=
    mul_min_of_nonneg B_quad B_tr (le_of_lt hV3_pos)
  rw [hmin_mul]
  exact le_min hm52_quad.2 htr_zm

/-! ### Universal Plaquette-Boundary Coordinate Toolkit & Multi-Spoke Casimir Families -/

private theorem wilsonCovariance_add_left_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {F₁ F₂ K : GaugeConfig N L → ℝ}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hK : Continuous K) :
    wilsonCovariance N L β (fun U => F₁ U + F₂ U) K =
      wilsonCovariance N L β F₁ K + wilsonCovariance N L β F₂ K := by
  unfold wilsonCovariance
  rw [wilsonExpectation_add β hF₁ hF₂]
  have hpt :
      (fun U : GaugeConfig N L =>
        (F₁ U + F₂ U - (wilsonExpectation N L β F₁ + wilsonExpectation N L β F₂)) *
          (K U - wilsonExpectation N L β K)) =
      fun U =>
        (F₁ U - wilsonExpectation N L β F₁) * (K U - wilsonExpectation N L β K) +
          (F₂ U - wilsonExpectation N L β F₂) * (K U - wilsonExpectation N L β K) := by
    funext U; ring
  rw [hpt]
  exact wilsonExpectation_add β
    ((hF₁.sub continuous_const).mul (hK.sub continuous_const))
    ((hF₂.sub continuous_const).mul (hK.sub continuous_const))

private theorem wilsonCovariance_const_mul_left_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (c : ℝ) (F K : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun U => c * F U) K =
      c * wilsonCovariance N L β F K := by
  unfold wilsonCovariance
  rw [wilsonExpectation_const_mul β c F]
  have hpt :
      (fun U : GaugeConfig N L =>
        (c * F U - c * wilsonExpectation N L β F) * (K U - wilsonExpectation N L β K)) =
      fun U => c * ((F U - wilsonExpectation N L β F) * (K U - wilsonExpectation N L β K)) := by
    funext U; ring
  rw [hpt, wilsonExpectation_const_mul]

private theorem wilsonCovariance_finset_sum_left_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N L → ℝ)
    (hFc : ∀ i ∈ s, Continuous (F i))
    {K : GaugeConfig N L → ℝ} (hK : Continuous K) :
    wilsonCovariance N L β (fun U => ∑ i ∈ s, F i U) K =
      ∑ i ∈ s, wilsonCovariance N L β (F i) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold wilsonCovariance wilsonExpectation
      simp
  | @insert a s ha ih =>
      have hpt : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hpt,
        wilsonCovariance_add_left_m53 β
          (hFc a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hFc i (Finset.mem_insert_of_mem hi))
          hK,
        ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha]

private theorem boundaryFinset_coord_facts_m53
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {p : Plaquette4D L} {e : Link4D L}
    (hp : e ∈ boundaryFinset p) :
    (∀ α : Fin 4, e.1 α = p.1.1 α ∨ e.1 α = p.1.1 α + 1) ∧
    e.1 e.2 = p.1.1 e.2 := by
  rcases Finset.mem_image.mp hp with ⟨idx, _, hidx⟩
  rcases p with ⟨⟨w, σ, τ⟩, hστ⟩
  dsimp only at hστ ⊢
  have hne : σ ≠ τ := ne_of_lt hστ
  fin_cases idx
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    exact ⟨fun _ => Or.inl rfl, rfl⟩
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    refine ⟨fun α => ?_, ?_⟩
    · by_cases hα : α = σ
      · subst hα; right; simp [shiftSite]
      · left; simp [shiftSite, Function.update_of_ne hα]
    · simp [shiftSite, Function.update_of_ne hne.symm]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    refine ⟨fun α => ?_, ?_⟩
    · by_cases hα : α = τ
      · subst hα; right; simp [shiftSite]
      · left; simp [shiftSite, Function.update_of_ne hα]
    · simp [shiftSite, Function.update_of_ne hne]
  · dsimp only [plaquetteBoundaryLinks] at hidx
    rw [← hidx]
    exact ⟨fun _ => Or.inl rfl, rfl⟩

private theorem sharedIncidentPlaquettes_comm_m53
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e₁ e₂ : Link4D L) :
    sharedIncidentPlaquettes e₁ e₂ = sharedIncidentPlaquettes e₂ e₁ := by
  ext p
  simp only [sharedIncidentPlaquettes, incidentPlaquettes, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact and_comm

private theorem sharedIncidentPlaquettes_empty_of_axis_gap_m53
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e₁ e₂ : Link4D L} (α : Fin 4)
    (h0 : e₁.1 α ≠ e₂.1 α)
    (h1 : e₁.1 α ≠ e₂.1 α + 1)
    (h2 : e₂.1 α ≠ e₁.1 α + 1) :
    sharedIncidentPlaquettes e₁ e₂ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
  rcases (boundaryFinset_coord_facts_m53 hp.1.2).1 α with hc1 | hc1 <;>
    rcases (boundaryFinset_coord_facts_m53 hp.2).1 α with hc2 | hc2
  · exact h0 (hc1.trans hc2.symm)
  · exact h2 (by rw [hc2, hc1])
  · exact h1 (by rw [hc1, hc2])
  · exact h0 (hc1.trans hc2.symm)

private theorem sharedIncidentPlaquettes_empty_of_same_dir_at_m53
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e₁ e₂ : Link4D L} {ρ : Fin 4}
    (hd₁ : e₁.2 = ρ) (hd₂ : e₂.2 = ρ) (hne : e₁.1 ρ ≠ e₂.1 ρ) :
    sharedIncidentPlaquettes e₁ e₂ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
  have hb1 := (boundaryFinset_coord_facts_m53 hp.1.2).2
  have hb2 := (boundaryFinset_coord_facts_m53 hp.2).2
  rcases e₁ with ⟨x₁, d₁⟩
  rcases e₂ with ⟨x₂, d₂⟩
  dsimp only at hd₁ hd₂ hb1 hb2 hne
  subst hd₁; subst hd₂
  exact hne (hb1.trans hb2.symm)

private theorem sharedIncidentPlaquettes_empty_of_collinear_m53
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e₁ e₂ : Link4D L} {ρ : Fin 4}
    (hne : e₁ ≠ e₂) (hd₁ : e₁.2 = ρ) (hd₂ : e₂.2 = ρ)
    (hperp : ∀ α : Fin 4, α ≠ ρ → e₁.1 α = e₂.1 α) :
    sharedIncidentPlaquettes e₁ e₂ = ∅ := by
  refine sharedIncidentPlaquettes_empty_of_same_dir_at_m53 hd₁ hd₂ fun heq => hne ?_
  apply Prod.ext _ (hd₁.trans hd₂.symm)
  ext α
  by_cases hα : α = ρ
  · subst hα; exact heq
  · exact hperp α hα

private theorem sharedIncidentPlaquettes_empty_of_diff_dir_at_m53
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {e₁ e₂ : Link4D L} {ρ : Fin 4}
    (hd₁ : e₁.2 = ρ)
    (h0 : e₂.1 ρ ≠ e₁.1 ρ)
    (h1 : e₂.1 ρ ≠ e₁.1 ρ + 1) :
    sharedIncidentPlaquettes e₁ e₂ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [sharedIncidentPlaquettes, Finset.mem_filter, incidentPlaquettes, Finset.mem_filter] at hp
  have hb1 := (boundaryFinset_coord_facts_m53 hp.1.2).2
  rcases e₁ with ⟨x₁, d₁⟩
  dsimp only at hd₁ hb1 h0 h1
  subst hd₁
  rcases (boundaryFinset_coord_facts_m53 hp.2).1 d₁ with hc2 | hc2
  · exact h0 (hc2.trans hb1.symm)
  · exact h1 (by rw [hc2, hb1])

private theorem shiftSiteN_coord_self_m53 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) (μ : Fin 4) (s : ℕ) :
    shiftSiteN z μ s μ = z μ + ((s : ℕ) : ZMod (L μ)) := by
  induction s with
  | zero => simp [shiftSiteN]
  | succ s ih =>
      simp only [shiftSiteN, shiftSite, Function.update_self]
      rw [ih, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem shiftSiteN_coord_other_m53 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ α : Fin 4) (hα : α ≠ μ) (s : ℕ) :
    shiftSiteN z μ s α = z α := by
  induction s with
  | zero => rfl
  | succ s ih =>
      simp only [shiftSiteN, shiftSite, Function.update_of_ne hα]
      exact ih

private theorem rgScaleLattice_apply_pow_m53 (k : ℕ) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)]
    (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α :=
  (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := 1) k (M := M)).1.1 α

private theorem embedEvenSite_val_m53 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedEvenSite z α).val = 2 * (z α).val := by
  have hz : (z α).val < M α := (z α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem embedRGScaleSite_val_m53 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedRGScaleSite k z α).val = 2 ^ k * (z α).val := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, embedRGScaleSite]
      simp
  | succ k ih =>
      exact (embedEvenSite_val_m53 (embedRGScaleSite k z) α).trans
        (by rw [ih, pow_succ']; ring)

private theorem shiftSiteN_embedRGScaleSite_2pow_m53
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D M) (μ : Fin 4) :
    shiftSiteN (embedRGScaleSite k x) μ (2 ^ k) =
      embedRGScaleSite k (shiftSite x μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    rw [shiftSiteN_coord_self_m53]
    have hLμ : rgScaleLattice k M α = 2 ^ k * M α := rgScaleLattice_apply_pow_m53 k M α
    have hx_lt : (x α).val < M α := (x α).val_lt
    have hbase :
        embedRGScaleSite k x α =
          ((2 ^ k * (x α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m53 k x α, ZMod.natCast_zmod_val]
    have hrhs :
        embedRGScaleSite k (shiftSite x α) α =
          ((2 ^ k * (shiftSite x α α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m53 k (shiftSite x α) α, ZMod.natCast_zmod_val]
    rw [hbase, hrhs, ← Nat.cast_add]
    have hsh : shiftSite x α α = x α + 1 := by simp [shiftSite]
    rw [hsh]
    by_cases hwrap : (x α).val + 1 < M α
    · have hv : (x α + 1).val = (x α).val + 1 := by
        have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hwrap]
      rw [hv]
      have hmul : 2 ^ k * (x α).val + 2 ^ k = 2 ^ k * ((x α).val + 1) := by ring
      rw [hmul]
    · have hEqM : (x α).val + 1 = M α := by omega
      have hx1_zero : x α + 1 = 0 := by
        have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, hEqM, ZMod.natCast_self]
      rw [hx1_zero, ZMod.val_zero, mul_zero, Nat.cast_zero]
      have htot : 2 ^ k * (x α).val + 2 ^ k = rgScaleLattice k M α :=
        calc 2 ^ k * (x α).val + 2 ^ k
            = 2 ^ k * ((x α).val + 1) := by ring
          _ = 2 ^ k * M α := by rw [hEqM]
          _ = rgScaleLattice k M α := hLμ.symm
      rw [htot, ZMod.natCast_self]
  · rw [shiftSiteN_coord_other_m53 _ μ α hα]
    have hsh_other : shiftSite x μ α = x α := by simp [shiftSite, Function.update_of_ne hα]
    apply ZMod.val_injective
    rw [embedRGScaleSite_val_m53, embedRGScaleSite_val_m53, hsh_other]

private theorem lineHolonomy_update_of_ne_m53
    {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (σ : Fin 4) (m : ℕ) (e : Link4D L)
    (hne : ∀ j < m, (shiftSiteN z σ j, σ) ≠ e)
    (U : GaugeConfig N L) (V : SUN N) :
    lineHolonomy z σ m (Function.update U e V) = lineHolonomy z σ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [lineHolonomy]
      rw [ih (fun j hj => hne j (Nat.lt_succ_of_lt hj)),
        Function.update_of_ne (hne m (Nat.lt_succ_self m))]

private theorem planarRectWilsonLoopRe_update_of_dir_ne_m53
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R S : ℕ) (e : Link4D L)
    (hμ : e.2 ≠ μ) (hν : e.2 ≠ ν)
    (U : GaugeConfig N L) (V : SUN N) :
    planarRectWilsonLoopRe x₀ μ ν R S (Function.update U e V) =
      planarRectWilsonLoopRe x₀ μ ν R S U := by
  unfold planarRectWilsonLoopRe planarRectLoopHolonomy
  rw [lineHolonomy_update_of_ne_m53 _ μ R e (fun _ _ h => hμ (congrArg Prod.snd h).symm),
    lineHolonomy_update_of_ne_m53 _ ν S e (fun _ _ h => hν (congrArg Prod.snd h).symm),
    lineHolonomy_update_of_ne_m53 _ μ R e (fun _ _ h => hμ (congrArg Prod.snd h).symm),
    lineHolonomy_update_of_ne_m53 _ ν S e (fun _ _ h => hν (congrArg Prod.snd h).symm)]

private theorem shiftSite_update_sub_one_m53 {M : Fin 4 → ℕ}
    (z : Site4D M) (μ : Fin 4) :
    shiftSite (Function.update z μ (z μ - 1)) μ = z := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp [shiftSite]
  · simp [shiftSite, Function.update_of_ne hα]

private theorem embedRGScaleSite_update_sub_one_add_2pow_m53
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (μ : Fin 4) :
    embedRGScaleSite k (Function.update z μ (z μ - 1)) μ +
        ((2 ^ k : ℕ) : ZMod (rgScaleLattice k M μ)) =
      embedRGScaleSite k z μ := by
  have h1 := shiftSiteN_embedRGScaleSite_2pow_m53 k (Function.update z μ (z μ - 1)) μ
  rw [shiftSite_update_sub_one_m53] at h1
  have h2 := congrFun h1 μ
  rwa [shiftSiteN_coord_self_m53] at h2

private abbrev FourEdgeIdx_m53 (k : ℕ) : Type :=
  Fin 4 × Fin (2 ^ k - 2)

private def fourEdgeLink_m53 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (k : ℕ) (bt : FourEdgeIdx_m53 k) : Link4D L :=
  match bt.1 with
  | ⟨0, _⟩ => (shiftSiteN x₀ μ (bt.2.1 + 1), μ)
  | ⟨1, _⟩ => (shiftSiteN (shiftSiteN x₀ ν (2 ^ k)) μ (bt.2.1 + 1), μ)
  | ⟨2, _⟩ => (shiftSiteN (shiftSiteN x₀ μ (2 ^ k)) ν (bt.2.1 + 1), ν)
  | ⟨3, _⟩ => (shiftSiteN x₀ ν (bt.2.1 + 1), ν)

private theorem fourEdgeLink_coords_and_casimir_m53
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν)
    {k : ℕ} (hk2 : 2 ≤ k)
    (hLμ : 2 ^ k + 1 < L μ) (hLν : 2 ^ k + 1 < L ν) :
    (∀ bt : FourEdgeIdx_m53 k,
      ((fourEdgeLink_m53 x₀ μ ν k bt).2 = μ ∨ (fourEdgeLink_m53 x₀ μ ν k bt).2 = ν) ∧
      (∀ α : Fin 4, α ≠ μ → α ≠ ν → (fourEdgeLink_m53 x₀ μ ν k bt).1 α = x₀ α) ∧
      HasSingleLinkCasimirEigen hN1 (fourEdgeLink_m53 x₀ μ ν k bt)
        (-(((N : ℝ) ^ 2 - 1) / (N : ℝ)))
        (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k))) ∧
    Function.Injective (fourEdgeLink_m53 x₀ μ ν k) ∧
    (∀ a b : FourEdgeIdx_m53 k, a ≠ b →
      sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k a) (fourEdgeLink_m53 x₀ μ ν k b) = ∅) := by
  have hR4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hR1 : 1 ≤ 2 ^ k := by omega
  have hRLμ : 2 ^ k < L μ := by omega
  have hRLν : 2 ^ k < L ν := by omega
  have heig4 := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.1
    hN1 x₀ hμν hR1 hRLμ hR1 hRLν
  have hbt_props : ∀ bt : FourEdgeIdx_m53 k,
      ((fourEdgeLink_m53 x₀ μ ν k bt).2 = μ ∨ (fourEdgeLink_m53 x₀ μ ν k bt).2 = ν) ∧
      (∀ α : Fin 4, α ≠ μ → α ≠ ν → (fourEdgeLink_m53 x₀ μ ν k bt).1 α = x₀ α) ∧
      HasSingleLinkCasimirEigen hN1 (fourEdgeLink_m53 x₀ μ ν k bt)
        (-(((N : ℝ) ^ 2 - 1) / (N : ℝ)))
        (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k)) := by
    intro ⟨b, s⟩
    have hs_lt : s.1 + 1 < 2 ^ k := by have := s.2; omega
    fin_cases b <;> dsimp only [fourEdgeLink_m53]
    · refine ⟨Or.inl rfl, fun α hαμ _ => shiftSiteN_coord_other_m53 x₀ μ α hαμ _,
        (heig4.1 hs_lt).1⟩
    · refine ⟨Or.inl rfl, fun α hαμ hαν => ?_, (heig4.1 hs_lt).2⟩
      rw [shiftSiteN_coord_other_m53 _ μ α hαμ, shiftSiteN_coord_other_m53 _ ν α hαν]
    · refine ⟨Or.inr rfl, fun α hαμ hαν => ?_, (heig4.2 hs_lt).1⟩
      rw [shiftSiteN_coord_other_m53 _ ν α hαν, shiftSiteN_coord_other_m53 _ μ α hαμ]
    · refine ⟨Or.inr rfl, fun α _ hαν => shiftSiteN_coord_other_m53 x₀ ν α hαν _,
        (heig4.2 hs_lt).2⟩
  have hcoord_μν : ∀ (b : Fin 4) (s : Fin (2 ^ k - 2)),
      (b = 0 →
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).2 = μ ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 μ = x₀ μ + ((s.1 + 1 : ℕ) : ZMod (L μ)) ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 ν = x₀ ν) ∧
      (b = 1 →
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).2 = μ ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 μ = x₀ μ + ((s.1 + 1 : ℕ) : ZMod (L μ)) ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 ν = x₀ ν + ((2 ^ k : ℕ) : ZMod (L ν))) ∧
      (b = 2 →
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).2 = ν ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 μ = x₀ μ + ((2 ^ k : ℕ) : ZMod (L μ)) ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 ν = x₀ ν + ((s.1 + 1 : ℕ) : ZMod (L ν))) ∧
      (b = 3 →
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).2 = ν ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 μ = x₀ μ ∧
        (fourEdgeLink_m53 x₀ μ ν k (b, s)).1 ν = x₀ ν + ((s.1 + 1 : ℕ) : ZMod (L ν))) := by
    intro b s
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; dsimp only [fourEdgeLink_m53]
      exact ⟨rfl, shiftSiteN_coord_self_m53 _ _ _, shiftSiteN_coord_other_m53 _ μ ν hμν.symm _⟩
    · rintro rfl; dsimp only [fourEdgeLink_m53]
      refine ⟨rfl, ?_, ?_⟩
      · rw [shiftSiteN_coord_self_m53, shiftSiteN_coord_other_m53 _ ν μ hμν]
      · rw [shiftSiteN_coord_other_m53 _ μ ν hμν.symm, shiftSiteN_coord_self_m53]
    · rintro rfl; dsimp only [fourEdgeLink_m53]
      refine ⟨rfl, ?_, ?_⟩
      · rw [shiftSiteN_coord_other_m53 _ ν μ hμν, shiftSiteN_coord_self_m53]
      · rw [shiftSiteN_coord_self_m53, shiftSiteN_coord_other_m53 _ μ ν hμν.symm]
    · rintro rfl; dsimp only [fourEdgeLink_m53]
      exact ⟨rfl, shiftSiteN_coord_other_m53 _ ν μ hμν _, shiftSiteN_coord_self_m53 _ _ _⟩
  have hcast_ne_zero : ∀ {n m : ℕ} [NeZero n], 1 ≤ m → m < n → ((m : ℕ) : ZMod n) ≠ 0 := by
    intro n m _ hm1 hmn heq
    have hv : ((m : ℕ) : ZMod n).val = 0 := by rw [heq, ZMod.val_zero]
    rw [ZMod.val_natCast_of_lt hmn] at hv
    omega
  have hcast_inj_lt : ∀ {n a b : ℕ} [NeZero n], a < n → b < n →
      ((a : ℕ) : ZMod n) = ((b : ℕ) : ZMod n) → a = b := by
    intro n a b _ ha hb heq
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  have hR_gap : ∀ {n : ℕ} [NeZero n], 2 ^ k + 1 < n → (z : ZMod n) →
      z ≠ z + ((2 ^ k : ℕ) : ZMod n) ∧
      z ≠ (z + ((2 ^ k : ℕ) : ZMod n)) + 1 ∧
      z + ((2 ^ k : ℕ) : ZMod n) ≠ z + 1 := by
    intro n _ hlt z
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 : ((2 ^ k : ℕ) : ZMod n) = 0 := by
        have h1 : z + ((2 ^ k : ℕ) : ZMod n) = z + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h1
      exact hcast_ne_zero hR1 (by omega) h0
    · intro h
      have h0 : ((2 ^ k + 1 : ℕ) : ZMod n) = 0 := by
        have h1 : z + ((2 ^ k + 1 : ℕ) : ZMod n) = z + 0 := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← h, add_zero]
        exact add_left_cancel h1
      exact hcast_ne_zero (by omega) hlt h0
    · intro h
      have h1 : ((2 ^ k : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        have h2 : z + ((2 ^ k : ℕ) : ZMod n) = z + ((1 : ℕ) : ZMod n) := by simpa using h
        exact add_left_cancel h2
      have heq := hcast_inj_lt (by omega) (by omega) h1
      omega
  have hinj : Function.Injective (fourEdgeLink_m53 x₀ μ ν k) := by
    intro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ heq
    have hd : (fourEdgeLink_m53 x₀ μ ν k (b₁, s₁)).2 = (fourEdgeLink_m53 x₀ μ ν k (b₂, s₂)).2 :=
      congrArg Prod.snd heq
    have hcμ : (fourEdgeLink_m53 x₀ μ ν k (b₁, s₁)).1 μ =
        (fourEdgeLink_m53 x₀ μ ν k (b₂, s₂)).1 μ := by rw [heq]
    have hcν : (fourEdgeLink_m53 x₀ μ ν k (b₁, s₁)).1 ν =
        (fourEdgeLink_m53 x₀ μ ν k (b₂, s₂)).1 ν := by rw [heq]
    have hs1_lt : s₁.1 + 1 < L μ ∧ s₁.1 + 1 < L ν := ⟨by have := s₁.2; omega, by have := s₁.2; omega⟩
    have hs2_lt : s₂.1 + 1 < L μ ∧ s₂.1 + 1 < L ν := ⟨by have := s₂.2; omega, by have := s₂.2; omega⟩
    fin_cases b₁ <;> fin_cases b₂ <;>
      change _ at hd hcμ hcν ⊢
    · rcases (hcoord_μν 0 s₁).1 rfl with ⟨_, h1, _⟩
      rcases (hcoord_μν 0 s₂).1 rfl with ⟨_, h2, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (0, s₁)).1 μ =
        (fourEdgeLink_m53 x₀ μ ν k (0, s₂)).1 μ at hcμ
      rw [h1, h2] at hcμ
      have hs := hcast_inj_lt hs1_lt.1 hs2_lt.1 (add_left_cancel hcμ)
      exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hs))
    · rcases (hcoord_μν 0 s₁).1 rfl with ⟨_, _, h1⟩
      rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨_, _, h2⟩
      change (fourEdgeLink_m53 x₀ μ ν k (0, s₁)).1 ν =
        (fourEdgeLink_m53 x₀ μ ν k (1, s₂)).1 ν at hcν
      rw [h1, h2] at hcν
      exact absurd hcν (hR_gap hLν (x₀ ν)).1
    · rcases (hcoord_μν 0 s₁).1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (0, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (2, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd hμν
    · rcases (hcoord_μν 0 s₁).1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (0, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (3, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd hμν
    · rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨_, _, h1⟩
      rcases (hcoord_μν 0 s₂).1 rfl with ⟨_, _, h2⟩
      change (fourEdgeLink_m53 x₀ μ ν k (1, s₁)).1 ν =
        (fourEdgeLink_m53 x₀ μ ν k (0, s₂)).1 ν at hcν
      rw [h1, h2] at hcν
      exact absurd hcν.symm (hR_gap hLν (x₀ ν)).1
    · rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨_, h1, _⟩
      rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨_, h2, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (1, s₁)).1 μ =
        (fourEdgeLink_m53 x₀ μ ν k (1, s₂)).1 μ at hcμ
      rw [h1, h2] at hcμ
      have hs := hcast_inj_lt hs1_lt.1 hs2_lt.1 (add_left_cancel hcμ)
      exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hs))
    · rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (1, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (2, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd hμν
    · rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (1, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (3, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd hμν
    · rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 0 s₂).1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (2, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (0, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd.symm hμν
    · rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (2, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (1, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd.symm hμν
    · rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨_, _, h1⟩
      rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨_, _, h2⟩
      change (fourEdgeLink_m53 x₀ μ ν k (2, s₁)).1 ν =
        (fourEdgeLink_m53 x₀ μ ν k (2, s₂)).1 ν at hcν
      rw [h1, h2] at hcν
      have hs := hcast_inj_lt hs1_lt.2 hs2_lt.2 (add_left_cancel hcν)
      exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hs))
    · rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨_, h1, _⟩
      rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨_, h2, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (2, s₁)).1 μ =
        (fourEdgeLink_m53 x₀ μ ν k (3, s₂)).1 μ at hcμ
      rw [h1, h2] at hcμ
      exact absurd hcμ.symm (hR_gap hLμ (x₀ μ)).1
    · rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 0 s₂).1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (3, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (0, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd.symm hμν
    · rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨hd1, _, _⟩
      rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨hd2, _, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (3, s₁)).2 =
        (fourEdgeLink_m53 x₀ μ ν k (1, s₂)).2 at hd
      rw [hd1, hd2] at hd; exact absurd hd.symm hμν
    · rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨_, h1, _⟩
      rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨_, h2, _⟩
      change (fourEdgeLink_m53 x₀ μ ν k (3, s₁)).1 μ =
        (fourEdgeLink_m53 x₀ μ ν k (2, s₂)).1 μ at hcμ
      rw [h1, h2] at hcμ
      exact absurd hcμ (hR_gap hLμ (x₀ μ)).1
    · rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨_, _, h1⟩
      rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨_, _, h2⟩
      change (fourEdgeLink_m53 x₀ μ ν k (3, s₁)).1 ν =
        (fourEdgeLink_m53 x₀ μ ν k (3, s₂)).1 ν at hcν
      rw [h1, h2] at hcν
      have hs := hcast_inj_lt hs1_lt.2 hs2_lt.2 (add_left_cancel hcν)
      exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel hs))
  refine ⟨hbt_props, hinj, ?_⟩
  intro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ hab
  have hs_ne_end : ∀ {n : ℕ} [NeZero n], 2 ^ k + 1 < n → (z : ZMod n) → (s : Fin (2 ^ k - 2)) →
      (z ≠ z + ((s.1 + 1 : ℕ) : ZMod n) ∧
        z ≠ (z + ((s.1 + 1 : ℕ) : ZMod n)) + 1) ∧
      (z + ((2 ^ k : ℕ) : ZMod n) ≠ z + ((s.1 + 1 : ℕ) : ZMod n) ∧
        z + ((2 ^ k : ℕ) : ZMod n) ≠ (z + ((s.1 + 1 : ℕ) : ZMod n)) + 1) := by
    intro n _ hlt z s
    have hs_b := s.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      have h0 : ((s.1 + 1 : ℕ) : ZMod n) = 0 := by
        have h1 : z + ((s.1 + 1 : ℕ) : ZMod n) = z + 0 := by rw [add_zero]; exact h.symm
        exact add_left_cancel h1
      exact hcast_ne_zero (by omega) (by omega) h0
    · intro h
      have h0 : ((s.1 + 2 : ℕ) : ZMod n) = 0 := by
        have h1 : z + ((s.1 + 2 : ℕ) : ZMod n) = z + 0 := by
          rw [show s.1 + 2 = (s.1 + 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
            ← add_assoc, ← h, add_zero]
        exact add_left_cancel h1
      exact hcast_ne_zero (by omega) (by omega) h0
    · intro h
      have he := hcast_inj_lt (by omega) (by omega) (add_left_cancel h)
      omega
    · intro h
      have h1 : z + ((2 ^ k : ℕ) : ZMod n) = z + ((s.1 + 2 : ℕ) : ZMod n) := by
        rwa [show s.1 + 2 = (s.1 + 1) + 1 by omega, Nat.cast_add, Nat.cast_one, ← add_assoc]
      have he := hcast_inj_lt (by omega) (by omega) (add_left_cancel h1)
      omega
  have hsame_s : ∀ {n : ℕ} [NeZero n], 2 ^ k + 1 < n → (z : ZMod n) →
      (t₁ t₂ : Fin (2 ^ k - 2)) → t₁ ≠ t₂ →
        z + ((t₁.1 + 1 : ℕ) : ZMod n) ≠ z + ((t₂.1 + 1 : ℕ) : ZMod n) := by
    intro n _ hlt z t₁ t₂ hne h
    have he := hcast_inj_lt (by have := t₁.2; omega) (by have := t₂.2; omega) (add_left_cancel h)
    exact hne (Fin.ext (by omega))
  fin_cases b₁ <;> fin_cases b₂
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (0, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (0, s₂)) = ∅
    have hts : s₁ ≠ s₂ := fun h => hab (Prod.ext rfl h)
    rcases (hcoord_μν 0 s₁).1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 0 s₂).1 rfl with ⟨hd2, hc2, _⟩
    exact sharedIncidentPlaquettes_empty_of_same_dir_at_m53 hd1 hd2
      (by rw [hc1, hc2]; exact hsame_s hLμ (x₀ μ) s₁ s₂ hts)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (0, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (1, s₂)) = ∅
    rcases (hcoord_μν 0 s₁).1 rfl with ⟨_, _, hv1⟩
    rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨_, _, hv2⟩
    rcases hR_gap hLν (x₀ ν) with ⟨g0, g1, g2⟩
    exact sharedIncidentPlaquettes_empty_of_axis_gap_m53 ν
      (by rw [hv1, hv2]; exact g0) (by rw [hv1, hv2]; exact g1) (by rw [hv1, hv2]; exact g2)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (0, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (2, s₂)) = ∅
    rcases (hcoord_μν 0 s₁).1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨_, hc2, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₁).2 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd1
      (by rw [hc1, hc2]; exact h0) (by rw [hc1, hc2]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (0, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (3, s₂)) = ∅
    rcases (hcoord_μν 0 s₁).1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨_, hc2, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₁).1 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd1
      (by rw [hc1, hc2]; exact h0) (by rw [hc1, hc2]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (1, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (0, s₂)) = ∅
    rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨_, _, hv1⟩
    rcases (hcoord_μν 0 s₂).1 rfl with ⟨_, _, hv2⟩
    rcases hR_gap hLν (x₀ ν) with ⟨g0, g1, g2⟩
    exact sharedIncidentPlaquettes_empty_of_axis_gap_m53 ν
      (by rw [hv1, hv2]; exact g0.symm) (by rw [hv1, hv2]; exact g2) (by rw [hv1, hv2]; exact g1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (1, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (1, s₂)) = ∅
    have hts : s₁ ≠ s₂ := fun h => hab (Prod.ext rfl h)
    rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨hd2, hc2, _⟩
    exact sharedIncidentPlaquettes_empty_of_same_dir_at_m53 hd1 hd2
      (by rw [hc1, hc2]; exact hsame_s hLμ (x₀ μ) s₁ s₂ hts)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (1, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (2, s₂)) = ∅
    rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨_, hc2, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₁).2 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd1
      (by rw [hc1, hc2]; exact h0) (by rw [hc1, hc2]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (1, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (3, s₂)) = ∅
    rcases (hcoord_μν 1 s₁).2.1 rfl with ⟨hd1, hc1, _⟩
    rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨_, hc2, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₁).1 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd1
      (by rw [hc1, hc2]; exact h0) (by rw [hc1, hc2]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (2, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (0, s₂)) = ∅
    rw [sharedIncidentPlaquettes_comm_m53]
    rcases (hcoord_μν 0 s₂).1 rfl with ⟨hd2, hc2, _⟩
    rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨_, hc1, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₂).2 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd2
      (by rw [hc2, hc1]; exact h0) (by rw [hc2, hc1]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (2, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (1, s₂)) = ∅
    rw [sharedIncidentPlaquettes_comm_m53]
    rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨hd2, hc2, _⟩
    rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨_, hc1, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₂).2 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd2
      (by rw [hc2, hc1]; exact h0) (by rw [hc2, hc1]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (2, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (2, s₂)) = ∅
    have hts : s₁ ≠ s₂ := fun h => hab (Prod.ext rfl h)
    rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨hd1, _, hc1⟩
    rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨hd2, _, hc2⟩
    exact sharedIncidentPlaquettes_empty_of_same_dir_at_m53 hd1 hd2
      (by rw [hc1, hc2]; exact hsame_s hLν (x₀ ν) s₁ s₂ hts)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (2, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (3, s₂)) = ∅
    rcases (hcoord_μν 2 s₁).2.2.1 rfl with ⟨_, hv1, _⟩
    rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨_, hv2, _⟩
    rcases hR_gap hLμ (x₀ μ) with ⟨g0, g1, g2⟩
    exact sharedIncidentPlaquettes_empty_of_axis_gap_m53 μ
      (by rw [hv1, hv2]; exact g0.symm) (by rw [hv1, hv2]; exact g2) (by rw [hv1, hv2]; exact g1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (3, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (0, s₂)) = ∅
    rw [sharedIncidentPlaquettes_comm_m53]
    rcases (hcoord_μν 0 s₂).1 rfl with ⟨hd2, hc2, _⟩
    rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨_, hc1, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₂).1 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd2
      (by rw [hc2, hc1]; exact h0) (by rw [hc2, hc1]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (3, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (1, s₂)) = ∅
    rw [sharedIncidentPlaquettes_comm_m53]
    rcases (hcoord_μν 1 s₂).2.1 rfl with ⟨hd2, hc2, _⟩
    rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨_, hc1, _⟩
    rcases (hs_ne_end hLμ (x₀ μ) s₂).1 with ⟨h0, h1⟩
    exact sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 hd2
      (by rw [hc2, hc1]; exact h0) (by rw [hc2, hc1]; exact h1)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (3, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (2, s₂)) = ∅
    rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨_, hv1, _⟩
    rcases (hcoord_μν 2 s₂).2.2.1 rfl with ⟨_, hv2, _⟩
    rcases hR_gap hLμ (x₀ μ) with ⟨g0, g1, g2⟩
    exact sharedIncidentPlaquettes_empty_of_axis_gap_m53 μ
      (by rw [hv1, hv2]; exact g0) (by rw [hv1, hv2]; exact g1) (by rw [hv1, hv2]; exact g2)
  · change sharedIncidentPlaquettes (fourEdgeLink_m53 x₀ μ ν k (3, s₁))
      (fourEdgeLink_m53 x₀ μ ν k (3, s₂)) = ∅
    have hts : s₁ ≠ s₂ := fun h => hab (Prod.ext rfl h)
    rcases (hcoord_μν 3 s₁).2.2.2 rfl with ⟨hd1, _, hc1⟩
    rcases (hcoord_μν 3 s₂).2.2.2 rfl with ⟨hd2, _, hc2⟩
    exact sharedIncidentPlaquettes_empty_of_same_dir_at_m53 hd1 hd2
      (by rw [hc1, hc2]; exact hsame_s hLν (x₀ ν) s₁ s₂ hts)

private abbrev SixSpokeIdx_m53 (k : ℕ) : Type :=
  Fin 3 × Bool × Fin (2 ^ k - 1)

private abbrev ThreeSpokeIdx_m53 (k : ℕ) : Type :=
  Fin 3 × Fin (2 ^ k - 1)

private def sixSpokeLink_m53 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (t : ℕ) (idx : SixSpokeIdx_m53 k) : Link4D (rgScaleLattice k M) :=
  let y₀ : Site4D M := Function.update y 0 0
  let ρ : Fin 4 := idx.1.succ
  if idx.2.1 then
    (shiftSiteN
      (shiftSiteN (embedRGScaleSite k (Function.update y₀ ρ (y₀ ρ - 1))) 0 t)
      ρ idx.2.2.1, ρ)
  else
    (shiftSiteN (shiftSiteN (embedRGScaleSite k y₀) 0 t) ρ (idx.2.2.1 + 1), ρ)

private def threeSpokeLink_m53 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (t : ℕ) (idx : ThreeSpokeIdx_m53 k) : Link4D (rgScaleLattice k M) :=
  sixSpokeLink_m53 k y t (idx.1, false, idx.2)

private def sixSpokeShiftNat_m53 (k : ℕ) (idx : SixSpokeIdx_m53 k) : ℕ :=
  if idx.2.1 then idx.2.2.1 else 2 ^ k + idx.2.2.1 + 1

private theorem sixSpokeLink_coords_and_disjoint_m53
    {k : ℕ} (hk1 : 1 ≤ k) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hMs3 : ∀ i : Fin 3, 3 ≤ M i.succ)
    (y : Site4D M) (t : ℕ) :
    let Lk := rgScaleLattice k M
    let y₀ : Site4D M := Function.update y 0 0
    let x₀ : Site4D Lk := shiftSiteN (embedRGScaleSite k y₀) 0 t
    (∀ idx : SixSpokeIdx_m53 k,
      (sixSpokeLink_m53 k y t idx).2 = idx.1.succ ∧
      (∀ α : Fin 4, α ≠ idx.1.succ → (sixSpokeLink_m53 k y t idx).1 α = x₀ α) ∧
      ((sixSpokeLink_m53 k y t idx).1 idx.1.succ - x₀ idx.1.succ) +
          ((2 ^ k : ℕ) : ZMod (Lk idx.1.succ)) =
        ((sixSpokeShiftNat_m53 k idx : ℕ) : ZMod (Lk idx.1.succ)) ∧
      sixSpokeShiftNat_m53 k idx < 2 * 2 ^ k ∧
      sixSpokeShiftNat_m53 k idx ≠ 2 ^ k ∧
      sixSpokeShiftNat_m53 k idx + 1 ≠ 2 ^ k) ∧
    Function.Injective (sixSpokeLink_m53 k y t) ∧
    (∀ a b : SixSpokeIdx_m53 k, a ≠ b →
      sharedIncidentPlaquettes (sixSpokeLink_m53 k y t a) (sixSpokeLink_m53 k y t b) = ∅) := by
  intro Lk y₀ x₀
  have hR2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have hLk_gt : ∀ i : Fin 3, 2 * 2 ^ k < Lk i.succ := by
    intro i
    dsimp only [Lk]
    rw [rgScaleLattice_apply_pow_m53 k M i.succ]
    have hm := hMs3 i
    calc 2 * 2 ^ k = 2 ^ k * 2 := by ring
      _ < 2 ^ k * M i.succ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hprops : ∀ idx : SixSpokeIdx_m53 k,
      (sixSpokeLink_m53 k y t idx).2 = idx.1.succ ∧
      (∀ α : Fin 4, α ≠ idx.1.succ → (sixSpokeLink_m53 k y t idx).1 α = x₀ α) ∧
      ((sixSpokeLink_m53 k y t idx).1 idx.1.succ - x₀ idx.1.succ) +
          ((2 ^ k : ℕ) : ZMod (Lk idx.1.succ)) =
        ((sixSpokeShiftNat_m53 k idx : ℕ) : ZMod (Lk idx.1.succ)) ∧
      sixSpokeShiftNat_m53 k idx < 2 * 2 ^ k ∧
      sixSpokeShiftNat_m53 k idx ≠ 2 ^ k ∧
      sixSpokeShiftNat_m53 k idx + 1 ≠ 2 ^ k := by
    intro ⟨i, b, s⟩
    have hρ0 : i.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero i
    have hs_lt : s.1 < 2 ^ k - 1 := s.2
    have hx₀_ρ : x₀ i.succ = embedRGScaleSite k y₀ i.succ :=
      shiftSiteN_coord_other_m53 _ 0 i.succ hρ0 t
    cases b
    · -- `b = false` (`+e_ρ` spoke):
      change (shiftSiteN x₀ i.succ (s.1 + 1), i.succ).2 = i.succ ∧
        (∀ α : Fin 4, α ≠ i.succ → (shiftSiteN x₀ i.succ (s.1 + 1), i.succ).1 α = x₀ α) ∧
        ((shiftSiteN x₀ i.succ (s.1 + 1), i.succ).1 i.succ - x₀ i.succ) +
            ((2 ^ k : ℕ) : ZMod (Lk i.succ)) =
          ((2 ^ k + s.1 + 1 : ℕ) : ZMod (Lk i.succ)) ∧
        2 ^ k + s.1 + 1 < 2 * 2 ^ k ∧
        2 ^ k + s.1 + 1 ≠ 2 ^ k ∧
        (2 ^ k + s.1 + 1) + 1 ≠ 2 ^ k
      refine ⟨rfl, fun α hα => shiftSiteN_coord_other_m53 x₀ i.succ α hα _, ?_, ?_, ?_, ?_⟩
      · dsimp only
        rw [shiftSiteN_coord_self_m53]
        push_cast
        ring
      · omega
      · omega
      · omega
    · -- `b = true` (`-e_ρ` spoke):
      change (shiftSiteN
          (shiftSiteN (embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1))) 0 t)
          i.succ s.1, i.succ).2 = i.succ ∧
        (∀ α : Fin 4, α ≠ i.succ →
          (shiftSiteN
            (shiftSiteN (embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1))) 0 t)
            i.succ s.1, i.succ).1 α = x₀ α) ∧
        ((shiftSiteN
            (shiftSiteN (embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1))) 0 t)
            i.succ s.1, i.succ).1 i.succ - x₀ i.succ) +
            ((2 ^ k : ℕ) : ZMod (Lk i.succ)) =
          ((s.1 : ℕ) : ZMod (Lk i.succ)) ∧
        s.1 < 2 * 2 ^ k ∧
        s.1 ≠ 2 ^ k ∧
        s.1 + 1 ≠ 2 ^ k
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro α hα
        dsimp only
        rw [shiftSiteN_coord_other_m53 _ i.succ α hα]
        by_cases hα0 : α = 0
        · subst hα0
          rw [shiftSiteN_coord_self_m53]
          dsimp only [x₀]
          rw [shiftSiteN_coord_self_m53]
          have hu0 : Function.update y₀ i.succ (y₀ i.succ - 1) 0 = y₀ 0 :=
            Function.update_of_ne hρ0.symm _ _
          have he0 :
              embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1)) 0 =
                embedRGScaleSite k y₀ 0 := by
            apply ZMod.val_injective
            rw [embedRGScaleSite_val_m53, embedRGScaleSite_val_m53, hu0]
          rw [he0]
        · rw [shiftSiteN_coord_other_m53 _ 0 α hα0]
          dsimp only [x₀]
          rw [shiftSiteN_coord_other_m53 _ 0 α hα0]
          have huα : Function.update y₀ i.succ (y₀ i.succ - 1) α = y₀ α :=
            Function.update_of_ne hα _ _
          apply ZMod.val_injective
          rw [embedRGScaleSite_val_m53, embedRGScaleSite_val_m53, huα]
      · dsimp only
        rw [shiftSiteN_coord_self_m53, shiftSiteN_coord_other_m53 _ 0 i.succ hρ0 t, hx₀_ρ]
        have hsub := embedRGScaleSite_update_sub_one_add_2pow_m53 k y₀ i.succ
        calc ((embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1)) i.succ +
                ((s.1 : ℕ) : ZMod (Lk i.succ))) -
              embedRGScaleSite k y₀ i.succ) +
              ((2 ^ k : ℕ) : ZMod (Lk i.succ))
            = (embedRGScaleSite k (Function.update y₀ i.succ (y₀ i.succ - 1)) i.succ +
                ((2 ^ k : ℕ) : ZMod (Lk i.succ))) -
              embedRGScaleSite k y₀ i.succ + ((s.1 : ℕ) : ZMod (Lk i.succ)) := by ring
          _ = ((s.1 : ℕ) : ZMod (Lk i.succ)) := by rw [hsub, sub_self, zero_add]
      · omega
      · omega
      · omega
  have hinj : Function.Injective (sixSpokeLink_m53 k y t) := by
    intro a₁ a₂ heq
    have hd : (sixSpokeLink_m53 k y t a₁).2 = (sixSpokeLink_m53 k y t a₂).2 :=
      congrArg Prod.snd heq
    rw [(hprops a₁).1, (hprops a₂).1] at hd
    have hi : a₁.1 = a₂.1 := Fin.succ_injective _ hd
    rcases a₁ with ⟨i₁, b₁, s₁⟩
    rcases a₂ with ⟨i₂, b₂, s₂⟩
    dsimp only at hi
    subst hi
    have hc : (sixSpokeLink_m53 k y t (i₁, b₁, s₁)).1 i₁.succ =
        (sixSpokeLink_m53 k y t (i₁, b₂, s₂)).1 i₁.succ := by rw [heq]
    have hsh_eq :
        ((sixSpokeShiftNat_m53 k (i₁, b₁, s₁) : ℕ) : ZMod (Lk i₁.succ)) =
          ((sixSpokeShiftNat_m53 k (i₁, b₂, s₂) : ℕ) : ZMod (Lk i₁.succ)) := by
      rw [← (hprops (i₁, b₁, s₁)).2.2.1, ← (hprops (i₁, b₂, s₂)).2.2.1, hc]
    have hval := congrArg ZMod.val hsh_eq
    have hlt1 : sixSpokeShiftNat_m53 k (i₁, b₁, s₁) < Lk i₁.succ :=
      lt_trans (hprops (i₁, b₁, s₁)).2.2.2.1 (hLk_gt i₁)
    have hlt2 : sixSpokeShiftNat_m53 k (i₁, b₂, s₂) < Lk i₁.succ :=
      lt_trans (hprops (i₁, b₂, s₂)).2.2.2.1 (hLk_gt i₁)
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hs1_b := s₁.2
    have hs2_b := s₂.2
    cases b₁ <;> cases b₂
    · have hv1 : (2 ^ k + s₁.1) + 1 = (2 ^ k + s₂.1) + 1 := hval
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (Nat.add_left_cancel (Nat.add_right_cancel hv1))))
    · have hv1 : 2 ^ k + s₁.1 + 1 = s₂.1 := hval
      omega
    · have hv1 : s₁.1 = 2 ^ k + s₂.1 + 1 := hval
      omega
    · have hv1 : s₁.1 = s₂.1 := hval
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext hv1))
  refine ⟨hprops, hinj, ?_⟩
  intro a₁ a₂ hab
  have hne_e : sixSpokeLink_m53 k y t a₁ ≠ sixSpokeLink_m53 k y t a₂ :=
    fun h => hab (hinj h)
  by_cases hi : a₁.1 = a₂.1
  · refine sharedIncidentPlaquettes_empty_of_collinear_m53 hne_e (hprops a₁).1
      (by rw [hi]; exact (hprops a₂).1) fun α hα => ?_
    rw [(hprops a₁).2.1 α hα, (hprops a₂).2.1 α (by rwa [← hi])]
  · have hρ_ne : a₁.1.succ ≠ a₂.1.succ := fun h => hi (Fin.succ_injective _ h)
    have he₂_ρ₁ : (sixSpokeLink_m53 k y t a₂).1 a₁.1.succ = x₀ a₁.1.succ :=
      (hprops a₂).2.1 a₁.1.succ hρ_ne
    have hlt_sh : sixSpokeShiftNat_m53 k a₁ < Lk a₁.1.succ :=
      lt_trans (hprops a₁).2.2.2.1 (hLk_gt a₁.1)
    have hlt_R : 2 ^ k < Lk a₁.1.succ := by have := hLk_gt a₁.1; omega
    refine sharedIncidentPlaquettes_empty_of_diff_dir_at_m53 (hprops a₁).1 ?_ ?_
    · rw [he₂_ρ₁]
      intro h0
      have h1 := (hprops a₁).2.2.1
      rw [← h0, sub_self, zero_add] at h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt_R, ZMod.val_natCast_of_lt hlt_sh] at hv
      exact (hprops a₁).2.2.2.2.1 hv.symm
    · rw [he₂_ρ₁]
      intro h0
      have h1 :
          (((sixSpokeLink_m53 k y t a₁).1 a₁.1.succ + 1) - x₀ a₁.1.succ) +
            ((2 ^ k : ℕ) : ZMod (Lk a₁.1.succ)) =
          ((sixSpokeShiftNat_m53 k a₁ + 1 : ℕ) : ZMod (Lk a₁.1.succ)) := by
        rw [Nat.cast_add, Nat.cast_one]
        calc (((sixSpokeLink_m53 k y t a₁).1 a₁.1.succ + 1) - x₀ a₁.1.succ) +
                ((2 ^ k : ℕ) : ZMod (Lk a₁.1.succ))
            = (((sixSpokeLink_m53 k y t a₁).1 a₁.1.succ - x₀ a₁.1.succ) +
                ((2 ^ k : ℕ) : ZMod (Lk a₁.1.succ))) + 1 := by ring
          _ = ((sixSpokeShiftNat_m53 k a₁ : ℕ) : ZMod (Lk a₁.1.succ)) + 1 := by
                rw [(hprops a₁).2.2.1]
      rw [← h0, sub_self, zero_add] at h1
      have hlt_sh1 : sixSpokeShiftNat_m53 k a₁ + 1 < Lk a₁.1.succ := by
        have := (hprops a₁).2.2.2.1; have := hLk_gt a₁.1; omega
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast_of_lt hlt_R, ZMod.val_natCast_of_lt hlt_sh1] at hv
      exact (hprops a₁).2.2.2.2.2 hv.symm

private def activeCloverFinset_m53 (i : Fin 3) (b : Bool) : Finset CloverIdx :=
  Finset.univ.filter (fun c : CloverIdx => (c.1.1.1 = i ∧ c.2.1 = b) ∨ (c.1.1.2 = i ∧ c.2.2 = b))

private theorem card_activeCloverFinset_m53 (i : Fin 3) (b : Bool) :
    (activeCloverFinset_m53 i b).card = 4 := by
  revert i b
  decide

private def activeCubicFinset_m53 (i : Fin 3) :
    Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } :=
  Finset.univ.filter (fun q => q.1.1 = i ∨ q.1.2 = i)

private theorem card_activeCubicFinset_m53 (i : Fin 3) :
    (activeCubicFinset_m53 i).card = 2 := by
  revert i
  decide

private theorem unshiftSiteIf_comm_m53 {M : Fin 4 → ℕ}
    (z : Site4D M) {μ ν : Fin 4} (hμν : μ ≠ ν) (b₁ b₂ : Bool) :
    unshiftSiteIf (unshiftSiteIf z μ b₁) ν b₂ =
      unshiftSiteIf (unshiftSiteIf z ν b₂) μ b₁ := by
  unfold unshiftSiteIf
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  ext α
  by_cases hαν : α = ν
  · subst hαν
    simp [Function.update_of_ne hμν.symm]
  · by_cases hαμ : α = μ
    · subst hαμ
      simp [Function.update_of_ne hμν]
    · simp [Function.update_of_ne hαμ, Function.update_of_ne hαν]

private theorem shiftSiteN_embed_unshift_true_2pow_m53
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (σ : Fin 4) (t : ℕ) :
    shiftSiteN
        (shiftSiteN (embedRGScaleSite k (unshiftSiteIf z σ true)) 0 t)
        σ (2 ^ k) =
      shiftSiteN (embedRGScaleSite k z) 0 t := by
  unfold unshiftSiteIf
  simp only [↓reduceIte]
  rw [shiftSiteN_comm _ 0 σ t (2 ^ k),
    shiftSiteN_embedRGScaleSite_2pow_m53 k (Function.update z σ (z σ - 1)) σ,
    shiftSite_update_sub_one_m53]

private theorem clover_loop_casimir_and_indep_on_sixSpoke_m53
    {N : ℕ} (hN1 : 1 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ)
    (y : Site4D M) (t : ℕ) (idx : SixSpokeIdx_m53 k) (c : CloverIdx) :
    let Lk := rgScaleLattice k M
    let W_c : GaugeConfig N Lk → ℝ :=
      planarRectWilsonLoopRe
        (shiftSiteN (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1) 0 t)
        c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k)
    (c ∈ activeCloverFinset_m53 idx.1 idx.2.1 →
      HasSingleLinkCasimirEigen hN1 (sixSpokeLink_m53 k y t idx)
        (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) W_c) ∧
    (c ∉ activeCloverFinset_m53 idx.1 idx.2.1 →
      ∀ (U : GaugeConfig N Lk) (V : SUN N),
        W_c (Function.update U (sixSpokeLink_m53 k y t idx) V) = W_c U) := by
  intro Lk W_c
  rcases idx with ⟨i, sgn, s⟩
  rcases c with ⟨⟨⟨i₁, i₂⟩, hi12⟩, b₁, b₂⟩
  let y₀ : Site4D M := Function.update y 0 0
  let μ : Fin 4 := i₁.succ
  let ν : Fin 4 := i₂.succ
  have hμ0 : μ ≠ 0 := Fin.succ_ne_zero i₁
  have hν0 : ν ≠ 0 := Fin.succ_ne_zero i₂
  have hμν : μ ≠ ν := ne_of_lt (Fin.succ_lt_succ_iff.mpr hi12)
  have hR2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
  have hR1 : 1 ≤ 2 ^ k := by omega
  have hLk_gt : ∀ j : Fin 3, 2 * 2 ^ k < Lk j.succ := by
    intro j
    dsimp only [Lk]
    rw [rgScaleLattice_apply_pow_m53 k M j.succ]
    have hm := hMs3 j
    calc 2 * 2 ^ k = 2 ^ k * 2 := by ring
      _ < 2 ^ k * M j.succ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hRLμ : 2 ^ k < Lk μ := by have := hLk_gt i₁; dsimp only [μ]; omega
  have hRLν : 2 ^ k < Lk ν := by have := hLk_gt i₂; dsimp only [ν]; omega
  let base_c : Site4D M := unshiftSiteIf (unshiftSiteIf y₀ μ b₁) ν b₂
  let base_k : Site4D Lk := shiftSiteN (embedRGScaleSite k base_c) 0 t
  have hWc_eq : W_c = planarRectWilsonLoopRe base_k μ ν (2 ^ k) (2 ^ k) := rfl
  have heig_base := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.1
    hN1 base_k hμν hR1 hRLμ hR1 hRLν
  have hsp_props := (sixSpokeLink_coords_and_disjoint_m53 hk1 hMs3 y t).1 (i, sgn, s)
  -- Helper expressing `sixSpokeLink_m53 k y t (i, sgn, s)` along `unshiftSiteIf y₀ i.succ sgn`:
  let r_idx : ℕ := if sgn then s.1 else s.1 + 1
  have hr_lt : r_idx < 2 ^ k := by
    dsimp only [r_idx]; have := s.2; cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hspoke_eq :
      sixSpokeLink_m53 k y t (i, sgn, s) =
        (shiftSiteN
          (shiftSiteN (embedRGScaleSite k (unshiftSiteIf y₀ i.succ sgn)) 0 t)
          i.succ r_idx, i.succ) := by
    dsimp only [sixSpokeLink_m53, unshiftSiteIf, r_idx]
    cases sgn <;> rfl
  refine ⟨?_, ?_⟩
  · intro hact
    rw [activeCloverFinset_m53, Finset.mem_filter] at hact
    dsimp only at hact
    rw [hWc_eq]
    rcases hact.2 with ⟨hi1, hb1⟩ | ⟨hi2, hb2⟩
    · subst hi1; subst hb1
      rw [hspoke_eq]
      cases b₂
      · -- `b₂ = false`: bottom edge
        have hbk : base_k =
            shiftSiteN (embedRGScaleSite k (unshiftSiteIf y₀ i₁.succ b₁)) 0 t := by
          dsimp only [base_k, base_c, μ, unshiftSiteIf]
          rfl
        rw [← hbk]
        exact (heig_base.1 hr_lt).1
      · -- `b₂ = true`: top edge
        have htop : shiftSiteN base_k ν (2 ^ k) =
            shiftSiteN (embedRGScaleSite k (unshiftSiteIf y₀ i₁.succ b₁)) 0 t :=
          shiftSiteN_embed_unshift_true_2pow_m53 k (unshiftSiteIf y₀ i₁.succ b₁) ν t
        rw [← htop]
        exact (heig_base.1 hr_lt).2
    · subst hi2; subst hb2
      rw [hspoke_eq]
      have hcomm : base_c = unshiftSiteIf (unshiftSiteIf y₀ i₂.succ b₂) μ b₁ :=
        unshiftSiteIf_comm_m53 y₀ hμν b₁ b₂
      cases b₁
      · -- `b₁ = false`: left edge
        have hbk : base_k =
            shiftSiteN (embedRGScaleSite k (unshiftSiteIf y₀ i₂.succ b₂)) 0 t := by
          dsimp only [base_k]
          rw [hcomm]
          rfl
        rw [← hbk]
        exact (heig_base.2 hr_lt).2
      · -- `b₁ = true`: right edge
        have hright : shiftSiteN base_k μ (2 ^ k) =
            shiftSiteN (embedRGScaleSite k (unshiftSiteIf y₀ i₂.succ b₂)) 0 t := by
          dsimp only [base_k]
          rw [hcomm]
          exact shiftSiteN_embed_unshift_true_2pow_m53 k (unshiftSiteIf y₀ i₂.succ b₂) μ t
        rw [← hright]
        exact (heig_base.2 hr_lt).1
  · intro hnact U V
    rw [activeCloverFinset_m53, Finset.mem_filter] at hnact
    dsimp only at hnact
    rw [hWc_eq]
    by_cases h1 : i₁ = i
    · subst h1
      have hb1_ne : b₁ ≠ sgn := fun hb => hnact ⟨Finset.mem_univ _, Or.inl ⟨rfl, hb⟩⟩
      -- Any link of `W_c` along `ν` has direction `ν ≠ μ = e.2`; along `μ` has `b₁ ≠ sgn` quadrant!
      have hbase_μ :
          (base_k μ - (shiftSiteN (embedRGScaleSite k y₀) 0 t) μ) +
              ((2 ^ k : ℕ) : ZMod (Lk μ)) =
            if b₁ then 0 else ((2 ^ k : ℕ) : ZMod (Lk μ)) := by
        dsimp only [base_k, base_c]
        rw [shiftSiteN_coord_other_m53 _ 0 μ hμ0 t, shiftSiteN_coord_other_m53 _ 0 μ hμ0 t]
        have huν : unshiftSiteIf (unshiftSiteIf y₀ μ b₁) ν b₂ μ = unshiftSiteIf y₀ μ b₁ μ := by
          unfold unshiftSiteIf
          cases b₂ <;> simp [Function.update_of_ne hμν]
        have heν :
            embedRGScaleSite k (unshiftSiteIf (unshiftSiteIf y₀ μ b₁) ν b₂) μ =
              embedRGScaleSite k (unshiftSiteIf y₀ μ b₁) μ := by
          apply ZMod.val_injective
          rw [embedRGScaleSite_val_m53, embedRGScaleSite_val_m53, huν]
        rw [heν]
        unfold unshiftSiteIf
        cases b₁
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_add]
        · simp only [↓reduceIte]
          have hsub := embedRGScaleSite_update_sub_one_add_2pow_m53 k y₀ μ
          calc (embedRGScaleSite k (Function.update y₀ μ (y₀ μ - 1)) μ -
                  embedRGScaleSite k y₀ μ) + ((2 ^ k : ℕ) : ZMod (Lk μ))
              = (embedRGScaleSite k (Function.update y₀ μ (y₀ μ - 1)) μ +
                  ((2 ^ k : ℕ) : ZMod (Lk μ))) - embedRGScaleSite k y₀ μ := by ring
            _ = 0 := by rw [hsub, sub_self]
      have hμ_edge_ne : ∀ (w : Site4D Lk), w μ = base_k μ →
          ∀ j < 2 ^ k, (shiftSiteN w μ j, μ) ≠ sixSpokeLink_m53 k y t (i₁, sgn, s) := by
        intro w hw j hj heq
        have hc := congrFun (congrArg Prod.fst heq) μ
        dsimp only at hc
        rw [shiftSiteN_coord_self_m53, hw] at hc
        have hsh :
            (((base_k μ + ((j : ℕ) : ZMod (Lk μ))) -
                (shiftSiteN (embedRGScaleSite k y₀) 0 t) μ) +
              ((2 ^ k : ℕ) : ZMod (Lk μ))) =
            ((sixSpokeShiftNat_m53 k (i₁, sgn, s) : ℕ) : ZMod (Lk μ)) := by
          dsimp only [μ] at hc ⊢
          rw [hc]
          exact hsp_props.2.2.1
        have hrew :
            ((base_k μ + ((j : ℕ) : ZMod (Lk μ))) -
                (shiftSiteN (embedRGScaleSite k y₀) 0 t) μ) +
              ((2 ^ k : ℕ) : ZMod (Lk μ)) =
            ((base_k μ - (shiftSiteN (embedRGScaleSite k y₀) 0 t) μ) +
              ((2 ^ k : ℕ) : ZMod (Lk μ))) + ((j : ℕ) : ZMod (Lk μ)) := by ring
        rw [hrew, hbase_μ] at hsh
        have hs_b := s.2
        have hLk_i1 := hLk_gt i₁
        cases b₁ <;> cases sgn
        · exact hb1_ne rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, ← Nat.cast_add] at hsh
          change ((2 ^ k + j : ℕ) : ZMod (Lk i₁.succ)) = ((s.1 : ℕ) : ZMod (Lk i₁.succ)) at hsh
          have hv := congrArg ZMod.val hsh
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
        · simp only [↓reduceIte, zero_add] at hsh
          change ((j : ℕ) : ZMod (Lk i₁.succ)) =
            ((2 ^ k + s.1 + 1 : ℕ) : ZMod (Lk i₁.succ)) at hsh
          have hv := congrArg ZMod.val hsh
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
        · exact hb1_ne rfl
      have hν_dir_ne : ∀ (w : Site4D Lk) (j : ℕ), j < 2 ^ k →
          (shiftSiteN w ν j, ν) ≠ sixSpokeLink_m53 k y t (i₁, sgn, s) := by
        intro w j _ heq
        have hd := congrArg Prod.snd heq
        rw [hsp_props.1] at hd
        exact hμν hd.symm
      unfold planarRectWilsonLoopRe planarRectLoopHolonomy
      rw [lineHolonomy_update_of_ne_m53 base_k μ (2 ^ k) _ (hμ_edge_ne base_k rfl),
        lineHolonomy_update_of_ne_m53 _ ν (2 ^ k) _ (hν_dir_ne _),
        lineHolonomy_update_of_ne_m53 (shiftSiteN base_k ν (2 ^ k)) μ (2 ^ k) _
          (hμ_edge_ne _ (shiftSiteN_coord_other_m53 base_k ν μ hμν _)),
        lineHolonomy_update_of_ne_m53 base_k ν (2 ^ k) _ (hν_dir_ne _)]
    · by_cases h2 : i₂ = i
      · subst h2
        have hb2_ne : b₂ ≠ sgn := fun hb => hnact ⟨Finset.mem_univ _, Or.inr ⟨rfl, hb⟩⟩
        have hbase_ν :
            (base_k ν - (shiftSiteN (embedRGScaleSite k y₀) 0 t) ν) +
                ((2 ^ k : ℕ) : ZMod (Lk ν)) =
              if b₂ then 0 else ((2 ^ k : ℕ) : ZMod (Lk ν)) := by
          dsimp only [base_k, base_c]
          rw [shiftSiteN_coord_other_m53 _ 0 ν hν0 t, shiftSiteN_coord_other_m53 _ 0 ν hν0 t,
            unshiftSiteIf_comm_m53 y₀ hμν b₁ b₂]
          have huμ : unshiftSiteIf (unshiftSiteIf y₀ ν b₂) μ b₁ ν = unshiftSiteIf y₀ ν b₂ ν := by
            unfold unshiftSiteIf
            cases b₁ <;> simp [Function.update_of_ne hμν.symm]
          have heμ :
              embedRGScaleSite k (unshiftSiteIf (unshiftSiteIf y₀ ν b₂) μ b₁) ν =
                embedRGScaleSite k (unshiftSiteIf y₀ ν b₂) ν := by
            apply ZMod.val_injective
            rw [embedRGScaleSite_val_m53, embedRGScaleSite_val_m53, huμ]
          rw [heμ]
          unfold unshiftSiteIf
          cases b₂
          · simp only [Bool.false_eq_true, ↓reduceIte, sub_self, zero_add]
          · simp only [↓reduceIte]
            have hsub := embedRGScaleSite_update_sub_one_add_2pow_m53 k y₀ ν
            calc (embedRGScaleSite k (Function.update y₀ ν (y₀ ν - 1)) ν -
                    embedRGScaleSite k y₀ ν) + ((2 ^ k : ℕ) : ZMod (Lk ν))
                = (embedRGScaleSite k (Function.update y₀ ν (y₀ ν - 1)) ν +
                    ((2 ^ k : ℕ) : ZMod (Lk ν))) - embedRGScaleSite k y₀ ν := by ring
              _ = 0 := by rw [hsub, sub_self]
        have hν_edge_ne : ∀ (w : Site4D Lk), w ν = base_k ν →
            ∀ j < 2 ^ k, (shiftSiteN w ν j, ν) ≠ sixSpokeLink_m53 k y t (i₂, sgn, s) := by
          intro w hw j hj heq
          have hc := congrFun (congrArg Prod.fst heq) ν
          dsimp only at hc
          rw [shiftSiteN_coord_self_m53, hw] at hc
          have hsh :
              (((base_k ν + ((j : ℕ) : ZMod (Lk ν))) -
                  (shiftSiteN (embedRGScaleSite k y₀) 0 t) ν) +
                ((2 ^ k : ℕ) : ZMod (Lk ν))) =
              ((sixSpokeShiftNat_m53 k (i₂, sgn, s) : ℕ) : ZMod (Lk ν)) := by
            dsimp only [ν] at hc ⊢
            rw [hc]
            exact hsp_props.2.2.1
          have hrew :
              ((base_k ν + ((j : ℕ) : ZMod (Lk ν))) -
                  (shiftSiteN (embedRGScaleSite k y₀) 0 t) ν) +
                ((2 ^ k : ℕ) : ZMod (Lk ν)) =
              ((base_k ν - (shiftSiteN (embedRGScaleSite k y₀) 0 t) ν) +
                ((2 ^ k : ℕ) : ZMod (Lk ν))) + ((j : ℕ) : ZMod (Lk ν)) := by ring
          rw [hrew, hbase_ν] at hsh
          have hs_b := s.2
          have hLk_i2 := hLk_gt i₂
          cases b₂ <;> cases sgn
          · exact hb2_ne rfl
          · simp only [Bool.false_eq_true, ↓reduceIte, ← Nat.cast_add] at hsh
            change ((2 ^ k + j : ℕ) : ZMod (Lk i₂.succ)) = ((s.1 : ℕ) : ZMod (Lk i₂.succ)) at hsh
            have hv := congrArg ZMod.val hsh
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          · simp only [↓reduceIte, zero_add] at hsh
            change ((j : ℕ) : ZMod (Lk i₂.succ)) =
              ((2 ^ k + s.1 + 1 : ℕ) : ZMod (Lk i₂.succ)) at hsh
            have hv := congrArg ZMod.val hsh
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
            omega
          · exact hb2_ne rfl
        have hμ_dir_ne : ∀ (w : Site4D Lk) (j : ℕ), j < 2 ^ k →
            (shiftSiteN w μ j, μ) ≠ sixSpokeLink_m53 k y t (i₂, sgn, s) := by
          intro w j _ heq
          have hd := congrArg Prod.snd heq
          rw [hsp_props.1] at hd
          exact hμν hd
        unfold planarRectWilsonLoopRe planarRectLoopHolonomy
        rw [lineHolonomy_update_of_ne_m53 base_k μ (2 ^ k) _ (hμ_dir_ne _),
          lineHolonomy_update_of_ne_m53 (shiftSiteN base_k μ (2 ^ k)) ν (2 ^ k) _
            (hν_edge_ne _ (shiftSiteN_coord_other_m53 base_k μ ν hμν.symm _)),
          lineHolonomy_update_of_ne_m53 _ μ (2 ^ k) _ (hμ_dir_ne _),
          lineHolonomy_update_of_ne_m53 base_k ν (2 ^ k) _ (hν_edge_ne base_k rfl)]
      · refine planarRectWilsonLoopRe_update_of_dir_ne_m53 base_k μ ν (2 ^ k) (2 ^ k) _ ?_ ?_ U V
        · rw [hsp_props.1]; exact fun h => h1 (Fin.succ_injective _ h.symm)
        · rw [hsp_props.1]; exact fun h => h2 (Fin.succ_injective _ h.symm)

private theorem finset_toList_map_sum_m53
    {α : Type*} (s : Finset α) (φ : α → ℝ) :
    (s.toList.map φ).sum = ∑ a ∈ s, φ a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem pastLinkGibbsFluctSum_univ_map_ge_m53
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL : ∀ μ : Fin 4, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β)
    {α : Type*} [Fintype α] (g : α → Link4D L)
    (hginj : Function.Injective g)
    (hgdisj : ∀ a b : α, a ≠ b → sharedIncidentPlaquettes (g a) (g b) = ∅)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    (∑ a : α,
      (wilsonCovariance N L β F (dsCasimirKernel β (g a))) ^ 2 /
        (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) ≤
      pastLinkGibbsFluctSum N L ((Finset.univ : Finset α).toList.map g) β F := by
  let es : List (Link4D L) := (Finset.univ : Finset α).toList.map g
  have hnd : es.Nodup := (Finset.nodup_toList Finset.univ).map hginj
  have hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅ := by
    intro e₁ he₁ e₂ he₂ hne
    rcases List.mem_map.mp he₁ with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp he₂ with ⟨a₂, _, rfl⟩
    exact hgdisj a₁ a₂ (fun h => hne (congrArg g h))
  have hge := pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hL hβ es hdisj hnd hF
  have hsum :
      (es.map (fun e =>
        (wilsonCovariance N L β F (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum =
      ∑ a : α,
        (wilsonCovariance N L β F (dsCasimirKernel β (g a))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    dsimp only [es]
    rw [List.map_map]
    exact finset_toList_map_sum_m53 Finset.univ _
  rwa [hsum] at hge

private theorem wilsonVariance_le_expect_sub_one_sq_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) :
    wilsonVariance N L β F ≤ wilsonExpectation N L β (fun U => (F U - 1) ^ 2) := by
  let μ : ℝ := wilsonExpectation N L β F
  have hsub : Continuous (fun U : GaugeConfig N L => F U - μ) := hF.sub continuous_const
  have h1 : Continuous (fun U : GaugeConfig N L => (F U - μ) ^ 2) := hsub.pow 2
  have h2 : Continuous (fun U : GaugeConfig N L => (2 * (μ - 1)) * (F U - μ)) :=
    continuous_const.mul hsub
  have h3 : Continuous (fun _ : GaugeConfig N L => (μ - 1) ^ 2) := continuous_const
  have hrew :
      (fun U : GaugeConfig N L => (F U - 1) ^ 2) =
        fun U => ((F U - μ) ^ 2 + (2 * (μ - 1)) * (F U - μ)) + (μ - 1) ^ 2 := by
    funext U; ring
  have h12 : Continuous (fun U : GaugeConfig N L => (F U - μ) ^ 2 + (2 * (μ - 1)) * (F U - μ)) :=
    h1.add h2
  have hexp :
      wilsonExpectation N L β (fun U => (F U - 1) ^ 2) =
        wilsonVariance N L β F + (μ - 1) ^ 2 := by
    rw [hrew,
      wilsonExpectation_add β h12 h3,
      wilsonExpectation_add β h1 h2,
      wilsonExpectation_const_mul β (2 * (μ - 1)) (fun U => F U - μ),
      wilsonExpectation_const β ((μ - 1) ^ 2)]
    have hmean_sub :
        wilsonExpectation N L β (fun U => F U - μ) = 0 := by
      have hm : (fun U : GaugeConfig N L => F U - μ) = fun U => F U + (-μ) := by
        funext U; ring
      have hnegμ : Continuous (fun _ : GaugeConfig N L => -μ) := continuous_const
      rw [hm, wilsonExpectation_add β hF hnegμ, wilsonExpectation_const β (-μ)]
      dsimp only [μ]; ring
    rw [hmean_sub]
    unfold wilsonVariance
    dsimp only [μ]
    ring
  have hnn : 0 ≤ (μ - 1) ^ 2 := sq_nonneg _
  linarith only [hexp, hnn]

private theorem sqrt_one_sub_scaled_ratio_m53
    {a b d V E : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hV_nn : 0 ≤ V) (hV : V ≤ b / d) (hE : a / d ≤ E) :
    0 < Real.sqrt (1 - a / b) ∧
    Real.sqrt (1 - a / b) < 1 ∧
    (1 - (Real.sqrt (1 - a / b)) ^ 2) * V ≤ E := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hrat_pos : 0 < a / b := div_pos ha hb_pos
  have hrat_lt1 : a / b < 1 := (div_lt_one hb_pos).mpr hab
  have hsub_pos : 0 < 1 - a / b := by linarith only [hrat_lt1]
  have hsub_lt1 : 1 - a / b < 1 := by linarith only [hrat_pos]
  refine ⟨Real.sqrt_pos.mpr hsub_pos, ?_, ?_⟩
  · calc Real.sqrt (1 - a / b) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hsub_pos) hsub_lt1
      _ = 1 := Real.sqrt_one
  · rw [Real.sq_sqrt (le_of_lt hsub_pos)]
    have h1 : 1 - (1 - a / b) = a / b := by ring
    rw [h1]
    have hm : (a / b) * V ≤ (a / b) * (b / d) :=
      mul_le_mul_of_nonneg_left hV (le_of_lt hrat_pos)
    have hcancel : (a / b) * (b / d) = a / d := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hd]
    have h0 := hV_nn
    exact (hm.trans_eq hcancel).trans hE

private theorem octahedral_and_cubic_timeShifted_casimir_cov_m53
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hM0_2 : 2 ≤ M 0) (hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ)
    (β : ℝ) (y : Site4D M) (t : ℕ) :
    let Lk := rgScaleLattice k M
    let F_oct_t : GaugeConfig N Lk → ℝ :=
      fun U =>
        zeroSliceOctahedralScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    let F_cub_t : GaugeConfig N Lk → ℝ :=
      fun U =>
        zeroSliceCubicScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    (∀ idx : SixSpokeIdx_m53 k,
      wilsonCovariance N Lk β F_oct_t (dsCasimirKernel β (sixSpokeLink_m53 k y t idx)) =
        -((1 / 12 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
          ∑ c ∈ activeCloverFinset_m53 idx.1 idx.2.1,
            wilsonExpectation N Lk β
              (planarRectWilsonLoopRe
                (shiftSiteN (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1) 0 t)
                c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k))) ∧
    (∀ idx : ThreeSpokeIdx_m53 k,
      wilsonCovariance N Lk β F_cub_t (dsCasimirKernel β (threeSpokeLink_m53 k y t idx)) =
        -((1 / 3 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) *
          ∑ q ∈ activeCubicFinset_m53 idx.1,
            wilsonExpectation N Lk β
              (planarRectWilsonLoopRe
                (shiftSiteN (embedRGScaleSite k (Function.update y 0 0)) 0 t)
                q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k))) := by
  classical
  intro Lk F_oct_t F_cub_t
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 k M α]
    fin_cases α
    · calc 2 = 1 * 2 := by decide
        _ ≤ 2 ^ k * M 0 := Nat.mul_le_mul hR1 hM0_2
    · have := hMs3 0
      calc 2 ≤ 1 * 3 := by decide
        _ ≤ 2 ^ k * M 1 := Nat.mul_le_mul hR1 this
    · have := hMs3 1
      calc 2 ≤ 1 * 3 := by decide
        _ ≤ 2 ^ k * M 2 := Nat.mul_le_mul hR1 this
    · have := hMs3 2
      calc 2 ≤ 1 * 3 := by decide
        _ ≤ 2 ^ k * M 3 := Nat.mul_le_mul hR1 this
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k |>.2.2.1
  have hds := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.1
    hN1 hLk2 β
  let W_clov : CloverIdx → GaugeConfig N Lk → ℝ := fun c =>
    planarRectWilsonLoopRe
      (shiftSiteN (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1) 0 t)
      c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k)
  let W_cub : { q : Fin 3 × Fin 3 // q.1 < q.2 } → GaugeConfig N Lk → ℝ := fun q =>
    planarRectWilsonLoopRe
      (shiftSiteN (embedRGScaleSite k (Function.update y 0 0)) 0 t)
      q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k)
  have hFoct_eq : F_oct_t = fun U => (1 / 12 : ℝ) * ∑ c : CloverIdx, W_clov c U := by
    funext U
    dsimp only [F_oct_t, W_clov]
    unfold zeroSliceOctahedralScalarPlaquette
    have hdiv :
        (∑ c : CloverIdx,
          (plaquetteHolonomy
              (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (zeroSliceCloverPlaquette y c)).1.trace.re) / (12 * (N : ℝ)) =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            ((plaquetteHolonomy
                (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
                (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) := by
      rw [← Finset.sum_div]
      field_simp [hNr_ne]
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hplaq_pull (zeroSliceCloverPlaquette y c) (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U),
      planarRectWilsonLoopRe_timeShiftConfig_nat_m53]
    rfl
  have hFcub_eq :
      F_cub_t = fun U => (1 / 3 : ℝ) * ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, W_cub q U := by
    funext U
    dsimp only [F_cub_t, W_cub]
    unfold zeroSliceCubicScalarPlaquette
    have hdiv :
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy
              (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (zeroSliceSpatialPlanePlaquette y q)).1.trace.re) / (3 * (N : ℝ)) =
        (1 / 3 : ℝ) *
          ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            ((plaquetteHolonomy
                (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
                (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) := by
      rw [← Finset.sum_div]
      field_simp [hNr_ne]
    rw [hdiv]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hplaq_pull (zeroSliceSpatialPlanePlaquette y q)
        (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U),
      planarRectWilsonLoopRe_timeShiftConfig_nat_m53]
    rfl
  refine ⟨?_, ?_⟩
  · intro idx
    let e := sixSpokeLink_m53 k y t idx
    rw [hFoct_eq,
      wilsonCovariance_const_mul_left_m53 β (1 / 12 : ℝ) _ (dsCasimirKernel β e),
      wilsonCovariance_finset_sum_left_m53 β Finset.univ W_clov
        (fun c _ => continuous_planarRectWilsonLoopRe _ _ _ _ _)
        (continuous_dsCasimirKernel β e)]
    have hterm : ∀ c : CloverIdx,
        wilsonCovariance N Lk β (W_clov c) (dsCasimirKernel β e) =
          if c ∈ activeCloverFinset_m53 idx.1 idx.2.1 then
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β (W_clov c)
          else 0 := by
      intro c
      rcases clover_loop_casimir_and_indep_on_sixSpoke_m53 hN1 hk1 hMs3 y t idx c with
        ⟨hcas, hind⟩
      by_cases hc : c ∈ activeCloverFinset_m53 idx.1 idx.2.1
      · simp only [hc, ↓reduceIte]
        exact (hds e).1 _ (hcas hc)
      · simp only [hc, ↓reduceIte]
        exact (hds e).2 (continuous_planarRectWilsonLoopRe _ _ _ _ _) (hind hc)
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfilt_clov :
        Finset.univ.filter (fun c => c ∈ activeCloverFinset_m53 idx.1 idx.2.1) =
          activeCloverFinset_m53 idx.1 idx.2.1 := by
      ext c; simp
    rw [hfilt_clov, ← Finset.mul_sum]
    dsimp only [W_clov]
    ring
  · intro ⟨i, s⟩
    let e := threeSpokeLink_m53 k y t (i, s)
    rw [hFcub_eq,
      wilsonCovariance_const_mul_left_m53 β (1 / 3 : ℝ) _ (dsCasimirKernel β e),
      wilsonCovariance_finset_sum_left_m53 β Finset.univ W_cub
        (fun q _ => continuous_planarRectWilsonLoopRe _ _ _ _ _)
        (continuous_dsCasimirKernel β e)]
    have hterm : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        wilsonCovariance N Lk β (W_cub q) (dsCasimirKernel β e) =
          if q ∈ activeCubicFinset_m53 i then
            (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β (W_cub q)
          else 0 := by
      intro q
      have hW_eq : W_cub q = W_clov (q, false, false) := rfl
      have hact_iff :
          (q, false, false) ∈ activeCloverFinset_m53 i false ↔ q ∈ activeCubicFinset_m53 i := by
        simp [activeCloverFinset_m53, activeCubicFinset_m53]
      rcases clover_loop_casimir_and_indep_on_sixSpoke_m53 hN1 hk1 hMs3 y t (i, false, s)
        (q, false, false) with ⟨hcas, hind⟩
      rw [hW_eq]
      by_cases hq : q ∈ activeCubicFinset_m53 i
      · simp only [hq, ↓reduceIte]
        exact (hds e).1 _ (hcas (hact_iff.mpr hq))
      · simp only [hq, ↓reduceIte]
        exact (hds e).2 (continuous_planarRectWilsonLoopRe _ _ _ _ _)
          (hind (fun h => hq (hact_iff.mp h)))
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hfilt_cub :
        Finset.univ.filter (fun q => q ∈ activeCubicFinset_m53 i) =
          activeCubicFinset_m53 i := by
      ext q; simp
    rw [hfilt_cub, ← Finset.mul_sum]
    dsimp only [W_cub]
    ring

private theorem weightedExpectation_and_variance_pullback_m53
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO : Continuous O) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    weightedExpectation wk O = wilsonExpectation N Lk β (O ∘ pureRGDecimate k) ∧
    weightedVariance wk O = wilsonVariance N Lk β (O ∘ pureRGDecimate k) := by
  intro Lk wk
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  let w0 := boltzmannWeight (N := N) (L := Lk) β
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U : GaugeConfig N Lk, 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hcore := hm44.2.1 hw0_cont hw0_pos hw0_gauge
  have hexp1 : weightedExpectation wk O = wilsonExpectation N Lk β (O ∘ pureRGDecimate k) :=
    (hcore.2.2.2.2.1 hO).1.symm
  refine ⟨hexp1, ?_⟩
  let μ := weightedExpectation wk O
  have hsq_cont : Continuous (fun V : GaugeConfig N M => (O V - μ) ^ 2) :=
    (hO.sub continuous_const).pow 2
  have hvar_pull :
      weightedExpectation wk (fun V => (O V - μ) ^ 2) =
        wilsonExpectation N Lk β ((fun V => (O V - μ) ^ 2) ∘ pureRGDecimate k) :=
    (hcore.2.2.2.2.1 (O := fun V => (O V - μ) ^ 2) hsq_cont).1.symm
  change weightedExpectation wk (fun V => (O V - μ) ^ 2) = _
  rw [hvar_pull]
  unfold wilsonVariance
  dsimp only [μ]
  rw [hexp1]
  rfl

private theorem structural_fourEdge_staticVariance_le_m53
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk2 : 2 ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 0 < β) (y : Site4D M) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let P_y := zeroSliceSpatialPlaquette (N := N) y
    (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) * (weightedExpectation wk P_y) ^ 2) /
        (72 * (N : ℝ) ^ 2 * β ^ 2) ≤
      weightedVariance wk P_y := by
  intro Lk wk P_y
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hR4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 k M α]
    have hm := hM2 α
    calc 2 ≤ 4 * 2 := by decide
      _ ≤ 2 ^ k * M α := Nat.mul_le_mul hR4 hm
  have hLk_gt : ∀ α : Fin 4, 2 ^ k + 1 < Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 k M α]
    have hm := hM2 α
    have hmul : 2 ^ k * 2 ≤ 2 ^ k * M α := Nat.mul_le_mul_left (2 ^ k) hm
    omega
  let y₀ : Site4D M := Function.update y 0 0
  let x₀ : Site4D Lk := embedRGScaleSite k y₀
  let W : GaugeConfig N Lk → ℝ := planarRectWilsonLoopRe x₀ 1 2 (2 ^ k) (2 ^ k)
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k |>.2.2.1
  have hPy_pull : P_y ∘ pureRGDecimate k = W := by
    funext U
    dsimp only [P_y, Function.comp_apply, W, x₀, y₀]
    unfold zeroSliceSpatialPlaquette
    exact hplaq_pull (zeroSlicePlaquette12 y) U
  rcases weightedExpectation_and_variance_pullback_m53 k β (continuous_zeroSliceSpatialPlaquette y)
    with ⟨hexp_eq, hvar_eq⟩
  rw [hexp_eq, hvar_eq, hPy_pull]
  rcases fourEdgeLink_coords_and_casimir_m53 (N := N) hN1 x₀
    (show (1 : Fin 4) ≠ 2 by decide) hk2 (hLk_gt 1) (hLk_gt 2) with
    ⟨hbt_props, hinj, hdisj⟩
  have hds := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.1
    hN1 hLk2 β
  have hcov : ∀ a : FourEdgeIdx_m53 k,
      wilsonCovariance N Lk β W (dsCasimirKernel β (fourEdgeLink_m53 x₀ 1 2 k a)) =
        (-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β W :=
    fun a => (hds _).1 _ (hbt_props a).2.2
  have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ
    (fourEdgeLink_m53 x₀ 1 2 k) hinj hdisj
    (continuous_planarRectWilsonLoopRe x₀ 1 2 (2 ^ k) (2 ^ k))
  have hle_var :
      pastLinkGibbsFluctSum N Lk
        ((Finset.univ : Finset (FourEdgeIdx_m53 k)).toList.map (fourEdgeLink_m53 x₀ 1 2 k)) β W ≤
        wilsonVariance N Lk β W :=
    pastLinkGibbsFluctSum_le_wilsonVariance _ β
      (continuous_planarRectWilsonLoopRe x₀ 1 2 (2 ^ k) (2 ^ k))
  have hsum_eq :
      (∑ a : FourEdgeIdx_m53 k,
        (wilsonCovariance N Lk β W (dsCasimirKernel β (fourEdgeLink_m53 x₀ 1 2 k a))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
      ((4 * (2 ^ k - 2) : ℕ) : ℝ) *
        (((-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β W) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) := by
    have hc :
        (∑ a : FourEdgeIdx_m53 k,
          (wilsonCovariance N Lk β W (dsCasimirKernel β (fourEdgeLink_m53 x₀ 1 2 k a))) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
        ∑ _a : FourEdgeIdx_m53 k,
          ((-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β W) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) :=
      Finset.sum_congr rfl fun a _ => by rw [hcov a]
    rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_eq] at hge
  have hN21_ne : ((N : ℝ) ^ 2 - 1) ≠ 0 := by
    have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
    exact ne_of_gt this
  have halg :
      ((4 * (2 ^ k - 2) : ℕ) : ℝ) *
        (((-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β W) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) =
      (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) * (wilsonExpectation N Lk β W) ^ 2) /
        (72 * (N : ℝ) ^ 2 * β ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hNr_ne, hN21_ne, ne_of_gt hβ]; ring
  rw [halg] at hge
  exact hge.trans hle_var

private theorem average_loop_variance_le_two_256_pow_m53
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (P : ι → Plaquette4D M) (t : ℕ) :
    let Lk := rgScaleLattice k M
    let F : GaugeConfig N Lk → ℝ :=
      fun U =>
        ((∑ c ∈ s,
          (plaquetteHolonomy
              (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (P c)).1.trace.re / (N : ℝ)) / (s.card : ℝ))
    wilsonVariance N Lk β F ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk F
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k |>.2.2.1
  let W : ι → GaugeConfig N Lk → ℝ := fun c =>
    planarRectWilsonLoopRe
      (shiftSiteN (embedRGScaleSite k (P c).1.1) 0 t)
      (P c).1.2.1 (P c).1.2.2 (2 ^ k) (2 ^ k)
  have hF_eq : F = fun U => (∑ c ∈ s, W c U) / (s.card : ℝ) := by
    funext U
    dsimp only [F, W]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hplaq_pull (P c) (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U),
      planarRectWilsonLoopRe_timeShiftConfig_nat_m53]
  have hF_cont : Continuous F := by
    rw [hF_eq]
    exact (continuous_finsetSum s fun c _ => continuous_planarRectWilsonLoopRe _ _ _ _ _).div_const _
  have hv_le := wilsonVariance_le_expect_sub_one_sq_m53 β hF_cont
  have hpt : ∀ U : GaugeConfig N Lk,
      (F U - 1) ^ 2 ≤ (1 / (s.card : ℝ)) * ∑ c ∈ s, (W c U - 1) ^ 2 := by
    intro U
    have hdiff : F U - 1 = (∑ c ∈ s, (W c U - 1)) / (s.card : ℝ) := by
      rw [hF_eq]
      dsimp only
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        sub_div, div_self hcard_ne]
    rw [hdiff, div_pow]
    have hcs := sq_sum_finset_le_card_mul_sum_sq_m53 s (fun c => W c U - 1)
    calc (∑ c ∈ s, (W c U - 1)) ^ 2 / (s.card : ℝ) ^ 2
        ≤ ((s.card : ℝ) * ∑ c ∈ s, (W c U - 1) ^ 2) / (s.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (1 / (s.card : ℝ)) * ∑ c ∈ s, (W c U - 1) ^ 2 := by field_simp [hcard_ne]
  have hmono := wilsonExpectation_mono_cont_m53 β
    (f := fun U => (F U - 1) ^ 2)
    (g := fun U => (1 / (s.card : ℝ)) * ∑ c ∈ s, (W c U - 1) ^ 2)
    ((hF_cont.sub continuous_const).pow 2)
    (continuous_const.mul
      (continuous_finsetSum s fun c _ =>
        ((continuous_planarRectWilsonLoopRe _ _ _ _ _).sub continuous_const).pow 2))
    hpt
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_sum_finset_m53 β s (fun c U => (W c U - 1) ^ 2)
      (fun c _ => ((continuous_planarRectWilsonLoopRe _ _ _ _ _).sub continuous_const).pow 2)]
    at hmono
  let B_var : ℝ := (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2
  have hterm : ∀ c ∈ s,
      wilsonExpectation N Lk β (fun U => (W c U - 1) ^ 2) ≤ B_var :=
    fun c _ =>
      ((planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
        hN k heven hM2 hβ_thr hlog (P c).2
        (shiftSiteN (embedRGScaleSite k (P c).1.1) 0 t)).2
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  calc wilsonVariance N Lk β F
      ≤ (1 / (s.card : ℝ)) * ((s.card : ℝ) * B_var) :=
        hv_le.trans (hmono.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
    _ = B_var := by field_simp [hcard_ne]

private theorem sixSpoke_and_threeSpoke_timeShifted_cov_sq_ge_m53
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (hk1 : 1 ≤ k)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (y : Site4D M) (t : ℕ) :
    let Lk := rgScaleLattice k M
    let F_oct_t : GaugeConfig N Lk → ℝ :=
      fun U =>
        zeroSliceOctahedralScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    let F_cub_t : GaugeConfig N Lk → ℝ :=
      fun U =>
        zeroSliceCubicScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    (∀ idx : SixSpokeIdx_m53 k,
      (((N : ℝ) ^ 2 - 1) / (6 * (N : ℝ))) ^ 2 ≤
        (wilsonCovariance N Lk β F_oct_t
          (dsCasimirKernel β (sixSpokeLink_m53 k y t idx))) ^ 2) ∧
    (∀ idx : ThreeSpokeIdx_m53 k,
      (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2 ≤
        (wilsonCovariance N Lk β F_cub_t
          (dsCasimirKernel β (threeSpokeLink_m53 k y t idx))) ^ 2) := by
  intro Lk F_oct_t F_cub_t
  have hM0_2 : 2 ≤ M 0 := by have := heven 0; have := hM2 0; omega
  have hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ := fun j => by
    have := heven j.succ; have := hM2 j.succ; omega
  rcases octahedral_and_cubic_timeShifted_casimir_cov_m53 (N := N) hN hk1 hM0_2 hMs3 β y t with
    ⟨hcov_oct, hcov_cub⟩
  refine ⟨?_, ?_⟩
  · intro idx
    rw [hcov_oct idx]
    set sumW : ℝ :=
      ∑ c ∈ activeCloverFinset_m53 idx.1 idx.2.1,
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe
            (shiftSiteN (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1) 0 t)
            c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k))
    have hsum_ge2 : (2 : ℝ) ≤ sumW := by
      have hle := Finset.sum_le_sum fun c (_ : c ∈ activeCloverFinset_m53 idx.1 idx.2.1) =>
        ((planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
          hN k heven hM2 hβ_thr hlog (Fin.succ_lt_succ_iff.mpr c.1.2)
          (shiftSiteN (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1) 0 t)).1
      rw [Finset.sum_const, nsmul_eq_mul, card_activeCloverFinset_m53] at hle
      linarith only [hle]
    have hsq4 : (4 : ℝ) ≤ sumW ^ 2 := by
      have hm := mul_nonneg (by linarith only [hsum_ge2] : 0 ≤ sumW - 2)
        (by linarith only [hsum_ge2] : 0 ≤ sumW + 2)
      linarith only [hm, (by ring : (sumW - 2) * (sumW + 2) = sumW ^ 2 - 4)]
    have hcoef_nn : (0 : ℝ) ≤ (((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ))) ^ 2 := sq_nonneg _
    calc (((N : ℝ) ^ 2 - 1) / (6 * (N : ℝ))) ^ 2
        = (((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ))) ^ 2 * 4 := by ring
      _ ≤ (((N : ℝ) ^ 2 - 1) / (12 * (N : ℝ))) ^ 2 * sumW ^ 2 :=
          mul_le_mul_of_nonneg_left hsq4 hcoef_nn
      _ = (-((1 / 12 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) * sumW) ^ 2 := by ring
  · intro idx
    rw [hcov_cub idx]
    let y₀ : Site4D M := Function.update y 0 (0 : ZMod (M 0))
    set sumW : ℝ :=
      ∑ q ∈ activeCubicFinset_m53 idx.1,
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe
            (shiftSiteN (embedRGScaleSite k y₀) 0 t)
            q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k))
    have hsum_ge1 : (1 : ℝ) ≤ sumW := by
      have hle := Finset.sum_le_sum fun q (_ : q ∈ activeCubicFinset_m53 idx.1) =>
        ((planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
          hN k heven hM2 hβ_thr hlog (Fin.succ_lt_succ_iff.mpr q.2)
          (shiftSiteN (embedRGScaleSite k y₀) 0 t)).1
      rw [Finset.sum_const, nsmul_eq_mul, card_activeCubicFinset_m53] at hle
      linarith only [hle]
    have hsq1 : (1 : ℝ) ≤ sumW ^ 2 := by
      have hm := mul_nonneg (by linarith only [hsum_ge1] : 0 ≤ sumW - 1)
        (by linarith only [hsum_ge1] : 0 ≤ sumW + 1)
      linarith only [hm, (by ring : (sumW - 1) * (sumW + 1) = sumW ^ 2 - 1)]
    have hcoef_nn : (0 : ℝ) ≤ (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2 := sq_nonneg _
    calc (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2
        = (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2 * 1 := by ring
      _ ≤ (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2 * sumW ^ 2 :=
          mul_le_mul_of_nonneg_left hsq1 hcoef_nn
      _ = (-((1 / 3 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ))) * sumW) ^ 2 := by ring

private theorem octahedral_and_cubic_timeShifted_variance_le_m53
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (y : Site4D M) (t : ℕ) :
    let Lk := rgScaleLattice k M
    wilsonVariance N Lk β
      (fun U =>
        zeroSliceCubicScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))) ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 ∧
    wilsonVariance N Lk β
      (fun U =>
        zeroSliceOctahedralScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))) ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S_cub : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } := Finset.univ
  have hcard_cub_nat : S_cub.card = 3 := by
    have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    dsimp only [S_cub]; rw [Finset.card_univ, hc]
  have hcard_cub : (S_cub.card : ℝ) = 3 := by rw [hcard_cub_nat]; norm_num
  have hne_cub : S_cub.Nonempty := Finset.card_pos.mp (by omega)
  have hv_cub := average_loop_variance_le_two_256_pow_m53
    hN k heven hM2 hβ_thr hlog S_cub hne_cub (zeroSliceSpatialPlanePlaquette y) t
  dsimp only at hv_cub
  have hcub_eq :
      (fun U : GaugeConfig N Lk =>
        (∑ q ∈ S_cub,
          (plaquetteHolonomy
              (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) /
        (S_cub.card : ℝ)) =
      fun U =>
        zeroSliceCubicScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U)) := by
    funext U
    dsimp only [S_cub]
    rw [hcard_cub, ← Finset.sum_div]
    unfold zeroSliceCubicScalarPlaquette
    field_simp [hNr_ne]
  rw [hcub_eq] at hv_cub
  let S_oct : Finset CloverIdx := Finset.univ
  have hcard_oct_nat : S_oct.card = 12 := by
    dsimp only [S_oct]; rw [Finset.card_univ, card_cloverIdx]
  have hcard_oct : (S_oct.card : ℝ) = 12 := by rw [hcard_oct_nat]; norm_num
  have hne_oct : S_oct.Nonempty := Finset.card_pos.mp (by omega)
  have hv_oct := average_loop_variance_le_two_256_pow_m53
    hN k heven hM2 hβ_thr hlog S_oct hne_oct (zeroSliceCloverPlaquette y) t
  dsimp only at hv_oct
  have hoct_eq :
      (fun U : GaugeConfig N Lk =>
        (∑ c ∈ S_oct,
          (plaquetteHolonomy
              (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) /
        (S_oct.card : ℝ)) =
      fun U =>
        zeroSliceOctahedralScalarPlaquette y
          (pureRGDecimate k (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U)) := by
    funext U
    dsimp only [S_oct]
    rw [hcard_oct, ← Finset.sum_div]
    unfold zeroSliceOctahedralScalarPlaquette
    field_simp [hNr_ne]
  rw [hoct_eq] at hv_oct
  exact ⟨hv_cub, hv_oct⟩

private theorem sharpened_multiSpoke_staticVariance_and_collarContraction_m53
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {k : ℕ}, 2 ≤ k →
      0 < sharpenedSpatialPlaquetteCollarContractionFactor N k ∧
      sharpenedSpatialPlaquetteCollarContractionFactor N k < 1) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      0 < sharpenedCubicGlueballCollarContractionFactor N k ∧
      sharpenedCubicGlueballCollarContractionFactor N k < 1 ∧
      0 < sharpenedOctahedralGlueballCollarContractionFactor N k ∧
      sharpenedOctahedralGlueballCollarContractionFactor N k < 1) ∧
    (∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ (y : Site4D M),
        let Lk := rgScaleLattice k M
        let Mfine : ℕ := 2 ^ k * M_half 0
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let F_sp : GaugeConfig N Lk → ℝ := zeroSliceSpatialPlaquette y ∘ pureRGDecimate k
        let F_cub : GaugeConfig N Lk → ℝ := zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k
        let F_oct : GaugeConfig N Lk → ℝ :=
          zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
        (2 ≤ k →
          (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (288 * (N : ℝ) ^ 2 * β ^ 2) ≤
            weightedVariance wk (zeroSliceSpatialPlaquette (N := N) y) ∧
          ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
            (1 - (sharpenedSpatialPlaquetteCollarContractionFactor N k) ^ 2) *
                wilsonVariance N Lk β F_sp ≤
              wilsonExpectation N Lk β
                (fun U => (F_sp U - blockFoldedTransfer Mfine 0 β ℓ F_sp U) ^ 2)) ∧
        (1 ≤ k →
          (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (864 * (N : ℝ) ^ 2 * β ^ 2) ≤
            weightedVariance wk (zeroSliceCubicScalarPlaquette (N := N) y) ∧
          (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2) ≤
            weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
          ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
            (1 - (sharpenedCubicGlueballCollarContractionFactor N k) ^ 2) *
                wilsonVariance N Lk β F_cub ≤
              wilsonExpectation N Lk β
                (fun U => (F_cub U - blockFoldedTransfer Mfine 0 β ℓ F_cub U) ^ 2) ∧
            (1 - (sharpenedOctahedralGlueballCollarContractionFactor N k) ^ 2) *
                wilsonVariance N Lk β F_oct ≤
              wilsonExpectation N Lk β
                (fun U => (F_oct U - blockFoldedTransfer Mfine 0 β ℓ F_oct U) ^ 2))) := by
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNr_pos
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hN21_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN21_pos
  have hN21_le : (N : ℝ) ^ 2 - 1 ≤ (N : ℝ) ^ 2 := by linarith
  have hc1_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
  have hexp6_ge1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N / 6) := Real.one_le_exp (by linarith)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N) := Real.one_le_exp (le_of_lt hc1_pos)
  have hsp_ab : ∀ {k : ℕ}, 2 ≤ k →
      0 < ((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ∧
      ((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) <
        20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6) := by
    intro k hk2
    have hR4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
    have hpos : (0 : ℝ) < ((2 ^ k - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle256 : ((2 ^ k - 2 : ℕ) : ℝ) ≤ ((256 : ℝ) ^ k) := by
      calc ((2 ^ k - 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ = (2 : ℝ) ^ k := by push_cast; rfl
        _ ≤ (256 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    refine ⟨mul_pos hpos hN21_pos, ?_⟩
    have h1 : ((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ≤ ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 :=
      mul_le_mul hle256 hN21_le (le_of_lt hN21_pos) (by positivity)
    have h2 : ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 <
        20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 := by
      have hp : 0 < (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) := mul_pos hN2_pos (by positivity)
      linarith only [hp]
    have h3 : 20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 ≤
        20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6) :=
      mul_le_mul_of_nonneg_left hexp6_ge1 (by positivity)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hspoke_ab : ∀ {k : ℕ}, 1 ≤ k →
      0 < ((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ∧
      ((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) <
        1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) ∧
      ((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) <
        3456 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) := by
    intro k hk1
    have hR2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    have hpos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle256 : ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((256 : ℝ) ^ k) := by
      calc ((2 ^ k - 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ = (2 : ℝ) ^ k := by push_cast; rfl
        _ ≤ (256 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h1 : ((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ≤ ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 :=
      mul_le_mul hle256 hN21_le (le_of_lt hN21_pos) (by positivity)
    have h2 : ((256 : ℝ) ^ k) * (N : ℝ) ^ 2 <
        1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 := by
      have hp : 0 < (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) := mul_pos hN2_pos (by positivity)
      linarith only [hp]
    have h3 : 1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * 1 ≤
        1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) :=
      mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    have hcub_lt := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
    have hoct_lt : ((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) <
        3456 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) := by
      have hp : 0 ≤ (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N) := by positivity
      linarith only [hcub_lt, hp]
    exact ⟨mul_pos hpos hN21_pos, hcub_lt, hoct_lt⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk2
    rcases hsp_ab hk2 with ⟨ha, hab⟩
    rcases sqrt_one_sub_scaled_ratio_m53 ha hab zero_lt_one (le_of_lt (div_pos (lt_trans ha hab) zero_lt_one))
      (le_refl _) (le_refl _) with ⟨hpos, hlt1, _⟩
    exact ⟨hpos, hlt1⟩
  · intro k hk1
    rcases hspoke_ab hk1 with ⟨ha, hcub, hoct⟩
    rcases sqrt_one_sub_scaled_ratio_m53 ha hcub zero_lt_one
      (le_of_lt (div_pos (lt_trans ha hcub) zero_lt_one)) (le_refl _) (le_refl _) with
      ⟨hc_pos, hc_lt1, _⟩
    rcases sqrt_one_sub_scaled_ratio_m53 ha hoct zero_lt_one
      (le_of_lt (div_pos (lt_trans ha hoct) zero_lt_one)) (le_refl _) (le_refl _) with
      ⟨ho_pos, ho_lt1, _⟩
    exact ⟨hc_pos, hc_lt1, ho_pos, ho_lt1⟩
  · intro k M M_half _ heven hM2 β hβ_thr hlog y Lk Mfine wk F_sp F_cub F_oct
    have hN1 : 1 ≤ N := by omega
    have hβ_pos : 0 < β := by
      have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
      have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
      linarith
    have heven_Lk0 : Lk 0 = 2 * Mfine := by
      dsimp only [Lk, Mfine]
      rw [rgScaleLattice_apply_pow_m53 k M 0, heven 0]
      ring
    have hM_ge4 : ∀ α : Fin 4, 4 ≤ M α := fun α => by have := heven α; have := hM2 α; omega
    have hM_ge2 : ∀ α : Fin 4, 2 ≤ M α := fun α => le_trans (by decide) (hM_ge4 α)
    have hMs_ge3 : ∀ j : Fin 3, 3 ≤ M j.succ := fun j => le_trans (by decide) (hM_ge4 j.succ)
    have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
      intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 k M α]
      have hm := hM_ge2 α
      calc 2 = 1 * 2 := by decide
        _ ≤ 2 ^ k * M α := Nat.mul_le_mul hpow1 hm
    have hdec_cont : Continuous (pureRGDecimate (N := N) (M := M) k) :=
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
    have hm46_1 :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M)).1 k
    have hvar_nn : ∀ G : GaugeConfig N Lk → ℝ, 0 ≤ wilsonVariance N Lk β G := by
      intro G
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N Lk β))
    have hpast0_of_zs : ∀ {G : GaugeConfig N Lk → ℝ}, IsZeroSliceSpatialObservable G →
        ∀ U₁ U₂ : GaugeConfig N Lk,
          (∀ e : Link4D Lk, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → G U₁ = G U₂ := by
      intro G hG U₁ U₂ heq
      refine hG U₁ U₂ fun e he2 he0 => heq e ?_
      exact (isPastFoldedLink_zero_iff heven_Lk0 e).mpr ⟨he2, he0⟩
    refine ⟨?_, ?_⟩
    · intro hk2
      rcases hsp_ab hk2 with ⟨ha_sp, hab_sp⟩
      let y₀ : Site4D M := Function.update y 0 0
      let x₀ : Site4D Lk := embedRGScaleSite k y₀
      let W_sp : GaugeConfig N Lk → ℝ := planarRectWilsonLoopRe x₀ 1 2 (2 ^ k) (2 ^ k)
      have hFsp_eq : F_sp = W_sp := by
        funext U
        dsimp only [F_sp, Function.comp_apply, W_sp, x₀, y₀]
        unfold zeroSliceSpatialPlaquette
        exact hm46_1.2.2.1 (zeroSlicePlaquette12 y) U
      have hLk_gt : ∀ α : Fin 4, 2 ^ k + 1 < Lk α := by
        intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 k M α]
        have hm := hM_ge4 α
        have hmul : 2 ^ k * 4 ≤ 2 ^ k * M α := Nat.mul_le_mul_left (2 ^ k) hm
        omega
      rcases fourEdgeLink_coords_and_casimir_m53 (N := N) hN1 x₀
        (show (1 : Fin 4) ≠ 2 by decide) hk2 (hLk_gt 1) (hLk_gt 2) with
        ⟨hbt_props, hinj, hdisj⟩
      have hds := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.1
        hN1 hLk2 β
      have hmean_W : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β W_sp :=
        ((planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
          hN k heven hM2 hβ_thr hlog (show (1 : Fin 4) < 2 by decide) x₀).1
      have hfluct_sp :
          (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (288 * (N : ℝ) ^ 2 * β ^ 2) ≤
            pastLinkGibbsFluctSum N Lk
              ((Finset.univ : Finset (FourEdgeIdx_m53 k)).toList.map (fourEdgeLink_m53 x₀ 1 2 k))
              β F_sp := by
        rw [hFsp_eq]
        have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ_pos
          (fourEdgeLink_m53 x₀ 1 2 k) hinj hdisj
          (continuous_planarRectWilsonLoopRe x₀ 1 2 (2 ^ k) (2 ^ k))
        have hterm_ge : ∀ a : FourEdgeIdx_m53 k,
            ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2) ≤
              (wilsonCovariance N Lk β W_sp
                (dsCasimirKernel β (fourEdgeLink_m53 x₀ 1 2 k a))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
          intro a
          rw [(hds _).1 _ (hbt_props a).2.2]
          have hsq_mean : (1 / 4 : ℝ) ≤ (wilsonExpectation N Lk β W_sp) ^ 2 := by
            have h1 : 0 ≤ wilsonExpectation N Lk β W_sp - 1 / 2 := by linarith only [hmean_W]
            have h2 : 0 ≤ wilsonExpectation N Lk β W_sp + 1 / 2 := by linarith only [hmean_W]
            have hm := mul_nonneg h1 h2
            linarith only [hm,
              (by ring : (wilsonExpectation N Lk β W_sp - 1 / 2) *
                (wilsonExpectation N Lk β W_sp + 1 / 2) =
                (wilsonExpectation N Lk β W_sp) ^ 2 - 1 / 4)]
          have hrew :
              ((-(((N : ℝ) ^ 2 - 1) / (N : ℝ))) * wilsonExpectation N Lk β W_sp) ^ 2 /
                (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
              (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
                (wilsonExpectation N Lk β W_sp) ^ 2 := by
            field_simp [hNr_ne, hN21_ne, ne_of_gt hβ_pos]
          rw [hrew]
          calc ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)
              = (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) * (1 / 4 : ℝ) := by
                  field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
            _ ≤ (((N : ℝ) ^ 2 - 1) / (288 * (N : ℝ) ^ 2 * β ^ 2)) *
                  (wilsonExpectation N Lk β W_sp) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq_mean (by positivity)
        have hsum_ge := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (FourEdgeIdx_m53 k))) =>
          hterm_ge a
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul] at hsum_ge
        have halg :
            ((4 * (2 ^ k - 2) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2 * β ^ 2)) =
              (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
        rw [halg] at hsum_ge
        exact hsum_ge.trans hge
      rcases weightedExpectation_and_variance_pullback_m53 k β
        (continuous_zeroSliceSpatialPlaquette y) with ⟨_, hvar_sp_eq⟩
      have hFsp_cont : Continuous F_sp := (continuous_zeroSliceSpatialPlaquette y).comp hdec_cont
      refine ⟨?_, ?_⟩
      · rw [hvar_sp_eq]
        exact hfluct_sp.trans (pastLinkGibbsFluctSum_le_wilsonVariance _ β hFsp_cont)
      · intro ℓ hℓ1 hℓ_le
        have hFsp_zs : IsZeroSliceSpatialObservable F_sp :=
          hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
        have hes_past :
            ∀ e ∈ (Finset.univ : Finset (FourEdgeIdx_m53 k)).toList.map
              (fourEdgeLink_m53 x₀ 1 2 k),
              IsPastFoldedLink Mfine (0 + ℓ - 1) e := by
          intro e he
          rcases List.mem_map.mp he with ⟨a, _, rfl⟩
          refine IsPastFoldedLink.mono (Nat.zero_le _) ((isPastFoldedLink_zero_iff heven_Lk0 _).mpr ?_)
          have hd0 : (fourEdgeLink_m53 x₀ 1 2 k a).2 ≠ 0 := by
            rcases (hbt_props a).1 with hd | hd <;> rw [hd] <;> decide
          have hx0 : (fourEdgeLink_m53 x₀ 1 2 k a).1 0 = 0 := by
            rw [(hbt_props a).2.1 0 (by decide) (by decide)]
            apply ZMod.val_injective
            rw [ZMod.val_zero]
            dsimp only [x₀, y₀]
            rw [embedRGScaleSite_val_m53]
            simp
          exact ⟨hd0, hx0⟩
        have hfl_block := hfluct_sp.trans
          (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven_Lk0 hℓ1
            (by simpa only [Nat.zero_add] using hℓ_le) _ hes_past β hFsp_cont
            (hpast0_of_zs hFsp_zs))
        have hy0_eq : zeroSliceSpatialPlaquette (N := N) y₀ = zeroSliceSpatialPlaquette y := by
          funext V
          unfold zeroSliceSpatialPlaquette zeroSlicePlaquette12
          dsimp only [y₀]
          rw [Function.update_idem]
        have hm46_per :=
          (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
            (N := N) (M := M)).2.2 hN k heven hM2 hβ_thr hlog
            (show y₀ 0 = 0 by simp [y₀])
        have hm46_os :=
          (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
            (N := N) (M := M)).2.1 k (heven 0) (hM2 0) (le_of_lt hβ_pos)
            (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y₀)
            (zeroSliceSpatialPlaquette_gaugeTransform y₀)
            (continuous_zeroSliceSpatialPlaquette y₀)
        have hvar_sp_ub :
            wilsonVariance N Lk β F_sp ≤
              (20736 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) /
                (288 * (N : ℝ) ^ 2 * β ^ 2) := by
          have hv := hm46_per.2.2.2
          rw [hm46_os.1.2.1, hy0_eq] at hv
          exact hv.trans_eq (by field_simp [hNr_ne, ne_of_gt hβ_pos]; ring)
        exact (sqrt_one_sub_scaled_ratio_m53 ha_sp hab_sp (by positivity)
          (hvar_nn F_sp) hvar_sp_ub hfl_block).2.2
    · intro hk1
      rcases hspoke_ab hk1 with ⟨ha_sp, hcub_lt, hoct_lt⟩
      rcases sixSpokeLink_coords_and_disjoint_m53 hk1 hMs_ge3 y 0 with
        ⟨h6_props, h6_inj, h6_disj⟩
      rcases sixSpoke_and_threeSpoke_timeShifted_cov_sq_ge_m53 (N := N) hN hk1
        heven hM2 hβ_thr hlog y 0 with ⟨hcov_oct_sq, hcov_cub_sq⟩
      have hts0 : ∀ U : GaugeConfig N Lk,
          timeShiftConfig (((0 : ℕ) : ZMod (Lk 0))) U = U := by
        intro U; simpa only [Nat.cast_zero] using timeShiftConfig_zero U
      have hFoct0_eq :
          (fun U : GaugeConfig N Lk =>
            zeroSliceOctahedralScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (((0 : ℕ) : ZMod (Lk 0))) U))) = F_oct := by
        funext U; dsimp only [F_oct, Function.comp_apply]; rw [hts0 U]
      have hFcub0_eq :
          (fun U : GaugeConfig N Lk =>
            zeroSliceCubicScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (((0 : ℕ) : ZMod (Lk 0))) U))) = F_cub := by
        funext U; dsimp only [F_cub, Function.comp_apply]; rw [hts0 U]
      rw [hFoct0_eq] at hcov_oct_sq
      rw [hFcub0_eq] at hcov_cub_sq
      have hFoct_cont : Continuous F_oct :=
        (continuous_zeroSliceOctahedralScalarPlaquette y).comp hdec_cont
      have hFcub_cont : Continuous F_cub :=
        (continuous_zeroSliceCubicScalarPlaquette y).comp hdec_cont
      have hdenom_pos : 0 < 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
      have hfluct_oct :
          (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2) ≤
            pastLinkGibbsFluctSum N Lk
              ((Finset.univ : Finset (SixSpokeIdx_m53 k)).toList.map (sixSpokeLink_m53 k y 0))
              β F_oct := by
        have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ_pos
          (sixSpokeLink_m53 k y 0) h6_inj h6_disj hFoct_cont
        have hterm : ∀ idx : SixSpokeIdx_m53 k,
            ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
              (wilsonCovariance N Lk β F_oct
                (dsCasimirKernel β (sixSpokeLink_m53 k y 0 idx))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
          intro idx
          calc ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)
              = (((N : ℝ) ^ 2 - 1) / (6 * (N : ℝ))) ^ 2 /
                  (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
                  field_simp [hNr_ne, hN21_ne, ne_of_gt hβ_pos]; ring
            _ ≤ (wilsonCovariance N Lk β F_oct
                  (dsCasimirKernel β (sixSpokeLink_m53 k y 0 idx))) ^ 2 /
                  (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) :=
                div_le_div_of_nonneg_right (hcov_oct_sq idx) (le_of_lt hdenom_pos)
        have hsum_ge := Finset.sum_le_sum
          fun idx (_ : idx ∈ (Finset.univ : Finset (SixSpokeIdx_m53 k))) => hterm idx
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
        have halg :
            ((3 * (2 * (2 ^ k - 1)) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) =
            (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
          field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
        rw [halg] at hsum_ge
        exact hsum_ge.trans hge
      have h3_inj : Function.Injective (threeSpokeLink_m53 k y 0) := by
        intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
        have h : (i₁, false, s₁) = (i₂, false, s₂) := h6_inj heq
        have h1 : i₁ = i₂ := congrArg Prod.fst h
        have h2 : s₁ = s₂ := congrArg (fun p : Fin 3 × Bool × Fin (2 ^ k - 1) => p.2.2) h
        subst h1; subst h2; rfl
      have h3_disj : ∀ a b : ThreeSpokeIdx_m53 k, a ≠ b →
          sharedIncidentPlaquettes (threeSpokeLink_m53 k y 0 a) (threeSpokeLink_m53 k y 0 b) = ∅ := by
        intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ hne
        refine h6_disj (i₁, false, s₁) (i₂, false, s₂) fun h => hne ?_
        have h1 : i₁ = i₂ := congrArg Prod.fst h
        have h2 : s₁ = s₂ := congrArg (fun p : Fin 3 × Bool × Fin (2 ^ k - 1) => p.2.2) h
        subst h1; subst h2; rfl
      have hfluct_cub :
          (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (864 * (N : ℝ) ^ 2 * β ^ 2) ≤
            pastLinkGibbsFluctSum N Lk
              ((Finset.univ : Finset (ThreeSpokeIdx_m53 k)).toList.map (threeSpokeLink_m53 k y 0))
              β F_cub := by
        have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ_pos
          (threeSpokeLink_m53 k y 0) h3_inj h3_disj hFcub_cont
        have hterm : ∀ idx : ThreeSpokeIdx_m53 k,
            ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
              (wilsonCovariance N Lk β F_cub
                (dsCasimirKernel β (threeSpokeLink_m53 k y 0 idx))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
          intro idx
          calc ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)
              = (((N : ℝ) ^ 2 - 1) / (3 * (N : ℝ))) ^ 2 /
                  (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
                  field_simp [hNr_ne, hN21_ne, ne_of_gt hβ_pos]; ring
            _ ≤ (wilsonCovariance N Lk β F_cub
                  (dsCasimirKernel β (threeSpokeLink_m53 k y 0 idx))) ^ 2 /
                  (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) :=
                div_le_div_of_nonneg_right (hcov_cub_sq idx) (le_of_lt hdenom_pos)
        have hsum_ge := Finset.sum_le_sum
          fun idx (_ : idx ∈ (Finset.univ : Finset (ThreeSpokeIdx_m53 k))) => hterm idx
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul] at hsum_ge
        have halg :
            ((3 * (2 ^ k - 1) : ℕ) : ℝ) *
              (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) =
            (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (864 * (N : ℝ) ^ 2 * β ^ 2) := by
          rw [Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
        rw [halg] at hsum_ge
        exact hsum_ge.trans hge
      rcases weightedExpectation_and_variance_pullback_m53 k β
        (continuous_zeroSliceCubicScalarPlaquette y) with ⟨_, hvar_cub_eq⟩
      rcases weightedExpectation_and_variance_pullback_m53 k β
        (continuous_zeroSliceOctahedralScalarPlaquette y) with ⟨_, hvar_oct_eq⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hvar_cub_eq]
        exact hfluct_cub.trans (pastLinkGibbsFluctSum_le_wilsonVariance _ β hFcub_cont)
      · rw [hvar_oct_eq]
        exact hfluct_oct.trans (pastLinkGibbsFluctSum_le_wilsonVariance _ β hFoct_cont)
      · intro ℓ hℓ1 hℓ_le
        have h6_past : ∀ idx : SixSpokeIdx_m53 k,
            IsPastFoldedLink Mfine (0 + ℓ - 1) (sixSpokeLink_m53 k y 0 idx) := by
          intro idx
          refine IsPastFoldedLink.mono (Nat.zero_le _)
            ((isPastFoldedLink_zero_iff heven_Lk0 _).mpr ?_)
          refine ⟨by rw [(h6_props idx).1]; exact Fin.succ_ne_zero idx.1, ?_⟩
          rw [(h6_props idx).2.1 0 (Fin.succ_ne_zero idx.1).symm]
          dsimp only [shiftSiteN]
          apply ZMod.val_injective
          rw [ZMod.val_zero, embedRGScaleSite_val_m53]
          simp
        have hes6_past :
            ∀ e ∈ (Finset.univ : Finset (SixSpokeIdx_m53 k)).toList.map (sixSpokeLink_m53 k y 0),
              IsPastFoldedLink Mfine (0 + ℓ - 1) e := by
          intro e he; rcases List.mem_map.mp he with ⟨idx, _, rfl⟩; exact h6_past idx
        have hes3_past :
            ∀ e ∈ (Finset.univ : Finset (ThreeSpokeIdx_m53 k)).toList.map
              (threeSpokeLink_m53 k y 0),
              IsPastFoldedLink Mfine (0 + ℓ - 1) e := by
          intro e he; rcases List.mem_map.mp he with ⟨⟨i, s⟩, _, rfl⟩; exact h6_past (i, false, s)
        have hfl_cub_blk := hfluct_cub.trans
          (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven_Lk0 hℓ1
            (by simpa only [Nat.zero_add] using hℓ_le) _ hes3_past β hFcub_cont
            (hpast0_of_zs (hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y))))
        have hfl_oct_blk := hfluct_oct.trans
          (pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven_Lk0 hℓ1
            (by simpa only [Nat.zero_add] using hℓ_le) _ hes6_past β hFoct_cont
            (hpast0_of_zs
              (hm46_1.1 (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y))))
        -- Variance ceilings `≤ (2 * 256^k * exp(stage1CancelRate N)) / β²`:
        rcases octahedral_and_cubic_timeShifted_variance_le_m53
          hN k heven hM2 hβ_thr hlog y 0 with ⟨hv_cub0, hv_oct0⟩
        rw [hFcub0_eq] at hv_cub0
        rw [hFoct0_eq] at hv_oct0
        have hv_cub_scaled :
            wilsonVariance N Lk β F_cub ≤
              (1728 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) /
                (864 * (N : ℝ) ^ 2 * β ^ 2) := by
          refine hv_cub0.trans_eq ?_
          field_simp [hNr_ne, ne_of_gt hβ_pos]
          ring
        have hv_oct_scaled :
            wilsonVariance N Lk β F_oct ≤
              (3456 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          refine hv_oct0.trans_eq ?_
          field_simp [hNr_ne, ne_of_gt hβ_pos]
          ring
        exact ⟨(sqrt_one_sub_scaled_ratio_m53 ha_sp hcub_lt (by positivity)
            (hvar_nn F_cub) hv_cub_scaled hfl_cub_blk).2.2,
          (sqrt_one_sub_scaled_ratio_m53 ha_sp hoct_lt (by positivity)
            (hvar_nn F_oct) hv_oct_scaled hfl_oct_blk).2.2⟩

/-- **Section 1 Public Theorem — Direct Matrix Trace–Frobenius Inequality, Stokes-Area-Free
`N`-Cancelled `O_N((R² + S²) / β)` Cylinder-Wall Loop Smoothness, Unified UV–IR
`min(O_N(64^m · 256^r / β²), O_N(4^m · 16^r / β))` Dirichlet Envelope, and Full 4-Edge / 3-Spoke /
6-Spoke (`2×` / `3×` / `6×`) Static Coarse Variance & Collar Amplification**:
1. **Universal Complex Matrix Trace–Frobenius Bounds**:
   For every `X, Y : Matrix (Fin N) (Fin N) ℂ`,
   `(X.trace.re - Y.trace.re)² ≤ N · frobNormSq (X - Y)` and
   `(X.trace.re / N - Y.trace.re / N)² ≤ frobNormSq (X - Y) / N`.
2. **Stokes-Area-Free `N`-Cancelled `O_N((R² + S²) / β)` Loop Smoothness & Unified UV–IR
   Intermediate-Scale Coarse Dirichlet Envelope**:
   - Every `R × S` spatial rectangular Wilson loop (`μ ≠ 0`, `ν ≠ 0`) on an even 4D torus
     `L α = 2 M_half α` (`2 ≤ M_half α`, `1 ≤ β`, `ln β ≤ L i.succ`) satisfies
     `𝔼_β[(W_{R × S}(U) - W_{R × S}(timeShiftConfig 1 U))²] ≤ (96 · (R² + S²) · exp(c₁(N)/6)) / β`;
   - Across every dyadic RG split `(m, r : ℕ)`, all three local `0^{++}` observables
     `O ∈ {zeroSliceSpatialPlaquette y, zeroSliceCubicScalarPlaquette y, zeroSliceOctahedralScalarPlaquette y}`
     satisfy the unified UV–IR coarse temporal Dirichlet envelope
     `coarseUnitStepDirichletEnergy w_r (O ∘ pureRGDecimate m) ≤ min ((4608 · 64^m · 256^r · exp(c₁(N)/6)) / β²) ((192 · 4^m · 16^r · exp(c₁(N)/6)) / β)`,
     and `sliceZeroMomentumOctahedralClover 0` satisfies the `V_{3,c}`-scaled `min` envelope.
3. **Arbitrary-Torus Structural 4-Edge Static Coarse Variance Bound & `2×` / `3×` / `6×`
   Multi-Spoke Static Coarse Variance and `β`-Free Collar Contraction Amplification**:
   - On **every** 4D torus `M` (`∀ α, 2 ≤ M α`, even or odd `M 0`!) and `0 < β` (`2 ≤ k`),
     `(((2^k - 2) · (N² - 1) · (𝔼_{w_k}[P_y])²) / (72 N² β²)) ≤ Var_{w_k}(P_y)`;
   - In the multiscale weak-coupling regime, full 4-edge (`4 · (2^k - 2)` links, `2 ≤ k`),
     3-spoke cubic (`3 · (2^k - 1)` links, `1 ≤ k`), and 6-spoke 3D octahedral (`6 · (2^k - 1)`
     links, `1 ≤ k`) Casimir summation sharpens both static coarse variance floors and
     `(M, β, ℓ)`-independent `blockFoldedTransfer` collar contraction factors by `2×`, `3×`, and
     `6×` (while dropping `3 ≤ M_half i.succ` to `2 ≤ M_half α`). -/
theorem directTraceCylinderWall_and_multiSpoke_staticVariance_amplification
    {N : ℕ} :
    (∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      (X.trace.re - Y.trace.re) ^ 2 ≤ (N : ℝ) * frobNormSq (X - Y) ∧
      (X.trace.re / (N : ℝ) - Y.trace.re / (N : ℝ)) ^ 2 ≤ frobNormSq (X - Y) / (N : ℝ)) ∧
    ((2 ≤ N →
        ∀ {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)],
          (∀ α : Fin 4, L α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
          ∀ (x₀ : Site4D L) {μ ν : Fin 4}, μ ≠ 0 → ν ≠ 0 →
          ∀ (R S : ℕ),
            wilsonExpectation N L β
              (fun U =>
                (planarRectWilsonLoopRe x₀ μ ν R S U -
                  planarRectWilsonLoopRe x₀ μ ν R S
                    (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) ≤
              (96 * ((R : ℝ) ^ 2 + (S : ℝ) ^ 2) * Real.exp (stage1CancelRate N / 6)) / β) ∧
      (2 ≤ N →
        ∀ (m r : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (m + r) M i.succ : ℕ) : ℝ)) →
            let M_m := rgScaleLattice m M
            let w_r :=
              iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
            let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
            let B_env : ℝ :=
              min
                ((4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r) *
                  Real.exp (stage1CancelRate N / 6)) / β ^ 2)
                ((192 * ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r) *
                  Real.exp (stage1CancelRate N / 6)) / β)
            (∀ y : Site4D M,
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceSpatialPlaquette y ∘ pureRGDecimate m) ≤ B_env ∧
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate m) ≤ B_env ∧
              coarseUnitStepDirichletEnergy w_r
                (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate m) ≤ B_env) ∧
            coarseUnitStepDirichletEnergy w_r
              (sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) ∘
                pureRGDecimate m) ≤
              V3_c * B_env)) ∧
    ((2 ≤ N →
        ∀ {k : ℕ}, 2 ≤ k →
        ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, 2 ≤ M α) →
          ∀ {β : ℝ}, 0 < β →
          ∀ (y : Site4D M),
            let wk :=
              iteratedPushWeight k
                (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
            (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) *
                (weightedExpectation wk (zeroSliceSpatialPlaquette (N := N) y)) ^ 2) /
              (72 * (N : ℝ) ^ 2 * β ^ 2) ≤
            weightedVariance wk (zeroSliceSpatialPlaquette (N := N) y)) ∧
      (2 ≤ N →
        (∀ {k : ℕ}, 2 ≤ k →
          0 < sharpenedSpatialPlaquetteCollarContractionFactor N k ∧
          sharpenedSpatialPlaquetteCollarContractionFactor N k < 1) ∧
        (∀ {k : ℕ}, 1 ≤ k →
          0 < sharpenedCubicGlueballCollarContractionFactor N k ∧
          sharpenedCubicGlueballCollarContractionFactor N k < 1 ∧
          0 < sharpenedOctahedralGlueballCollarContractionFactor N k ∧
          sharpenedOctahedralGlueballCollarContractionFactor N k < 1) ∧
        (∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          ∀ (y : Site4D M),
            let Lk := rgScaleLattice k M
            let Mfine : ℕ := 2 ^ k * M_half 0
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
            let F_sp : GaugeConfig N Lk → ℝ := zeroSliceSpatialPlaquette y ∘ pureRGDecimate k
            let F_cub : GaugeConfig N Lk → ℝ :=
              zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k
            let F_oct : GaugeConfig N Lk → ℝ :=
              zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
            (2 ≤ k →
              (((2 ^ k - 2 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (288 * (N : ℝ) ^ 2 * β ^ 2) ≤
                weightedVariance wk (zeroSliceSpatialPlaquette (N := N) y) ∧
              ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
                (1 - (sharpenedSpatialPlaquetteCollarContractionFactor N k) ^ 2) *
                    wilsonVariance N Lk β F_sp ≤
                  wilsonExpectation N Lk β
                    (fun U => (F_sp U - blockFoldedTransfer Mfine 0 β ℓ F_sp U) ^ 2)) ∧
            (1 ≤ k →
              (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (864 * (N : ℝ) ^ 2 * β ^ 2) ≤
                weightedVariance wk (zeroSliceCubicScalarPlaquette (N := N) y) ∧
              (((2 ^ k - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2) ≤
                weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
              ∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
                (1 - (sharpenedCubicGlueballCollarContractionFactor N k) ^ 2) *
                    wilsonVariance N Lk β F_cub ≤
                  wilsonExpectation N Lk β
                    (fun U => (F_cub U - blockFoldedTransfer Mfine 0 β ℓ F_cub U) ^ 2) ∧
                (1 - (sharpenedOctahedralGlueballCollarContractionFactor N k) ^ 2) *
                    wilsonVariance N Lk β F_oct ≤
                  wilsonExpectation N Lk β
                    (fun U => (F_oct U - blockFoldedTransfer Mfine 0 β ℓ F_oct U) ^ 2))))) :=
  ⟨fun X Y =>
      ⟨matrix_trace_re_sub_sq_le_dim_mul_frobNormSq_m53 X Y,
       matrix_normTrace_re_sub_sq_le_frobNormSq_div_m53 X Y⟩,
   ⟨fun hN _ _ _ hev hM2 _ hβ1 hlog x₀ _ _ hμ hν R S =>
      planarRectWilsonLoopRe_directTrace_unitTimeShift_diff_sq_le_m53
        hN hev hM2 hβ1 hlog x₀ hμ hν R S,
    fun hN m r _ _ _ hev hM2 _ hβ1 hlog =>
      intermediateScale_directTrace_and_min_dirichlet_le_m53 hN m r hev hM2 hβ1 hlog⟩,
   ⟨fun hN _ hk2 _ _ hM2 _ hβ y =>
      structural_fourEdge_staticVariance_le_m53 hN hk2 hM2 hβ y,
    fun hN => sharpened_multiSpoke_staticVariance_and_collarContraction_m53 hN⟩⟩


/-! ## Section 2: Constructive Arbitrary-Coefficient (`∀ c⁺, c⁻`), Multi-Site, Joint Two-Slice
(`{x_0 = k₀, x_0 = 2 M_fine - k₀}`) Intermediate-Scale `2^r` Collar Conditional-Variance Ratio
Coercivity and `|S|`-Free, 4D-Volume-Uniform Schur `ℓ² → ℓ²` Spatial-Clustering Upgrade -/

private def periodicAxisSublattice_m53 (d m : ℕ) : Finset (ZMod m) :=
  (Finset.univ : Finset (Fin (m / d))).image (fun a => ((d * a.1 : ℕ) : ZMod m))

private theorem periodicAxisSublattice_card_and_sep_m53
    {d m : ℕ} [NeZero m] (hd1 : 1 ≤ d) :
    (periodicAxisSublattice_m53 d m).card = m / d ∧
    ∀ u₁ ∈ periodicAxisSublattice_m53 d m,
      ∀ u₂ ∈ periodicAxisSublattice_m53 d m,
        u₁ ≠ u₂ → d ≤ torusAxisDist (u₁ - u₂) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hinj : Function.Injective (fun a : Fin (m / d) => ((d * a.1 : ℕ) : ZMod m)) := by
    intro a₁ a₂ heq
    have hlt1 : d * a₁.1 < m := by
      have ha1 : a₁.1 + 1 ≤ m / d := a₁.2
      have hmul : d * (a₁.1 + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d ha1
      have hmul_eq : d * (a₁.1 + 1) = d * a₁.1 + d := by ring
      have hdiv : d * (m / d) ≤ m := Nat.mul_div_le m d
      omega
    have hlt2 : d * a₂.1 < m := by
      have ha2 : a₂.1 + 1 ≤ m / d := a₂.2
      have hmul : d * (a₂.1 + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d ha2
      have hmul_eq : d * (a₂.1 + 1) = d * a₂.1 + d := by ring
      have hdiv : d * (m / d) ≤ m := Nat.mul_div_le m d
      omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) hv)
  have hcard : (periodicAxisSublattice_m53 d m).card = m / d := by
    unfold periodicAxisSublattice_m53
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hne
  unfold periodicAxisSublattice_m53 at hu₁ hu₂
  rcases Finset.mem_image.mp hu₁ with ⟨a₁, _, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨a₂, _, rfl⟩
  have hne_a : a₁.1 ≠ a₂.1 :=
    fun h => hne (congrArg (fun a : Fin (m / d) => ((d * a.1 : ℕ) : ZMod m)) (Fin.ext h))
  have hdiv_le : d * (m / d) ≤ m := Nat.mul_div_le m d
  have hord : ∀ {p q : Fin (m / d)}, p.1 < q.1 →
      d ≤ torusAxisDist (((d * q.1 : ℕ) : ZMod m) - ((d * p.1 : ℕ) : ZMod m)) ∧
      d ≤ torusAxisDist (((d * p.1 : ℕ) : ZMod m) - ((d * q.1 : ℕ) : ZMod m)) := by
    intro p q hpq
    have hdiff_ge : d ≤ d * (q.1 - p.1) := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * (q.1 - p.1) := Nat.mul_le_mul_left d (by omega)
    have hq_le : q.1 + 1 ≤ m / d := q.2
    have hdiff_le : d * (q.1 - p.1) ≤ m - d := by
      have h1 : q.1 - p.1 + 1 ≤ m / d := by omega
      have h2 : d * (q.1 - p.1 + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d h1
      have h3 : d * (q.1 - p.1 + 1) = d * (q.1 - p.1) + d := by ring
      omega
    have hdiff_lt : d * (q.1 - p.1) < m := by omega
    have hsub_qp :
        ((d * q.1 : ℕ) : ZMod m) - ((d * p.1 : ℕ) : ZMod m) =
          ((d * (q.1 - p.1) : ℕ) : ZMod m) := by
      have hnat : d * p.1 + d * (q.1 - p.1) = d * q.1 := by
        rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hpq)]
      have hcast :
          ((d * p.1 : ℕ) : ZMod m) + ((d * (q.1 - p.1) : ℕ) : ZMod m) =
            ((d * q.1 : ℕ) : ZMod m) := by
        rw [← Nat.cast_add, hnat]
      calc ((d * q.1 : ℕ) : ZMod m) - ((d * p.1 : ℕ) : ZMod m)
          = (((d * p.1 : ℕ) : ZMod m) + ((d * (q.1 - p.1) : ℕ) : ZMod m)) -
              ((d * p.1 : ℕ) : ZMod m) := by rw [hcast]
        _ = ((d * (q.1 - p.1) : ℕ) : ZMod m) := by ring
    have hsub_pq :
        ((d * p.1 : ℕ) : ZMod m) - ((d * q.1 : ℕ) : ZMod m) =
          ((m - d * (q.1 - p.1) : ℕ) : ZMod m) := by
      have hnat : d * q.1 + (m - d * (q.1 - p.1)) = d * p.1 + m := by
        have h1 : d * p.1 + d * (q.1 - p.1) = d * q.1 := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hpq)]
        omega
      have hcast :
          ((d * q.1 : ℕ) : ZMod m) + ((m - d * (q.1 - p.1) : ℕ) : ZMod m) =
            ((d * p.1 : ℕ) : ZMod m) + ((m : ℕ) : ZMod m) := by
        rw [← Nat.cast_add, ← Nat.cast_add, hnat]
      rw [ZMod.natCast_self, add_zero] at hcast
      calc ((d * p.1 : ℕ) : ZMod m) - ((d * q.1 : ℕ) : ZMod m)
          = (((d * q.1 : ℕ) : ZMod m) + ((m - d * (q.1 - p.1) : ℕ) : ZMod m)) -
              ((d * q.1 : ℕ) : ZMod m) := by rw [hcast]
        _ = ((m - d * (q.1 - p.1) : ℕ) : ZMod m) := by ring
    refine ⟨?_, ?_⟩
    · rw [hsub_qp]; unfold torusAxisDist
      rw [ZMod.val_natCast_of_lt hdiff_lt]
      exact le_min hdiff_ge (by omega)
    · rw [hsub_pq]; unfold torusAxisDist
      have hcomp_lt : m - d * (q.1 - p.1) < m := by omega
      rw [ZMod.val_natCast_of_lt hcomp_lt]
      exact le_min (by omega) (by omega)
  rcases lt_or_gt_of_ne hne_a with hlt | hgt
  · exact (hord hlt).2
  · exact (hord hgt).1

private def periodicCoarseSublattice_m53 (d : ℕ) (M : Fin 4 → ℕ) :
    Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) :=
  (periodicAxisSublattice_m53 d (M 1)) ×ˢ
    ((periodicAxisSublattice_m53 d (M 2)) ×ˢ (periodicAxisSublattice_m53 d (M 3)))

private theorem periodicCoarseSublattice_card_and_sep_m53
    {d : ℕ} (hd1 : 1 ≤ d) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)] :
    IsCoarseLInfSeparated d (periodicCoarseSublattice_m53 d M) ∧
    (periodicCoarseSublattice_m53 d M).card = (M 1 / d) * (M 2 / d) * (M 3 / d) := by
  rcases periodicAxisSublattice_card_and_sep_m53 (d := d) (m := M 1) hd1 with ⟨hc1, hs1⟩
  rcases periodicAxisSublattice_card_and_sep_m53 (d := d) (m := M 2) hd1 with ⟨hc2, hs2⟩
  rcases periodicAxisSublattice_card_and_sep_m53 (d := d) (m := M 3) hd1 with ⟨hc3, hs3⟩
  refine ⟨?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    unfold periodicCoarseSublattice_m53 at hz₁ hz₂
    rw [Finset.mem_product, Finset.mem_product] at hz₁ hz₂
    by_cases h1 : z₁.1 ≠ z₂.1
    · exact Or.inl (hs1 z₁.1 hz₁.1 z₂.1 hz₂.1 h1)
    · have h1_eq : z₁.1 = z₂.1 := not_ne_iff.mp h1
      by_cases h2 : z₁.2.1 ≠ z₂.2.1
      · exact Or.inr (Or.inl (hs2 z₁.2.1 hz₁.2.1 z₂.2.1 hz₂.2.1 h2))
      · have h2_eq : z₁.2.1 = z₂.2.1 := not_ne_iff.mp h2
        have h3 : z₁.2.2 ≠ z₂.2.2 := by
          intro h3
          exact hne (Prod.ext h1_eq (Prod.ext h2_eq h3))
        exact Or.inr (Or.inr (hs3 z₁.2.2 hz₁.2.2 z₂.2.2 hz₂.2.2 h3))
  · unfold periodicCoarseSublattice_m53
    rw [Finset.card_product, Finset.card_product, hc1, hc2, hc3, Nat.mul_assoc]

private theorem fine_axis_gap_of_coarse_axis_dist_m53
    {r m L_ax w d : ℕ} [NeZero m] [NeZero L_ax]
    (hr1 : 1 ≤ r) (hw1 : 1 ≤ w) (hwd : w + 1 ≤ d)
    (hL_ax : L_ax = 2 ^ r * m)
    {u₁ u₂ : ZMod m} (hdist : d ≤ torusAxisDist (u₁ - u₂))
    {x₁ x₂ α_off : ZMod L_ax} {a₁ a₂ : ℕ}
    (ha₁ : a₁ ≤ w * 2 ^ r) (ha₂ : a₂ ≤ w * 2 ^ r)
    (hx₁ : x₁ + α_off = ((2 ^ r * u₁.val : ℕ) : ZMod L_ax) + ((a₁ : ℕ) : ZMod L_ax))
    (hx₂ : x₂ + α_off = ((2 ^ r * u₂.val : ℕ) : ZMod L_ax) + ((a₂ : ℕ) : ZMod L_ax)) :
    x₁ ≠ x₂ ∧ x₁ ≠ x₂ + 1 ∧ x₂ ≠ x₁ + 1 := by
  let R : ℕ := 2 ^ r
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
  let v : ℕ := (u₁ - u₂).val
  have hv_lt : v < m := ZMod.val_lt (u₁ - u₂)
  unfold torusAxisDist at hdist
  have hv_ge : w + 1 ≤ v := le_trans hwd (le_trans hdist (min_le_left _ _))
  have hv_le : v ≤ m - (w + 1) := by
    have h1 : w + 1 ≤ m - v := le_trans hwd (le_trans hdist (min_le_right _ _))
    omega
  have hm_ge : 2 * (w + 1) ≤ m := by omega
  have hembed_diff :
      ((R * u₁.val : ℕ) : ZMod L_ax) - ((R * u₂.val : ℕ) : ZMod L_ax) =
        ((R * v : ℕ) : ZMod L_ax) := by
    have hmod_eq : (v + u₂.val) % m = u₁.val := by
      rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        sub_add_cancel]
    have hdiv_mod : m * ((v + u₂.val) / m) + u₁.val = v + u₂.val := by
      have h := Nat.div_add_mod (v + u₂.val) m
      rwa [hmod_eq] at h
    have hmul : L_ax * ((v + u₂.val) / m) + R * u₁.val = R * v + R * u₂.val := by
      calc L_ax * ((v + u₂.val) / m) + R * u₁.val
          = R * (m * ((v + u₂.val) / m) + u₁.val) := by
              rw [hL_ax]; dsimp only [R]; ring
        _ = R * (v + u₂.val) := congrArg (R * ·) hdiv_mod
        _ = R * v + R * u₂.val := by ring
    have hcast :
        ((L_ax : ℕ) : ZMod L_ax) * (((v + u₂.val) / m : ℕ) : ZMod L_ax) +
          ((R * u₁.val : ℕ) : ZMod L_ax) =
        ((R * v : ℕ) : ZMod L_ax) + ((R * u₂.val : ℕ) : ZMod L_ax) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, hmul]
    rw [ZMod.natCast_self, zero_mul, zero_add] at hcast
    calc ((R * u₁.val : ℕ) : ZMod L_ax) - ((R * u₂.val : ℕ) : ZMod L_ax)
        = (((R * v : ℕ) : ZMod L_ax) + ((R * u₂.val : ℕ) : ZMod L_ax)) -
            ((R * u₂.val : ℕ) : ZMod L_ax) := by rw [hcast]
      _ = ((R * v : ℕ) : ZMod L_ax) := by ring
  let K : ℕ := R * v + a₁ + (w * R - a₂)
  have hdiff_K :
      (x₁ - x₂) + ((w * R : ℕ) : ZMod L_ax) = ((K : ℕ) : ZMod L_ax) := by
    have hsub_a : ((w * R : ℕ) : ZMod L_ax) - ((a₂ : ℕ) : ZMod L_ax) =
        ((w * R - a₂ : ℕ) : ZMod L_ax) := by
      have hn : a₂ + (w * R - a₂) = w * R := Nat.add_sub_of_le ha₂
      have hc : ((a₂ : ℕ) : ZMod L_ax) + ((w * R - a₂ : ℕ) : ZMod L_ax) =
          ((w * R : ℕ) : ZMod L_ax) := by rw [← Nat.cast_add, hn]
      calc ((w * R : ℕ) : ZMod L_ax) - ((a₂ : ℕ) : ZMod L_ax)
          = (((a₂ : ℕ) : ZMod L_ax) + ((w * R - a₂ : ℕ) : ZMod L_ax)) -
              ((a₂ : ℕ) : ZMod L_ax) := by rw [hc]
        _ = ((w * R - a₂ : ℕ) : ZMod L_ax) := by ring
    calc (x₁ - x₂) + ((w * R : ℕ) : ZMod L_ax)
        = ((x₁ + α_off) - (x₂ + α_off)) + ((w * R : ℕ) : ZMod L_ax) := by ring
      _ = ((((R * u₁.val : ℕ) : ZMod L_ax) + ((a₁ : ℕ) : ZMod L_ax)) -
            (((R * u₂.val : ℕ) : ZMod L_ax) + ((a₂ : ℕ) : ZMod L_ax))) +
            ((w * R : ℕ) : ZMod L_ax) := by rw [hx₁, hx₂]
      _ = (((R * u₁.val : ℕ) : ZMod L_ax) - ((R * u₂.val : ℕ) : ZMod L_ax)) +
            ((a₁ : ℕ) : ZMod L_ax) +
            (((w * R : ℕ) : ZMod L_ax) - ((a₂ : ℕ) : ZMod L_ax)) := by ring
      _ = ((R * v : ℕ) : ZMod L_ax) + ((a₁ : ℕ) : ZMod L_ax) +
            ((w * R - a₂ : ℕ) : ZMod L_ax) := by rw [hembed_diff, hsub_a]
      _ = ((K : ℕ) : ZMod L_ax) := by
            dsimp only [K]; rw [Nat.cast_add, Nat.cast_add]
  have hK_gt : w * R + 1 < K := by
    have h1 : R * (w + 1) ≤ R * v := Nat.mul_le_mul_left R hv_ge
    have h2 : R * (w + 1) = w * R + R := by ring
    dsimp only [K]
    omega
  have hK_lt : K < L_ax + (w * R - 1) := by
    have h1 : R * v ≤ R * (m - (w + 1)) := Nat.mul_le_mul_left R hv_le
    have h2 : R * (m - (w + 1)) + R * (w + 1) = L_ax := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), hL_ax]
    have h3 : R * (w + 1) = w * R + R := by ring
    have hwR_ge2 : 2 ≤ w * R := by
      calc 2 = 1 * 2 := by decide
        _ ≤ w * R := Nat.mul_le_mul hw1 hR2
    dsimp only [K]
    have ha1_le : a₁ ≤ w * R := ha₁
    have ha2_le : w * R - a₂ ≤ w * R := Nat.sub_le _ _
    omega
  have hL_gt : w * R + 1 < L_ax := by
    have h1 : R * (2 * (w + 1)) ≤ L_ax := by
      rw [hL_ax]; exact Nat.mul_le_mul_left R hm_ge
    have h2 : R * (2 * (w + 1)) = 2 * (w * R) + 2 * R := by ring
    omega
  have hK_ne : ∀ t : ℕ, w * R - 1 ≤ t → t ≤ w * R + 1 →
      ((K : ℕ) : ZMod L_ax) ≠ ((t : ℕ) : ZMod L_ax) := by
    intro t ht_lo ht_hi heq
    have ht_lt_L : t < L_ax := lt_of_le_of_lt ht_hi hL_gt
    have hv_eq := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ht_lt_L] at hv_eq
    by_cases hKL : K < L_ax
    · rw [ZMod.val_natCast_of_lt hKL] at hv_eq
      omega
    · have hKL' : L_ax ≤ K := not_lt.mp hKL
      have hsub_lt : K - L_ax < t := by omega
      have hK_split : K = (K - L_ax) + L_ax := by omega
      have hcast_K : ((K : ℕ) : ZMod L_ax) = ((K - L_ax : ℕ) : ZMod L_ax) := by
        conv_lhs => rw [hK_split]
        rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have hv2 := congrArg ZMod.val (hcast_K.symm.trans heq)
      rw [ZMod.val_natCast_of_lt (lt_trans hsub_lt ht_lt_L),
        ZMod.val_natCast_of_lt ht_lt_L] at hv2
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine hK_ne (w * R) (by omega) (by omega) ?_
    rw [← hdiff_K, h, sub_self, zero_add]
  · intro h
    refine hK_ne (w * R + 1) (by omega) (le_refl _) ?_
    rw [← hdiff_K, h, Nat.cast_add, Nat.cast_one]
    ring
  · intro h
    have hwR_ge1 : 1 ≤ w * R := le_trans (by decide) (Nat.mul_le_mul hw1 hR2)
    refine hK_ne (w * R - 1) (le_refl _) (by omega) ?_
    have hadd1 : ((w * R - 1 : ℕ) : ZMod L_ax) + 1 = ((w * R : ℕ) : ZMod L_ax) := by
      have hn : (w * R - 1) + 1 = w * R := Nat.sub_add_cancel hwR_ge1
      calc ((w * R - 1 : ℕ) : ZMod L_ax) + 1
          = ((w * R - 1 : ℕ) : ZMod L_ax) + ((1 : ℕ) : ZMod L_ax) := by rw [Nat.cast_one]
        _ = ((w * R : ℕ) : ZMod L_ax) := by rw [← Nat.cast_add, hn]
    rw [← hdiff_K, h]
    calc (x₁ - (x₁ + 1)) + ((w * R : ℕ) : ZMod L_ax)
        = (((w * R - 1 : ℕ) : ZMod L_ax) + 1) - 1 := by rw [hadd1]; ring
      _ = ((w * R - 1 : ℕ) : ZMod L_ax) := by ring

private theorem lineHolonomy_congr_links_m53
    {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (σ : Fin 4) (m : ℕ)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ j < m, U₁ (shiftSiteN z σ j, σ) = U₂ (shiftSiteN z σ j, σ)) :
    lineHolonomy z σ m U₁ = lineHolonomy z σ m U₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [lineHolonomy]
      rw [ih (fun j hj => heq j (Nat.lt_succ_of_lt hj)),
        heq m (Nat.lt_succ_self m)]

private theorem planarRectWilsonLoopRe_congr_box_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) (R S : ℕ)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L,
      (e.2 = μ ∨ e.2 = ν) →
      (∀ α : Fin 4, α ≠ μ → α ≠ ν → e.1 α = x₀ α) →
      (∀ α : Fin 4, ∃ j ≤ max R S, e.1 α = x₀ α + ((j : ℕ) : ZMod (L α))) →
        U₁ e = U₂ e) :
    planarRectWilsonLoopRe x₀ μ ν R S U₁ = planarRectWilsonLoopRe x₀ μ ν R S U₂ := by
  have hbot : ∀ j < R, U₁ (shiftSiteN x₀ μ j, μ) = U₂ (shiftSiteN x₀ μ j, μ) := by
    intro j hj
    refine heq _ (Or.inl rfl)
      (fun α hαμ _ => shiftSiteN_coord_other_m53 x₀ μ α hαμ j) ?_
    intro α
    dsimp only
    by_cases hα : α = μ
    · subst hα
      exact ⟨j, le_trans (le_of_lt hj) (le_max_left R S), shiftSiteN_coord_self_m53 x₀ α j⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [shiftSiteN_coord_other_m53 x₀ μ α hα j, Nat.cast_zero, add_zero]
  have hright : ∀ j < S,
      U₁ (shiftSiteN (shiftSiteN x₀ μ R) ν j, ν) =
        U₂ (shiftSiteN (shiftSiteN x₀ μ R) ν j, ν) := by
    intro j hj
    refine heq _ (Or.inr rfl)
      (fun α hαμ hαν => by
        dsimp only
        rw [shiftSiteN_coord_other_m53 _ ν α hαν j, shiftSiteN_coord_other_m53 x₀ μ α hαμ R]) ?_
    intro α
    dsimp only
    by_cases hαν : α = ν
    · subst hαν
      refine ⟨j, le_trans (le_of_lt hj) (le_max_right R S), ?_⟩
      rw [shiftSiteN_coord_self_m53, shiftSiteN_coord_other_m53 x₀ μ α hμν.symm R]
    · by_cases hαμ : α = μ
      · subst hαμ
        refine ⟨R, le_max_left R S, ?_⟩
        rw [shiftSiteN_coord_other_m53 _ ν α hαν j, shiftSiteN_coord_self_m53]
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [shiftSiteN_coord_other_m53 _ ν α hαν j,
          shiftSiteN_coord_other_m53 x₀ μ α hαμ R, Nat.cast_zero, add_zero]
  have htop : ∀ j < R,
      U₁ (shiftSiteN (shiftSiteN x₀ ν S) μ j, μ) =
        U₂ (shiftSiteN (shiftSiteN x₀ ν S) μ j, μ) := by
    intro j hj
    refine heq _ (Or.inl rfl)
      (fun α hαμ hαν => by
        dsimp only
        rw [shiftSiteN_coord_other_m53 _ μ α hαμ j, shiftSiteN_coord_other_m53 x₀ ν α hαν S]) ?_
    intro α
    dsimp only
    by_cases hαμ : α = μ
    · subst hαμ
      refine ⟨j, le_trans (le_of_lt hj) (le_max_left R S), ?_⟩
      rw [shiftSiteN_coord_self_m53, shiftSiteN_coord_other_m53 x₀ ν α hμν S]
    · by_cases hαν : α = ν
      · subst hαν
        refine ⟨S, le_max_right R S, ?_⟩
        rw [shiftSiteN_coord_other_m53 _ μ α hαμ j, shiftSiteN_coord_self_m53]
      · refine ⟨0, Nat.zero_le _, ?_⟩
        rw [shiftSiteN_coord_other_m53 _ μ α hαμ j,
          shiftSiteN_coord_other_m53 x₀ ν α hαν S, Nat.cast_zero, add_zero]
  have hleft : ∀ j < S, U₁ (shiftSiteN x₀ ν j, ν) = U₂ (shiftSiteN x₀ ν j, ν) := by
    intro j hj
    refine heq _ (Or.inr rfl)
      (fun α _ hαν => shiftSiteN_coord_other_m53 x₀ ν α hαν j) ?_
    intro α
    dsimp only
    by_cases hα : α = ν
    · subst hα
      exact ⟨j, le_trans (le_of_lt hj) (le_max_right R S), shiftSiteN_coord_self_m53 x₀ α j⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [shiftSiteN_coord_other_m53 x₀ ν α hα j, Nat.cast_zero, add_zero]
  unfold planarRectWilsonLoopRe planarRectLoopHolonomy
  rw [lineHolonomy_congr_links_m53 _ _ _ hbot,
    lineHolonomy_congr_links_m53 _ _ _ hright,
    lineHolonomy_congr_links_m53 _ _ _ htop,
    lineHolonomy_congr_links_m53 _ _ _ hleft]

private theorem clover_and_spoke_window_m53
    {r : ℕ} (hr1 : 1 ≤ r) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ)
    (y : Site4D M) (t : ℕ) :
    let Lk := rgScaleLattice r M
    (∀ (idx : SixSpokeIdx_m53 r),
      (sixSpokeLink_m53 r y t idx).2 ≠ 0 ∧
      (sixSpokeLink_m53 r y t idx).1 0 = ((t : ℕ) : ZMod (Lk 0)) ∧
      ∀ j : Fin 3, ∃ a ≤ 2 * 2 ^ r,
        (sixSpokeLink_m53 r y t idx).1 j.succ + ((2 ^ r : ℕ) : ZMod (Lk j.succ)) =
          ((2 ^ r * (y j.succ).val : ℕ) : ZMod (Lk j.succ)) +
            ((a : ℕ) : ZMod (Lk j.succ))) ∧
    (∀ (c : CloverIdx) (j : Fin 3), ∃ b_off ≤ 2 ^ r,
      (shiftSiteN (embedRGScaleSite r (zeroSliceCloverPlaquette y c).1.1) 0 t) j.succ +
          ((2 ^ r : ℕ) : ZMod (Lk j.succ)) =
        ((2 ^ r * (y j.succ).val : ℕ) : ZMod (Lk j.succ)) +
          ((b_off : ℕ) : ZMod (Lk j.succ))) ∧
    (∀ c : CloverIdx,
      (shiftSiteN (embedRGScaleSite r (zeroSliceCloverPlaquette y c).1.1) 0 t) 0 =
        ((t : ℕ) : ZMod (Lk 0))) := by
  intro Lk
  let y₀ : Site4D M := Function.update y 0 (0 : ZMod (M 0))
  have hy0_sp : ∀ j : Fin 3, y₀ j.succ = y j.succ :=
    fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
  have hembed_cast : ∀ (z : Site4D M) (α : Fin 4),
      embedRGScaleSite r z α = ((2 ^ r * (z α).val : ℕ) : ZMod (Lk α)) := by
    intro z α
    rw [← embedRGScaleSite_val_m53 r z α, ZMod.natCast_zmod_val]
  have hembed_y0_zero : embedRGScaleSite r y₀ 0 = 0 := by
    rw [hembed_cast y₀ 0]
    have hy00 : y₀ 0 = 0 := Function.update_self 0 0 y
    rw [hy00, ZMod.val_zero, mul_zero, Nat.cast_zero]
  rcases sixSpokeLink_coords_and_disjoint_m53 hr1 hMs3 y t with ⟨hsp_props, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro idx
    have hd0 : (sixSpokeLink_m53 r y t idx).2 ≠ 0 := by
      rw [(hsp_props idx).1]; exact Fin.succ_ne_zero idx.1
    have ht0 : (sixSpokeLink_m53 r y t idx).1 0 = ((t : ℕ) : ZMod (Lk 0)) := by
      rw [(hsp_props idx).2.1 0 (Fin.succ_ne_zero idx.1).symm,
        shiftSiteN_coord_self_m53, hembed_y0_zero, zero_add]
    refine ⟨hd0, ht0, fun j => ?_⟩
    by_cases hj : j = idx.1
    · subst hj
      refine ⟨sixSpokeShiftNat_m53 r idx, le_of_lt (hsp_props idx).2.2.2.1, ?_⟩
      have h1 := (hsp_props idx).2.2.1
      rw [shiftSiteN_coord_other_m53 _ 0 idx.1.succ (Fin.succ_ne_zero idx.1) t,
        hembed_cast y₀ idx.1.succ, hy0_sp idx.1] at h1
      calc (sixSpokeLink_m53 r y t idx).1 idx.1.succ + ((2 ^ r : ℕ) : ZMod (Lk idx.1.succ))
          = ((2 ^ r * (y idx.1.succ).val : ℕ) : ZMod (Lk idx.1.succ)) +
              (((sixSpokeLink_m53 r y t idx).1 idx.1.succ -
                  ((2 ^ r * (y idx.1.succ).val : ℕ) : ZMod (Lk idx.1.succ))) +
                ((2 ^ r : ℕ) : ZMod (Lk idx.1.succ))) := by ring
        _ = ((2 ^ r * (y idx.1.succ).val : ℕ) : ZMod (Lk idx.1.succ)) +
              ((sixSpokeShiftNat_m53 r idx : ℕ) : ZMod (Lk idx.1.succ)) := by rw [h1]
    · have hne_succ : j.succ ≠ idx.1.succ := fun h => hj (Fin.succ_injective _ h)
      refine ⟨2 ^ r, by omega, ?_⟩
      rw [(hsp_props idx).2.1 j.succ hne_succ,
        shiftSiteN_coord_other_m53 _ 0 j.succ (Fin.succ_ne_zero j) t,
        hembed_cast y₀ j.succ, hy0_sp j]
  · intro ⟨⟨⟨i₁, i₂⟩, hi12⟩, b₁, b₂⟩ j
    have hμν : i₁.succ ≠ i₂.succ := ne_of_lt (Fin.succ_lt_succ_iff.mpr hi12)
    change ∃ b_off ≤ 2 ^ r,
      (shiftSiteN
        (embedRGScaleSite r (unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂))
        0 t) j.succ + ((2 ^ r : ℕ) : ZMod (Lk j.succ)) =
      ((2 ^ r * (y j.succ).val : ℕ) : ZMod (Lk j.succ)) +
        ((b_off : ℕ) : ZMod (Lk j.succ))
    rw [shiftSiteN_coord_other_m53 _ 0 j.succ (Fin.succ_ne_zero j) t]
    by_cases hj2 : j = i₂
    · subst j
      have hu :
          unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂ i₂.succ =
            unshiftSiteIf y₀ i₂.succ b₂ i₂.succ := by
        unfold unshiftSiteIf
        cases b₂ <;> cases b₁
        · rfl
        · exact Function.update_of_ne hμν.symm _ _
        · rfl
        · simp only [↓reduceIte, Function.update_self, Function.update_of_ne hμν.symm]
      have he :
          embedRGScaleSite r
              (unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂) i₂.succ =
            embedRGScaleSite r (unshiftSiteIf y₀ i₂.succ b₂) i₂.succ := by
        rw [hembed_cast, hembed_cast, hu]
      rw [he]
      cases b₂
      · refine ⟨2 ^ r, le_refl _, ?_⟩
        unfold unshiftSiteIf
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hembed_cast y₀ i₂.succ, hy0_sp i₂]
      · refine ⟨0, Nat.zero_le _, ?_⟩
        unfold unshiftSiteIf
        simp only [↓reduceIte, Nat.cast_zero, add_zero]
        rw [embedRGScaleSite_update_sub_one_add_2pow_m53 r y₀ i₂.succ,
          hembed_cast y₀ i₂.succ, hy0_sp i₂]
    · have hne2 : j.succ ≠ i₂.succ := fun h => hj2 (Fin.succ_injective _ h)
      have hu2 :
          unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂ j.succ =
            unshiftSiteIf y₀ i₁.succ b₁ j.succ := by
        unfold unshiftSiteIf
        cases b₂ <;> simp [Function.update_of_ne hne2]
      have he2 :
          embedRGScaleSite r
              (unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂) j.succ =
            embedRGScaleSite r (unshiftSiteIf y₀ i₁.succ b₁) j.succ := by
        rw [hembed_cast, hembed_cast, hu2]
      rw [he2]
      by_cases hj1 : j = i₁
      · subst j
        cases b₁
        · refine ⟨2 ^ r, le_refl _, ?_⟩
          unfold unshiftSiteIf
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hembed_cast y₀ i₁.succ, hy0_sp i₁]
        · refine ⟨0, Nat.zero_le _, ?_⟩
          unfold unshiftSiteIf
          simp only [↓reduceIte, Nat.cast_zero, add_zero]
          rw [embedRGScaleSite_update_sub_one_add_2pow_m53 r y₀ i₁.succ,
            hembed_cast y₀ i₁.succ, hy0_sp i₁]
      · have hne1 : j.succ ≠ i₁.succ := fun h => hj1 (Fin.succ_injective _ h)
        have hu1 : unshiftSiteIf y₀ i₁.succ b₁ j.succ = y₀ j.succ := by
          unfold unshiftSiteIf
          cases b₁ <;> simp [Function.update_of_ne hne1]
        refine ⟨2 ^ r, le_refl _, ?_⟩
        rw [hembed_cast, hu1, hy0_sp j]
  · intro ⟨⟨⟨i₁, i₂⟩, _⟩, b₁, b₂⟩
    change (shiftSiteN
        (embedRGScaleSite r (unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂))
        0 t) 0 = ((t : ℕ) : ZMod (Lk 0))
    rw [shiftSiteN_coord_self_m53]
    have hu0 :
        unshiftSiteIf (unshiftSiteIf y₀ i₁.succ b₁) i₂.succ b₂ 0 = y₀ 0 := by
      unfold unshiftSiteIf
      cases b₂ <;> cases b₁ <;>
        simp [Function.update_of_ne (Fin.succ_ne_zero i₂).symm,
          Function.update_of_ne (Fin.succ_ne_zero i₁).symm]
    rw [hembed_cast, hu0]
    have hy00 : y₀ 0 = 0 := Function.update_self 0 0 y
    rw [hy00, ZMod.val_zero, mul_zero, Nat.cast_zero, zero_add]

private theorem octahedral_slice_congr_and_crossSite_disjoint_m53
    {N r : ℕ} (hN1 : 1 ≤ N) (hr1 : 1 ≤ r)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ) :
    let Lk := rgScaleLattice r M
    let F_slice : ℕ → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
      fun t z U =>
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
          (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    (∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) (U₁ U₂ : GaugeConfig N Lk),
      (∀ e : Link4D Lk, e.2 ≠ 0 → e.1 0 = ((t : ℕ) : ZMod (Lk 0)) → U₁ e = U₂ e) →
        F_slice t z U₁ = F_slice t z U₂) ∧
    (∀ (t₁ t₂ : ℕ), ((t₁ : ℕ) : ZMod (Lk 0)) ≠ ((t₂ : ℕ) : ZMod (Lk 0)) →
      ∀ (z₁ z₂ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3))
        (idx₂ : SixSpokeIdx_m53 r) (U : GaugeConfig N Lk) (V : SUN N),
        F_slice t₁ z₁
          (Function.update U (sixSpokeLink_m53 r (embedZeroSliceSite z₂) t₂ idx₂) V) =
          F_slice t₁ z₁ U) ∧
    (∀ {z₁ z₂ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)},
      (3 ≤ torusAxisDist (z₁.1 - z₂.1) ∨
        3 ≤ torusAxisDist (z₁.2.1 - z₂.2.1) ∨
        3 ≤ torusAxisDist (z₁.2.2 - z₂.2.2)) →
      ∀ (t₁ t₂ : ℕ),
        (∀ (idx₁ idx₂ : SixSpokeIdx_m53 r),
          sixSpokeLink_m53 r (embedZeroSliceSite z₁) t₁ idx₁ ≠
            sixSpokeLink_m53 r (embedZeroSliceSite z₂) t₂ idx₂ ∧
          sharedIncidentPlaquettes
            (sixSpokeLink_m53 r (embedZeroSliceSite z₁) t₁ idx₁)
            (sixSpokeLink_m53 r (embedZeroSliceSite z₂) t₂ idx₂) = ∅) ∧
        (∀ (idx₂ : SixSpokeIdx_m53 r) (U : GaugeConfig N Lk) (V : SUN N),
          F_slice t₁ z₁
            (Function.update U (sixSpokeLink_m53 r (embedZeroSliceSite z₂) t₂ idx₂) V) =
            F_slice t₁ z₁ U)) := by
  intro Lk F_slice
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 r |>.2.2.1
  have hF_expand : ∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) (U : GaugeConfig N Lk),
      F_slice t z U =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            planarRectWilsonLoopRe
              (shiftSiteN
                (embedRGScaleSite r (zeroSliceCloverPlaquette (embedZeroSliceSite z) c).1.1) 0 t)
              c.1.1.1.succ c.1.1.2.succ (2 ^ r) (2 ^ r) U := by
    intro t z U
    dsimp only [F_slice]
    unfold zeroSliceOctahedralScalarPlaquette
    have hdiv :
        (∑ c : CloverIdx,
          (plaquetteHolonomy
              (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
              (zeroSliceCloverPlaquette (embedZeroSliceSite z) c)).1.trace.re) /
            (12 * (N : ℝ)) =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            ((plaquetteHolonomy
                (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
                (zeroSliceCloverPlaquette (embedZeroSliceSite z) c)).1.trace.re / (N : ℝ)) := by
      rw [← Finset.sum_div]; field_simp [hNr_ne]
    rw [hdiv]
    refine congrArg ((1 / 12 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hplaq_pull (zeroSliceCloverPlaquette (embedZeroSliceSite z) c)
        (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U),
      planarRectWilsonLoopRe_timeShiftConfig_nat_m53]
    rfl
  have hcongr : ∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) (U₁ U₂ : GaugeConfig N Lk),
      (∀ e : Link4D Lk, e.2 ≠ 0 → e.1 0 = ((t : ℕ) : ZMod (Lk 0)) → U₁ e = U₂ e) →
        F_slice t z U₁ = F_slice t z U₂ := by
    intro t z U₁ U₂ heq
    rw [hF_expand t z U₁, hF_expand t z U₂]
    refine congrArg ((1 / 12 : ℝ) * ·) ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    have hμν : c.1.1.1.succ ≠ c.1.1.2.succ := ne_of_lt (Fin.succ_lt_succ_iff.mpr c.1.2)
    have ht_c := (clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite z) t).2.2 c
    refine planarRectWilsonLoopRe_congr_box_m53 _ hμν (2 ^ r) (2 ^ r) ?_
    intro e hd h0 _
    have he2 : e.2 ≠ 0 := by
      rcases hd with hd | hd <;> rw [hd] <;> exact Fin.succ_ne_zero _
    have he0 : e.1 0 = ((t : ℕ) : ZMod (Lk 0)) := by
      rw [h0 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm, ht_c]
    exact heq e he2 he0
  refine ⟨hcongr, ?_, ?_⟩
  · intro t₁ t₂ ht_ne z₁ z₂ idx₂ U V
    refine hcongr t₁ z₁ _ _ fun e _ he0 => ?_
    have hsp0 := ((clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite z₂) t₂).1 idx₂).2.1
    refine Function.update_of_ne ?_ _ _
    intro heq
    rw [heq, hsp0] at he0
    exact ht_ne he0.symm
  · intro z₁ z₂ hsep t₁ t₂
    have hj_ax : ∃ j : Fin 3,
        3 ≤ torusAxisDist
          (embedZeroSliceSite z₁ j.succ - embedZeroSliceSite z₂ j.succ) := by
      rcases hsep with h1 | h2 | h3
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩
    rcases hj_ax with ⟨j, hdist_j⟩
    have hLk_j : Lk j.succ = 2 ^ r * M j.succ := rgScaleLattice_apply_pow_m53 r M j.succ
    rcases clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite z₁) t₁ with
      ⟨hsp1, hclov1, _⟩
    rcases clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite z₂) t₂ with
      ⟨hsp2, _, _⟩
    refine ⟨?_, ?_⟩
    · intro idx₁ idx₂
      rcases (hsp1 idx₁).2.2 j with ⟨a₁, ha₁, hx₁⟩
      rcases (hsp2 idx₂).2.2 j with ⟨a₂, ha₂, hx₂⟩
      rcases fine_axis_gap_of_coarse_axis_dist_m53 hr1 (w := 2) (d := 3)
        (by decide) (by decide) hLk_j hdist_j ha₁ ha₂ hx₁ hx₂ with ⟨g0, g1, g2⟩
      exact ⟨fun h => g0 (congrFun (congrArg Prod.fst h) j.succ),
        sharedIncidentPlaquettes_empty_of_axis_gap_m53 j.succ g0 g1 g2⟩
    · intro idx₂ U V
      rcases (hsp2 idx₂).2.2 j with ⟨a₂, ha₂, hx₂⟩
      rw [hF_expand t₁ z₁
          (Function.update U (sixSpokeLink_m53 r (embedZeroSliceSite z₂) t₂ idx₂) V),
        hF_expand t₁ z₁ U]
      refine congrArg ((1 / 12 : ℝ) * ·) ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases hclov1 c j with ⟨b_off, hb_off, hbase_j⟩
      have hμν : c.1.1.1.succ ≠ c.1.1.2.succ := ne_of_lt (Fin.succ_lt_succ_iff.mpr c.1.2)
      refine planarRectWilsonLoopRe_congr_box_m53 _ hμν (2 ^ r) (2 ^ r) ?_
      intro e _ _ hwin
      rcases hwin j.succ with ⟨s_j, hs_j, he_j⟩
      rw [max_self] at hs_j
      have hx₁ :
          e.1 j.succ + ((2 ^ r : ℕ) : ZMod (Lk j.succ)) =
            ((2 ^ r * (embedZeroSliceSite z₁ j.succ).val : ℕ) : ZMod (Lk j.succ)) +
              ((b_off + s_j : ℕ) : ZMod (Lk j.succ)) := by
        rw [Nat.cast_add, he_j]
        calc (shiftSiteN
                (embedRGScaleSite r (zeroSliceCloverPlaquette (embedZeroSliceSite z₁) c).1.1) 0 t₁
                j.succ + ((s_j : ℕ) : ZMod (Lk j.succ))) + ((2 ^ r : ℕ) : ZMod (Lk j.succ))
            = (shiftSiteN
                (embedRGScaleSite r (zeroSliceCloverPlaquette (embedZeroSliceSite z₁) c).1.1) 0 t₁
                j.succ + ((2 ^ r : ℕ) : ZMod (Lk j.succ))) + ((s_j : ℕ) : ZMod (Lk j.succ)) := by
                ring
          _ = ((2 ^ r * (embedZeroSliceSite z₁ j.succ).val : ℕ) : ZMod (Lk j.succ)) +
                ((b_off : ℕ) : ZMod (Lk j.succ)) + ((s_j : ℕ) : ZMod (Lk j.succ)) := by
                rw [hbase_j]
          _ = _ := by ring
      have ha₁ : b_off + s_j ≤ 2 * 2 ^ r := by omega
      rcases fine_axis_gap_of_coarse_axis_dist_m53 hr1 (w := 2) (d := 3)
        (by decide) (by decide) hLk_j hdist_j ha₁ ha₂ hx₁ hx₂ with ⟨g0, _, _⟩
      exact Function.update_of_ne (fun h => g0 (congrFun (congrArg Prod.fst h) j.succ)) _ _
private theorem multiSite_zeroSlice_fluct_floor_m53
    {N r : ℕ} (hN : 2 ≤ N) (hr1 : 1 ≤ r)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N r ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r M i.succ : ℕ) : ℝ))
    {S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3))}
    (hsep : IsCoarseLInfSeparated 3 S)
    (c₀ : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ) :
    let Lk := rgScaleLattice r M
    let Mfine : ℕ := 2 ^ r * M_half 0
    let F_slice : ℕ → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
      fun t z U =>
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
          (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    let H₀ : GaugeConfig N Lk → ℝ := fun U => ∑ z ∈ S, c₀ z * F_slice 0 z U
    (∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine 0 e → U₁ e = U₂ e) →
        H₀ U₁ = H₀ U₂) ∧
    (∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
      (∑ z ∈ S, (c₀ z) ^ 2) *
          ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N Lk β
          (fun U => (H₀ U - blockFoldedTransfer Mfine 0 β ℓ H₀ U) ^ 2)) := by
  classical
  intro Lk Mfine F_slice H₀
  have hN1 : 1 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hN21_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN21_pos
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]
    rw [rgScaleLattice_apply_pow_m53 r M 0, heven 0]
    ring
  have hM_ge4 : ∀ α : Fin 4, 4 ≤ M α := fun α => by have := heven α; have := hM2 α; omega
  have hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ := fun j => le_trans (by decide) (hM_ge4 j.succ)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 r M α]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hm : 2 ≤ M α := le_trans (by decide) (hM_ge4 α)
    calc 2 = 1 * 2 := by decide
      _ ≤ 2 ^ r * M α := Nat.mul_le_mul h1 hm
  have hdec_cont : Continuous (pureRGDecimate (N := N) (M := M) r) :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) r (M := M)).1.2.1
  have hF_cont : ∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)),
      Continuous (F_slice t z) := fun t z =>
    ((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp hdec_cont).comp
      (continuous_timeShiftConfig ((t : ℕ) : ZMod (Lk 0)))
  have hH0_cont : Continuous H₀ :=
    continuous_finsetSum S fun z _ => continuous_const.mul (hF_cont 0 z)
  rcases octahedral_slice_congr_and_crossSite_disjoint_m53 (N := N) hN1 hr1 hMs3 with
    ⟨hcongr, _, hcross⟩
  have hMfine_pos : 0 < Mfine := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have h2 := hM2 0
    dsimp only [Mfine]
    exact Nat.mul_pos (by omega) (by omega)
  have hH0_bnd : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine 0 e → U₁ e = U₂ e) →
        H₀ U₁ = H₀ U₂ := by
    intro U₁ U₂ heq
    dsimp only [H₀]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine congrArg (c₀ z * ·) (hcongr 0 z U₁ U₂ fun e he2 he0 => heq e ?_)
    refine ⟨he2, Or.inl ?_⟩
    rw [he0, Nat.cast_zero, ZMod.val_zero]
  refine ⟨hH0_bnd, ?_⟩
  intro ℓ hℓ1 hℓ_le
  let Idx0 := { z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3) // z ∈ S } × SixSpokeIdx_m53 r
  let g0 : Idx0 → Link4D Lk := fun p =>
    sixSpokeLink_m53 r (embedZeroSliceSite p.1.1) 0 p.2
  have hg0_inj : Function.Injective g0 := by
    intro p₁ p₂ heq
    by_cases hz : p₁.1 = p₂.1
    · rcases p₁ with ⟨z₁, idx₁⟩
      rcases p₂ with ⟨z₂, idx₂⟩
      dsimp only at hz
      subst hz
      have hi := (sixSpokeLink_coords_and_disjoint_m53 hr1 hMs3 (embedZeroSliceSite z₁.1) 0).2.1 heq
      exact Prod.ext rfl hi
    · have hzne : p₁.1.1 ≠ p₂.1.1 := fun h => hz (Subtype.ext h)
      exfalso
      exact (((hcross (hsep p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 hzne) 0 0).1 p₁.2 p₂.2).1) heq
  have hg0_disj : ∀ a b : Idx0, a ≠ b → sharedIncidentPlaquettes (g0 a) (g0 b) = ∅ := by
    intro p₁ p₂ hne
    by_cases hz : p₁.1 = p₂.1
    · rcases p₁ with ⟨z₁, idx₁⟩
      rcases p₂ with ⟨z₂, idx₂⟩
      dsimp only at hz
      subst hz
      have hidx : idx₁ ≠ idx₂ := fun h => hne (Prod.ext rfl h)
      exact (sixSpokeLink_coords_and_disjoint_m53 hr1 hMs3 (embedZeroSliceSite z₁.1) 0).2.2
        idx₁ idx₂ hidx
    · have hzne : p₁.1.1 ≠ p₂.1.1 := fun h => hz (Subtype.ext h)
      exact ((hcross (hsep p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 hzne) 0 0).1 p₁.2 p₂.2).2
  have hds := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.1
    hN1 hLk2 β
  have hcov_g0 : ∀ p : Idx0,
      wilsonCovariance N Lk β H₀ (dsCasimirKernel β (g0 p)) =
        c₀ p.1.1 * wilsonCovariance N Lk β (F_slice 0 p.1.1) (dsCasimirKernel β (g0 p)) := by
    intro ⟨⟨z₀, hz₀⟩, idx₀⟩
    dsimp only [H₀, g0]
    rw [wilsonCovariance_finset_sum_left_m53 β S (fun z U => c₀ z * F_slice 0 z U)
      (fun z _ => continuous_const.mul (hF_cont 0 z))
      (continuous_dsCasimirKernel β _)]
    have hterm : ∀ z ∈ S,
        wilsonCovariance N Lk β (fun U => c₀ z * F_slice 0 z U)
          (dsCasimirKernel β (sixSpokeLink_m53 r (embedZeroSliceSite z₀) 0 idx₀)) =
        if z = z₀ then
          c₀ z₀ * wilsonCovariance N Lk β (F_slice 0 z₀)
            (dsCasimirKernel β (sixSpokeLink_m53 r (embedZeroSliceSite z₀) 0 idx₀))
        else 0 := by
      intro z hz
      rw [wilsonCovariance_const_mul_left_m53 β (c₀ z) (F_slice 0 z) _]
      by_cases hzz : z = z₀
      · subst hzz; simp only [↓reduceIte]
      · simp only [hzz, ↓reduceIte]
        have hind := (hcross (hsep z hz z₀ hz₀ hzz) 0 0).2 idx₀
        rw [(hds _).2 (hF_cont 0 z) hind, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S z₀]
    simp only [hz₀, ↓reduceIte]
  have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ_pos g0 hg0_inj hg0_disj hH0_cont
  have hes_past :
      ∀ e ∈ (Finset.univ : Finset Idx0).toList.map g0,
        IsPastFoldedLink Mfine (0 + ℓ - 1) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨⟨z, _⟩, idx⟩, _, rfl⟩
    rcases (clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite z) 0).1 idx with
      ⟨hd0, ht0, _⟩
    refine IsPastFoldedLink.mono (Nat.zero_le _)
      (IsFoldedBoundarySpatialLink.isPastFoldedLink ⟨hd0, Or.inl ?_⟩)
    rw [ht0, Nat.cast_zero, ZMod.val_zero]
  have hH0_past : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → H₀ U₁ = H₀ U₂ :=
    fun U₁ U₂ heq => hH0_bnd U₁ U₂ fun e he => heq e he.isPastFoldedLink
  have hblk := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven_Lk0 hℓ1
    (by simpa only [Nat.zero_add] using hℓ_le) _ hes_past β hH0_cont hH0_past
  have hdenom_pos : 0 < 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
  have hpt_ge : ∀ p : Idx0,
      (c₀ p.1.1) ^ 2 * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        (wilsonCovariance N Lk β H₀ (dsCasimirKernel β (g0 p))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro p
    rw [hcov_g0 p, mul_pow]
    have hcsq := (sixSpoke_and_threeSpoke_timeShifted_cov_sq_ge_m53
      hN hr1 heven hM2 hβ_thr hlog (embedZeroSliceSite p.1.1) 0).1 p.2
    have h1 :
        ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
          (wilsonCovariance N Lk β (F_slice 0 p.1.1) (dsCasimirKernel β (g0 p))) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
      calc ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)
          = (((N : ℝ) ^ 2 - 1) / (6 * (N : ℝ))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
              field_simp [hNr_ne, hN21_ne, ne_of_gt hβ_pos]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcsq (le_of_lt hdenom_pos)
    calc (c₀ p.1.1) ^ 2 * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))
        ≤ (c₀ p.1.1) ^ 2 *
            ((wilsonCovariance N Lk β (F_slice 0 p.1.1) (dsCasimirKernel β (g0 p))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := (mul_div_assoc _ _ _).symm
  have hsum_ge := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset Idx0)) => hpt_ge p
  have hsum_eval :
      (∑ p : Idx0, (c₀ p.1.1) ^ 2 * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))) =
      (∑ z ∈ S, (c₀ z) ^ 2) *
        ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ z : { z // z ∈ S },
        (∑ _idx : SixSpokeIdx_m53 r,
          (c₀ z.1) ^ 2 * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))) =
        (c₀ z.1) ^ 2 *
          ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
      intro z
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      field_simp [hNr_ne, ne_of_gt hβ_pos]
      ring
    simp_rw [hinner]
    rw [Finset.sum_coe_sort S
      (fun z => (c₀ z) ^ 2 *
        ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2))),
      ← Finset.sum_mul]
  rw [hsum_eval] at hsum_ge
  exact hsum_ge.trans (hge.trans hblk)

private theorem multiSite_twoSlice_fluct_floor_m53
    {N r : ℕ} (hN : 2 ≤ N) (hr1 : 1 ≤ r)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N r ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r M i.succ : ℕ) : ℝ))
    {S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3))}
    (hsep : IsCoarseLInfSeparated 3 S)
    {k₀ : ℕ} (hk0_1 : 1 ≤ k₀) (hk0_lt : k₀ < 2 ^ r * M_half 0)
    (c_plus c_minus : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ) :
    let Lk := rgScaleLattice r M
    let Mfine : ℕ := 2 ^ r * M_half 0
    let F_slice : ℕ → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
      fun t z U =>
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
          (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
    let H : GaugeConfig N Lk → ℝ :=
      fun U =>
        ∑ z ∈ S, (c_plus z * F_slice k₀ z U + c_minus z * F_slice (2 * Mfine - k₀) z U)
    (∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine k₀ e → U₁ e = U₂ e) →
        H U₁ = H U₂) ∧
    (∀ {ℓ : ℕ}, 1 ≤ ℓ → k₀ + ℓ ≤ Mfine →
      (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
          ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N Lk β
          (fun U => (H U - blockFoldedTransfer Mfine k₀ β ℓ H U) ^ 2)) := by
  classical
  intro Lk Mfine F_slice H
  have hN1 : 1 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hN21_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN21_pos
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
    linarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]
    rw [rgScaleLattice_apply_pow_m53 r M 0, heven 0]
    ring
  have hk0_lt' : k₀ < Mfine := hk0_lt
  have ht_plus_lt : k₀ < Lk 0 := by omega
  have ht_minus_lt : 2 * Mfine - k₀ < Lk 0 := by omega
  have ht_ne : ((k₀ : ℕ) : ZMod (Lk 0)) ≠ ((2 * Mfine - k₀ : ℕ) : ZMod (Lk 0)) := by
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt ht_plus_lt, ZMod.val_natCast_of_lt ht_minus_lt] at hv
    omega
  have hM_ge4 : ∀ α : Fin 4, 4 ≤ M α := fun α => by have := heven α; have := hM2 α; omega
  have hMs3 : ∀ j : Fin 3, 3 ≤ M j.succ := fun j => le_trans (by decide) (hM_ge4 j.succ)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_apply_pow_m53 r M α]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hm : 2 ≤ M α := le_trans (by decide) (hM_ge4 α)
    calc 2 = 1 * 2 := by decide
      _ ≤ 2 ^ r * M α := Nat.mul_le_mul h1 hm
  have hdec_cont : Continuous (pureRGDecimate (N := N) (M := M) r) :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) r (M := M)).1.2.1
  have hF_cont : ∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)),
      Continuous (F_slice t z) := fun t z =>
    ((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp hdec_cont).comp
      (continuous_timeShiftConfig ((t : ℕ) : ZMod (Lk 0)))
  have hH_cont : Continuous H :=
    continuous_finsetSum S fun z _ =>
      (continuous_const.mul (hF_cont k₀ z)).add
        (continuous_const.mul (hF_cont (2 * Mfine - k₀) z))
  rcases octahedral_slice_congr_and_crossSite_disjoint_m53 (N := N) hN1 hr1 hMs3 with
    ⟨hcongr, hdiff_time, hcross⟩
  have hH_bnd : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine k₀ e → U₁ e = U₂ e) →
        H U₁ = H U₂ := by
    intro U₁ U₂ heq
    dsimp only [H]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hp : F_slice k₀ z U₁ = F_slice k₀ z U₂ := by
      refine hcongr k₀ z U₁ U₂ fun e he2 he0 => heq e ⟨he2, Or.inl ?_⟩
      rw [he0, ZMod.val_natCast_of_lt ht_plus_lt]
    have hm : F_slice (2 * Mfine - k₀) z U₁ = F_slice (2 * Mfine - k₀) z U₂ := by
      refine hcongr (2 * Mfine - k₀) z U₁ U₂ fun e he2 he0 => heq e ⟨he2, Or.inr ?_⟩
      rw [he0, ZMod.val_natCast_of_lt ht_minus_lt]
      omega
    rw [hp, hm]
  refine ⟨hH_bnd, ?_⟩
  intro ℓ hℓ1 hk0_ℓ
  let sliceTime : Bool → ℕ := fun side => if side then 2 * Mfine - k₀ else k₀
  let sliceCoeff : Bool → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ :=
    fun side z => if side then c_minus z else c_plus z
  let Idx2 :=
    ({ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3) // z ∈ S } × Bool) × SixSpokeIdx_m53 r
  let g2 : Idx2 → Link4D Lk := fun p =>
    sixSpokeLink_m53 r (embedZeroSliceSite p.1.1.1) (sliceTime p.1.2) p.2
  have hg2_time_val : ∀ p : Idx2, (g2 p).1 0 = ((sliceTime p.1.2 : ℕ) : ZMod (Lk 0)) :=
    fun p =>
      ((clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite p.1.1.1) (sliceTime p.1.2)).1 p.2).2.1
  have hg2_bnd : ∀ p : Idx2, IsFoldedBoundarySpatialLink Mfine k₀ (g2 p) := by
    intro p
    have hd0 :=
      ((clover_and_spoke_window_m53 hr1 hMs3 (embedZeroSliceSite p.1.1.1) (sliceTime p.1.2)).1 p.2).1
    refine ⟨hd0, ?_⟩
    have ht := hg2_time_val p
    cases hs : p.1.2
    · left
      rw [ht, hs]
      simp only [sliceTime, Bool.false_eq_true, ↓reduceIte]
      exact ZMod.val_natCast_of_lt ht_plus_lt
    · right
      rw [ht, hs]
      simp only [sliceTime, ↓reduceIte]
      rw [ZMod.val_natCast_of_lt ht_minus_lt]
      omega
  have hg2_inj_and_disj :
      ∀ a b : Idx2, a ≠ b → g2 a ≠ g2 b ∧ sharedIncidentPlaquettes (g2 a) (g2 b) = ∅ := by
    intro p₁ p₂ hne
    by_cases hs : p₁.1.2 = p₂.1.2
    · by_cases hz : p₁.1.1 = p₂.1.1
      · rcases p₁ with ⟨⟨z₁, s₁⟩, idx₁⟩
        rcases p₂ with ⟨⟨z₂, s₂⟩, idx₂⟩
        dsimp only at hs hz
        subst hs; subst hz
        have hidx : idx₁ ≠ idx₂ := fun h => hne (Prod.ext rfl h)
        rcases sixSpokeLink_coords_and_disjoint_m53 hr1 hMs3
          (embedZeroSliceSite z₁.1) (sliceTime s₁) with ⟨_, hinj, hdisj⟩
        exact ⟨fun h => hidx (hinj h), hdisj idx₁ idx₂ hidx⟩
      · have hzne : p₁.1.1.1 ≠ p₂.1.1.1 := fun h => hz (Subtype.ext h)
        exact (hcross (hsep p₁.1.1.1 p₁.1.1.2 p₂.1.1.1 p₂.1.1.2 hzne)
          (sliceTime p₁.1.2) (sliceTime p₂.1.2)).1 p₁.2 p₂.2
    · rcases p₁ with ⟨⟨z₁, s₁⟩, idx₁⟩
      rcases p₂ with ⟨⟨z₂, s₂⟩, idx₂⟩
      dsimp only at hs
      cases s₁ <;> cases s₂
      · exact absurd rfl hs
      · have ht1 : ((g2 ((z₁, false), idx₁)).1 0).val = k₀ := by
          rw [hg2_time_val]; simp only [sliceTime, Bool.false_eq_true, ↓reduceIte]
          exact ZMod.val_natCast_of_lt ht_plus_lt
        have ht2 : ((g2 ((z₂, true), idx₂)).1 0).val + k₀ = 2 * Mfine := by
          rw [hg2_time_val]; simp only [sliceTime, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt ht_minus_lt]; omega
        exact sharedIncidentPlaquettes_empty_of_foldedBoundarySlices
          heven_Lk0 hk0_1 hk0_lt' ht1 ht2
      · have ht2 : ((g2 ((z₂, false), idx₂)).1 0).val = k₀ := by
          rw [hg2_time_val]; simp only [sliceTime, Bool.false_eq_true, ↓reduceIte]
          exact ZMod.val_natCast_of_lt ht_plus_lt
        have ht1 : ((g2 ((z₁, true), idx₁)).1 0).val + k₀ = 2 * Mfine := by
          rw [hg2_time_val]; simp only [sliceTime, ↓reduceIte]
          rw [ZMod.val_natCast_of_lt ht_minus_lt]; omega
        rcases sharedIncidentPlaquettes_empty_of_foldedBoundarySlices
          heven_Lk0 hk0_1 hk0_lt' ht2 ht1 with ⟨hne_e, hdisj_e⟩
        rw [sharedIncidentPlaquettes_comm_m53]
        exact ⟨hne_e.symm, hdisj_e⟩
      · exact absurd rfl hs
  have hg2_inj : Function.Injective g2 :=
    fun a b heq => by_contra fun hne => (hg2_inj_and_disj a b hne).1 heq
  have hg2_disj : ∀ a b : Idx2, a ≠ b → sharedIncidentPlaquettes (g2 a) (g2 b) = ∅ :=
    fun a b hne => (hg2_inj_and_disj a b hne).2
  have hds := (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.1
    hN1 hLk2 β
  have hcov_g2 : ∀ p : Idx2,
      wilsonCovariance N Lk β H (dsCasimirKernel β (g2 p)) =
        sliceCoeff p.1.2 p.1.1.1 *
          wilsonCovariance N Lk β (F_slice (sliceTime p.1.2) p.1.1.1)
            (dsCasimirKernel β (g2 p)) := by
    intro ⟨⟨⟨z₀, hz₀⟩, side⟩, idx₀⟩
    dsimp only [H, g2]
    rw [wilsonCovariance_finset_sum_left_m53 β S
      (fun z U => c_plus z * F_slice k₀ z U + c_minus z * F_slice (2 * Mfine - k₀) z U)
      (fun z _ => (continuous_const.mul (hF_cont k₀ z)).add
        (continuous_const.mul (hF_cont (2 * Mfine - k₀) z)))
      (continuous_dsCasimirKernel β _)]
    have hterm : ∀ z ∈ S,
        wilsonCovariance N Lk β
          (fun U => c_plus z * F_slice k₀ z U + c_minus z * F_slice (2 * Mfine - k₀) z U)
          (dsCasimirKernel β
            (sixSpokeLink_m53 r (embedZeroSliceSite z₀) (sliceTime side) idx₀)) =
        if z = z₀ then
          sliceCoeff side z₀ *
            wilsonCovariance N Lk β (F_slice (sliceTime side) z₀)
              (dsCasimirKernel β
                (sixSpokeLink_m53 r (embedZeroSliceSite z₀) (sliceTime side) idx₀))
        else 0 := by
      intro z hz
      let e₀ := sixSpokeLink_m53 r (embedZeroSliceSite z₀) (sliceTime side) idx₀
      have hcp_cont : Continuous (fun U : GaugeConfig N Lk => c_plus z * F_slice k₀ z U) :=
        continuous_const.mul (hF_cont k₀ z)
      have hcm_cont :
          Continuous (fun U : GaugeConfig N Lk => c_minus z * F_slice (2 * Mfine - k₀) z U) :=
        continuous_const.mul (hF_cont (2 * Mfine - k₀) z)
      rw [wilsonCovariance_add_left_m53 β hcp_cont hcm_cont (continuous_dsCasimirKernel β e₀),
        wilsonCovariance_const_mul_left_m53 β (c_plus z) (F_slice k₀ z) _,
        wilsonCovariance_const_mul_left_m53 β (c_minus z) (F_slice (2 * Mfine - k₀) z) _]
      by_cases hzz : z = z₀
      · subst hzz
        simp only [↓reduceIte]
        cases side
        · simp only [sliceTime, sliceCoeff, Bool.false_eq_true, ↓reduceIte]
          have hind_m := hdiff_time (2 * Mfine - k₀) k₀ ht_ne.symm z z idx₀
          rw [(hds e₀).2 (hF_cont (2 * Mfine - k₀) z) hind_m, mul_zero, add_zero]
          rfl
        · simp only [sliceTime, sliceCoeff, ↓reduceIte]
          have hind_p := hdiff_time k₀ (2 * Mfine - k₀) ht_ne z z idx₀
          rw [(hds e₀).2 (hF_cont k₀ z) hind_p, mul_zero, zero_add]
          rfl
      · simp only [hzz, ↓reduceIte]
        have hind_p := (hcross (hsep z hz z₀ hz₀ hzz) k₀ (sliceTime side)).2 idx₀
        have hind_m := (hcross (hsep z hz z₀ hz₀ hzz) (2 * Mfine - k₀) (sliceTime side)).2 idx₀
        rw [(hds e₀).2 (hF_cont k₀ z) hind_p,
          (hds e₀).2 (hF_cont (2 * Mfine - k₀) z) hind_m,
          mul_zero, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S z₀]
    simp only [hz₀, ↓reduceIte]
  have hge := pastLinkGibbsFluctSum_univ_map_ge_m53 hN hLk2 hβ_pos g2 hg2_inj hg2_disj hH_cont
  have hes_past :
      ∀ e ∈ (Finset.univ : Finset Idx2).toList.map g2,
        IsPastFoldedLink Mfine (k₀ + ℓ - 1) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨p, _, rfl⟩
    exact IsPastFoldedLink.mono (by omega : k₀ ≤ k₀ + ℓ - 1) (hg2_bnd p).isPastFoldedLink
  have hH_past : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsPastFoldedLink Mfine k₀ e → U₁ e = U₂ e) → H U₁ = H U₂ :=
    fun U₁ U₂ heq => hH_bnd U₁ U₂ fun e he => heq e he.isPastFoldedLink
  have hblk := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct heven_Lk0 hℓ1 hk0_ℓ
    _ hes_past β hH_cont hH_past
  have hdenom_pos : 0 < 288 * ((N : ℝ) ^ 2 - 1) * β ^ 2 := by positivity
  have hpt_ge : ∀ p : Idx2,
      (sliceCoeff p.1.2 p.1.1.1) ^ 2 *
          (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
        (wilsonCovariance N Lk β H (dsCasimirKernel β (g2 p))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro p
    rw [hcov_g2 p, mul_pow]
    have hcsq := (sixSpoke_and_threeSpoke_timeShifted_cov_sq_ge_m53
      hN hr1 heven hM2 hβ_thr hlog (embedZeroSliceSite p.1.1.1) (sliceTime p.1.2)).1 p.2
    have h1 :
        ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2) ≤
          (wilsonCovariance N Lk β (F_slice (sliceTime p.1.2) p.1.1.1)
              (dsCasimirKernel β (g2 p))) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
      calc ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)
          = (((N : ℝ) ^ 2 - 1) / (6 * (N : ℝ))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
              field_simp [hNr_ne, hN21_ne, ne_of_gt hβ_pos]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hcsq (le_of_lt hdenom_pos)
    calc (sliceCoeff p.1.2 p.1.1.1) ^ 2 *
            (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))
        ≤ (sliceCoeff p.1.2 p.1.1.1) ^ 2 *
            ((wilsonCovariance N Lk β (F_slice (sliceTime p.1.2) p.1.1.1)
                (dsCasimirKernel β (g2 p))) ^ 2 /
              (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = _ := (mul_div_assoc _ _ _).symm
  have hsum_ge := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset Idx2)) => hpt_ge p
  have hsum_eval :
      (∑ p : Idx2,
        (sliceCoeff p.1.2 p.1.1.1) ^ 2 *
          (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))) =
      (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
        ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ zb : { z // z ∈ S } × Bool,
        (∑ _idx : SixSpokeIdx_m53 r,
          (sliceCoeff zb.2 zb.1.1) ^ 2 *
            (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2))) =
        (sliceCoeff zb.2 zb.1.1) ^ 2 *
          ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
      intro zb
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
      field_simp [hNr_ne, ne_of_gt hβ_pos]
      ring
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
    have hbool : ∀ z : { z // z ∈ S },
        (∑ b : Bool,
          (sliceCoeff b z.1) ^ 2 *
            ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2))) =
        ((c_plus z.1) ^ 2 + (c_minus z.1) ^ 2) *
          ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
      intro z
      rw [Fintype.sum_bool]
      simp only [sliceCoeff, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hbool]
    rw [Finset.sum_coe_sort S
      (fun z => ((c_plus z) ^ 2 + (c_minus z) ^ 2) *
        ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) / (1728 * (N : ℝ) ^ 2 * β ^ 2))),
      ← Finset.sum_mul]
  rw [hsum_eval] at hsum_ge
  exact hsum_ge.trans (hge.trans hblk)

private theorem wilsonVariance_add_le_two_m53
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {A B : GaugeConfig N L → ℝ} (hA : Continuous A) (hB : Continuous B) :
    wilsonVariance N L β (fun U => A U + B U) ≤
      2 * wilsonVariance N L β A + 2 * wilsonVariance N L β B := by
  let μA := wilsonExpectation N L β A
  let μB := wilsonExpectation N L β B
  have hmean : wilsonExpectation N L β (fun U => A U + B U) = μA + μB :=
    wilsonExpectation_add β hA hB
  unfold wilsonVariance
  rw [hmean]
  have h1 : Continuous (fun U : GaugeConfig N L => (A U - μA) ^ 2) :=
    (hA.sub continuous_const).pow 2
  have h2 : Continuous (fun U : GaugeConfig N L => (B U - μB) ^ 2) :=
    (hB.sub continuous_const).pow 2
  have h2A : Continuous (fun U : GaugeConfig N L => 2 * (A U - μA) ^ 2) :=
    continuous_const.mul h1
  have h2B : Continuous (fun U : GaugeConfig N L => 2 * (B U - μB) ^ 2) :=
    continuous_const.mul h2
  have hpt : ∀ U : GaugeConfig N L,
      ((A U + B U) - (μA + μB)) ^ 2 ≤ 2 * (A U - μA) ^ 2 + 2 * (B U - μB) ^ 2 := by
    intro U
    have hnn : 0 ≤ ((A U - μA) - (B U - μB)) ^ 2 := sq_nonneg _
    linarith only [hnn,
      (by ring : ((A U - μA) - (B U - μB)) ^ 2 + ((A U + B U) - (μA + μB)) ^ 2 =
        2 * (A U - μA) ^ 2 + 2 * (B U - μB) ^ 2)]
  have hLHS : Continuous (fun U : GaugeConfig N L => ((A U + B U) - (μA + μB)) ^ 2) :=
    (((hA.add hB).sub continuous_const).pow 2)
  have hRHS :
      Continuous (fun U : GaugeConfig N L => 2 * (A U - μA) ^ 2 + 2 * (B U - μB) ^ 2) :=
    h2A.add h2B
  have hmono := wilsonExpectation_mono_cont_m53 β hLHS hRHS hpt
  rw [wilsonExpectation_add β h2A h2B,
    wilsonExpectation_const_mul β 2 (fun U => (A U - μA) ^ 2),
    wilsonExpectation_const_mul β 2 (fun U => (B U - μB) ^ 2)] at hmono
  exact hmono

private theorem weightedCovariance_pullback_m53
    {N : ℕ} (r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O₁ O₂ : GaugeConfig N M → ℝ} (hO₁ : Continuous O₁) (hO₂ : Continuous O₂) :
    let Lk := rgScaleLattice r M
    let wr := iteratedPushWeight r (boltzmannWeight (N := N) (L := Lk) β)
    weightedCovariance wr O₁ O₂ =
      wilsonCovariance N Lk β (O₁ ∘ pureRGDecimate r) (O₂ ∘ pureRGDecimate r) := by
  intro Lk wr
  rcases weightedExpectation_and_variance_pullback_m53 r β hO₁ with ⟨he1, _⟩
  rcases weightedExpectation_and_variance_pullback_m53 r β hO₂ with ⟨he2, _⟩
  let μ₁ := weightedExpectation wr O₁
  let μ₂ := weightedExpectation wr O₂
  have hprod : Continuous (fun V : GaugeConfig N M => (O₁ V - μ₁) * (O₂ V - μ₂)) :=
    (hO₁.sub continuous_const).mul (hO₂.sub continuous_const)
  rcases weightedExpectation_and_variance_pullback_m53 r β hprod with ⟨hep, _⟩
  unfold weightedCovariance wilsonCovariance
  change weightedExpectation wr (fun V => (O₁ V - μ₁) * (O₂ V - μ₂)) = _
  rw [hep]
  dsimp only [μ₁, μ₂]
  rw [he1, he2]
  rfl

private theorem singleSlice_cauchySchwarz_and_schur_variance_le_m53
    {N : ℕ} (r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    (S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)))
    (c : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ) (t : ℕ) :
    let Lk := rgScaleLattice r M
    let wr := iteratedPushWeight r (boltzmannWeight (N := N) (L := Lk) β)
    let P : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N M → ℝ :=
      fun z => zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
    let F_slice : ℕ → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
      fun τ z U => P z (pureRGDecimate r (timeShiftConfig ((τ : ℕ) : ZMod (Lk 0)) U))
    let G_t : GaugeConfig N Lk → ℝ := fun U => ∑ z ∈ S, c z * F_slice t z U
    wilsonVariance N Lk β G_t ≤
      ((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c z) ^ 2) ∧
    (∀ {C_sp q_sp : ℝ}, 0 ≤ C_sp → 0 ≤ q_sp → q_sp < 1 →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S,
        |weightedCovariance wr (P z₁) (P z₂)| ≤
          C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) * weightedVariance wr (P 0)) →
      wilsonVariance N Lk β G_t ≤
        C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
          (∑ z ∈ S, (c z) ^ 2)) := by
  classical
  intro Lk wr P F_slice G_t
  let G_0 : GaugeConfig N Lk → ℝ := fun U => ∑ z ∈ S, c z * (P z ∘ pureRGDecimate r) U
  have hGt_shift : G_t = fun U => G_0 (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U) := by
    funext U; dsimp only [G_t, G_0, F_slice, Function.comp_apply]
  have hvar_shift : wilsonVariance N Lk β G_t = wilsonVariance N Lk β G_0 := by
    rw [hGt_shift]; exact wilsonVariance_timeShiftConfig β _ G_0
  rw [hvar_shift]
  have hdec_cont : Continuous (pureRGDecimate (N := N) (M := M) r) :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) r (M := M)).1.2.1
  have hP_cont : ∀ z, Continuous (P z) :=
    fun z => continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
  have hFP_cont : ∀ z, Continuous (P z ∘ pureRGDecimate r) :=
    fun z => (hP_cont z).comp hdec_cont
  have hm49_trans :=
    (coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction
      (N := N)).2.1 r (M := M) β |>.1
  have hvar_Pz : ∀ z, wilsonVariance N Lk β (P z ∘ pureRGDecimate r) = weightedVariance wr (P 0) := by
    intro z
    rw [← (weightedExpectation_and_variance_pullback_m53 r β (hP_cont z)).2]
    exact (hm49_trans z).2.1
  have hvar_P0_nn : 0 ≤ weightedVariance wr (P 0) := by
    rw [← hvar_Pz 0]
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N Lk β))
  have hmean_G0 :
      wilsonExpectation N Lk β G_0 =
        ∑ z ∈ S, c z * wilsonExpectation N Lk β (P z ∘ pureRGDecimate r) := by
    dsimp only [G_0]
    rw [wilsonExpectation_sum_finset_m53 β S
      (fun z U => c z * (P z ∘ pureRGDecimate r) U)
      (fun z _ => continuous_const.mul (hFP_cont z))]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact wilsonExpectation_const_mul β (c z) (P z ∘ pureRGDecimate r)
  let δ : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
    fun z U => (P z ∘ pureRGDecimate r) U - wilsonExpectation N Lk β (P z ∘ pureRGDecimate r)
  have hδ_cont : ∀ z, Continuous (δ z) := fun z => (hFP_cont z).sub continuous_const
  have hG0_sub : ∀ U : GaugeConfig N Lk,
      G_0 U - wilsonExpectation N Lk β G_0 = ∑ z ∈ S, c z * δ z U := by
    intro U
    rw [hmean_G0]
    dsimp only [G_0, δ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  refine ⟨?_, ?_⟩
  · -- Part 1: Cauchy–Schwarz variance bound
    have hpt : ∀ U : GaugeConfig N Lk,
        (G_0 U - wilsonExpectation N Lk β G_0) ^ 2 ≤
          (∑ z ∈ S, (c z) ^ 2) * (∑ z ∈ S, (δ z U) ^ 2) := by
      intro U
      rw [hG0_sub U]
      exact Finset.sum_mul_sq_le_sq_mul_sq S c (fun z => δ z U)
    have hG0_cont : Continuous G_0 :=
      continuous_finsetSum S fun z _ => continuous_const.mul (hFP_cont z)
    have hLHS :
        Continuous (fun U : GaugeConfig N Lk => (G_0 U - wilsonExpectation N Lk β G_0) ^ 2) :=
      (hG0_cont.sub continuous_const).pow 2
    have hRHS :
        Continuous
          (fun U : GaugeConfig N Lk => (∑ z ∈ S, (c z) ^ 2) * ∑ z ∈ S, (δ z U) ^ 2) :=
      continuous_const.mul (continuous_finsetSum S fun z _ => (hδ_cont z).pow 2)
    have hmono := wilsonExpectation_mono_cont_m53 β hLHS hRHS hpt
    rw [wilsonExpectation_const_mul β (∑ z ∈ S, (c z) ^ 2) (fun U => ∑ z ∈ S, (δ z U) ^ 2),
      wilsonExpectation_sum_finset_m53 β S (fun z U => (δ z U) ^ 2)
        (fun z _ => (hδ_cont z).pow 2)] at hmono
    have hsum_var :
        (∑ z ∈ S, wilsonExpectation N Lk β (fun U => (δ z U) ^ 2)) =
          (S.card : ℝ) * weightedVariance wr (P 0) := by
      have hc : ∀ z ∈ S,
          wilsonExpectation N Lk β (fun U => (δ z U) ^ 2) = weightedVariance wr (P 0) :=
        fun z _ => hvar_Pz z
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    unfold wilsonVariance
    calc wilsonExpectation N Lk β (fun U => (G_0 U - wilsonExpectation N Lk β G_0) ^ 2)
        ≤ (∑ z ∈ S, (c z) ^ 2) * (∑ z ∈ S, wilsonExpectation N Lk β (fun U => (δ z U) ^ 2)) :=
          hmono
      _ = ((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c z) ^ 2) := by
          rw [hsum_var]; ring
  · -- Part 2: Schur `ℓ² → ℓ²` spatial-clustering bound (completely `|S|`-free!)
    intro C_sp q_sp hC_nn hq_nn hq_lt1 hclust
    have hbilin :
        wilsonVariance N Lk β G_0 =
          ∑ z₁ ∈ S, ∑ z₂ ∈ S,
            (c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂) := by
      unfold wilsonVariance
      have hsq_expand :
          (fun U : GaugeConfig N Lk => (G_0 U - wilsonExpectation N Lk β G_0) ^ 2) =
            fun U => ∑ z₁ ∈ S, ∑ z₂ ∈ S, (c z₁ * c z₂) * (δ z₁ U * δ z₂ U) := by
        funext U
        rw [hG0_sub U, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => by ring
      rw [hsq_expand,
        wilsonExpectation_sum_finset_m53 β S
          (fun z₁ U => ∑ z₂ ∈ S, (c z₁ * c z₂) * (δ z₁ U * δ z₂ U))
          (fun z₁ _ => continuous_finsetSum S fun z₂ _ =>
            continuous_const.mul ((hδ_cont z₁).mul (hδ_cont z₂)))]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [wilsonExpectation_sum_finset_m53 β S
        (fun z₂ U => (c z₁ * c z₂) * (δ z₁ U * δ z₂ U))
        (fun z₂ _ => continuous_const.mul ((hδ_cont z₁).mul (hδ_cont z₂)))]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [wilsonExpectation_const_mul β (c z₁ * c z₂) (fun U => δ z₁ U * δ z₂ U)]
      have hcov_eq := weightedCovariance_pullback_m53 r β (hP_cont z₁) (hP_cont z₂)
      dsimp only at hcov_eq
      rw [hcov_eq]
      rfl
    rw [hbilin]
    let K_geom : ℝ := ((1 + q_sp) / (1 - q_sp)) ^ 3
    have hgeom_univ :
        (∑ w : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q_sp ^ (torusSpatialL1Dist w)) ≤ K_geom :=
      (coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction
        (N := N)).1.2 hq_nn hq_lt1
    have hrow_sum : ∀ z₁ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
        (∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂))) ≤ K_geom := by
      intro z₁
      have hinj : Function.Injective
          (fun z₂ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3) => z₁ - z₂) := by
        intro a b h
        dsimp only at h
        calc a = z₁ - (z₁ - a) := by abel
          _ = z₁ - (z₁ - b) := by rw [h]
          _ = b := by abel
      calc (∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))
          = ∑ w ∈ S.image (fun z₂ => z₁ - z₂), q_sp ^ (torusSpatialL1Dist w) :=
              (Finset.sum_image (f := fun w => q_sp ^ (torusSpatialL1Dist w))
                fun a _ b _ h => hinj h).symm
        _ ≤ ∑ w : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q_sp ^ (torusSpatialL1Dist w) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => pow_nonneg hq_nn _
        _ ≤ K_geom := hgeom_univ
    have hcol_sum : ∀ z₂ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
        (∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂))) ≤ K_geom := by
      intro z₂
      have hinj : Function.Injective
          (fun z₁ : ZMod (M 1) × ZMod (M 2) × ZMod (M 3) => z₁ - z₂) := by
        intro a b h
        dsimp only at h
        calc a = (a - z₂) + z₂ := by abel
          _ = (b - z₂) + z₂ := by rw [h]
          _ = b := by abel
      calc (∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))
          = ∑ w ∈ S.image (fun z₁ => z₁ - z₂), q_sp ^ (torusSpatialL1Dist w) :=
              (Finset.sum_image (f := fun w => q_sp ^ (torusSpatialL1Dist w))
                fun a _ b _ h => hinj h).symm
        _ ≤ ∑ w : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q_sp ^ (torusSpatialL1Dist w) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => pow_nonneg hq_nn _
        _ ≤ K_geom := hgeom_univ
    have hterm_le : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
        (c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂) ≤
          (((c z₁) ^ 2 + (c z₂) ^ 2) / 2) *
            (C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) * weightedVariance wr (P 0)) := by
      intro z₁ hz₁ z₂ hz₂
      have h1 :
          (c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂) ≤
            |(c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂)| := le_abs_self _
      rw [abs_mul, abs_mul] at h1
      have h2 : |c z₁| * |c z₂| ≤ ((c z₁) ^ 2 + (c z₂) ^ 2) / 2 := by
        have hnn : 0 ≤ (|c z₁| - |c z₂|) ^ 2 := sq_nonneg _
        have hsq1 : |c z₁| ^ 2 = (c z₁) ^ 2 := sq_abs _
        have hsq2 : |c z₂| ^ 2 = (c z₂) ^ 2 := sq_abs _
        linarith only [hnn, hsq1, hsq2,
          (by ring : (|c z₁| - |c z₂|) ^ 2 = |c z₁| ^ 2 + |c z₂| ^ 2 - 2 * (|c z₁| * |c z₂|))]
      have h3 : (|c z₁| * |c z₂|) * |weightedCovariance wr (P z₁) (P z₂)| ≤
          (((c z₁) ^ 2 + (c z₂) ^ 2) / 2) *
            (C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) * weightedVariance wr (P 0)) :=
        mul_le_mul h2 (hclust z₁ hz₁ z₂ hz₂) (abs_nonneg _) (by positivity)
      exact h1.trans h3
    have hsum1 :
        (∑ z₁ ∈ S, ∑ z₂ ∈ S, (c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂)) ≤
        (1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0)) *
          ((∑ z₁ ∈ S, (c z₁) ^ 2 * ∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂))) +
            (∑ z₂ ∈ S, (c z₂) ^ 2 * ∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))) := by
      have hle := Finset.sum_le_sum fun z₁ hz₁ =>
        Finset.sum_le_sum fun z₂ hz₂ => hterm_le z₁ hz₁ z₂ hz₂
      refine hle.trans_eq ?_
      have hsplit :
          (∑ z₁ ∈ S, ∑ z₂ ∈ S,
            (((c z₁) ^ 2 + (c z₂) ^ 2) / 2) *
              (C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) * weightedVariance wr (P 0))) =
          (∑ z₁ ∈ S, ∑ z₂ ∈ S,
            ((1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0))) *
              ((c z₁) ^ 2 * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))) +
          (∑ z₁ ∈ S, ∑ z₂ ∈ S,
            ((1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0))) *
              ((c z₂) ^ 2 * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z₂ _ => by ring
      rw [hsplit]
      have hA :
          (∑ z₁ ∈ S, ∑ z₂ ∈ S,
            ((1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0))) *
              ((c z₁) ^ 2 * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))) =
          (1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0)) *
            ∑ z₁ ∈ S, (c z₁) ^ 2 * ∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hB :
          (∑ z₁ ∈ S, ∑ z₂ ∈ S,
            ((1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0))) *
              ((c z₂) ^ 2 * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))) =
          (1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0)) *
            ∑ z₂ ∈ S, (c z₂) ^ 2 * ∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hA, hB, ← mul_add]
    have hA_le :
        (∑ z₁ ∈ S, (c z₁) ^ 2 * ∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂))) ≤
          K_geom * ∑ z ∈ S, (c z) ^ 2 := by
      calc (∑ z₁ ∈ S, (c z₁) ^ 2 * ∑ z₂ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))
          ≤ ∑ z₁ ∈ S, (c z₁) ^ 2 * K_geom :=
              Finset.sum_le_sum fun z₁ _ => mul_le_mul_of_nonneg_left (hrow_sum z₁) (sq_nonneg _)
        _ = K_geom * ∑ z ∈ S, (c z) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    have hB_le :
        (∑ z₂ ∈ S, (c z₂) ^ 2 * ∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂))) ≤
          K_geom * ∑ z ∈ S, (c z) ^ 2 := by
      calc (∑ z₂ ∈ S, (c z₂) ^ 2 * ∑ z₁ ∈ S, q_sp ^ (torusSpatialL1Dist (z₁ - z₂)))
          ≤ ∑ z₂ ∈ S, (c z₂) ^ 2 * K_geom :=
              Finset.sum_le_sum fun z₂ _ => mul_le_mul_of_nonneg_left (hcol_sum z₂) (sq_nonneg _)
        _ = K_geom * ∑ z ∈ S, (c z) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
    have hcoef_nn : 0 ≤ (1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0)) :=
      mul_nonneg (by norm_num) (mul_nonneg hC_nn hvar_P0_nn)
    calc (∑ z₁ ∈ S, ∑ z₂ ∈ S, (c z₁ * c z₂) * weightedCovariance wr (P z₁) (P z₂))
        ≤ (1 / 2 : ℝ) * (C_sp * weightedVariance wr (P 0)) *
            (K_geom * ∑ z ∈ S, (c z) ^ 2 + K_geom * ∑ z ∈ S, (c z) ^ 2) :=
          hsum1.trans (mul_le_mul_of_nonneg_left (add_le_add hA_le hB_le) hcoef_nn)
      _ = C_sp * K_geom * weightedVariance wr (P 0) * ∑ z ∈ S, (c z) ^ 2 := by ring

private theorem ratio_from_weighted_sumSq_m53
    {a b d S_sq V E : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (hV_nn : 0 ≤ V)
    (hV : V ≤ S_sq * (b / d))
    (hE : S_sq * (a / d) ≤ E) :
    0 < Real.sqrt (1 - a / b) ∧
    Real.sqrt (1 - a / b) < 1 ∧
    (1 - (Real.sqrt (1 - a / b)) ^ 2) * V ≤ E := by
  have hb_pos : 0 < b := lt_trans ha hab
  have hrat_pos : 0 < a / b := div_pos ha hb_pos
  have hrat_lt1 : a / b < 1 := (div_lt_one hb_pos).mpr hab
  have hsub_pos : 0 < 1 - a / b := by linarith only [hrat_lt1]
  have hsub_lt1 : 1 - a / b < 1 := by linarith only [hrat_pos]
  refine ⟨Real.sqrt_pos.mpr hsub_pos, ?_, ?_⟩
  · calc Real.sqrt (1 - a / b) < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hsub_pos) hsub_lt1
      _ = 1 := Real.sqrt_one
  · rw [Real.sq_sqrt (le_of_lt hsub_pos)]
    have h1 : 1 - (1 - a / b) = a / b := by ring
    rw [h1]
    have hm : (a / b) * V ≤ (a / b) * (S_sq * (b / d)) :=
      mul_le_mul_of_nonneg_left hV (le_of_lt hrat_pos)
    have hcancel : (a / b) * (S_sq * (b / d)) = S_sq * (a / d) := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hd]
    have _ := hV_nn
    exact (hm.trans_eq hcancel).trans hE

/-- **Section 2 Public Theorem — Constructive Arbitrary-Coefficient (`∀ c⁺, c⁻`), Multi-Site,
Joint Two-Slice (`{x_0 = k₀, x_0 = 2 M_fine - k₀}`) Intermediate-Scale `2^r` Collar
Conditional-Variance Ratio Coercivity and `|S|`-Free, 4D-Volume-Uniform Schur `ℓ² → ℓ²`
Spatial-Clustering Upgrade**:
1. **Explicit Periodic `d`-Spaced Sublattice Witness & Contraction-Factor Bounds**:
   - For every `1 ≤ d` and every 4D coarse torus `M`, there exists an explicit periodic sublattice
     `S ⊆ ZMod (M 1) × ZMod (M 2) × ZMod (M 3)` satisfying `IsCoarseLInfSeparated d S` and
     `S.card = (M 1 / d) * (M 2 / d) * (M 3 / d)` (`1 ≤ S.card` whenever `∀ j : Fin 3, d ≤ M j.succ`);
   - For every `2 ≤ N`, `1 ≤ r`, `cardS : ℕ`, `C_sp q_sp : ℝ`,
     `0 < multiSiteTwoSliceCollarContractionFactor N r cardS < 1` and
     `0 < schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp < 1`.
2. **Sign-Cancellation-Free Multi-Site Single-Slice (`k₀ = 0`) & Joint Two-Slice
   (`1 ≤ k₀ < M_fine`, `{x_0 = k₀, x_0 = 2 M_fine - k₀}`) Orthogonal Sum-of-Squares Fluctuation
   Floors and `(M, β, k₀, ℓ, c⁺, c⁻)`-Independent Conditional-Variance Ratio Coercivity**:
   - Across **any** `IsCoarseLInfSeparated 3 S`, **any** signed/oscillating real coefficient
     profiles `c₀, c_plus, c_minus : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ`, **any** boundary
     slice index `1 ≤ k₀ < M_fine` (plus single-slice `k₀ = 0`), and **any** collar half-thickness
     `1 ≤ ℓ ≤ M_fine - k₀`:
     - `H₀` (`k₀ = 0`) and `H` (`1 ≤ k₀ < M_fine`) are supported on
       `IsFoldedBoundarySpatialLink M_fine 0` and `IsFoldedBoundarySpatialLink M_fine k₀`;
     - All cross-site and cross-slice Dyson–Schwinger Casimir covariances vanish identically, so
       signs square without cancellation:
       `(∑_{z ∈ S} (c₀ z)²) · (((2^r - 1)(N² - 1)) / (1728 N² β²)) ≤ 𝔼_β[(H₀ - blockFoldedTransfer M_fine 0 β ℓ H₀)²]`
       and
       `(∑_{z ∈ S} ((c⁺_z)² + (c⁻_z)²)) · (((2^r - 1)(N² - 1)) / (1728 N² β²)) ≤ 𝔼_β[(H - blockFoldedTransfer M_fine k₀ β ℓ H)²]`;
     - Both `β^{-2}` and `∑ ((c⁺_z)² + (c⁻_z)²)` cancel in the conditional-variance ratio, yielding
       `(1 - (multiSiteTwoSliceCollarContractionFactor N r S.card)²) · Var_β(H) ≤ 𝔼_β[(H - blockFoldedTransfer M_fine k₀ β ℓ H)²]`
       (and likewise for `H₀` at `k₀ = 0`).
3. **`|S|`-Independent, 4D-Volume-Uniform Schur `ℓ² → ℓ²` Spatial-Clustering Upgrade**:
   Under equal-time coarse spatial `L¹`-exponential clustering
   `|weightedCovariance w_r (P z₁) (P z₂)| ≤ C_sp · q_sp^{torusSpatialL1Dist (z₁ - z₂)} · Var_{w_r}(P 0)`
   (`0 ≤ C_sp`, `0 ≤ q_sp < 1`), Schur's `ℓ² → ℓ²` bilinear test replaces `S.card` by the universal
   dimension-independent geometric constant `C_sp · ((1 + q_sp)/(1 - q_sp))³`, proving
   `Var_β(H) ≤ 2 · C_sp · ((1 + q_sp)/(1 - q_sp))³ · Var_{w_r}(P 0) · ∑_{z ∈ S} ((c⁺_z)² + (c⁻_z)²)`
   and the **`|S|`-independent, 4D-volume-uniform, `(c⁺, c⁻, k₀, ℓ, β)`-independent** variance-ratio
   floor
   `(1 - (schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp)²) · Var_β(H) ≤ 𝔼_β[(H - blockFoldedTransfer M_fine k₀ β ℓ H)²]`
   (and likewise for `H₀` at `k₀ = 0`). -/
theorem multiSiteAndTwoSliceCollar_betaFree_varianceRatio_and_schurClustering
    {N : ℕ} (hN : 2 ≤ N) :
    ((∀ {d : ℕ}, 1 ≤ d → ∀ (M : Fin 4 → ℕ) [∀ α, NeZero (M α)],
        ∃ S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)),
          IsCoarseLInfSeparated d S ∧
          S.card = (M 1 / d) * (M 2 / d) * (M 3 / d) ∧
          ((∀ j : Fin 3, d ≤ M j.succ) → 1 ≤ S.card)) ∧
      (∀ {r : ℕ}, 1 ≤ r → ∀ (cardS : ℕ) (C_sp q_sp : ℝ),
        0 < multiSiteTwoSliceCollarContractionFactor N r cardS ∧
        multiSiteTwoSliceCollarContractionFactor N r cardS < 1 ∧
        0 < schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp ∧
        schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp < 1)) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) →
        (∀ α : Fin 4, 2 ≤ M_half α) →
        ∀ {β : ℝ}, constructiveMultiscaleThreshold N r ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r M i.succ : ℕ) : ℝ)) →
        ∀ {S : Finset (ZMod (M 1) × ZMod (M 2) × ZMod (M 3))},
          IsCoarseLInfSeparated 3 S →
            let Lk := rgScaleLattice r M
            let Mfine : ℕ := 2 ^ r * M_half 0
            let wr := iteratedPushWeight r (boltzmannWeight (N := N) (L := Lk) β)
            let P : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N M → ℝ :=
              fun z => zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
            let F_slice : ℕ → (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N Lk → ℝ :=
              fun t z U => P z (pureRGDecimate r (timeShiftConfig ((t : ℕ) : ZMod (Lk 0)) U))
            (∀ (c₀ : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ),
              let H₀ : GaugeConfig N Lk → ℝ := fun U => ∑ z ∈ S, c₀ z * F_slice 0 z U
              (∀ U₁ U₂ : GaugeConfig N Lk,
                (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine 0 e → U₁ e = U₂ e) →
                  H₀ U₁ = H₀ U₂) ∧
              (∀ {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ Mfine →
                (∑ z ∈ S, (c₀ z) ^ 2) *
                    ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
                      (1728 * (N : ℝ) ^ 2 * β ^ 2)) ≤
                  wilsonExpectation N Lk β
                    (fun U => (H₀ U - blockFoldedTransfer Mfine 0 β ℓ H₀ U) ^ 2) ∧
                (1 - (multiSiteTwoSliceCollarContractionFactor N r S.card) ^ 2) *
                    wilsonVariance N Lk β H₀ ≤
                  wilsonExpectation N Lk β
                    (fun U => (H₀ U - blockFoldedTransfer Mfine 0 β ℓ H₀ U) ^ 2) ∧
                (∀ {C_sp q_sp : ℝ}, 0 ≤ C_sp → 0 ≤ q_sp → q_sp < 1 →
                  (∀ z₁ ∈ S, ∀ z₂ ∈ S,
                    |weightedCovariance wr (P z₁) (P z₂)| ≤
                      C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) *
                        weightedVariance wr (P 0)) →
                  wilsonVariance N Lk β H₀ ≤
                    C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
                      (∑ z ∈ S, (c₀ z) ^ 2) ∧
                  (1 - (schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp) ^ 2) *
                      wilsonVariance N Lk β H₀ ≤
                    wilsonExpectation N Lk β
                      (fun U => (H₀ U - blockFoldedTransfer Mfine 0 β ℓ H₀ U) ^ 2)))) ∧
            (∀ {k₀ : ℕ}, 1 ≤ k₀ → k₀ < Mfine →
              ∀ (c_plus c_minus : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → ℝ),
                let H : GaugeConfig N Lk → ℝ :=
                  fun U =>
                    ∑ z ∈ S,
                      (c_plus z * F_slice k₀ z U +
                        c_minus z * F_slice (2 * Mfine - k₀) z U)
                (∀ U₁ U₂ : GaugeConfig N Lk,
                  (∀ e : Link4D Lk, IsFoldedBoundarySpatialLink Mfine k₀ e → U₁ e = U₂ e) →
                    H U₁ = H U₂) ∧
                (∀ {ℓ : ℕ}, 1 ≤ ℓ → k₀ + ℓ ≤ Mfine →
                  (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
                      ((((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1)) /
                        (1728 * (N : ℝ) ^ 2 * β ^ 2)) ≤
                    wilsonExpectation N Lk β
                      (fun U => (H U - blockFoldedTransfer Mfine k₀ β ℓ H U) ^ 2) ∧
                  (1 - (multiSiteTwoSliceCollarContractionFactor N r S.card) ^ 2) *
                      wilsonVariance N Lk β H ≤
                    wilsonExpectation N Lk β
                      (fun U => (H U - blockFoldedTransfer Mfine k₀ β ℓ H U) ^ 2) ∧
                  (∀ {C_sp q_sp : ℝ}, 0 ≤ C_sp → 0 ≤ q_sp → q_sp < 1 →
                    (∀ z₁ ∈ S, ∀ z₂ ∈ S,
                      |weightedCovariance wr (P z₁) (P z₂)| ≤
                        C_sp * q_sp ^ (torusSpatialL1Dist (z₁ - z₂)) *
                          weightedVariance wr (P 0)) →
                    wilsonVariance N Lk β H ≤
                      2 * C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 *
                        weightedVariance wr (P 0) *
                        (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) ∧
                    (1 - (schurClusteredTwoSliceCollarContractionFactor N r C_sp q_sp) ^ 2) *
                        wilsonVariance N Lk β H ≤
                      wilsonExpectation N Lk β
                        (fun U => (H U - blockFoldedTransfer Mfine k₀ β ℓ H U) ^ 2))))) := by
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNr_pos
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by linarith [sq_le_sq' (by linarith) hNr2]
  have hN21_le : (N : ℝ) ^ 2 - 1 ≤ (N : ℝ) ^ 2 := by linarith
  have hc1_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (stage1CancelRate N) := Real.one_le_exp (le_of_lt hc1_pos)
  have hab_gen : ∀ {r : ℕ}, 1 ≤ r → ∀ {W : ℝ}, 1 ≤ W →
      0 < ((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ∧
      ((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) <
        6912 * W * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) := by
    intro r hr1 W hW1
    have hR2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    have hpos : (0 : ℝ) < ((2 ^ r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle256 : ((2 ^ r - 1 : ℕ) : ℝ) ≤ ((256 : ℝ) ^ r) := by
      calc ((2 ^ r - 1 : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        _ = (2 : ℝ) ^ r := by push_cast; rfl
        _ ≤ (256 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have h1 : ((2 ^ r - 1 : ℕ) : ℝ) * ((N : ℝ) ^ 2 - 1) ≤ ((256 : ℝ) ^ r) * (N : ℝ) ^ 2 :=
      mul_le_mul hle256 hN21_le (le_of_lt hN21_pos) (by positivity)
    have h2 : ((256 : ℝ) ^ r) * (N : ℝ) ^ 2 <
        6912 * 1 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * 1 := by
      have hp : 0 < (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) := mul_pos hN2_pos (by positivity)
      linarith only [hp]
    have h3 : 6912 * 1 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * 1 ≤
        6912 * W * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) := by
      have hm1 : 6912 * 1 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) ≤
          6912 * W * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) := by
        have hp : 0 ≤ (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) := by positivity
        nlinarith only [hW1, hp]
      have hW0 : 0 ≤ W := le_trans zero_le_one hW1
      calc 6912 * 1 * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * 1
          ≤ 6912 * W * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * 1 :=
              mul_le_mul_of_nonneg_right hm1 zero_le_one
        _ ≤ 6912 * W * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
    exact ⟨mul_pos hpos hN21_pos, lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro d hd1 M _
    rcases periodicCoarseSublattice_card_and_sep_m53 hd1 M with ⟨hsep, hcard⟩
    refine ⟨periodicCoarseSublattice_m53 d M, hsep, hcard, fun hMd => ?_⟩
    rw [hcard]
    have hd_pos : 0 < d := by omega
    have h1 : 1 ≤ M 1 / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using hMd 0)
    have h2 : 1 ≤ M 2 / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using hMd 1)
    have h3 : 1 ≤ M 3 / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa using hMd 2)
    calc 1 = 1 * 1 * 1 := by decide
      _ ≤ (M 1 / d) * (M 2 / d) * (M 3 / d) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  · intro r hr1 cardS C_sp q_sp
    have hW_card : (1 : ℝ) ≤ ((max 1 cardS : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 cardS
    have hW_schur : (1 : ℝ) ≤ max 1 (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3) :=
      le_max_left 1 _
    rcases hab_gen hr1 hW_card with ⟨ha1, hab1⟩
    rcases hab_gen hr1 hW_schur with ⟨ha2, hab2⟩
    rcases ratio_from_weighted_sumSq_m53 ha1 hab1 zero_lt_one (S_sq := 1)
      (le_of_lt (div_pos (lt_trans ha1 hab1) zero_lt_one))
      (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) with ⟨hp1, hlt1, _⟩
    rcases ratio_from_weighted_sumSq_m53 ha2 hab2 zero_lt_one (S_sq := 1)
      (le_of_lt (div_pos (lt_trans ha2 hab2) zero_lt_one))
      (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) with ⟨hp2, hlt2, _⟩
    exact ⟨hp1, hlt1, hp2, hlt2⟩
  · intro r hr1 M M_half _ heven hM2 β hβ_thr hlog S hsep Lk Mfine wr P F_slice
    have hβ_pos : 0 < β := by
      have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
      have h2 : (2 : ℝ) ≤ constructiveWeakCouplingThreshold N := le_max_left _ _
      linarith
    have hvar_nn : ∀ G : GaugeConfig N Lk → ℝ, 0 ≤ wilsonVariance N Lk β G := by
      intro G
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N Lk β))
    have hP0_ub :
        weightedVariance wr (P 0) ≤
          (2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2 :=
      (coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction
        (N := N)).2.2 hN r heven hM2 hβ_thr hlog |>.1
    have hvar_P0_nn : 0 ≤ weightedVariance wr (P 0) := by
      rw [(weightedExpectation_and_variance_pullback_m53 r β
        (continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite (0 : ZMod (M 1) × ZMod (M 2) × ZMod (M 3))))).2]
      exact hvar_nn _
    have hW_card : (1 : ℝ) ≤ ((max 1 S.card : ℕ) : ℝ) := by
      exact_mod_cast le_max_left 1 S.card
    have hcard_le_max : (S.card : ℝ) ≤ ((max 1 S.card : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 S.card
    rcases hab_gen hr1 hW_card with ⟨ha_c, hab_c⟩
    have hd_pos : 0 < 1728 * (N : ℝ) ^ 2 * β ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · intro c₀ H₀
      rcases multiSite_zeroSlice_fluct_floor_m53 hN hr1 heven hM2 hβ_thr hlog hsep c₀ with
        ⟨hbnd0, hfl0⟩
      rcases singleSlice_cauchySchwarz_and_schur_variance_le_m53 (N := N) r β S c₀ 0 with
        ⟨hcs0, hschur0⟩
      refine ⟨hbnd0, ?_⟩
      intro ℓ hℓ1 hℓ_le
      have hE0 := hfl0 hℓ1 hℓ_le
      have hsum0_nn : 0 ≤ ∑ z ∈ S, (c₀ z) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hV0_cs :
          wilsonVariance N Lk β H₀ ≤
            (∑ z ∈ S, (c₀ z) ^ 2) *
              ((6912 * ((max 1 S.card : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
        have h1 : (S.card : ℝ) * weightedVariance wr (P 0) ≤
            ((max 1 S.card : ℕ) : ℝ) *
              ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          mul_le_mul hcard_le_max hP0_ub hvar_P0_nn (by positivity)
        have h2 : ((max 1 S.card : ℕ) : ℝ) *
              ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) ≤
            (6912 * ((max 1 S.card : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
              Real.exp (stage1CancelRate N)) /
              (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          have hp : 0 ≤ ((max 1 S.card : ℕ) : ℝ) * ((256 : ℝ) ^ r) *
              Real.exp (stage1CancelRate N) / β ^ 2 := by positivity
          have heq :
              (6912 * ((max 1 S.card : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2) =
              4 * (((max 1 S.card : ℕ) : ℝ) * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N) / β ^ 2) := by
            field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
          have heq2 :
              ((max 1 S.card : ℕ) : ℝ) *
                ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) =
              2 * (((max 1 S.card : ℕ) : ℝ) * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N) / β ^ 2) := by ring
          linarith only [hp, heq, heq2]
        calc wilsonVariance N Lk β H₀
            ≤ ((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c₀ z) ^ 2) := hcs0
          _ = (∑ z ∈ S, (c₀ z) ^ 2) * ((S.card : ℝ) * weightedVariance wr (P 0)) := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) hsum0_nn
      have hrat0_cs :=
        (ratio_from_weighted_sumSq_m53 ha_c hab_c hd_pos (hvar_nn H₀) hV0_cs hE0).2.2
      refine ⟨hE0, hrat0_cs, ?_⟩
      intro C_sp q_sp hC_nn hq_nn hq_lt1 hclust
      have hv_sc0 := hschur0 hC_nn hq_nn hq_lt1 hclust
      let W_sc : ℝ := max 1 (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3)
      have hW_sc1 : 1 ≤ W_sc := le_max_left 1 _
      have hsc_le_W : C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 ≤ W_sc := le_max_right 1 _
      rcases hab_gen hr1 hW_sc1 with ⟨ha_s, hab_s⟩
      have hV0_sc :
          wilsonVariance N Lk β H₀ ≤
            (∑ z ∈ S, (c₀ z) ^ 2) *
              ((6912 * W_sc * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
        have h1 : C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) ≤
            W_sc * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          mul_le_mul hsc_le_W hP0_ub hvar_P0_nn (le_trans zero_le_one hW_sc1)
        have h2 : W_sc * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) ≤
            (6912 * W_sc * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
              Real.exp (stage1CancelRate N)) /
              (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          have hp : 0 ≤ W_sc * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) / β ^ 2 :=
            div_nonneg
              (mul_nonneg (mul_nonneg (le_trans zero_le_one hW_sc1) (by positivity))
                (le_of_lt (Real.exp_pos _)))
              (sq_nonneg β)
          have heq :
              (6912 * W_sc * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2) =
              4 * (W_sc * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) / β ^ 2) := by
            field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
          have heq2 :
              W_sc * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2) =
              2 * (W_sc * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N) / β ^ 2) := by ring
          linarith only [hp, heq, heq2]
        calc wilsonVariance N Lk β H₀
            ≤ (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0)) *
                (∑ z ∈ S, (c₀ z) ^ 2) := hv_sc0
          _ = (∑ z ∈ S, (c₀ z) ^ 2) *
                (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0)) :=
              mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans h2) hsum0_nn
      exact ⟨hv_sc0,
        (ratio_from_weighted_sumSq_m53 ha_s hab_s hd_pos (hvar_nn H₀) hV0_sc hE0).2.2⟩
    · intro k₀ hk0_1 hk0_lt c_plus c_minus H
      rcases multiSite_twoSlice_fluct_floor_m53 hN hr1 heven hM2 hβ_thr hlog hsep
        hk0_1 hk0_lt c_plus c_minus with ⟨hbnd2, hfl2⟩
      rcases singleSlice_cauchySchwarz_and_schur_variance_le_m53 (N := N) r β S c_plus k₀ with
        ⟨hcs_p, hschur_p⟩
      rcases singleSlice_cauchySchwarz_and_schur_variance_le_m53 (N := N) r β S c_minus
        (2 * Mfine - k₀) with ⟨hcs_m, hschur_m⟩
      have hdec_cont : Continuous (pureRGDecimate (N := N) (M := M) r) :=
        (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
          (N := N) r (M := M)).1.2.1
      have hF_cont : ∀ (t : ℕ) (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)),
          Continuous (F_slice t z) := fun t z =>
        ((continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)).comp hdec_cont).comp
          (continuous_timeShiftConfig ((t : ℕ) : ZMod (Lk 0)))
      let H_p : GaugeConfig N Lk → ℝ := fun U => ∑ z ∈ S, c_plus z * F_slice k₀ z U
      let H_m : GaugeConfig N Lk → ℝ :=
        fun U => ∑ z ∈ S, c_minus z * F_slice (2 * Mfine - k₀) z U
      have hHp_cont : Continuous H_p :=
        continuous_finsetSum S fun z _ => continuous_const.mul (hF_cont k₀ z)
      have hHm_cont : Continuous H_m :=
        continuous_finsetSum S fun z _ => continuous_const.mul (hF_cont (2 * Mfine - k₀) z)
      have hH_split : H = fun U => H_p U + H_m U := by
        funext U; dsimp only [H, H_p, H_m]; exact Finset.sum_add_distrib
      have hvar_H_add :
          wilsonVariance N Lk β H ≤
            2 * wilsonVariance N Lk β H_p + 2 * wilsonVariance N Lk β H_m := by
        rw [hH_split]; exact wilsonVariance_add_le_two_m53 β hHp_cont hHm_cont
      refine ⟨hbnd2, ?_⟩
      intro ℓ hℓ1 hk0_ℓ
      have hE2 := hfl2 hℓ1 hk0_ℓ
      have hsum2_eq :
          (∑ z ∈ S, (c_plus z) ^ 2) + (∑ z ∈ S, (c_minus z) ^ 2) =
            ∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2) :=
        Finset.sum_add_distrib.symm
      have hsum2_nn : 0 ≤ ∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2) :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hV2_cs :
          wilsonVariance N Lk β H ≤
            (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
              ((6912 * ((max 1 S.card : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
        have h1 : 2 * ((S.card : ℝ) * weightedVariance wr (P 0)) ≤
            2 * (((max 1 S.card : ℕ) : ℝ) *
              ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hcard_le_max hP0_ub hvar_P0_nn (by positivity)) (by norm_num)
        have h2 :
            2 * (((max 1 S.card : ℕ) : ℝ) *
              ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) =
            (6912 * ((max 1 S.card : ℕ) : ℝ) * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
              Real.exp (stage1CancelRate N)) /
              (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
        have hcs_comb :
            wilsonVariance N Lk β H ≤
              (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
                (2 * ((S.card : ℝ) * weightedVariance wr (P 0))) := by
          have hp_le : 2 * wilsonVariance N Lk β H_p ≤
              2 * (((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c_plus z) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_p (by norm_num)
          have hm_le : 2 * wilsonVariance N Lk β H_m ≤
              2 * (((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c_minus z) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_m (by norm_num)
          calc wilsonVariance N Lk β H
              ≤ 2 * (((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c_plus z) ^ 2)) +
                  2 * (((S.card : ℝ) * weightedVariance wr (P 0)) * (∑ z ∈ S, (c_minus z) ^ 2)) :=
                hvar_H_add.trans (add_le_add hp_le hm_le)
            _ = ((∑ z ∈ S, (c_plus z) ^ 2) + (∑ z ∈ S, (c_minus z) ^ 2)) *
                  (2 * ((S.card : ℝ) * weightedVariance wr (P 0))) := by ring
            _ = _ := by rw [hsum2_eq]
        exact hcs_comb.trans (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hsum2_nn)
      have hrat2_cs :=
        (ratio_from_weighted_sumSq_m53 ha_c hab_c hd_pos (hvar_nn H) hV2_cs hE2).2.2
      refine ⟨hE2, hrat2_cs, ?_⟩
      intro C_sp q_sp hC_nn hq_nn hq_lt1 hclust
      have hv_scp := hschur_p hC_nn hq_nn hq_lt1 hclust
      have hv_scm := hschur_m hC_nn hq_nn hq_lt1 hclust
      have hv_sc2 :
          wilsonVariance N Lk β H ≤
            2 * C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
              (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) := by
        have hp_le := mul_le_mul_of_nonneg_left hv_scp (by norm_num : (0 : ℝ) ≤ 2)
        have hm_le := mul_le_mul_of_nonneg_left hv_scm (by norm_num : (0 : ℝ) ≤ 2)
        calc wilsonVariance N Lk β H
            ≤ 2 * (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
                  (∑ z ∈ S, (c_plus z) ^ 2)) +
                2 * (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
                  (∑ z ∈ S, (c_minus z) ^ 2)) :=
              hvar_H_add.trans (add_le_add hp_le hm_le)
          _ = 2 * C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
                ((∑ z ∈ S, (c_plus z) ^ 2) + (∑ z ∈ S, (c_minus z) ^ 2)) := by ring
          _ = _ := by rw [hsum2_eq]
      let W_sc : ℝ := max 1 (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3)
      have hW_sc1 : 1 ≤ W_sc := le_max_left 1 _
      have hsc_le_W : C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 ≤ W_sc := le_max_right 1 _
      rcases hab_gen hr1 hW_sc1 with ⟨ha_s, hab_s⟩
      have hV2_sc :
          wilsonVariance N Lk β H ≤
            (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
              ((6912 * W_sc * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
                Real.exp (stage1CancelRate N)) /
                (1728 * (N : ℝ) ^ 2 * β ^ 2)) := by
        have h1 : 2 * (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0)) ≤
            2 * (W_sc * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsc_le_W hP0_ub hvar_P0_nn (le_trans zero_le_one hW_sc1)) (by norm_num)
        have h2 :
            2 * (W_sc * ((2 * ((256 : ℝ) ^ r) * Real.exp (stage1CancelRate N)) / β ^ 2)) =
            (6912 * W_sc * (N : ℝ) ^ 2 * ((256 : ℝ) ^ r) *
              Real.exp (stage1CancelRate N)) /
              (1728 * (N : ℝ) ^ 2 * β ^ 2) := by
          field_simp [hNr_ne, ne_of_gt hβ_pos]; ring
        calc wilsonVariance N Lk β H
            ≤ (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
                (2 * (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0))) := by
              linarith only [hv_sc2,
                (by ring :
                  2 * C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0) *
                    (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) =
                  (∑ z ∈ S, ((c_plus z) ^ 2 + (c_minus z) ^ 2)) *
                    (2 * (C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wr (P 0))))]
          _ ≤ _ := mul_le_mul_of_nonneg_left (h1.trans_eq h2) hsum2_nn
      exact ⟨hv_sc2,
        (ratio_from_weighted_sumSq_m53 ha_s hab_s hd_pos (hvar_nn H) hV2_sc hE2).2.2⟩


/-! ## Section 3: `16^{k_n} / β_n`-Sharpened `O_N(8^{k_n} / (d_RG · β_n))` Static Equal-Time
Variance Threshold, Diverging `Ω_N(32^{k_n} / β_n) → +∞` Headroom, and Dynamic-Hypothesis-Free
Continuum Mass-Gap Closure -/

private theorem nat_sq_le_sixteen_pow_m53 (k : ℕ) :
    ((k : ℕ) : ℝ) ^ 2 ≤ (16 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      cases k with
      | zero => norm_num
      | succ m =>
          have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
            have h : 1 ≤ m + 1 := by omega
            exact_mod_cast h
          have hstep : (((m + 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast at hk1 ⊢
            nlinarith only [hk1]
          calc (((m + 1) + 1 : ℕ) : ℝ) ^ 2
              ≤ 16 * ((m + 1 : ℕ) : ℝ) ^ 2 := hstep
            _ ≤ 16 * (16 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (16 : ℝ) ^ ((m + 1) + 1) := (pow_succ' (16 : ℝ) (m + 1)).symm

private theorem sharpenedStaticVariance_implies_dirichlet_m53
    {N : ℕ} (hN : 2 ≤ N)
    {k r' : ℕ} (hr'k : r' ≤ k)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {K_phys a β : ℝ} (hK : 0 < K_phys) (ha : 0 < a) (hβ1 : 1 ≤ β)
    (hlog : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (y : Site4D M)
    (hvar :
      sharpenedStaticGlueballVarianceFloor N k r' K_phys a β ≤
        weightedVariance
          (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β))
          (zeroSliceOctahedralScalarPlaquette (N := N) y)) :
    coarseUnitStepDirichletEnergy
      (iteratedPushWeight r'
        (boltzmannWeight (N := N)
          (L := rgScaleLattice r' (rgScaleLattice (k - r') M)) β))
      (zeroSliceOctahedralScalarPlaquette (N := N) y ∘ pureRGDecimate (k - r')) ≤
    2 * (K_phys * (((2 ^ r' : ℕ) : ℝ) * a)) *
      weightedVariance
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β))
        (zeroSliceOctahedralScalarPlaquette (N := N) y) := by
  let m : ℕ := k - r'
  have hmr : m + r' = k := Nat.sub_add_cancel hr'k
  have hlog_mr : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice (m + r') M i.succ : ℕ) : ℝ) := by
    rwa [hmr]
  have hdir_min :=
    (((directTraceCylinderWall_and_multiSpoke_staticVariance_amplification (N := N)).2.1.2
      hN m r' heven hM2 hβ1 hlog_mr).1 y).2.2
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  let C_pre : ℝ := 2 * (K_phys * (((2 ^ r' : ℕ) : ℝ) * a))
  have h2r_cast : ((2 ^ r' : ℕ) : ℝ) = (2 : ℝ) ^ r' := by push_cast; rfl
  have hC_pos : 0 < C_pre := by
    dsimp only [C_pre]; positivity
  have hpow64 : ((64 : ℝ) ^ k) * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') =
      ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r') := by
    rw [← hmr, pow_add]
    have h256 : ((64 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') = (256 : ℝ) ^ r' := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc ((64 : ℝ) ^ m * (64 : ℝ) ^ r') * (2 : ℝ) ^ r' * (2 : ℝ) ^ r'
        = (64 : ℝ) ^ m * (((64 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r')) := by ring
      _ = (64 : ℝ) ^ m * (256 : ℝ) ^ r' := by rw [h256]
  have hpow4 : ((4 : ℝ) ^ k) * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') =
      ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r') := by
    rw [← hmr, pow_add]
    have h16 : ((4 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r') = (16 : ℝ) ^ r' := by
      rw [← mul_pow, ← mul_pow]; norm_num
    calc ((4 : ℝ) ^ m * (4 : ℝ) ^ r') * (2 : ℝ) ^ r' * (2 : ℝ) ^ r'
        = (4 : ℝ) ^ m * (((4 : ℝ) ^ r') * ((2 : ℝ) ^ r') * ((2 : ℝ) ^ r')) := by ring
      _ = (4 : ℝ) ^ m * (16 : ℝ) ^ r' := by rw [h16]
  have hbr1 :
      (4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) / β ^ 2 =
        C_pre * staticGlueballVarianceDirichletFloor N k r' K_phys a β := by
    dsimp only [C_pre]
    unfold staticGlueballVarianceDirichletFloor
    rw [h2r_cast, mul_assoc 4608 ((64 : ℝ) ^ m) ((256 : ℝ) ^ r'), ← hpow64]
    field_simp [ne_of_gt hK, ne_of_gt ha, ne_of_gt hβ_pos]
    ring
  have hbr2 :
      (192 * ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) / β =
        C_pre *
          ((96 * ((4 : ℝ) ^ k) * ((2 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) /
            (K_phys * a * β)) := by
    dsimp only [C_pre]
    rw [h2r_cast, mul_assoc 192 ((4 : ℝ) ^ m) ((16 : ℝ) ^ r'), ← hpow4]
    field_simp [ne_of_gt hK, ne_of_gt ha, ne_of_gt hβ_pos]
    ring
  have hmin_mul : ∀ x y : ℝ, min (C_pre * x) (C_pre * y) = C_pre * min x y := by
    intro x y
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, min_eq_left (mul_le_mul_of_nonneg_left hxy (le_of_lt hC_pos))]
    · rw [min_eq_right hyx, min_eq_right (mul_le_mul_of_nonneg_left hyx (le_of_lt hC_pos))]
  have henv_eq :
      min
        ((4608 * ((64 : ℝ) ^ m) * ((256 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) / β ^ 2)
        ((192 * ((4 : ℝ) ^ m) * ((16 : ℝ) ^ r') * Real.exp (stage1CancelRate N / 6)) / β) =
      C_pre * sharpenedStaticGlueballVarianceFloor N k r' K_phys a β := by
    rw [hbr1, hbr2, hmin_mul]
    rfl
  rw [henv_eq] at hdir_min
  exact hdir_min.trans (mul_le_mul_of_nonneg_left hvar (le_of_lt hC_pos))

private theorem sharpenedStaticVariance_trajectory_headroom_m53
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG K_phys : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hK : 0 < K_phys)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let V_ceil : ℕ → ℝ := fun n =>
      (2 * ((256 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N)) / (βseq n) ^ 2
    let V_dRG_floor : ℕ → ℝ := fun n =>
      (4608 * ((128 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
        (K_phys * d_RG * (βseq n) ^ 2)
    let V_sharp_floor : ℕ → ℝ := fun n =>
      (192 * ((8 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
        (K_phys * d_RG * βseq n)
    (∀ (r'_seq : ℕ → ℕ),
      (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
      (∀ᶠ n in atTop,
        sharpenedStaticGlueballVarianceFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
          weightedVariance (wk_seq n) (O_oct n)) →
      ∀ᶠ n in atTop,
        coarseUnitStepDirichletEnergy
          (iteratedPushWeight (r'_seq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (r'_seq n)
                (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
              (βseq n)))
          (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
        2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
          weightedVariance (wk_seq n) (O_oct n)) ∧
    (∀ᶠ n in atTop,
      sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
        V_sharp_floor n) ∧
    (∀ᶠ n in atTop,
      V_dRG_floor n / V_sharp_floor n = (24 * ((16 : ℝ) ^ (kseq n))) / βseq n ∧
      V_ceil n / V_sharp_floor n =
        ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 96) *
          (((32 : ℝ) ^ (kseq n)) / βseq n)) ∧
    Tendsto (fun n => V_dRG_floor n / V_sharp_floor n) atTop atTop ∧
    Tendsto (fun n => V_ceil n / V_sharp_floor n) atTop atTop ∧
    (∀ᶠ n in atTop,
      sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) <
        V_ceil n) := by
  intro aseq kseq Mseq_c Lk_seq wk_seq O_oct V_ceil V_dRG_floor V_sharp_floor
  rcases (staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge.{0, 0} (N := N) hN).1
    hΛ hd_RG hK βseq hβ_top M0_seq Ms_seq hphys_time hphys_space with
    ⟨⟨hk_top, _, _, hauto_ev⟩, _⟩
  have hM_even : ∀ n (α : Fin 4), Mseq_c n α = 2 * (spIsoTorus (M0_seq n) (Ms_seq n) α) := by
    intro n α; fin_cases α <;> rfl
  have hM_ge2 : ∀ {n : ℕ}, 2 ≤ M0_seq n → 3 ≤ Ms_seq n →
      ∀ α : Fin 4, 2 ≤ spIsoTorus (M0_seq n) (Ms_seq n) α := by
    intro n h0 hs α
    fin_cases α
    · exact h0
    · exact le_trans (by decide) hs
    · exact le_trans (by decide) hs
    · exact le_trans (by decide) hs
  have hpart1 :
      ∀ (r'_seq : ℕ → ℕ),
        (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
        (∀ᶠ n in atTop,
          sharpenedStaticGlueballVarianceFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
            weightedVariance (wk_seq n) (O_oct n)) →
        ∀ᶠ n in atTop,
          coarseUnitStepDirichletEnergy
            (iteratedPushWeight (r'_seq n)
              (boltzmannWeight (N := N)
                (L := rgScaleLattice (r'_seq n)
                  (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
                (βseq n)))
            (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
          2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
            weightedVariance (wk_seq n) (O_oct n) := by
    intro r'_seq hr'_ev hvar_ev
    filter_upwards [hauto_ev, hr'_ev, hvar_ev] with n hauto hr' hvar
    rcases hauto with ⟨hβ1, ha_pos, _, _, hM02, hMs3, hlog⟩
    exact sharpenedStaticVariance_implies_dirichlet_m53 hN hr' (hM_even n)
      (hM_ge2 hM02 hMs3) hK ha_pos hβ1 hlog (0 : Site4D (Mseq_c n)) hvar
  have hfloor_le :
      ∀ᶠ n in atTop,
        sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
          V_sharp_floor n := by
    filter_upwards [hauto_ev] with n hauto
    rcases hauto with ⟨hβ1, ha_pos, hd_lo, _, _, _, _⟩
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have h2k_cast : ((2 ^ (kseq n) : ℕ) : ℝ) = (2 : ℝ) ^ (kseq n) := by push_cast; rfl
    rw [h2k_cast] at hd_lo
    have h8k : (8 : ℝ) ^ (kseq n) = ((4 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ (kseq n)) := by
      rw [← mul_pow]; norm_num
    have hbr_le :
        (96 * ((4 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ (0 : ℕ)) *
            Real.exp (stage1CancelRate N / 6)) /
          (K_phys * aseq n * βseq n) ≤ V_sharp_floor n := by
      dsimp only [V_sharp_floor]
      rw [pow_zero, mul_one, h8k,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hm : (d_RG / 2) * (192 * ((4 : ℝ) ^ (kseq n)) *
          Real.exp (stage1CancelRate N / 6) * K_phys * βseq n) ≤
          (((2 : ℝ) ^ (kseq n)) * aseq n) * (192 * ((4 : ℝ) ^ (kseq n)) *
          Real.exp (stage1CancelRate N / 6) * K_phys * βseq n) :=
        mul_le_mul_of_nonneg_right (le_of_lt hd_lo) (by positivity)
      linarith only [hm,
        (by ring : (d_RG / 2) * (192 * ((4 : ℝ) ^ (kseq n)) *
            Real.exp (stage1CancelRate N / 6) * K_phys * βseq n) =
          (96 * ((4 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) *
            (K_phys * d_RG * βseq n)),
        (by ring : (((2 : ℝ) ^ (kseq n)) * aseq n) * (192 * ((4 : ℝ) ^ (kseq n)) *
            Real.exp (stage1CancelRate N / 6) * K_phys * βseq n) =
          (192 * (((4 : ℝ) ^ (kseq n)) * ((2 : ℝ) ^ (kseq n))) *
            Real.exp (stage1CancelRate N / 6)) * (K_phys * aseq n * βseq n))]
    exact le_trans (min_le_right _ _) hbr_le
  have hratios_ev :
      ∀ᶠ n in atTop,
        V_dRG_floor n / V_sharp_floor n = (24 * ((16 : ℝ) ^ (kseq n))) / βseq n ∧
        V_ceil n / V_sharp_floor n =
          ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 96) *
            (((32 : ℝ) ^ (kseq n)) / βseq n) := by
    filter_upwards [hauto_ev] with n hauto
    rcases hauto with ⟨hβ1, _, _, _, _, _, _⟩
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hβ1
    have hexp6_ne : Real.exp (stage1CancelRate N / 6) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h8_ne : (8 : ℝ) ^ (kseq n) ≠ 0 := ne_of_gt (by positivity)
    have h128 : (128 : ℝ) ^ (kseq n) = ((16 : ℝ) ^ (kseq n)) * ((8 : ℝ) ^ (kseq n)) := by
      rw [← mul_pow]; norm_num
    have h256 : (256 : ℝ) ^ (kseq n) = ((32 : ℝ) ^ (kseq n)) * ((8 : ℝ) ^ (kseq n)) := by
      rw [← mul_pow]; norm_num
    have hexp_split :
        Real.exp (stage1CancelRate N) =
          Real.exp ((5 / 6 : ℝ) * stage1CancelRate N) *
            Real.exp (stage1CancelRate N / 6) := by
      rw [← Real.exp_add]
      refine congrArg Real.exp ?_
      ring
    refine ⟨?_, ?_⟩
    · dsimp only [V_dRG_floor, V_sharp_floor]
      rw [h128]
      field_simp [ne_of_gt hK, ne_of_gt hd_RG, ne_of_gt hβ_pos, hexp6_ne, h8_ne]
      ring
    · dsimp only [V_ceil, V_sharp_floor]
      rw [h256, hexp_split]
      field_simp [ne_of_gt hK, ne_of_gt hd_RG, ne_of_gt hβ_pos, hexp6_ne, h8_ne]
      ring
  -- Divergence of `16^{k_n} / β_n` and `32^{k_n} / β_n` from 2-loop asymptotic freedom:
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let c_slope : ℝ := (12 * Real.pi ^ 2) / (11 * (N : ℝ) ^ 2 * Real.log 2)
  have hc_slope_pos : 0 < c_slope := by
    dsimp only [c_slope]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hslope : Tendsto (fun n => ((kseq n : ℕ) : ℝ) / βseq n) atTop (nhds c_slope) :=
    ((asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening
      (N := N)).1.2.2.2 hN1 hΛ hd_RG).comp hβ_top
  have hk_real : Tendsto (fun n => ((kseq n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hk2_div_top :
      Tendsto (fun n => ((kseq n : ℕ) : ℝ) * (((kseq n : ℕ) : ℝ) / βseq n)) atTop atTop :=
    Filter.Tendsto.atTop_mul_pos hc_slope_pos hk_real hslope
  have h16_div_top : Tendsto (fun n => ((16 : ℝ) ^ (kseq n)) / βseq n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hk2_div_top
    filter_upwards [hauto_ev] with n hauto
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hauto.1
    calc ((kseq n : ℕ) : ℝ) * (((kseq n : ℕ) : ℝ) / βseq n)
        = (((kseq n : ℕ) : ℝ) ^ 2) / βseq n := by ring
      _ ≤ ((16 : ℝ) ^ (kseq n)) / βseq n :=
          div_le_div_of_nonneg_right (nat_sq_le_sixteen_pow_m53 (kseq n)) (le_of_lt hβ_pos)
  have h32_div_top : Tendsto (fun n => ((32 : ℝ) ^ (kseq n)) / βseq n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ h16_div_top
    filter_upwards [hauto_ev] with n hauto
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hauto.1
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) (kseq n)) (le_of_lt hβ_pos)
  have hrat_dRG_top : Tendsto (fun n => V_dRG_floor n / V_sharp_floor n) atTop atTop := by
    have h24 := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 24) h16_div_top
    refine Filter.Tendsto.congr' ?_ h24
    filter_upwards [hratios_ev] with n hr
    rw [hr.1, mul_div_assoc]
  have hrat_ceil_top : Tendsto (fun n => V_ceil n / V_sharp_floor n) atTop atTop := by
    have hc_pos :
        0 < (K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 96 := by positivity
    have hmul := Filter.Tendsto.const_mul_atTop hc_pos h32_div_top
    refine Filter.Tendsto.congr' ?_ hmul
    filter_upwards [hratios_ev] with n hr
    exact hr.2.symm
  have hlt_ceil_ev :
      ∀ᶠ n in atTop,
        sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) <
          V_ceil n := by
    have hgt1 := hrat_ceil_top.eventually_gt_atTop (1 : ℝ)
    filter_upwards [hauto_ev, hfloor_le, hgt1] with n hauto hfl hgt
    have hβ_pos : 0 < βseq n := lt_of_lt_of_le zero_lt_one hauto.1
    have hVs_pos : 0 < V_sharp_floor n := by
      dsimp only [V_sharp_floor]; positivity
    have hlt : V_sharp_floor n < V_ceil n := (one_lt_div hVs_pos).mp hgt
    exact lt_of_le_of_lt hfl hlt
  exact ⟨hpart1, hfloor_le, hratios_ev, hrat_dRG_top, hrat_ceil_top, hlt_ceil_ev⟩

private theorem sharpened8PowStaticVariance_continuum_closure_m53.{u}
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys K_phys : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ : 0 < γ_phys) (hK : 0 < K_phys)
    {ι : Type u} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
    (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ)
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)) → SUN N) V,
      O_ch n α (gaugeTransform γ V) = O_ch n α V)
    (hOch_cont : ∀ n α, Continuous (O_ch n α))
    (hphys_time :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hphys_space :
      Tendsto
        (fun n =>
          ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * Ms_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hfine_collar :
      ∀ᶠ n in atTop,
        1 ≤ r_seq n ∧
        r_seq n ≤ dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) ∧
        0 ≤ q_seq n ∧
        q_seq n ≤
          Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))) ∧
        ∀ s : ℕ,
          s < 2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) - r_seq n) *
              M0_seq n →
            HasSpatialCollarConditionalVarianceFloor N
              (rgScaleLattice
                (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
              (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
                M0_seq n)
              (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) (q_seq n))
    (hstatic_var :
      ∀ᶠ n in atTop,
        sharpenedStaticGlueballVarianceFloor N
          (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
          0 K_phys (twoLoopLatticeSpacing N Λ_L (βseq n)) (βseq n) ≤
        weightedVariance
          (iteratedPushWeight
            (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
            (boltzmannWeight (N := N)
              (L := rgScaleLattice
                (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
                (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)))
              (βseq n)))
          (zeroSliceOctahedralScalarPlaquette
            (0 : Site4D (spIsoTorus (2 * M0_seq n) (2 * Ms_seq n))))) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let Lseq : ℕ → Fin 4 → ℕ := fun n =>
      spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * (2 * Ms_seq n))
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
      O_oct n ∘ spIsoPureRGDecimate (kseq n)
    let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
      fun n o => Option.elim o (O_oct n) (O_ch n)
    let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
      fun n o U =>
        O_ext n o
          (pureRGDecimate (kseq n)
            (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
    let Z_ext : ℕ → Option ι → ℝ :=
      fun n o =>
        Option.elim o
          ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
          (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
    Fintype.card OctahedralGroup48 = 48 ∧
    Fintype.card OctahedralChargeGroup96 = 96 ∧
    (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
      F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
    ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
      (Γ : Option ι → Option ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
      StrictMono φ ∧
      d_RG / 2 ≤ δ_RG ∧
      δ_RG ≤ d_RG ∧
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        Tendsto
          (fun j =>
            (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o₁ o₂ r))) ∧
      (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
      Γ none none 0 = 1 ∧
      Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
      (∀ r : ℕ,
        Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
          Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
      Continuous H_cont ∧
      (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
            (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      osChannelClass hΓ none ≠ 0 ∧
      osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (o₁ o₂ : Option ι) (r : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ o₁)
          (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
      (∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
      Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
      osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
      (∀ r : ℕ,
        osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
      (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
            osQuotientNormSq hΓ Ψ) ∧
      (∃ m_gap : ℝ,
        0 < γ_phys ∧
        γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
        osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
        m_gap ≤ K_phys ∧
        Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
        (∀ Δt : ℝ, 0 < Δt →
          Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
            atTop (nhds m_gap)) ∧
        Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap)) := by
  let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
  let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
  let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
  let η_k : ℕ → ℝ := fun n => γ_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)
  have hm51_p3 :=
    (interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge.{0, u}
      (N := N)).2.2 hN hΛ hd_RG hγ hK (ι := ι) βseq hβ_top M0_seq (fun n => 2 * Ms_seq n)
      kseq (fun _ => 0) η_k
  rcases (staticVarianceAndIntermediateFineCollar_continuum_massGap_bridge.{0, 0} (N := N) hN).1
    hΛ hd_RG hK βseq hβ_top M0_seq Ms_seq hphys_time hphys_space with
    ⟨⟨hk_top_raw, _, _, hauto_ev⟩, _⟩
  have h0_le : ∀ᶠ n in atTop, 0 ≤ kseq n :=
    Filter.Eventually.of_forall fun _ => Nat.zero_le _
  have hk_top : Tendsto (fun n => kseq n - 0) atTop atTop := by
    simpa only [Nat.sub_zero] using hk_top_raw
  have hdir_ev :=
    (sharpenedStaticVariance_trajectory_headroom_m53
      hN hΛ hd_RG hK βseq hβ_top M0_seq Ms_seq hphys_time hphys_space).1
      (fun _ => 0) h0_le hstatic_var
  have hant_ev :
      ∀ᶠ n in atTop,
        kseq n ≤ kseq n ∧
        γ_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ η_k n ∧
        HasCoarseSpatialBoundaryCovarianceDecay N
          (rgScaleLattice (kseq n - kseq n) (Mseq_c n))
          (2 ^ (kseq n - kseq n) * M0_seq n) 0 (2 ^ (kseq n - kseq n) * M0_seq n)
          (iteratedPushWeight (kseq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (kseq n)
                (rgScaleLattice (kseq n - kseq n) (Mseq_c n)))
              (βseq n)))
          ((Real.exp (-η_k n)) ^ (2 ^ (kseq n - kseq n) * M0_seq n)) := by
    filter_upwards [hauto_ev, hfine_collar] with n hauto hfc
    rcases hauto with ⟨_, ha_pos, _, _, hM02, _, _⟩
    rcases hfc with ⟨hr1, hrk, hq_nn, hq_le, hcol_s⟩
    refine ⟨le_rfl, le_rfl, ?_⟩
    let q_exp : ℝ := Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n))
    have hq_exp_pos : 0 < q_exp := Real.exp_pos _
    have hq_exp_lt1 : q_exp < 1 := by
      dsimp only [q_exp]
      rw [Real.exp_lt_one_iff]
      have hp : 0 < γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) := by positivity
      linarith only [hp]
    have hcol_exp :
        ∀ s : ℕ, s < 2 ^ (kseq n - r_seq n) * M0_seq n →
          HasSpatialCollarConditionalVarianceFloor N
            (rgScaleLattice (kseq n) (Mseq_c n))
            (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (r_seq n)) (2 ^ (r_seq n)) (βseq n) q_exp :=
      fun s hs =>
        (intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity
          (N := N)).1.2 hq_nn hq_le (hcol_s s hs)
    have hamp :=
      ((intermediateScale_fineCollar_amplification_and_betaFree_varianceRatio_coercivity
        (N := N)).2.1 hr1 hrk (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02
        hq_exp_pos hq_exp_lt1 hcol_exp).1.2.2.2.2.2.2
        (M0_seq n) (by omega : 1 ≤ M0_seq n) le_rfl
    have hpow_split : 2 ^ (kseq n - r_seq n) * 2 ^ (r_seq n) = 2 ^ (kseq n) := by
      rw [← pow_add, Nat.sub_add_cancel hrk]
    have hqRG_eq : q_exp ^ (2 ^ (kseq n - r_seq n)) = Real.exp (-η_k n) := by
      dsimp only [q_exp, η_k]
      rw [← Real.exp_nat_mul, ← hpow_split]
      refine congrArg Real.exp ?_
      push_cast
      ring
    rw [hqRG_eq] at hamp
    have hgoal :
        ∀ z : ℕ, z = 0 →
          HasCoarseSpatialBoundaryCovarianceDecay N
            (rgScaleLattice z (Mseq_c n))
            (2 ^ z * M0_seq n) 0 (2 ^ z * M0_seq n)
            (iteratedPushWeight (kseq n)
              (boltzmannWeight (N := N)
                (L := rgScaleLattice (kseq n) (rgScaleLattice z (Mseq_c n)))
                (βseq n)))
            ((Real.exp (-η_k n)) ^ (2 ^ z * M0_seq n)) := by
      intro z hz
      subst hz
      simpa only [pow_zero, one_mul, rgScaleLattice] using hamp
    exact hgoal (kseq n - kseq n) (Nat.sub_self _)
  exact hm51_p3 O_ch hOch_zs hOch_gauge hOch_cont hphys_time hphys_space
    hant_ev h0_le hk_top hdir_ev

/-- **Section 3 Public Theorem — `16^{k_n} / β_n`-Sharpened `O_N(8^{k_n} / (d_RG · β_n))` Static
Equal-Time Variance Threshold, Diverging `Ω_N(32^{k_n} / β_n) → +∞` Headroom, and
Dynamic-Hypothesis-Free Continuum Mass-Gap Closure**:
1. **Unified UV–IR Static Variance Threshold `sharpenedStaticGlueballVarianceFloor` & Diverging
   `24 · 16^{k_n} / β_n → +∞` Reduction + `Ω_N(32^{k_n} / β_n) → +∞` Headroom**:
   Along any weak-coupling continuum trajectory `(βseq → +∞, M0_seq, Ms_seq)` on
   `Mseq_c n = spIsoTorus (2 M0_seq n) (2 Ms_seq n)` with diverging physical 4D volume:
   - At any intermediate RG scale `r'_n ≤ k_n`, the purely static equal-time (`t = 0`) coarse
     `0^{++}` variance lower bound
     `sharpenedStaticGlueballVarianceFloor N k_n r'_n K_phys a_n β_n ≤ Var_{w_{k_n}}(O_{0^{++}})`
     automatically implies the dynamic intermediate-scale Dirichlet smoothness bound
     `coarseUnitStepDirichletEnergy w_{r'_n} (O_{0^{++}} ∘ pureRGDecimate (k_n - r'_n)) ≤ 2 (K_phys · 2^{r'_n} a_n) Var_{w_{k_n}}(O_{0^{++}})`;
   - At `r'_n = 0`, `sharpenedStaticGlueballVarianceFloor` is bounded above by
     `V_sharp_floor(n) = (192 · 8^{k_n} · exp(c₁(N)/6)) / (K_phys · d_RG · β_n)`;
   - Compared to Module #52's `V_dRG_floor(n) = (4608 · 128^{k_n} · exp(c₁(N)/6)) / (K_phys · d_RG · β_n²)`
     and the constructive coarse variance ceiling `V_ceil(n) = (2 · 256^{k_n} · exp(c₁(N))) / β_n²`,
     2-loop asymptotic freedom (`k_n / β_n → 12 π² / (11 N² ln 2) > 0`) yields
     `V_dRG_floor(n) / V_sharp_floor(n) = (24 · 16^{k_n}) / β_n → +∞` and
     `V_ceil(n) / V_sharp_floor(n) = ((K_phys · d_RG · exp((5/6) c₁(N))) / 96) · (32^{k_n} / β_n) → +∞`
     (hence `sharpenedStaticGlueballVarianceFloor < V_ceil` eventually).
2. **Complete 96-Element `O_h × ℤ_2^C`-Invariant Continuum Mass-Gap Closure under the
   `16^{k_n} / β_n`-Weaker Static Equal-Time Variance Threshold**:
   Combining intermediate-scale fine-lattice `HasSpatialCollarConditionalVarianceFloor`
   (`1 ≤ r_n ≤ k_n`) with the purely static equal-time (`t = 0`) coarse variance lower bound
   `sharpenedStaticGlueballVarianceFloor N k_n 0 K_phys a_n β_n ≤ Var_{w_{k_n}}(O_{0^{++}})`
   constructs the 96-element `O_h × ℤ_2^C`-invariant continuous-time `H_cont` + multi-channel
   `OSQuotientSpace hΓ` limit (`osChannelClass hΓ none ≠ 0`, `‖[O_{0^{++}}]‖² = 1`, `C = +1 / -1`
   orthogonality) and establishes the physical continuum mass-gap sandwich
   `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`. -/
theorem sharpened8PowStaticVariance_and_fineCollar_continuum_massGap_bridge
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {Λ_L d_RG K_phys : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < K_phys →
      ∀ (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let V_ceil : ℕ → ℝ := fun n =>
          (2 * ((256 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N)) / (βseq n) ^ 2
        let V_dRG_floor : ℕ → ℝ := fun n =>
          (4608 * ((128 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
            (K_phys * d_RG * (βseq n) ^ 2)
        let V_sharp_floor : ℕ → ℝ := fun n =>
          (192 * ((8 : ℝ) ^ (kseq n)) * Real.exp (stage1CancelRate N / 6)) /
            (K_phys * d_RG * βseq n)
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        (∀ (r'_seq : ℕ → ℕ),
          (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
          (∀ᶠ n in atTop,
            sharpenedStaticGlueballVarianceFloor N (kseq n) (r'_seq n) K_phys (aseq n) (βseq n) ≤
              weightedVariance (wk_seq n) (O_oct n)) →
          ∀ᶠ n in atTop,
            coarseUnitStepDirichletEnergy
              (iteratedPushWeight (r'_seq n)
                (boltzmannWeight (N := N)
                  (L := rgScaleLattice (r'_seq n)
                    (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
                  (βseq n)))
              (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
            2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
              weightedVariance (wk_seq n) (O_oct n)) ∧
        (∀ᶠ n in atTop,
          sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
            V_sharp_floor n) ∧
        (∀ᶠ n in atTop,
          V_dRG_floor n / V_sharp_floor n = (24 * ((16 : ℝ) ^ (kseq n))) / βseq n ∧
          V_ceil n / V_sharp_floor n =
            ((K_phys * d_RG * Real.exp ((5 / 6 : ℝ) * stage1CancelRate N)) / 96) *
              (((32 : ℝ) ^ (kseq n)) / βseq n)) ∧
        Tendsto (fun n => V_dRG_floor n / V_sharp_floor n) atTop atTop ∧
        Tendsto (fun n => V_ceil n / V_sharp_floor n) atTop atTop ∧
        (∀ᶠ n in atTop,
          sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) <
            V_ceil n)) ∧
    (∀ {Λ_L d_RG γ_phys K_phys : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < γ_phys → 0 < K_phys →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ms_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ms_seq n)]
        (r_seq : ℕ → ℕ) (q_seq : ℕ → ℝ),
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (2 * Ms_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let Lseq : ℕ → Fin 4 → ℕ := fun n =>
          spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * (2 * Ms_seq n))
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
          O_oct n ∘ spIsoPureRGDecimate (kseq n)
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * Ms_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            1 ≤ r_seq n ∧
            r_seq n ≤ kseq n ∧
            0 ≤ q_seq n ∧
            q_seq n ≤ Real.exp (-γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n)) ∧
            ∀ s : ℕ, s < 2 ^ (kseq n - r_seq n) * M0_seq n →
              HasSpatialCollarConditionalVarianceFloor N (Lk_seq n)
                (2 ^ (kseq n) * M0_seq n) (s * 2 ^ (r_seq n)) (2 ^ (r_seq n))
                (βseq n) (q_seq n)) →
          (∀ᶠ n in atTop,
            sharpenedStaticGlueballVarianceFloor N (kseq n) 0 K_phys (aseq n) (βseq n) ≤
              weightedVariance (wk_seq n) (O_oct n)) →
          let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
            fun n o => Option.elim o (O_oct n) (O_ch n)
          let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
            fun n o U =>
              O_ext n o
                (pureRGDecimate (kseq n)
                  (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
          let Z_ext : ℕ → Option ι → ℝ :=
            fun n o =>
              Option.elim o
                ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
                (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
          Fintype.card OctahedralGroup48 = 48 ∧
          Fintype.card OctahedralChargeGroup96 = 96 ∧
          (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
            F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
          ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
            (Γ : Option ι → Option ι → ℕ → ℝ)
            (hΓ : IsJointMultiChannelOSGramFamily Γ)
            (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
            StrictMono φ ∧
            d_RG / 2 ≤ δ_RG ∧
            δ_RG ≤ d_RG ∧
            Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              Tendsto
                (fun j =>
                  (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                    osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                      (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                atTop (nhds (Γ o₁ o₂ r))) ∧
            (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
            Γ none none 0 = 1 ∧
            Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
            (∀ r : ℕ,
              Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
                Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
            Continuous H_cont ∧
            (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
            (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                  (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
            (∀ Ψ : OSQuotientSpace hΓ,
              0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
            osChannelClass hΓ none ≠ 0 ∧
            osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
            (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
            (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
            (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
              osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ),
              osQuotientInner hΓ (osChannelClass hΓ o₁)
                (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
            (∀ α : ι,
              (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                O_ch n α (chargeConjConfig V) = -O_ch n α V) →
              ∀ r : ℕ,
                Γ none (some α) r = 0 ∧
                osQuotientInner hΓ (osChannelClass hΓ none)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
            Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
            (∀ r : ℕ,
              osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            (∃ m_gap : ℝ,
              0 < γ_phys ∧
              γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
              osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
              m_gap ≤ K_phys ∧
              Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
              (∀ Δt : ℝ, 0 < Δt →
                Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                  atTop (nhds m_gap)) ∧
              Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) :=
  ⟨fun {_Λ _d _K} hΛ hd hK βseq hβ M0 Ms _ _ hpt hps =>
      sharpenedStaticVariance_trajectory_headroom_m53 hN hΛ hd hK βseq hβ M0 Ms hpt hps,
   fun {_Λ _d _γ _K} hΛ hd hγ hK {_ι} _ βseq hβ M0 Ms _ _ rseq qseq Och hzs hg hc hpt hps
      hfc hst =>
      sharpened8PowStaticVariance_continuum_closure_m53
        hN hΛ hd hγ hK βseq hβ M0 Ms rseq qseq Och hzs hg hc hpt hps hfc hst⟩

end TruthMines.YangMills4DMassGap
