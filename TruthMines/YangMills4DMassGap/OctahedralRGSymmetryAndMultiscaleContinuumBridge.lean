module

public import TruthMines.YangMills4DMassGap.CoarseZeroMomentumGlueballSusceptibilityAndCollarCoercivity

/-!
# Full 96-Element `O_h × ℤ_2^{(C)}` (`A_1^{++}`) & 4D Hypercubic `S_4` Multi-Scale RG Equivariance, Coarse Octahedral `0^{++}` Glueball `Ω_N(2^k / β²)` Coercivity & All-Time Polynomial Survival, and `huv_log`-Free Dyadic Effective-RG Continuum Mass-Gap Bridge

This module unifies the **multi-scale Wilson–Balaban `2^k`-decimated effective renormalization-group
tower** (`rgScaleLattice k`, `pureRGDecimate k`, `iteratedPushWeight k`, `iteratedCondExpectation k`)
with the **full 96-element octahedral-plus-charge-conjugation symmetry group
`OctahedralChargeGroup96 = O_h × ℤ_2^{(C)}` (`A_1^{++}` = continuum `0^{++}` glueball quantum
numbers), 24-element 4D hypercubic `S_4` axis-permutation symmetry, multi-loop localized
Bochner–Fourier polynomial survival of the coarse `S_3`-cubic and `O_h`-octahedral glueball
correlators, and a `huv_log`-free / `htemp_log_sched`-free dyadic physical-scale effective-RG
continuum mass-gap bridge**:

1. **All-Scale (`∀ k : ℕ`) 96-Element `O_h × ℤ_2^{(C)}` (`A_1^{++}`) & 24-Element 4D Hypercubic
   `S_4` RG Equivariance, `A_1^{++}` Quantum-Number Preservation Along Conditional RG Projections,
   and `C = +1` vs. `C = -1` Coarse Superselection**
   (`multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry`):
   - Constructs the cast-free torus reindexing isomorphism `reindexSite` / `reindexGaugeConfig`
     preserving `configHaar`, `wilsonAction`, `boltzmannWeight`, `wilsonExpectation`,
     `sliceConnectedCorrelator`, `timeShiftConfig`, `gaugeTransform`, `chargeConjConfig`, and
     `spatialReflectConfig`, and defines `spIsoPureRGDecimate k` mapping
     `GaugeConfig N (spIsoTorus (2^k * L₀) (2^k * L_s)) → GaugeConfig N (spIsoTorus L₀ L_s)`;
   - Proves exact all-scale (`∀ k : ℕ`) pointwise equivariance of `pureRGDecimate k` under charge
     conjugation `chargeConjConfig` (together with `prolongRGScale k`), all three spatial
     coordinate reflections `spatialReflectConfig i` (`i : Fin 3`, via exact non-Abelian link-order
     reversal `(U₀ U₁)⁻¹ = U₁⁻¹ U₀⁻¹`), all `4! = 24` 4D hypercubic axis permutations
     `pullPermute N _ σ` (`σ : Equiv.Perm (Fin 4)`), and all `96` elements of
     `OctahedralChargeGroup96 = OctahedralGroup48 × ℤ_2^{(C)}` on `spIsoTorus`;
   - Combines `IsOpenPosMeasure (configHaar N M)` continuous-density uniqueness with `L²(μ_w)`
     martingale orthogonality to prove exact invariance of `wk = iteratedPushWeight k (boltzmannWeight β)`
     and equivariance of `iteratedCondExpectation k (boltzmannWeight β)` under `chargeConjConfig`,
     `spatialReflectConfig i`, `pullPermute N M σ`, and all `96` elements of
     `OctahedralChargeGroup96`—establishing **exact `A_1^{++}` (`0^{++}`) quantum-number
     preservation along the entire `k`-step RG projection flow `F ↦ E_k`**, strict `L²(w_k)`
     orthogonality `<G>_{w_k} = 0` and `weightedCovariance wk F (G ∘ timeShiftConfig τ) = 0` between
     `C = +1` and `C = -1` coarse sectors across all `k, τ : ℕ`, and 4D hypercubic isotropy on
     symmetric coarse tori.

2. **4D-Volume-Uniform `Ω_N(2^k / β²)` Coarse Effective-RG `S_3`-Cubic & `A_1^{++}` `O_h`-Octahedral
   Glueball Coercivity, Multi-Loop Localized Bochner–Fourier Transfer (`0` `log β ≤ L` in
   `restPair`), All-Time Polynomial Survival, and Closed-Loop Macroscopic-Lag (`2^k · τ`) Fine
   Step-Ratio Bounds** (`coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival`):
   - Evaluates the exact axis-`1` coarse-backbone Dyson–Schwinger Casimir covariance for both
     `zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k` (`2` incident `2^k × 2^k` loops) and
     `zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k` (`4` incident `2^k × 2^k` loops)
     across `2^k` pairwise plaquette-disjoint collinear fine links (**zero checkerboard loss for all
     `k : ℕ`**), proving 4D-volume-uniform (`M`-independent) `Ω_N(2^k / β²)` positive-time drops
     and two-sided perimeter-vs-surface variance sandwiches (`8×` sharper at `k = 0` than single-link
     clover bounds);
   - Establishes a general multi-loop localized Bochner–Fourier inequality for arbitrary finite
     averages of zero-slice `2^k × 2^k` spatial rectangular Wilson loops inside a spatial box `b_sp`
     (via `restPair_one_one_le_poly_of_spatialBox`), yielding **4D-volume-uniform (`M`-independent)
     constructive all-time (`0 ≤ τ ≤ M_half 0`) polynomial lower bounds, all-time (`∀ τ : ℕ`) strict
     positivity (`2 ≤ β`), coarse consecutive step-ratio sandwiches, and closed-loop unconditional
     macroscopic-lag (`2^k · τ`) fine step-ratio lower bounds** for both
     `zeroSliceCubicScalarPlaquette` and the full 96-element `A_1^{++}`-certified
     `zeroSliceOctahedralScalarPlaquette`.

3. **Canonical Dyadic Physical RG Scale Selector (`dyadicPhysicalRGScale d_RG a`) and
   `huv_log`-Free / `htemp_log_sched`-Free Multi-Scale Effective-RG to `A_1^{++}`-Certified
   Continuous-Time Continuum Mass-Gap Bridge**
   (`dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge`):
   - Defines the computable binary floor logarithm `dyadicFloorLog2` and canonical physical RG
     blocking depth `dyadicPhysicalRGScale d_RG a = dyadicFloorLog2 ⌊d_RG / a⌋₊`, proving the
     strict two-sided physical spacing window `d_RG / 2 < (2^k : ℝ) * a ≤ d_RG` for all
     `0 < a ≤ d_RG` and `dyadicPhysicalRGScale d_RG (a_n) → +∞` as `β_n → +∞`;
   - Proves that coarse effective-RG 3-point OS log-convexity automatically upgrades **single-point
     coarse midpoint exponential decay** `C^{w_k}_O(M₀) ≤ q_RG^{M₀} Var_{w_k}(O)` (`0 < q_RG < 1`)
     to **all-time coarse exponential clustering** `C^{w_k}_O(τ) ≤ q_RG^τ Var_{w_k}(O)` across all
     `0 ≤ τ ≤ M₀`;
   - Proves the **`huv_log`-free and `htemp_log_sched`-free Multi-Scale Effective-RG Continuum
     `A_1^{++}` Mass-Gap Bridge** (both for the physical-scale `d_RG × d_RG` RG-decimated `A_1^{++}`
     Wilson-loop glueball operator `O_oct ∘ spIsoPureRGDecimate k_n` and for the microscopic `1 × 1`
     `zeroSliceOctahedralScalarPlaquette 0` operator via its `A_1^{++}`-invariant `k_n`-step
     conditional RG projection `E_{eff, n}`): under **only** two dimensionless coarse effective-RG
     estimates at fixed physical block spacing `2^{k_n} a_n ∈ (d_RG / 2, d_RG]` (coarse unit-step
     survival `c_RG ∈ (0, 1)` and coarse exponential clustering `q_RG ∈ (0, 1)`), OS secant root
     sharpening automatically discharges `hsingle_step` at `m_n = 2^{k_n}` while OS log-convex
     prefactor self-improvement (`IsContinuumOSCorrelator.le_mul_pow_of_forall_lt`) strips `1 / c_RG`
     without `huv_log`, producing a continuous-time `A_1^{++}`-certified OS correlator `H_cont : ℝ → ℝ`
     and a mesh-independent physical mass gap
     `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ m_gap ≤ (-ln c_RG) / δ_RG ≤ (2 (-ln c_RG)) / d_RG < +∞`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology BigOperators

/-! ## Public Definitions for Weighted Coarse Covariance, Cast-Free Torus Reindexing, and
Physical Dyadic RG Scale Selection -/

/-- Covariance `Cov_w(F, G) = <(F - <F>_w)(G - <G>_w)>_w` of two observables `F, G` under a strictly
positive density `w` over `configHaar N L`. -/
noncomputable def weightedCovariance {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (F G : GaugeConfig N L → ℝ) : ℝ :=
  weightedExpectation w
    (fun U => (F U - weightedExpectation w F) * (G U - weightedExpectation w G))

/-- Cast-free site reindexing `Site4D L₁ → Site4D L₂` across componentwise equal 4D torus dimensions
`∀ α : Fin 4, L₁ α = L₂ α` (`(reindexSite hL x α).val = (x α).val`). -/
def reindexSite {L₁ L₂ : Fin 4 → ℕ} (_hL : ∀ α : Fin 4, L₁ α = L₂ α)
    (x : Site4D L₁) : Site4D L₂ :=
  fun α => (((x α).val : ℕ) : ZMod (L₂ α))

/-- Cast-free gauge-configuration reindexing `GaugeConfig N L₁ → GaugeConfig N L₂` across
componentwise equal 4D torus dimensions `∀ α : Fin 4, L₁ α = L₂ α`. -/
def reindexGaugeConfig {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} (hL : ∀ α : Fin 4, L₁ α = L₂ α)
    (U : GaugeConfig N L₁) : GaugeConfig N L₂ :=
  fun e => U (reindexSite (fun α => (hL α).symm) e.1, e.2)

/-- Componentwise dimension equality between `spIsoTorus (2^k * L₀) (2^k * L_s)` and
`rgScaleLattice k (spIsoTorus L₀ L_s)`. -/
theorem spIsoTorus_eq_rgScaleLattice (k L₀ L_s : ℕ) (α : Fin 4) :
    spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s) α =
      rgScaleLattice k (spIsoTorus L₀ L_s) α := by
  induction k with
  | zero =>
      rcases α with ⟨m, hm⟩
      cases m <;> simp [spIsoTorus, rgScaleLattice]
  | succ k ih =>
      change spIsoTorus (2 ^ (k + 1) * L₀) (2 ^ (k + 1) * L_s) α =
        2 * rgScaleLattice k (spIsoTorus L₀ L_s) α
      rw [← ih]
      rcases α with ⟨m, hm⟩
      cases m <;> { dsimp [spIsoTorus]; ring }

/-- Cast-free `k`-scale dyadic decimation directly between spatially isotropic 4D tori
`GaugeConfig N (spIsoTorus (2^k * L₀) (2^k * L_s)) → GaugeConfig N (spIsoTorus L₀ L_s)`. -/
def spIsoPureRGDecimate {N : ℕ} (k : ℕ) {L₀ L_s : ℕ}
    (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))) :
    GaugeConfig N (spIsoTorus L₀ L_s) :=
  pureRGDecimate k (reindexGaugeConfig (spIsoTorus_eq_rgScaleLattice k L₀ L_s) U)

/-- Componentwise dimension equality between `permuteDim σ (rgScaleLattice k M)` and
`rgScaleLattice k (permuteDim σ M)` for every `4D` axis permutation `σ : Equiv.Perm (Fin 4)`. -/
theorem permuteDim_rgScaleLattice (k : ℕ) (M : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4))
    (α : Fin 4) :
    permuteDim σ (rgScaleLattice k M) α = rgScaleLattice k (permuteDim σ M) α := by
  induction k generalizing α with
  | zero => rfl
  | succ k ih =>
      change 2 * permuteDim σ (rgScaleLattice k M) α = 2 * rgScaleLattice k (permuteDim σ M) α
      rw [ih α]

/-- Computable binary floor logarithm `⌊log₂ m⌋` (`dyadicFloorLog2 0 = 0`,
`2 ^ (dyadicFloorLog2 m) ≤ m < 2 ^ (dyadicFloorLog2 m + 1)` for `1 ≤ m`). -/
def dyadicFloorLog2 (m : ℕ) : ℕ :=
  if m ≤ 1 then 0 else dyadicFloorLog2 (m / 2) + 1
termination_by m
decreasing_by omega

/-- Canonical physical dyadic RG blocking depth `k = ⌊log₂ ⌊d_RG / a⌋₊⌋` matching a fine lattice
spacing `0 < a ≤ d_RG` to a target macroscopic physical RG block spacing `d_RG > 0` inside the
two-sided physical window `d_RG / 2 < (2^k : ℝ) * a ≤ d_RG`. -/
noncomputable def dyadicPhysicalRGScale (d_RG a : ℝ) : ℕ :=
  dyadicFloorLog2 (Nat.floor (d_RG / a))

/-! ## Section 1: All-Scale (`∀ k : ℕ`) 96-Element `O_h × ℤ_2^{(C)}` (`A_1^{++}`) and 24-Element
4D Hypercubic `S_4` Equivariance of the Wilson–Balaban Effective-RG Tower -/

private theorem rgScaleLattice_neZero_m48 :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (α : Fin 4),
      NeZero (rgScaleLattice k M α)
  | 0, _, hM, α => hM α
  | k + 1, M, _, α =>
      have : NeZero (rgScaleLattice k M α) := rgScaleLattice_neZero_m48 k α
      ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩

private theorem continuous_const_mul_fn_m48
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem continuous_add_fn_m48
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x + g x) :=
  continuous_add.comp (hf.prodMk hg)

private theorem continuous_sub_fn_m48
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x - g x) :=
  continuous_sub.comp (hf.prodMk hg)

private theorem continuous_mul_fn_m48
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x * g x) :=
  continuous_mul.comp (hf.prodMk hg)

private theorem continuous_sq_fn_m48
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  hf.pow 2

/-- Fast integral change-of-variables for continuous functions along any continuous
`MeasurePreserving` map without `MeasurableEquiv` typeclass synthesis. -/
private theorem integral_comp_measurePreserving_cont_m48
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT_cont : Continuous T) (hmp : MeasurePreserving T μ ν)
    {G : Y → ℝ} (hG_cont : Continuous G) :
    (∫ x : X, G (T x) ∂μ) = ∫ y : Y, G y ∂ν := by
  have hmap := integral_map (μ := μ) hT_cont.measurable.aemeasurable
    (hG_cont.aestronglyMeasurable (μ := Measure.map T μ))
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Universal continuous-density uniqueness on `configHaar N L`: if two continuous real functions on
`GaugeConfig N L` have equal integrals against every continuous test function `φ`, they are
pointwise equal everywhere (by `IsOpenPosMeasure (configHaar N L)`). -/
private theorem eq_of_forall_continuous_integral_mul_eq_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {f₁ f₂ : GaugeConfig N L → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ φ : GaugeConfig N L → ℝ, Continuous φ →
      (∫ V : GaugeConfig N L, φ V * f₁ V ∂(configHaar N L)) =
        ∫ V : GaugeConfig N L, φ V * f₂ V ∂(configHaar N L)) :
    ∀ V : GaugeConfig N L, f₁ V = f₂ V := by
  let δ : GaugeConfig N L → ℝ := fun V => f₁ V - f₂ V
  have hδ_cont : Continuous δ := continuous_sub_fn_m48 hf₁ hf₂
  let g : GaugeConfig N L → ℝ := fun V => (δ V) ^ 2
  have hg_cont : Continuous g := continuous_sq_fn_m48 hδ_cont
  have hg_int : Integrable g (configHaar N L) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_zero : (∫ V : GaugeConfig N L, g V ∂(configHaar N L)) = 0 := by
    have h1 := heq δ hδ_cont
    have hint1 : Integrable (fun V => δ V * f₁ V) (configHaar N L) :=
      (continuous_mul_fn_m48 hδ_cont hf₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun V => δ V * f₂ V) (configHaar N L) :=
      (continuous_mul_fn_m48 hδ_cont hf₂).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : g = fun V => δ V * f₁ V - δ V * f₂ V := by
      funext V; dsimp only [g, δ]; ring
    rw [hpt, integral_sub hint1 hint2, h1, sub_self]
  intro V₀
  by_contra hne
  have hpos : 0 < g V₀ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let ε : ℝ := g V₀ / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let S_open : Set (GaugeConfig N L) := {V | ε < g V}
  have hS_open : IsOpen S_open := isOpen_lt continuous_const hg_cont
  have hS_ne : S_open.Nonempty := ⟨V₀, by change ε < g V₀; dsimp only [ε]; linarith⟩
  have hμ_pos : 0 < (configHaar N L) S_open := hS_open.measure_pos (configHaar N L) hS_ne
  have hμ_top : (configHaar N L) S_open ≠ ⊤ := measure_ne_top (configHaar N L) S_open
  have hμr_pos : 0 < (configHaar N L).real S_open :=
    ENNReal.toReal_pos (ne_of_gt hμ_pos) hμ_top
  have hle1 : ε * (configHaar N L).real S_open ≤
      ∫ V in S_open, g V ∂(configHaar N L) := by
    have hconst : (∫ _V in S_open, ε ∂(configHaar N L)) = ε * (configHaar N L).real S_open := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on
      (integrableOn_const hμ_top)
      hg_int.integrableOn
      hS_open.measurableSet
      (fun V hV => le_of_lt hV)
  have hle2 : (∫ V in S_open, g V ∂(configHaar N L)) ≤
      ∫ V, g V ∂(configHaar N L) :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hprod_pos : 0 < ε * (configHaar N L).real S_open := mul_pos hε_pos hμr_pos
  linarith

/-! ### Cast-Free Reindexing Algebra & Measure Preservation (`reindexSite`, `reindexGaugeConfig`) -/

private theorem reindexSite_val_m48 {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) (α : Fin 4) :
    (reindexSite hL x α).val = (x α).val := by
  have : NeZero (L₁ α) := ⟨by rw [hL α]; exact NeZero.ne (L₂ α)⟩
  have hlt : (x α).val < L₂ α := by rw [← hL α]; exact (x α).val_lt
  unfold reindexSite
  exact ZMod.val_natCast_of_lt hlt

private theorem reindexSite_left_inv_m48 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) :
    reindexSite (fun α => (hL α).symm) (reindexSite hL x) = x := by
  ext α
  apply ZMod.val_injective
  rw [reindexSite_val_m48, reindexSite_val_m48]

private theorem reindexSite_zero_m48 {L₁ L₂ : Fin 4 → ℕ}
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    reindexSite hL (0 : Site4D L₁) = (0 : Site4D L₂) := by
  ext α; unfold reindexSite; change ((0 : ZMod (L₁ α)).val : ZMod (L₂ α)) = 0; simp

private theorem reindexSite_shiftSite_m48 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) (μ : Fin 4) :
    reindexSite hL (shiftSite x μ) = shiftSite (reindexSite hL x) μ := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp only [reindexSite, shiftSite, Function.update_self]
    have hv : (x α).val < L₁ α := (x α).val_lt
    by_cases hwrap : (x α).val + 1 < L₁ α
    · have h1 : (x α + 1).val = (x α).val + 1 := by
        have hx : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (L₁ α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hx, ZMod.val_natCast_of_lt hwrap]
      rw [h1, Nat.cast_add, Nat.cast_one]
    · have heq : (x α).val + 1 = L₁ α := by omega
      have h1 : x α + 1 = 0 := by
        have hx : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (L₁ α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hx, heq, ZMod.natCast_self]
      have h2 : (((x α).val : ℕ) : ZMod (L₂ α)) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, heq, hL α, ZMod.natCast_self]
      rw [h1, ZMod.val_zero, Nat.cast_zero, h2]
  · simp [reindexSite, shiftSite, Function.update_of_ne hα]

private theorem reindexSite_timeShiftSite_m48 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (τ : ℕ) (x : Site4D L₁) :
    reindexSite hL (timeShiftSite ((τ : ZMod (L₁ 0))) x) =
      timeShiftSite ((τ : ZMod (L₂ 0))) (reindexSite hL x) := by
  ext α
  by_cases hα : α = 0
  · subst hα
    apply ZMod.val_injective
    rw [reindexSite_val_m48]
    simp only [timeShiftSite, Function.update_self]
    have h1 : x 0 + (τ : ZMod (L₁ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₁ 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have h2 : reindexSite hL x 0 + (τ : ZMod (L₂ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₂ 0)) := by
      rw [Nat.cast_add, ← reindexSite_val_m48 hL x 0, ZMod.natCast_zmod_val]
    let m : ℕ := (x 0).val + τ
    rw [h1, h2]
    have hv1 : ((m : ZMod (L₁ 0))).val = m % L₁ 0 := ZMod.val_natCast (n := L₁ 0) m
    have hv2 : ((m : ZMod (L₂ 0))).val = m % L₂ 0 := ZMod.val_natCast (n := L₂ 0) m
    rw [hv1, hv2, hL 0]
  · simp [reindexSite, timeShiftSite, Function.update_of_ne hα]

private theorem reindexSite_neg_coord_m48 {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (z : ZMod a) :
    (((-z).val : ℕ) : ZMod b) = -(((z.val : ℕ) : ZMod b)) := by
  by_cases hz : z.val = 0
  · have hz0 : z = 0 := by
      apply ZMod.val_injective
      simpa only [ZMod.val_zero] using hz
    subst hz0; simp
  · have hlt : z.val < a := z.val_lt
    have hsum_a : ((a - z.val : ℕ) : ZMod a) + z = 0 := by
      calc ((a - z.val : ℕ) : ZMod a) + z
          = ((a - z.val : ℕ) : ZMod a) + ((z.val : ℕ) : ZMod a) := by
              rw [ZMod.natCast_zmod_val z]
        _ = ((a - z.val + z.val : ℕ) : ZMod a) := (Nat.cast_add _ _).symm
        _ = ((a : ℕ) : ZMod a) := by rw [show a - z.val + z.val = a by omega]
        _ = 0 := ZMod.natCast_self a
    have hneg : -z = ((a - z.val : ℕ) : ZMod a) := (eq_neg_of_add_eq_zero_left hsum_a).symm
    have hval : (-z).val = a - z.val := by
      rw [hneg, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    have hsum_b : ((a - z.val : ℕ) : ZMod b) + ((z.val : ℕ) : ZMod b) = 0 := by
      rw [← Nat.cast_add, show a - z.val + z.val = b by omega, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum_b

private theorem reindexSite_sub_one_coord_m48 {a b : ℕ} [NeZero a] [NeZero b]
    (hab : a = b) (z : ZMod a) :
    (((-z - 1).val : ℕ) : ZMod b) = -(((z.val : ℕ) : ZMod b)) - 1 := by
  have hlt : z.val < a := z.val_lt
  have hsum_a : ((a - 1 - z.val : ℕ) : ZMod a) + (z + 1) = 0 := by
    have hz_eq : z + 1 = ((z.val + 1 : ℕ) : ZMod a) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hz_eq, ← Nat.cast_add, show a - 1 - z.val + (z.val + 1) = a by omega,
      ZMod.natCast_self]
  have hneg1 : -z - 1 = ((a - 1 - z.val : ℕ) : ZMod a) := by
    calc -z - 1 = -(z + 1) := by ring
      _ = ((a - 1 - z.val : ℕ) : ZMod a) := (eq_neg_of_add_eq_zero_left hsum_a).symm
  have hval : (-z - 1).val = a - 1 - z.val := by
    rw [hneg1, ZMod.val_natCast_of_lt (by omega)]
  rw [hval]
  have hsum_b : ((a - 1 - z.val : ℕ) : ZMod b) + ((((z.val : ℕ) : ZMod b)) + 1) = 0 := by
    have hb1 : (((z.val : ℕ) : ZMod b)) + 1 = ((z.val + 1 : ℕ) : ZMod b) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hb1, ← Nat.cast_add, show a - 1 - z.val + (z.val + 1) = b by omega,
      ZMod.natCast_self]
  calc ((a - 1 - z.val : ℕ) : ZMod b)
      = -((((z.val : ℕ) : ZMod b)) + 1) := eq_neg_of_add_eq_zero_left hsum_b
    _ = -(((z.val : ℕ) : ZMod b)) - 1 := by ring

private theorem reindexGaugeConfig_left_inv_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (U : GaugeConfig N L₁) :
    reindexGaugeConfig (fun α => (hL α).symm) (reindexGaugeConfig hL U) = U := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig
  dsimp only
  rw [reindexSite_left_inv_m48]

private theorem continuous_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    Continuous (reindexGaugeConfig (N := N) hL) :=
  continuous_pi fun e => continuous_apply (reindexSite (fun α => (hL α).symm) e.1, e.2)

private def reindexLinkEquiv_m48 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Link4D L₁ ≃ Link4D L₂ where
  toFun e := (reindexSite hL e.1, e.2)
  invFun e := (reindexSite (fun α => (hL α).symm) e.1, e.2)
  left_inv e := Prod.ext (reindexSite_left_inv_m48 hL e.1) rfl
  right_inv e := Prod.ext (reindexSite_left_inv_m48 (fun α => (hL α).symm) e.1) rfl

private theorem measurePreserving_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    MeasurePreserving (reindexGaugeConfig (N := N) hL)
      (configHaar N L₁) (configHaar N L₂) := by
  have heq : (reindexGaugeConfig (N := N) hL : GaugeConfig N L₁ → GaugeConfig N L₂) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D L₂ => SUN N) (reindexLinkEquiv_m48 hL)) := by
    funext U ⟨x, μ⟩
    simp only [reindexGaugeConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      reindexLinkEquiv_m48, Equiv.coe_fn_symm_mk, eqRec_eq_cast, cast_eq]
  rw [heq]
  exact measurePreserving_piCongrLeft (fun _ : Link4D L₂ => sunHaar N) (reindexLinkEquiv_m48 hL)

private def reindexPlaquetteEquiv_m48 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Plaquette4D L₁ ≃ Plaquette4D L₂ where
  toFun p := ⟨(reindexSite hL p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(reindexSite (fun α => (hL α).symm) p.1.1, p.1.2), p.2⟩
  left_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m48 hL p.1.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m48 (fun α => (hL α).symm) p.1.1) rfl)

private theorem plaquetteHolonomy_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (U : GaugeConfig N L₁) (p : Plaquette4D L₂) :
    plaquetteHolonomy (reindexGaugeConfig hL U) p =
      plaquetteHolonomy U ((reindexPlaquetteEquiv_m48 hL).symm p) := by
  unfold plaquetteHolonomy reindexGaugeConfig reindexPlaquetteEquiv_m48
  dsimp only [Equiv.coe_fn_symm_mk]
  rw [reindexSite_shiftSite_m48 (fun α => (hL α).symm) p.1.1 p.1.2.1,
    reindexSite_shiftSite_m48 (fun α => (hL α).symm) p.1.1 p.1.2.2]

private theorem wilsonAction_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ) (U : GaugeConfig N L₁) :
    wilsonAction β (reindexGaugeConfig hL U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_reindexGaugeConfig_m48 hL U]
  exact Fintype.sum_equiv (reindexPlaquetteEquiv_m48 hL).symm _ _ (fun _ => rfl)

private theorem boltzmannWeight_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ) (U : GaugeConfig N L₁) :
    boltzmannWeight β (reindexGaugeConfig hL U) = boltzmannWeight β U := by
  unfold boltzmannWeight; rw [wilsonAction_reindexGaugeConfig_m48]

private theorem wilsonExpectation_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ)
    {F : GaugeConfig N L₂ → ℝ} (hF : Continuous F) :
    wilsonExpectation N L₁ β (fun U => F (reindexGaugeConfig hL U)) =
      wilsonExpectation N L₂ β F := by
  have hcont := continuous_reindexGaugeConfig_m48 (N := N) hL
  have hmp := measurePreserving_reindexGaugeConfig_m48 (N := N) hL
  unfold wilsonExpectation partitionFunction
  have hnum :
      (∫ U : GaugeConfig N L₁, F (reindexGaugeConfig hL U) * boltzmannWeight β U ∂(configHaar N L₁)) =
        ∫ V : GaugeConfig N L₂, F V * boltzmannWeight β V ∂(configHaar N L₂) := by
    calc (∫ U : GaugeConfig N L₁, F (reindexGaugeConfig hL U) * boltzmannWeight β U ∂(configHaar N L₁))
        = ∫ U : GaugeConfig N L₁,
            (fun V => F V * boltzmannWeight β V) (reindexGaugeConfig hL U) ∂(configHaar N L₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only; rw [boltzmannWeight_reindexGaugeConfig_m48]
      _ = ∫ V : GaugeConfig N L₂, F V * boltzmannWeight β V ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m48 hcont hmp
            (continuous_mul_fn_m48 hF (continuous_boltzmannWeight β))
  have hden :
      (∫ U : GaugeConfig N L₁, boltzmannWeight β U ∂(configHaar N L₁)) =
        ∫ V : GaugeConfig N L₂, boltzmannWeight β V ∂(configHaar N L₂) := by
    calc (∫ U : GaugeConfig N L₁, boltzmannWeight β U ∂(configHaar N L₁))
        = ∫ U : GaugeConfig N L₁, boltzmannWeight β (reindexGaugeConfig hL U) ∂(configHaar N L₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          exact (boltzmannWeight_reindexGaugeConfig_m48 hL β U).symm
      _ = ∫ V : GaugeConfig N L₂, boltzmannWeight β V ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m48 hcont hmp (continuous_boltzmannWeight β)
  rw [hnum, hden]

private theorem timeShiftConfig_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (τ : ℕ) (U : GaugeConfig N L₁) :
    timeShiftConfig ((τ : ZMod (L₂ 0))) (reindexGaugeConfig hL U) =
      reindexGaugeConfig hL (timeShiftConfig ((τ : ZMod (L₁ 0))) U) := by
  funext ⟨x, μ⟩
  simp only [timeShiftConfig_apply, reindexGaugeConfig]
  rw [reindexSite_timeShiftSite_m48 (fun α => (hL α).symm) τ x]

private theorem sliceConnectedCorrelator_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ)
    {F : GaugeConfig N L₂ → ℝ} (hF : Continuous F) (t : ℕ) :
    sliceConnectedCorrelator N L₁ β (fun U => F (reindexGaugeConfig hL U)) t =
      sliceConnectedCorrelator N L₂ β F t := by
  unfold sliceConnectedCorrelator
  rw [wilsonExpectation_reindexGaugeConfig_m48 hL β hF]
  let G₂ : GaugeConfig N L₂ → ℝ :=
    fun V => (F V - wilsonExpectation N L₂ β F) *
      (F (timeShiftConfig ((t : ZMod (L₂ 0))) V) - wilsonExpectation N L₂ β F)
  have hG₂_cont : Continuous G₂ :=
    continuous_mul_fn_m48 (continuous_sub_fn_m48 hF continuous_const)
      (continuous_sub_fn_m48 (hF.comp (continuous_timeShiftConfig _)) continuous_const)
  have hfn :
      (fun U : GaugeConfig N L₁ =>
        (F (reindexGaugeConfig hL U) - wilsonExpectation N L₂ β F) *
          (F (reindexGaugeConfig hL (timeShiftConfig ((t : ZMod (L₁ 0))) U)) -
            wilsonExpectation N L₂ β F)) =
      fun U => G₂ (reindexGaugeConfig hL U) := by
    funext U
    dsimp only [G₂]
    rw [timeShiftConfig_reindexGaugeConfig_m48 hL t U]
  rw [hfn, wilsonExpectation_reindexGaugeConfig_m48 hL β hG₂_cont]

private theorem chargeConjConfig_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (U : GaugeConfig N L₁) :
    chargeConjConfig (reindexGaugeConfig hL U) =
      reindexGaugeConfig hL (chargeConjConfig U) := rfl

private theorem spatialReflectConfig_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (i : Fin 3) (U : GaugeConfig N L₁) :
    spatialReflectConfig i (reindexGaugeConfig hL U) =
      reindexGaugeConfig hL (spatialReflectConfig i U) := by
  funext ⟨x, μ⟩
  unfold spatialReflectConfig spatialReflectPartnerLink reindexGaugeConfig
  by_cases hμ : μ = i.succ
  · simp only [hμ, ↓reduceIte]
    apply congrArg Inv.inv
    apply congrArg (fun z => U (z, i.succ))
    ext α
    by_cases hα : α = i.succ
    · subst hα
      simp only [reindexSite, spatialReflectShift, Function.update_self]
      exact reindexSite_sub_one_coord_m48 (hL i.succ).symm (x i.succ)
    · simp [reindexSite, spatialReflectShift, Function.update_of_ne hα]
  · simp only [hμ, ↓reduceIte]
    apply congrArg (fun z => U (z, μ))
    ext α
    by_cases hα : α = i.succ
    · subst hα
      simp only [reindexSite, spatialReflectSite, Function.update_self]
      exact reindexSite_neg_coord_m48 (hL i.succ).symm (x i.succ)
    · simp [reindexSite, spatialReflectSite, Function.update_of_ne hα]

private theorem zeroSliceOctahedral_zero_reindexGaugeConfig_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (U : GaugeConfig N L₁) :
    zeroSliceOctahedralScalarPlaquette (0 : Site4D L₂) (reindexGaugeConfig hL U) =
      zeroSliceOctahedralScalarPlaquette (0 : Site4D L₁) U := by
  unfold zeroSliceOctahedralScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [plaquetteHolonomy_reindexGaugeConfig_m48 hL U]
  have hp : (reindexPlaquetteEquiv_m48 hL).symm (zeroSliceCloverPlaquette (0 : Site4D L₂) c) =
      zeroSliceCloverPlaquette (0 : Site4D L₁) c := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only [reindexPlaquetteEquiv_m48, Equiv.coe_fn_symm_mk, zeroSliceCloverPlaquette]
    have h0 : Function.update (0 : Site4D L₂) 0 0 = (0 : Site4D L₂) := by
      ext α; by_cases h : α = 0 <;> simp [h]
    have h0' : Function.update (0 : Site4D L₁) 0 0 = (0 : Site4D L₁) := by
      ext α; by_cases h : α = 0 <;> simp [h]
    rw [h0, h0']
    have hunshift : ∀ {z₂ : Site4D L₂} {z₁ : Site4D L₁},
        reindexSite (fun α => (hL α).symm) z₂ = z₁ →
        ∀ (ρ : Fin 4) (b : Bool),
          reindexSite (fun α => (hL α).symm) (unshiftSiteIf z₂ ρ b) = unshiftSiteIf z₁ ρ b := by
      intro z₂ z₁ hz ρ b
      subst hz
      cases b
      · rfl
      · ext α
        by_cases hα : α = ρ
        · subst hα
          simp only [unshiftSiteIf, ↓reduceIte, reindexSite, Function.update_self]
          have hv : (z₂ α).val < L₂ α := (z₂ α).val_lt
          by_cases hz0 : (z₂ α).val = 0
          · have hzero : z₂ α = 0 := by
              apply ZMod.val_injective
              simpa only [ZMod.val_zero] using hz0
            rw [hzero, zero_sub, ZMod.val_zero, Nat.cast_zero, zero_sub,
              reindexSite_neg_coord_m48 (hL α).symm 1]
            congr 1
            by_cases hL1 : L₂ α = 1
            · have : Subsingleton (ZMod (L₂ α)) := by rw [hL1]; infer_instance
              have : Subsingleton (ZMod (L₁ α)) := by rw [hL α, hL1]; infer_instance
              exact Subsingleton.elim _ _
            · have h1lt : 1 < L₂ α := by have := NeZero.pos (L₂ α); omega
              have hval1 : (1 : ZMod (L₂ α)).val = 1 :=
                ZMod.val_one_eq_one_mod _ ▸ Nat.mod_eq_of_lt h1lt
              rw [hval1, Nat.cast_one]
          · have hadd : (((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) + 1 = z₂ α := by
              calc (((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) + 1
                  = (((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) + ((1 : ℕ) : ZMod (L₂ α)) := by
                      rw [Nat.cast_one]
                _ = (((z₂ α).val - 1 + 1 : ℕ) : ZMod (L₂ α)) := (Nat.cast_add _ _).symm
                _ = z₂ α := by
                      rw [show (z₂ α).val - 1 + 1 = (z₂ α).val by omega, ZMod.natCast_zmod_val]
            have hsub : z₂ α - 1 = (((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) := by
              calc z₂ α - 1 = ((((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) + 1) - 1 := by rw [hadd]
                _ = (((z₂ α).val - 1 : ℕ) : ZMod (L₂ α)) := add_sub_cancel_right _ _
            rw [hsub, ZMod.val_natCast_of_lt (by omega),
              Nat.cast_sub (by omega : 1 ≤ (z₂ α).val), Nat.cast_one]
        · simp [unshiftSiteIf, reindexSite, Function.update_of_ne hα]
    exact hunshift (hunshift (reindexSite_zero_m48 (fun α => (hL α).symm)) _ _) _ _
  rw [hp]

/-! ### Pointwise All-Scale Equivariance of `pureRGDecimate k` and `prolongRGScale k` -/

private theorem pureDecimated_chargeConjConfig_m48 {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (chargeConjConfig U) =
      chargeConjConfig (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig chargeConjConfig
  exact ((sunChargeConj N).map_mul _ _).symm

private theorem pureRGDecimate_chargeConjConfig_m48 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} (U : GaugeConfig N (rgScaleLattice k M)),
      pureRGDecimate k (chargeConjConfig U) = chargeConjConfig (pureRGDecimate k U)
  | 0, _, _ => rfl
  | k + 1, M, U => by
      have h1 : pureDecimatedGaugeConfig (M := rgScaleLattice k M) (chargeConjConfig U) =
          chargeConjConfig (pureDecimatedGaugeConfig (M := rgScaleLattice k M) U) :=
        pureDecimated_chargeConjConfig_m48 (M := rgScaleLattice k M) U
      change pureRGDecimate k
          (pureDecimatedGaugeConfig (M := rgScaleLattice k M) (chargeConjConfig U)) =
        chargeConjConfig
          (pureRGDecimate k (pureDecimatedGaugeConfig (M := rgScaleLattice k M) U))
      rw [h1, pureRGDecimate_chargeConjConfig_m48 k]

private theorem prolongCoarse_chargeConjConfig_m48 {N : ℕ} {M : Fin 4 → ℕ}
    (V : GaugeConfig N M) :
    prolongCoarseConfig (chargeConjConfig V) =
      chargeConjConfig (prolongCoarseConfig V) := by
  funext e
  unfold prolongCoarseConfig chargeConjConfig
  by_cases h : (e.1 e.2).val % 2 = 1
  · simp [h]
  · simp [h, map_one]

private theorem prolongRGScale_chargeConjConfig_m48 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} (V : GaugeConfig N M),
      prolongRGScale k (chargeConjConfig V) = chargeConjConfig (prolongRGScale k V)
  | 0, _, _ => rfl
  | k + 1, _, V => by
      change prolongCoarseConfig (prolongRGScale k (chargeConjConfig V)) =
        chargeConjConfig (prolongCoarseConfig (prolongRGScale k V))
      rw [prolongRGScale_chargeConjConfig_m48 k V, prolongCoarse_chargeConjConfig_m48]

private theorem embedEvenSite_spatialReflectSite_m48 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (i : Fin 3) (y : Site4D M) :
    embedEvenSite (spatialReflectSite i y) =
      spatialReflectSite i (embedEvenSite y) := by
  ext α
  by_cases hα : α = i.succ
  · subst hα
    simp only [embedEvenSite, spatialReflectSite, Function.update_self]
    let v := (y i.succ).val
    have hv_lt : v < M i.succ := (y i.succ).val_lt
    by_cases hv0 : v = 0
    · have hy0 : y i.succ = 0 := by
        apply ZMod.val_injective
        simpa only [v, ZMod.val_zero] using hv0
      rw [hy0]; simp
    · have hsum_a : ((M i.succ - v : ℕ) : ZMod (M i.succ)) + y i.succ = 0 := by
        have hy_eq : y i.succ = ((v : ℕ) : ZMod (M i.succ)) :=
          (ZMod.natCast_zmod_val (y i.succ)).symm
        conv_lhs => rw [hy_eq]
        rw [← Nat.cast_add, show M i.succ - v + v = M i.succ by omega, ZMod.natCast_self]
      have hneg : -y i.succ = ((M i.succ - v : ℕ) : ZMod (M i.succ)) :=
        (eq_neg_of_add_eq_zero_left hsum_a).symm
      have hval : (-y i.succ).val = M i.succ - v := by
        rw [hneg, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have hsum_2 : ((2 * (M i.succ - v) : ℕ) : ZMod (2 * M i.succ)) +
          ((2 * v : ℕ) : ZMod (2 * M i.succ)) = 0 := by
        rw [← Nat.cast_add, show 2 * (M i.succ - v) + 2 * v = 2 * M i.succ by omega,
          ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hsum_2
  · simp [embedEvenSite, spatialReflectSite, Function.update_of_ne hα]

private theorem spatialReflectSite_shiftSite_ne_m48 {L : Fin 4 → ℕ}
    (i : Fin 3) (x : Site4D L) {μ : Fin 4} (hμ : μ ≠ i.succ) :
    spatialReflectSite i (shiftSite x μ) = shiftSite (spatialReflectSite i x) μ := by
  ext α
  by_cases hαi : α = i.succ
  · subst hαi; simp [spatialReflectSite, shiftSite, Function.update_of_ne hμ.symm]
  · by_cases hαμ : α = μ
    · subst hαμ; simp [spatialReflectSite, shiftSite, Function.update_of_ne hαi]
    · simp [spatialReflectSite, shiftSite, Function.update_of_ne hαi, Function.update_of_ne hαμ]

private theorem spatialReflectShift_embedEvenSite_pair_m48 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (i : Fin 3) (y : Site4D M) :
    spatialReflectShift i (embedEvenSite y) =
      shiftSite (embedEvenSite (spatialReflectShift i y)) i.succ ∧
    spatialReflectShift i (shiftSite (embedEvenSite y) i.succ) =
      embedEvenSite (spatialReflectShift i y) := by
  let v := (y i.succ).val
  have hv_lt : v < M i.succ := (y i.succ).val_lt
  have hneg1_val : (-y i.succ - 1).val = M i.succ - 1 - v := by
    have hsum_a : ((M i.succ - 1 - v : ℕ) : ZMod (M i.succ)) + (y i.succ + 1) = 0 := by
      have hy_eq : y i.succ + 1 = ((v + 1 : ℕ) : ZMod (M i.succ)) := by
        rw [Nat.cast_add, Nat.cast_one]
        dsimp only [v]
        rw [ZMod.natCast_zmod_val]
      rw [hy_eq, ← Nat.cast_add, show M i.succ - 1 - v + (v + 1) = M i.succ by omega,
        ZMod.natCast_self]
    have hneg1 : -y i.succ - 1 = ((M i.succ - 1 - v : ℕ) : ZMod (M i.succ)) := by
      calc -y i.succ - 1 = -(y i.succ + 1) := by ring
        _ = ((M i.succ - 1 - v : ℕ) : ZMod (M i.succ)) :=
            (eq_neg_of_add_eq_zero_left hsum_a).symm
    rw [hneg1, ZMod.val_natCast_of_lt (by omega)]
  refine ⟨?_, ?_⟩
  · ext α
    by_cases hα : α = i.succ
    · subst hα
      simp only [spatialReflectShift, shiftSite, embedEvenSite, Function.update_self, hneg1_val]
      have hsum :
          (((2 * (M i.succ - 1 - v) : ℕ) : ZMod (2 * M i.succ)) + 1) +
            (((2 * v : ℕ) : ZMod (2 * M i.succ)) + 1) = 0 := by
        have h1 : (((2 * (M i.succ - 1 - v) : ℕ) : ZMod (2 * M i.succ)) + 1) =
            ((2 * (M i.succ - 1 - v) + 1 : ℕ) : ZMod (2 * M i.succ)) := by
          rw [Nat.cast_add, Nat.cast_one]
        have h2 : (((2 * v : ℕ) : ZMod (2 * M i.succ)) + 1) =
            ((2 * v + 1 : ℕ) : ZMod (2 * M i.succ)) := by
          rw [Nat.cast_add, Nat.cast_one]
        rw [h1, h2, ← Nat.cast_add,
          show (2 * (M i.succ - 1 - v) + 1) + (2 * v + 1) = 2 * M i.succ by omega,
          ZMod.natCast_self]
      calc -(((2 * v : ℕ) : ZMod (2 * M i.succ))) - 1
          = -((((2 * v : ℕ) : ZMod (2 * M i.succ))) + 1) := by ring
        _ = (((2 * (M i.succ - 1 - v) : ℕ) : ZMod (2 * M i.succ)) + 1) :=
            (eq_neg_of_add_eq_zero_left hsum).symm
    · simp [spatialReflectShift, shiftSite, embedEvenSite, Function.update_of_ne hα]
  · ext α
    by_cases hα : α = i.succ
    · subst hα
      simp only [spatialReflectShift, shiftSite, embedEvenSite, Function.update_self, hneg1_val]
      have hsum :
          ((2 * (M i.succ - 1 - v) : ℕ) : ZMod (2 * M i.succ)) +
            ((((2 * v : ℕ) : ZMod (2 * M i.succ)) + 1) + 1) = 0 := by
        have h2 : ((((2 * v : ℕ) : ZMod (2 * M i.succ)) + 1) + 1) =
            ((2 * v + 2 : ℕ) : ZMod (2 * M i.succ)) := by
          push_cast; ring
        rw [h2, ← Nat.cast_add,
          show 2 * (M i.succ - 1 - v) + (2 * v + 2) = 2 * M i.succ by omega,
          ZMod.natCast_self]
      calc -((((2 * v : ℕ) : ZMod (2 * M i.succ))) + 1) - 1
          = -(((((2 * v : ℕ) : ZMod (2 * M i.succ))) + 1) + 1) := by ring
        _ = ((2 * (M i.succ - 1 - v) : ℕ) : ZMod (2 * M i.succ)) :=
            (eq_neg_of_add_eq_zero_left hsum).symm
    · simp [spatialReflectShift, shiftSite, embedEvenSite, Function.update_of_ne hα]

private theorem pureDecimated_spatialReflectConfig_m48 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (i : Fin 3) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (spatialReflectConfig i U) =
      spatialReflectConfig i (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  by_cases hμ : μ = i.succ
  · subst hμ
    simp only [pureDecimatedGaugeConfig, spatialReflectConfig, spatialReflectPartnerLink, ↓reduceIte]
    rcases spatialReflectShift_embedEvenSite_pair_m48 i y with ⟨h1, h2⟩
    rw [h1, h2, _root_.mul_inv_rev]
  · simp only [pureDecimatedGaugeConfig, spatialReflectConfig, spatialReflectPartnerLink, hμ,
      ↓reduceIte]
    rw [embedEvenSite_spatialReflectSite_m48 i y, spatialReflectSite_shiftSite_ne_m48 i _ hμ]

private theorem pureRGDecimate_spatialReflectConfig_m48 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (i : Fin 3)
      (U : GaugeConfig N (rgScaleLattice k M)),
      pureRGDecimate k (spatialReflectConfig i U) =
        spatialReflectConfig i (pureRGDecimate k U)
  | 0, _, _, _, _ => rfl
  | k + 1, M, _, i, U => by
      have : ∀ α, NeZero (rgScaleLattice k M α) := rgScaleLattice_neZero_m48 k
      have h1 : pureDecimatedGaugeConfig (M := rgScaleLattice k M) (spatialReflectConfig i U) =
          spatialReflectConfig i (pureDecimatedGaugeConfig (M := rgScaleLattice k M) U) :=
        pureDecimated_spatialReflectConfig_m48 (M := rgScaleLattice k M) i U
      change pureRGDecimate k
          (pureDecimatedGaugeConfig (M := rgScaleLattice k M) (spatialReflectConfig i U)) =
        spatialReflectConfig i
          (pureRGDecimate k (pureDecimatedGaugeConfig (M := rgScaleLattice k M) U))
      rw [h1, pureRGDecimate_spatialReflectConfig_m48 k i]

private theorem pureRGDecimate_pullPermute_m48 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (σ : Equiv.Perm (Fin 4))
      (U' : GaugeConfig N (rgScaleLattice k (permuteDim σ M))),
      pureRGDecimate k
          (pullPermute N (rgScaleLattice k M) σ
            (reindexGaugeConfig
              (fun α => (permuteDim_rgScaleLattice k M σ α).symm) U')) =
        pullPermute N M σ (pureRGDecimate k U')
  | 0, M, _, σ, U' => by
      funext ⟨y, μ⟩
      let y0 : Site4D (rgScaleLattice 0 M) := y
      let U0 : GaugeConfig N (permuteDim σ M) := U'
      change (pullPermute N (rgScaleLattice 0 M) σ
            (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice 0 M σ α).symm) U')) (y0, μ) =
        (pullPermute N M σ U0) (y, μ)
      rw [pullPermute_apply, pullPermute_apply]
      unfold reindexGaugeConfig reindexSite
      dsimp only [rgScaleLattice, y0, U0]
      apply congrArg (fun w => U' (w, σ μ))
      ext α
      exact ZMod.natCast_zmod_val _
  | k + 1, M, _, σ, U' => by
      have : ∀ α, NeZero (rgScaleLattice k M α) := rgScaleLattice_neZero_m48 k
      have : ∀ α, NeZero (permuteDim σ M α) := fun α => inferInstanceAs (NeZero (M (σ.symm α)))
      have : ∀ α, NeZero (rgScaleLattice k (permuteDim σ M) α) := rgScaleLattice_neZero_m48 k
      have hpull_re :
          pureDecimatedGaugeConfig (M := rgScaleLattice k M)
            (pullPermute N (rgScaleLattice (k + 1) M) σ
              (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice (k + 1) M σ α).symm) U')) =
          pullPermute N (rgScaleLattice k M) σ
            (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice k M σ α).symm)
              (pureDecimatedGaugeConfig (M := rgScaleLattice k (permuteDim σ M)) U')) := by
        have hstep : ∀ (y : Site4D (rgScaleLattice k M)) (μ : Fin 4),
            pureDecimatedGaugeConfig (M := rgScaleLattice k M)
              (pullPermute N (rgScaleLattice (k + 1) M) σ
                (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice (k + 1) M σ α).symm) U'))
              (y, μ) =
            pullPermute N (rgScaleLattice k M) σ
              (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice k M σ α).symm)
                (pureDecimatedGaugeConfig (M := rgScaleLattice k (permuteDim σ M)) U'))
              (y, μ) := by
          intro y μ
          let L1 := rgScaleLattice (k + 1) M
          let L1' := rgScaleLattice (k + 1) (permuteDim σ M)
          have : ∀ α, NeZero (L1 α) := rgScaleLattice_neZero_m48 (k + 1)
          have : ∀ α, NeZero (L1' α) := rgScaleLattice_neZero_m48 (k + 1)
          have : ∀ α, NeZero (permuteDim σ L1 α) :=
            fun α => inferInstanceAs (NeZero (L1 (σ.symm α)))
          have : ∀ α, NeZero (permuteDim σ (rgScaleLattice k M) α) :=
            fun α => inferInstanceAs (NeZero (rgScaleLattice k M (σ.symm α)))
          let x₀ : Site4D L1 := embedEvenSite (M := rgScaleLattice k M) y
          let x₁ : Site4D L1 := shiftSite (L := L1) x₀ μ
          change (pullPermute N L1 σ
                (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice (k + 1) M σ α).symm) U'))
                (x₀, μ) *
              (pullPermute N L1 σ
                (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice (k + 1) M σ α).symm) U'))
                (x₁, μ) =
            pullPermute N (rgScaleLattice k M) σ
              (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice k M σ α).symm)
                (pureDecimatedGaugeConfig (M := rgScaleLattice k (permuteDim σ M)) U'))
              (y, μ)
          rw [pullPermute_apply, pullPermute_apply, pullPermute_apply]
          unfold reindexGaugeConfig
          dsimp only
          change U' (reindexSite (fun α => permuteDim_rgScaleLattice (k + 1) M σ α)
                (permuteSiteEquiv σ L1 x₀), σ μ) *
              U' (reindexSite (fun α => permuteDim_rgScaleLattice (k + 1) M σ α)
                (permuteSiteEquiv σ L1 x₁), σ μ) =
            U' (embedEvenSite (M := rgScaleLattice k (permuteDim σ M))
                (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                  (permuteSiteEquiv σ (rgScaleLattice k M) y)), σ μ) *
              U' (shiftSite (L := L1')
                (embedEvenSite (M := rgScaleLattice k (permuteDim σ M))
                  (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                    (permuteSiteEquiv σ (rgScaleLattice k M) y))) (σ μ), σ μ)
          have h1 :
              reindexSite (fun α => permuteDim_rgScaleLattice (k + 1) M σ α)
                (permuteSiteEquiv σ L1 x₀) =
              embedEvenSite (M := rgScaleLattice k (permuteDim σ M))
                (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                  (permuteSiteEquiv σ (rgScaleLattice k M) y)) := by
            ext ν
            apply ZMod.val_injective
            rw [reindexSite_val_m48 (fun α => permuteDim_rgScaleLattice (k + 1) M σ α)]
            have hy1 : (y (σ.symm ν)).val < rgScaleLattice k M (σ.symm ν) := (y (σ.symm ν)).val_lt
            have hy2 :
                (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                  (permuteSiteEquiv σ (rgScaleLattice k M) y) ν).val = (y (σ.symm ν)).val :=
              reindexSite_val_m48 (fun α => permuteDim_rgScaleLattice k M σ α) _ ν
            have hdim_eq : rgScaleLattice k M (σ.symm ν) =
                rgScaleLattice k (permuteDim σ M) ν := permuteDim_rgScaleLattice k M σ ν
            have hx0_val : (permuteSiteEquiv σ L1 x₀ ν).val = 2 * (y (σ.symm ν)).val := by
              change (embedEvenSite (M := rgScaleLattice k M) y (σ.symm ν)).val = _
              unfold embedEvenSite
              exact ZMod.val_natCast_of_lt
                (show 2 * (y (σ.symm ν)).val < 2 * rgScaleLattice k M (σ.symm ν) by omega)
            have hrhs_val :
                (embedEvenSite (M := rgScaleLattice k (permuteDim σ M))
                  (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                    (permuteSiteEquiv σ (rgScaleLattice k M) y)) ν).val =
                  2 * (y (σ.symm ν)).val := by
              unfold embedEvenSite
              rw [hy2]
              exact ZMod.val_natCast_of_lt
                (show 2 * (y (σ.symm ν)).val < 2 * rgScaleLattice k (permuteDim σ M) ν by omega)
            exact hx0_val.trans hrhs_val.symm
          have h2 :
              reindexSite (fun α => permuteDim_rgScaleLattice (k + 1) M σ α)
                (permuteSiteEquiv σ L1 x₁) =
              shiftSite (L := L1')
                (embedEvenSite (M := rgScaleLattice k (permuteDim σ M))
                  (reindexSite (fun α => permuteDim_rgScaleLattice k M σ α)
                    (permuteSiteEquiv σ (rgScaleLattice k M) y)))
                (σ μ) := by
            dsimp only [x₁]
            rw [permuteSiteEquiv_shiftSite σ x₀ μ,
              reindexSite_shiftSite_m48 (fun α => permuteDim_rgScaleLattice (k + 1) M σ α),
              h1]
          rw [h1, h2]
        funext ⟨y, μ⟩; exact hstep y μ
      change pureRGDecimate k
          (pureDecimatedGaugeConfig (M := rgScaleLattice k M)
            (pullPermute N (rgScaleLattice (k + 1) M) σ
              (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice (k + 1) M σ α).symm) U'))) =
        pullPermute N M σ
          (pureRGDecimate k (pureDecimatedGaugeConfig (M := rgScaleLattice k (permuteDim σ M)) U'))
      rw [hpull_re,
        pureRGDecimate_pullPermute_m48 k σ
          (pureDecimatedGaugeConfig (M := rgScaleLattice k (permuteDim σ M)) U')]

private theorem spIsoPureRGDecimate_chargeConjConfig_m48 {N : ℕ} (k : ℕ) {L₀ L_s : ℕ}
    (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))) :
    spIsoPureRGDecimate k (chargeConjConfig U) =
      chargeConjConfig (spIsoPureRGDecimate k U) := by
  unfold spIsoPureRGDecimate
  rw [← chargeConjConfig_reindexGaugeConfig_m48, pureRGDecimate_chargeConjConfig_m48]

private theorem spIsoPureRGDecimate_spatialReflectConfig_m48 {N : ℕ} (k : ℕ) {L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s] (i : Fin 3)
    (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))) :
    spIsoPureRGDecimate k (spatialReflectConfig i U) =
      spatialReflectConfig i (spIsoPureRGDecimate k U) := by
  have : NeZero (2 ^ k * L₀) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L₀)⟩
  have : NeZero (2 ^ k * L_s) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L_s)⟩
  have : ∀ α, NeZero (rgScaleLattice k (spIsoTorus L₀ L_s) α) := rgScaleLattice_neZero_m48 k
  unfold spIsoPureRGDecimate
  rw [← spatialReflectConfig_reindexGaugeConfig_m48, pureRGDecimate_spatialReflectConfig_m48]

private theorem spIsoPullPerm_eq_pullPermute_m48 (N : ℕ) {L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s]
    (π : Equiv.Perm (Fin 3)) (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    let σ := spatialAxisPerm π
    have hdim : ∀ α : Fin 4, permuteDim σ (spIsoTorus L₀ L_s) α = spIsoTorus L₀ L_s α := by
      intro α; rcases α with ⟨m, _⟩; cases m <;> rfl
    spIsoPullPerm N π U =
      pullPermute N (spIsoTorus L₀ L_s) σ (reindexGaugeConfig (fun α => (hdim α).symm) U) := by
  intro σ hdim
  funext ⟨x, μ⟩
  rw [pullPermute_apply]
  unfold spIsoPullPerm reindexGaugeConfig
  apply congrArg (fun z => U (z, spatialAxisPerm π μ))
  ext ρ
  rcases ρ with ⟨m, hm⟩
  cases m with
  | zero => exact (ZMod.natCast_zmod_val (x 0)).symm
  | succ j => exact (ZMod.natCast_zmod_val (x (π.symm ⟨j, Nat.lt_of_succ_lt_succ hm⟩).succ)).symm

private theorem spIsoPureRGDecimate_spIsoPullPerm_m48 {N : ℕ} :
    ∀ (k : ℕ) {L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s] (π : Equiv.Perm (Fin 3))
      (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))),
      spIsoPureRGDecimate k (spIsoPullPerm N π U) =
        spIsoPullPerm N π (spIsoPureRGDecimate k U) := by
  intro k L₀ L_s _ _ π U
  have : NeZero (2 ^ k * L₀) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L₀)⟩
  have : NeZero (2 ^ k * L_s) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L_s)⟩
  have : ∀ α, NeZero (rgScaleLattice k (spIsoTorus L₀ L_s) α) := rgScaleLattice_neZero_m48 k
  let M := spIsoTorus L₀ L_s
  let Lsp := spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s)
  let σ : Equiv.Perm (Fin 4) := spatialAxisPerm π
  have hdim_c : ∀ α : Fin 4, permuteDim σ M α = M α := by
    intro α; rcases α with ⟨m, _⟩; cases m <;> rfl
  have hM_eq : permuteDim σ M = M := funext hdim_c
  have hsp_k := spIsoTorus_eq_rgScaleLattice k L₀ L_s
  have hcomb : ∀ α : Fin 4, Lsp α = rgScaleLattice k (permuteDim σ M) α := fun α =>
    (hsp_k α).trans (by rw [hM_eq])
  let U' : GaugeConfig N (rgScaleLattice k (permuteDim σ M)) :=
    reindexGaugeConfig hcomb U
  have hlhs :
      reindexGaugeConfig hsp_k (spIsoPullPerm N π U) =
      pullPermute N (rgScaleLattice k M) σ
        (reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice k M σ α).symm) U') := by
    funext ⟨x, μ⟩
    rw [pullPermute_apply]
    unfold reindexGaugeConfig spIsoPullPerm U'
    dsimp only
    apply congrArg (fun z => U (z, spatialAxisPerm π μ))
    ext ρ
    apply ZMod.val_injective
    refine Fin.cases ?_ (fun i => ?_) ρ
    · rw [spIsoPermSite_zero, reindexSite_val_m48, reindexSite_val_m48]
      dsimp only
      rw [reindexSite_val_m48]
      rfl
    · rw [spIsoPermSite_succ, reindexSite_val_m48, reindexSite_val_m48]
      dsimp only
      rw [reindexSite_val_m48]
      rfl
  unfold spIsoPureRGDecimate
  rw [hlhs, pureRGDecimate_pullPermute_m48 k σ U',
    spIsoPullPerm_eq_pullPermute_m48 N π]
  apply congrArg (pullPermute N M σ)
  have hsub :
      ∀ (M₁ M₂ : Fin 4 → ℕ) [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
        (hM : M₁ = M₂) (h1 : ∀ α, Lsp α = rgScaleLattice k M₁ α)
        (h2 : ∀ α, Lsp α = rgScaleLattice k M₂ α)
        (hd : ∀ α, M₂ α = M₁ α),
        pureRGDecimate k (reindexGaugeConfig h1 U) =
          reindexGaugeConfig hd (pureRGDecimate k (reindexGaugeConfig h2 U)) := by
    intro M₁ M₂ _ _ hM
    subst hM
    intro h1 h2 hd
    have h12 : reindexGaugeConfig h1 U = reindexGaugeConfig h2 U := rfl
    rw [h12]
    funext ⟨y, μ⟩
    unfold reindexGaugeConfig reindexSite
    dsimp only
    apply congrArg (fun z => pureRGDecimate k (reindexGaugeConfig h2 U) (z, μ))
    ext α
    exact (ZMod.natCast_zmod_val (y α)).symm
  exact hsub (permuteDim σ M) M hM_eq hcomb hsp_k (fun α => (hdim_c α).symm)

private theorem spIsoPureRGDecimate_octahedralActConfig_m48 {N : ℕ} (k : ℕ) {L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s] (g : OctahedralGroup48)
    (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))) :
    spIsoPureRGDecimate k (octahedralActConfig g U) =
      octahedralActConfig g (spIsoPureRGDecimate k U) := by
  unfold octahedralActConfig spatialSignReflectConfig
  have hstep : ∀ (b : Bool) (i : Fin 3)
      (W : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))),
      spIsoPureRGDecimate k ((if b then spatialReflectConfig i else id) W) =
        (if b then spatialReflectConfig i else id) (spIsoPureRGDecimate k W) := by
    intro b i W
    cases b
    · rfl
    · simp only [↓reduceIte]; exact spIsoPureRGDecimate_spatialReflectConfig_m48 k i W
  rw [hstep (g.sign 0) 0, hstep (g.sign 1) 1, hstep (g.sign 2) 2,
    spIsoPureRGDecimate_spIsoPullPerm_m48 k g.perm U]

private theorem spIsoPureRGDecimate_octahedralChargeActConfig_m48 {N : ℕ} (k : ℕ) {L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s] (gc : OctahedralChargeGroup96)
    (U : GaugeConfig N (spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s))) :
    spIsoPureRGDecimate k (octahedralChargeActConfig gc U) =
      octahedralChargeActConfig gc (spIsoPureRGDecimate k U) := by
  unfold octahedralChargeActConfig
  cases gc.charge
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact spIsoPureRGDecimate_octahedralActConfig_m48 k gc.oct U
  · simp only [↓reduceIte, spIsoPureRGDecimate_chargeConjConfig_m48,
      spIsoPureRGDecimate_octahedralActConfig_m48]

/-! ### Universal Measure-Preserving Symmetry Pushforward onto `iteratedPushWeight k` and
`iteratedCondExpectation k` -/

private theorem iteratedPushWeight_and_condExpectation_equivariant_m48
    {N : ℕ} (k : ℕ) {M₁ M₂ : Fin 4 → ℕ} [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    {Tf : GaugeConfig N (rgScaleLattice k M₁) → GaugeConfig N (rgScaleLattice k M₂)}
    {Tc : GaugeConfig N M₁ → GaugeConfig N M₂}
    {Tc_inv : GaugeConfig N M₂ → GaugeConfig N M₁}
    (hTf_cont : Continuous Tf)
    (hTf_mp : MeasurePreserving Tf
      (configHaar N (rgScaleLattice k M₁)) (configHaar N (rgScaleLattice k M₂)))
    (hTc_cont : Continuous Tc)
    (hTc_inv_cont : Continuous Tc_inv)
    (hTc_mp : MeasurePreserving Tc (configHaar N M₁) (configHaar N M₂))
    (hTc_left : ∀ V₁ : GaugeConfig N M₁, Tc_inv (Tc V₁) = V₁)
    (hintertwine : ∀ U₁ : GaugeConfig N (rgScaleLattice k M₁),
      pureRGDecimate k (Tf U₁) = Tc (pureRGDecimate k U₁))
    {w₁ : GaugeConfig N (rgScaleLattice k M₁) → ℝ}
    {w₂ : GaugeConfig N (rgScaleLattice k M₂) → ℝ}
    (hw₁_cont : Continuous w₁) (hw₁_pos : ∀ U, 0 < w₁ U)
    (hw₁_gauge : ∀ (Γ : Site4D (rgScaleLattice k M₁) → SUN N) U, w₁ (gaugeTransform Γ U) = w₁ U)
    (hw₂_cont : Continuous w₂) (hw₂_pos : ∀ U, 0 < w₂ U)
    (hw₂_gauge : ∀ (Γ : Site4D (rgScaleLattice k M₂) → SUN N) U, w₂ (gaugeTransform Γ U) = w₂ U)
    (hw_sym : ∀ U₁, w₂ (Tf U₁) = w₁ U₁) :
    (∀ V₁ : GaugeConfig N M₁,
      iteratedPushWeight k w₂ (Tc V₁) = iteratedPushWeight k w₁ V₁) ∧
    (∀ {F₂ : GaugeConfig N (rgScaleLattice k M₂) → ℝ},
      Continuous F₂ →
      (∀ (Γ : Site4D (rgScaleLattice k M₂) → SUN N) U, F₂ (gaugeTransform Γ U) = F₂ U) →
      (∀ (Γ₁ : Site4D (rgScaleLattice k M₁) → SUN N) U₁,
        F₂ (Tf (gaugeTransform Γ₁ U₁)) = F₂ (Tf U₁)) →
      ∀ V₁ : GaugeConfig N M₁,
        iteratedCondExpectation k w₁ (F₂ ∘ Tf) V₁ =
          iteratedCondExpectation k w₂ F₂ (Tc V₁)) := by
  have : ∀ α, NeZero (rgScaleLattice k M₁ α) := rgScaleLattice_neZero_m48 k
  have : ∀ α, NeZero (rgScaleLattice k M₂ α) := rgScaleLattice_neZero_m48 k
  have hm1 := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M₁)).2.1 hw₁_cont hw₁_pos hw₁_gauge
  have hm2 := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M₂)).2.1 hw₂_cont hw₂_pos hw₂_gauge
  let wk₁ := iteratedPushWeight k w₁
  let wk₂ := iteratedPushWeight k w₂
  have hwk₁_cont : Continuous wk₁ := hm1.1
  have hwk₁_pos : ∀ V, 0 < wk₁ V := hm1.2.1
  have hwk₂_cont : Continuous wk₂ := hm2.1
  have hZ₁_eq : (∫ V, wk₁ V ∂(configHaar N M₁)) =
      ∫ U, w₁ U ∂(configHaar N (rgScaleLattice k M₁)) := hm1.2.2.1
  have hZ₂_eq : (∫ V, wk₂ V ∂(configHaar N M₂)) =
      ∫ U, w₂ U ∂(configHaar N (rgScaleLattice k M₂)) := hm2.2.2.1
  have hZ_same : (∫ U, w₁ U ∂(configHaar N (rgScaleLattice k M₁))) =
      ∫ U, w₂ U ∂(configHaar N (rgScaleLattice k M₂)) := by
    calc (∫ U, w₁ U ∂(configHaar N (rgScaleLattice k M₁)))
        = ∫ U, w₂ (Tf U) ∂(configHaar N (rgScaleLattice k M₁)) := by
          simp_rw [hw_sym]
      _ = ∫ U, w₂ U ∂(configHaar N (rgScaleLattice k M₂)) :=
          integral_comp_measurePreserving_cont_m48 hTf_cont hTf_mp hw₂_cont
  have hZ₁_pos : 0 < ∫ U, w₁ U ∂(configHaar N (rgScaleLattice k M₁)) := by
    rw [← hZ₁_eq]
    let ε : ℝ := wk₁ (fun _ => 1) / 2
    have hε_pos : 0 < ε := by have := hwk₁_pos (fun _ => 1); dsimp [ε]; linarith
    let S_open : Set (GaugeConfig N M₁) := {V | ε < wk₁ V}
    have hS_open : IsOpen S_open := isOpen_lt continuous_const hwk₁_cont
    have hS_ne : S_open.Nonempty :=
      ⟨fun _ => 1, by change ε < wk₁ (fun _ => 1); dsimp [ε]; linarith [hwk₁_pos (fun _ => 1)]⟩
    have hμ_pos := hS_open.measure_pos (configHaar N M₁) hS_ne
    have hμ_top := measure_ne_top (configHaar N M₁) S_open
    have hμr_pos : 0 < (configHaar N M₁).real S_open := ENNReal.toReal_pos (ne_of_gt hμ_pos) hμ_top
    have hwk_int : Integrable wk₁ (configHaar N M₁) :=
      hwk₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : ε * (configHaar N M₁).real S_open ≤
        ∫ V in S_open, wk₁ V ∂(configHaar N M₁) := by
      have hc : (∫ _V in S_open, ε ∂(configHaar N M₁)) = ε * (configHaar N M₁).real S_open := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      exact setIntegral_mono_on (integrableOn_const hμ_top) hwk_int.integrableOn
        hS_open.measurableSet (fun _ hV => le_of_lt hV)
    have h2 : (∫ V in S_open, wk₁ V ∂(configHaar N M₁)) ≤
        ∫ V, wk₁ V ∂(configHaar N M₁) :=
      setIntegral_le_integral hwk_int
        (Filter.Eventually.of_forall fun V => le_of_lt (hwk₁_pos V))
    linarith [mul_pos hε_pos hμr_pos]
  have hpush₁ : ∀ {O₁ : GaugeConfig N M₁ → ℝ}, Continuous O₁ →
      (∫ V, O₁ V * wk₁ V ∂(configHaar N M₁)) =
        ∫ U, O₁ (pureRGDecimate k U) * w₁ U ∂(configHaar N (rgScaleLattice k M₁)) := by
    intro O₁ hO₁
    have hexp := (hm1.2.2.2.2.1 hO₁).1
    unfold weightedExpectation at hexp
    rw [hZ₁_eq, div_eq_div_iff (ne_of_gt hZ₁_pos) (ne_of_gt hZ₁_pos)] at hexp
    exact (mul_left_inj' (ne_of_gt hZ₁_pos)).mp hexp.symm
  have hpush₂ : ∀ {O₂ : GaugeConfig N M₂ → ℝ}, Continuous O₂ →
      (∫ V, O₂ V * wk₂ V ∂(configHaar N M₂)) =
        ∫ U, O₂ (pureRGDecimate k U) * w₂ U ∂(configHaar N (rgScaleLattice k M₂)) := by
    intro O₂ hO₂
    have hexp := (hm2.2.2.2.2.1 hO₂).1
    unfold weightedExpectation at hexp
    have hZ₂_pos : 0 < ∫ U, w₂ U ∂(configHaar N (rgScaleLattice k M₂)) := hZ_same ▸ hZ₁_pos
    rw [hZ₂_eq, div_eq_div_iff (ne_of_gt hZ₂_pos) (ne_of_gt hZ₂_pos)] at hexp
    exact (mul_left_inj' (ne_of_gt hZ₂_pos)).mp hexp.symm
  have hp_cont₂ := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M₂)).1.2.1
  have hwk_eq : ∀ V₁ : GaugeConfig N M₁, wk₂ (Tc V₁) = wk₁ V₁ := by
    refine eq_of_forall_continuous_integral_mul_eq_m48 (hwk₂_cont.comp hTc_cont) hwk₁_cont ?_
    intro φ hφ
    let ψ : GaugeConfig N M₂ → ℝ := φ ∘ Tc_inv
    have hψ_cont : Continuous ψ := hφ.comp hTc_inv_cont
    calc (∫ V₁, φ V₁ * wk₂ (Tc V₁) ∂(configHaar N M₁))
        = ∫ V₁, (fun V₂ => ψ V₂ * wk₂ V₂) (Tc V₁) ∂(configHaar N M₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V₁ => ?_)
          dsimp only [ψ, Function.comp_apply]; rw [hTc_left V₁]
      _ = ∫ V₂, ψ V₂ * wk₂ V₂ ∂(configHaar N M₂) :=
          integral_comp_measurePreserving_cont_m48 hTc_cont hTc_mp
            (continuous_mul_fn_m48 hψ_cont hwk₂_cont)
      _ = ∫ U₂, ψ (pureRGDecimate k U₂) * w₂ U₂
            ∂(configHaar N (rgScaleLattice k M₂)) := hpush₂ hψ_cont
      _ = ∫ U₁, ψ (pureRGDecimate k (Tf U₁)) * w₂ (Tf U₁)
            ∂(configHaar N (rgScaleLattice k M₁)) :=
          (integral_comp_measurePreserving_cont_m48 hTf_cont hTf_mp
            (continuous_mul_fn_m48 (hψ_cont.comp hp_cont₂) hw₂_cont)).symm
      _ = ∫ U₁, φ (pureRGDecimate k U₁) * w₁ U₁
            ∂(configHaar N (rgScaleLattice k M₁)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
          dsimp only [ψ, Function.comp_apply]
          rw [hintertwine U₁, hTc_left, hw_sym U₁]
      _ = ∫ V₁, φ V₁ * wk₁ V₁ ∂(configHaar N M₁) := (hpush₁ hφ).symm
  refine ⟨hwk_eq, fun {F₂} hF₂ hF₂_g hF₁_g => ?_⟩
  let F₁ : GaugeConfig N (rgScaleLattice k M₁) → ℝ := F₂ ∘ Tf
  have hF₁_cont : Continuous F₁ := hF₂.comp hTf_cont
  have hc1 := hm1.2.2.2.2.2 hF₁_cont hF₁_g
  have hc2 := hm2.2.2.2.2.2 hF₂ hF₂_g
  let E₁ := iteratedCondExpectation k w₁ F₁
  let E₂ := iteratedCondExpectation k w₂ F₂
  have hE₁_cont : Continuous E₁ := hc1.1
  have hE₂_cont : Continuous E₂ := hc2.1
  have hchar₁ : ∀ {O₁ : GaugeConfig N M₁ → ℝ}, Continuous O₁ →
      (∫ V₁, O₁ V₁ * (E₁ V₁ * wk₁ V₁) ∂(configHaar N M₁)) =
        ∫ U₁, O₁ (pureRGDecimate k U₁) * (F₁ U₁ * w₁ U₁)
          ∂(configHaar N (rgScaleLattice k M₁)) := by
    intro O₁ hO₁
    have horth := hc1.2.2.2.2.1 hO₁
    unfold weightedExpectation at horth
    have hnum0 :
        (∫ U₁, ((F₁ U₁ - E₁ (pureRGDecimate k U₁)) * O₁ (pureRGDecimate k U₁)) * w₁ U₁
          ∂(configHaar N (rgScaleLattice k M₁))) = 0 :=
      (div_eq_zero_iff.mp horth).resolve_right (ne_of_gt hZ₁_pos)
    have hp_cont := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M₁)).1.2.1
    have hi1 : Integrable (fun U₁ => O₁ (pureRGDecimate k U₁) * (F₁ U₁ * w₁ U₁))
        (configHaar N (rgScaleLattice k M₁)) :=
      (continuous_mul_fn_m48 (hO₁.comp hp_cont) (continuous_mul_fn_m48 hF₁_cont hw₁_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U₁ => (O₁ (pureRGDecimate k U₁) * E₁ (pureRGDecimate k U₁)) * w₁ U₁)
        (configHaar N (rgScaleLattice k M₁)) :=
      (continuous_mul_fn_m48
        (continuous_mul_fn_m48 (hO₁.comp hp_cont) (hE₁_cont.comp hp_cont))
        hw₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt :
        (fun U₁ => ((F₁ U₁ - E₁ (pureRGDecimate k U₁)) * O₁ (pureRGDecimate k U₁)) * w₁ U₁) =
        fun U₁ => O₁ (pureRGDecimate k U₁) * (F₁ U₁ * w₁ U₁) -
          (O₁ (pureRGDecimate k U₁) * E₁ (pureRGDecimate k U₁)) * w₁ U₁ := by
      funext U₁; ring
    rw [hpt, integral_sub hi1 hi2] at hnum0
    have heq_f := sub_eq_zero.mp hnum0
    rw [heq_f]
    have hpush_OE := hpush₁ (O₁ := fun V₁ => O₁ V₁ * E₁ V₁) (continuous_mul_fn_m48 hO₁ hE₁_cont)
    simpa only [mul_assoc] using hpush_OE
  have hchar₂ : ∀ {O₂ : GaugeConfig N M₂ → ℝ}, Continuous O₂ →
      (∫ V₂, O₂ V₂ * (E₂ V₂ * wk₂ V₂) ∂(configHaar N M₂)) =
        ∫ U₂, O₂ (pureRGDecimate k U₂) * (F₂ U₂ * w₂ U₂)
          ∂(configHaar N (rgScaleLattice k M₂)) := by
    intro O₂ hO₂
    have horth := hc2.2.2.2.2.1 hO₂
    unfold weightedExpectation at horth
    have hZ₂_pos : 0 < ∫ U, w₂ U ∂(configHaar N (rgScaleLattice k M₂)) := hZ_same ▸ hZ₁_pos
    have hnum0 :
        (∫ U₂, ((F₂ U₂ - E₂ (pureRGDecimate k U₂)) * O₂ (pureRGDecimate k U₂)) * w₂ U₂
          ∂(configHaar N (rgScaleLattice k M₂))) = 0 :=
      (div_eq_zero_iff.mp horth).resolve_right (ne_of_gt hZ₂_pos)
    have hi1 : Integrable (fun U₂ => O₂ (pureRGDecimate k U₂) * (F₂ U₂ * w₂ U₂))
        (configHaar N (rgScaleLattice k M₂)) :=
      (continuous_mul_fn_m48 (hO₂.comp hp_cont₂) (continuous_mul_fn_m48 hF₂ hw₂_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U₂ => (O₂ (pureRGDecimate k U₂) * E₂ (pureRGDecimate k U₂)) * w₂ U₂)
        (configHaar N (rgScaleLattice k M₂)) :=
      (continuous_mul_fn_m48
        (continuous_mul_fn_m48 (hO₂.comp hp_cont₂) (hE₂_cont.comp hp_cont₂))
        hw₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt :
        (fun U₂ => ((F₂ U₂ - E₂ (pureRGDecimate k U₂)) * O₂ (pureRGDecimate k U₂)) * w₂ U₂) =
        fun U₂ => O₂ (pureRGDecimate k U₂) * (F₂ U₂ * w₂ U₂) -
          (O₂ (pureRGDecimate k U₂) * E₂ (pureRGDecimate k U₂)) * w₂ U₂ := by
      funext U₂; ring
    rw [hpt, integral_sub hi1 hi2] at hnum0
    have heq_f := sub_eq_zero.mp hnum0
    rw [heq_f]
    have hpush_OE := hpush₂ (O₂ := fun V₂ => O₂ V₂ * E₂ V₂) (continuous_mul_fn_m48 hO₂ hE₂_cont)
    simpa only [mul_assoc] using hpush_OE
  have hprod_eq : ∀ V₁ : GaugeConfig N M₁, E₁ V₁ * wk₁ V₁ = E₂ (Tc V₁) * wk₁ V₁ := by
    refine eq_of_forall_continuous_integral_mul_eq_m48
      (continuous_mul_fn_m48 hE₁_cont hwk₁_cont)
      (continuous_mul_fn_m48 (hE₂_cont.comp hTc_cont) hwk₁_cont) ?_
    intro φ hφ
    let ψ : GaugeConfig N M₂ → ℝ := φ ∘ Tc_inv
    have hψ_cont : Continuous ψ := hφ.comp hTc_inv_cont
    rw [hchar₁ hφ]
    symm
    calc (∫ V₁, φ V₁ * (E₂ (Tc V₁) * wk₁ V₁) ∂(configHaar N M₁))
        = ∫ V₁, (fun V₂ => ψ V₂ * (E₂ V₂ * wk₂ V₂)) (Tc V₁) ∂(configHaar N M₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V₁ => ?_)
          dsimp only [ψ, Function.comp_apply]
          rw [hTc_left V₁, hwk_eq V₁]
      _ = ∫ V₂, ψ V₂ * (E₂ V₂ * wk₂ V₂) ∂(configHaar N M₂) :=
          integral_comp_measurePreserving_cont_m48 hTc_cont hTc_mp
            (continuous_mul_fn_m48 hψ_cont (continuous_mul_fn_m48 hE₂_cont hwk₂_cont))
      _ = ∫ U₂, ψ (pureRGDecimate k U₂) * (F₂ U₂ * w₂ U₂)
            ∂(configHaar N (rgScaleLattice k M₂)) := hchar₂ hψ_cont
      _ = ∫ U₁, ψ (pureRGDecimate k (Tf U₁)) * (F₂ (Tf U₁) * w₂ (Tf U₁))
            ∂(configHaar N (rgScaleLattice k M₁)) :=
          (integral_comp_measurePreserving_cont_m48 hTf_cont hTf_mp
            (continuous_mul_fn_m48 (hψ_cont.comp hp_cont₂)
              (continuous_mul_fn_m48 hF₂ hw₂_cont))).symm
      _ = ∫ U₁, φ (pureRGDecimate k U₁) * (F₁ U₁ * w₁ U₁)
            ∂(configHaar N (rgScaleLattice k M₁)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U₁ => ?_)
          dsimp only [ψ, F₁, Function.comp_apply]
          rw [hintertwine U₁, hTc_left, hw_sym U₁]
  intro V₁
  exact (mul_left_inj' (ne_of_gt (hwk₁_pos V₁))).mp (hprod_eq V₁)

/-! ### Gauge-Invariance Closure & Measure Preservation of `chargeConjConfig`, `spatialReflectConfig`,
`pullPermute`, and `octahedralChargeActConfig` -/

private theorem continuous_chargeConjConfig_m48 {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (chargeConjConfig (N := N) (L := L)) :=
  continuous_pi fun e => (map_continuous (sunChargeConj N)).comp (continuous_apply e)

private theorem continuous_spatialReflectConfig_m48 {N : ℕ} {L : Fin 4 → ℕ} (i : Fin 3) :
    Continuous (spatialReflectConfig (N := N) (L := L) i) := by
  refine continuous_pi fun e => ?_
  unfold spatialReflectConfig
  by_cases h : e.2 = i.succ
  · simp only [h, ↓reduceIte]; exact (continuous_apply _).inv
  · simp only [h, ↓reduceIte]; exact continuous_apply _

private theorem gaugeTransform_chargeConjConfig_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (Γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    chargeConjConfig (gaugeTransform Γ U) =
      gaugeTransform (fun x => sunChargeConj N (Γ x)) (chargeConjConfig U) := by
  funext ⟨x, μ⟩
  unfold chargeConjConfig gaugeTransform
  simp only [map_mul, map_inv]

private theorem gaugeTransform_spatialReflectConfig_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (i : Fin 3) (Γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    spatialReflectConfig i (gaugeTransform Γ U) =
      gaugeTransform (fun x => Γ (spatialReflectSite i x)) (spatialReflectConfig i U) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = i.succ
  · subst hμ
    simp only [spatialReflectConfig, spatialReflectPartnerLink, gaugeTransform, ↓reduceIte]
    have hsh : shiftSite (spatialReflectShift i x) i.succ = spatialReflectSite i x := by
      ext α
      by_cases hα : α = i.succ
      · subst hα; simp [shiftSite, spatialReflectShift, spatialReflectSite]
      · simp [shiftSite, spatialReflectShift, spatialReflectSite, Function.update_of_ne hα]
    have hsh2 : spatialReflectSite i (shiftSite x i.succ) = spatialReflectShift i x := by
      ext α
      by_cases hα : α = i.succ
      · subst hα
        simp only [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_self]
        ring
      · simp [spatialReflectSite, shiftSite, spatialReflectShift, Function.update_of_ne hα]
    rw [hsh, hsh2, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
  · simp only [spatialReflectConfig, spatialReflectPartnerLink, gaugeTransform, hμ, ↓reduceIte]
    rw [spatialReflectSite_shiftSite_ne_m48 i x hμ]

private theorem continuous_octahedralChargeActConfig_m48 {N L₀ L_s : ℕ}
    (gc : OctahedralChargeGroup96) :
    Continuous (octahedralChargeActConfig (N := N) (L₀ := L₀) (L_s := L_s) gc) := by
  have hperm : Continuous (spIsoPullPerm N (L₀ := L₀) (L_s := L_s) gc.oct.perm) :=
    continuous_pi fun _ => continuous_apply _
  have hstep : ∀ (b : Bool) (i : Fin 3),
      Continuous (if b then spatialReflectConfig (N := N) (L := spIsoTorus L₀ L_s) i else id) := by
    intro b i; cases b
    · exact continuous_id
    · exact continuous_spatialReflectConfig_m48 i
  have hoct : Continuous (octahedralActConfig (N := N) (L₀ := L₀) (L_s := L_s) gc.oct) :=
    (hstep (gc.oct.sign 0) 0).comp ((hstep (gc.oct.sign 1) 1).comp
      ((hstep (gc.oct.sign 2) 2).comp hperm))
  unfold octahedralChargeActConfig
  cases gc.charge
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hoct
  · simp only [↓reduceIte]; exact continuous_chargeConjConfig_m48.comp hoct

private theorem measurePreserving_spatialReflect_raw_m48 (N : ℕ) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (i : Fin 3) :
    MeasurePreserving (spatialReflectConfig (N := N) (L := L) i)
      (configHaar N L) (configHaar N L) :=
  measurePreserving_spatialReflectConfig N L i

private theorem measurePreserving_chargeConj_raw_m48 (N : ℕ) (L : Fin 4 → ℕ) [∀ α, NeZero (L α)] :
    MeasurePreserving (chargeConjConfig (N := N) (L := L))
      (configHaar N L) (configHaar N L) :=
  measurePreserving_chargeConjConfig N L

private theorem measurePreserving_octahedralChargeActConfig_m48 (N L₀ L_s : ℕ)
    [NeZero L₀] [NeZero L_s] (gc : OctahedralChargeGroup96) :
    MeasurePreserving (octahedralChargeActConfig (N := N) (L₀ := L₀) (L_s := L_s) gc)
      (configHaar N (spIsoTorus L₀ L_s)) (configHaar N (spIsoTorus L₀ L_s)) := by
  let L := spIsoTorus L₀ L_s
  let σ := spatialAxisPerm gc.oct.perm
  have hdim : ∀ α : Fin 4, permuteDim σ L α = L α := by
    intro α; rcases α with ⟨m, _⟩; cases m <;> rfl
  have hmp_perm : MeasurePreserving (spIsoPullPerm N (L₀ := L₀) (L_s := L_s) gc.oct.perm)
      (configHaar N L) (configHaar N L) := by
    have heq : spIsoPullPerm N (L₀ := L₀) (L_s := L_s) gc.oct.perm =
        (pullPermute N L σ) ∘ (reindexGaugeConfig (fun α => (hdim α).symm)) := by
      funext U; exact spIsoPullPerm_eq_pullPermute_m48 N gc.oct.perm U
    rw [heq]
    exact (measurePreserving_pullPermute N L σ).comp
      (measurePreserving_reindexGaugeConfig_m48 (fun α => (hdim α).symm))
  have hstep : ∀ (b : Bool) (i : Fin 3),
      MeasurePreserving (if b then spatialReflectConfig (N := N) (L := L) i else id)
        (configHaar N L) (configHaar N L) := by
    intro b i; cases b
    · exact MeasurePreserving.id _
    · simp only [↓reduceIte]; exact measurePreserving_spatialReflect_raw_m48 N L i
  have hmp_oct : MeasurePreserving (octahedralActConfig (N := N) (L₀ := L₀) (L_s := L_s) gc.oct)
      (configHaar N L) (configHaar N L) :=
    (hstep (gc.oct.sign 0) 0).comp ((hstep (gc.oct.sign 1) 1).comp
      ((hstep (gc.oct.sign 2) 2).comp hmp_perm))
  unfold octahedralChargeActConfig
  cases gc.charge
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmp_oct
  · simp only [↓reduceIte]
    exact (measurePreserving_chargeConj_raw_m48 N L).comp hmp_oct

private theorem wilsonAction_octahedralChargeActConfig_m48 {N L₀ L_s : ℕ}
    [NeZero L₀] [NeZero L_s] (gc : OctahedralChargeGroup96) (β : ℝ)
    (U : GaugeConfig N (spIsoTorus L₀ L_s)) :
    wilsonAction β (octahedralChargeActConfig gc U) = wilsonAction β U := by
  let L := spIsoTorus L₀ L_s
  let σ := spatialAxisPerm gc.oct.perm
  have hdim : ∀ α : Fin 4, permuteDim σ L α = L α := by
    intro α; rcases α with ⟨m, _⟩; cases m <;> rfl
  have hact_perm : wilsonAction β (spIsoPullPerm N gc.oct.perm U) = wilsonAction β U := by
    rw [spIsoPullPerm_eq_pullPermute_m48 N gc.oct.perm U, wilsonAction_pullPermute,
      wilsonAction_reindexGaugeConfig_m48]
  have hstep : ∀ (b : Bool) (i : Fin 3) (W : GaugeConfig N L),
      wilsonAction β ((if b then spatialReflectConfig i else id) W) = wilsonAction β W := by
    intro b i W; cases b
    · rfl
    · simp only [↓reduceIte]; exact wilsonAction_spatialReflectConfig i β W
  have hact_oct : wilsonAction β (octahedralActConfig gc.oct U) = wilsonAction β U := by
    unfold octahedralActConfig spatialSignReflectConfig
    rw [hstep (gc.oct.sign 0) 0, hstep (gc.oct.sign 1) 1, hstep (gc.oct.sign 2) 2, hact_perm]
  unfold octahedralChargeActConfig
  cases gc.charge
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hact_oct
  · simp only [↓reduceIte, wilsonAction_chargeConjConfig, hact_oct]

/-! ### Weighted Coarse Expectation Invariance & `C = +1` vs. `C = -1` Superselection -/

private theorem weightedExpectation_sym_m48 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    {T : GaugeConfig N L₁ → GaugeConfig N L₂}
    (hT_cont : Continuous T)
    (hmp : MeasurePreserving T (configHaar N L₁) (configHaar N L₂))
    {w₁ : GaugeConfig N L₁ → ℝ} {w₂ : GaugeConfig N L₂ → ℝ}
    (hw₂_cont : Continuous w₂)
    (hw : ∀ V₁, w₂ (T V₁) = w₁ V₁)
    {F : GaugeConfig N L₂ → ℝ} (hF_cont : Continuous F) :
    weightedExpectation w₁ (fun V₁ => F (T V₁)) = weightedExpectation w₂ F := by
  unfold weightedExpectation
  have hnum :
      (∫ V₁, F (T V₁) * w₁ V₁ ∂(configHaar N L₁)) =
        ∫ V₂, F V₂ * w₂ V₂ ∂(configHaar N L₂) := by
    calc (∫ V₁, F (T V₁) * w₁ V₁ ∂(configHaar N L₁))
        = ∫ V₁, (fun V₂ => F V₂ * w₂ V₂) (T V₁) ∂(configHaar N L₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V₁ => ?_)
          dsimp only; rw [hw V₁]
      _ = ∫ V₂, F V₂ * w₂ V₂ ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m48 hT_cont hmp
            (continuous_mul_fn_m48 hF_cont hw₂_cont)
  have hden :
      (∫ V₁, w₁ V₁ ∂(configHaar N L₁)) = ∫ V₂, w₂ V₂ ∂(configHaar N L₂) := by
    calc (∫ V₁, w₁ V₁ ∂(configHaar N L₁))
        = ∫ V₁, w₂ (T V₁) ∂(configHaar N L₁) := by simp_rw [hw]
      _ = ∫ V₂, w₂ V₂ ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m48 hT_cont hmp hw₂_cont
  rw [hnum, hden]

private theorem weightedExpectation_neg_m48 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (F : GaugeConfig N L → ℝ) :
    weightedExpectation w (fun V => -F V) = -weightedExpectation w F := by
  unfold weightedExpectation
  have hpt : (fun V => -F V * w V) = fun V => -(F V * w V) := by funext V; ring
  rw [hpt, integral_neg, neg_div]

private theorem coarse_chargeConj_superselection_m48 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w)
    (hw_C : ∀ V : GaugeConfig N M, w (chargeConjConfig V) = w V) :
    (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
      (∀ V, G (chargeConjConfig V) = -G V) →
      weightedExpectation w G = 0) ∧
    (∀ {F G : GaugeConfig N M → ℝ}, Continuous F → Continuous G →
      (∀ V, F (chargeConjConfig V) = F V) →
      (∀ V, G (chargeConjConfig V) = -G V) →
      ∀ τ : ℕ,
        weightedCovariance w F (fun V => G (timeShiftConfig ((τ : ZMod (M 0))) V)) = 0) := by
  have hmp := measurePreserving_chargeConj_raw_m48 N M
  have hmean0 : ∀ {G : GaugeConfig N M → ℝ}, Continuous G →
      (∀ V, G (chargeConjConfig V) = -G V) → weightedExpectation w G = 0 := by
    intro G hG_cont hG
    have h1 : weightedExpectation w (fun V => G (chargeConjConfig V)) = weightedExpectation w G :=
      weightedExpectation_sym_m48 continuous_chargeConjConfig_m48 hmp hw_cont hw_C hG_cont
    have h2 : (fun V => G (chargeConjConfig V)) = fun V => -G V := funext hG
    rw [h2, weightedExpectation_neg_m48] at h1
    linarith
  refine ⟨fun hGc hG => hmean0 hGc hG, fun {F G} hFc hGc hF hG τ => ?_⟩
  let Gτ : GaugeConfig N M → ℝ := fun V => G (timeShiftConfig ((τ : ZMod (M 0))) V)
  have hGτ_cont : Continuous Gτ := hGc.comp (continuous_timeShiftConfig _)
  have hGτ_odd : ∀ V, Gτ (chargeConjConfig V) = -Gτ V := by
    intro V
    dsimp only [Gτ]
    rw [timeShiftConfig_chargeConjConfig, hG]
  have hGτ_mean : weightedExpectation w Gτ = 0 := hmean0 hGτ_cont hGτ_odd
  unfold weightedCovariance
  refine hmean0
    (continuous_mul_fn_m48 (continuous_sub_fn_m48 hFc continuous_const)
      (continuous_sub_fn_m48 hGτ_cont continuous_const))
    fun V => ?_
  change (F (chargeConjConfig V) - weightedExpectation w F) *
      (Gτ (chargeConjConfig V) - weightedExpectation w Gτ) =
    -((F V - weightedExpectation w F) * (Gτ V - weightedExpectation w Gτ))
  rw [hF V, hGτ_odd V, hGτ_mean]
  ring

/-- **Flagship Theorem 1 (All-Scale 96-Element `O_h × ℤ_2^{(C)}` (`A_1^{++}`) & 24-Element 4D
Hypercubic `S_4` Multi-Scale RG Equivariance, `A_1^{++}` Quantum-Number Preservation Along
Conditional RG Projections, and `C = +1` vs. `C = -1` Coarse Superselection)**:
1. **Pointwise All-Scale (`∀ k : ℕ`) Equivariance of `pureRGDecimate k`, `prolongRGScale k`, and
   `spIsoPureRGDecimate k`**:
   - `pureRGDecimate k (chargeConjConfig U) = chargeConjConfig (pureRGDecimate k U)` and
     `prolongRGScale k (chargeConjConfig V) = chargeConjConfig (prolongRGScale k V)`;
   - `pureRGDecimate k (spatialReflectConfig i U) = spatialReflectConfig i (pureRGDecimate k U)`
     across all three spatial axes `i : Fin 3`;
   - `pureRGDecimate k` intertwines all `4! = 24` 4D hypercubic axis permutations
     `pullPermute N _ σ` (`σ : Equiv.Perm (Fin 4)`);
   - `spIsoPureRGDecimate k` intertwines all `96` elements `gc : OctahedralChargeGroup96`
     (`O_h × ℤ_2^{(C)}`) on `spIsoTorus (2^k * L₀) (2^k * L_s) → spIsoTorus L₀ L_s`.
2. **All-Scale (`∀ k : ℕ`) Symmetry Invariance of `wk = iteratedPushWeight k (boltzmannWeight β)`,
   Equivariance of `iteratedCondExpectation k`, and Coarse `C = +1` vs. `C = -1` Superselection**:
   - `wk (chargeConjConfig V) = wk V` and `wk (spatialReflectConfig i V) = wk V` (`∀ i : Fin 3`);
   - `iteratedCondExpectation k w₀ (F ∘ chargeConjConfig) V = iteratedCondExpectation k w₀ F (chargeConjConfig V)`
     and `iteratedCondExpectation k w₀ (F ∘ spatialReflectConfig i) V = iteratedCondExpectation k w₀ F (spatialReflectConfig i V)`;
   - Every continuous `C`-odd coarse observable `G` (`G ∘ chargeConjConfig = -G`) has
     `<G>_{w_k} = 0` and `weightedCovariance wk F (G ∘ timeShiftConfig τ) = 0` against every
     continuous `C`-even coarse observable `F` (`F ∘ chargeConjConfig = F`) across all `k, τ : ℕ`;
   - Across all `24` 4D hypercubic axis permutations `σ : Equiv.Perm (Fin 4)`, `iteratedPushWeight k`
     commutes with `pullPermute N M σ`.
3. **Exact `A_1^{++}` (`0^{++}`) 96-Element Quantum-Number Preservation Along `k`-Step RG
   Projections on `spIsoTorus L₀ L_s`**:
   For `wk := iteratedPushWeight k (boltzmannWeight β)` on `M := spIsoTorus L₀ L_s` and every fine
   `A_1^{++}` observable `F : GaugeConfig N (spIsoTorus (2^k * L₀) (2^k * L_s)) → ℝ` satisfying
   `∀ gc : OctahedralChargeGroup96, F ∘ octahedralChargeActConfig gc = F` (in particular,
   `zeroSliceOctahedralScalarPlaquette 0`), `wk (octahedralChargeActConfig gc V) = wk V` and the
   exact `k`-step conditional RG expectation
   `Ek := iteratedCondExpectation k (boltzmannWeight β) (F ∘ reindexGaugeConfig (fun α => (spIsoTorus_eq_rgScaleLattice k L₀ L_s α).symm))`
   satisfies `Ek (octahedralChargeActConfig gc V) = Ek V` for all `96` elements
   `gc : OctahedralChargeGroup96` and every `V : GaugeConfig N (spIsoTorus L₀ L_s)`. -/
theorem multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry {N : ℕ} :
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ U : GaugeConfig N (rgScaleLattice k M),
        pureRGDecimate k (chargeConjConfig U) = chargeConjConfig (pureRGDecimate k U)) ∧
      (∀ V : GaugeConfig N M,
        prolongRGScale k (chargeConjConfig V) = chargeConjConfig (prolongRGScale k V)) ∧
      (∀ (i : Fin 3) (U : GaugeConfig N (rgScaleLattice k M)),
        pureRGDecimate k (spatialReflectConfig i U) =
          spatialReflectConfig i (pureRGDecimate k U)) ∧
      (∀ (σ : Equiv.Perm (Fin 4))
        (U' : GaugeConfig N (rgScaleLattice k (permuteDim σ M))),
        pureRGDecimate k
            (pullPermute N (rgScaleLattice k M) σ
              (reindexGaugeConfig
                (fun α => (permuteDim_rgScaleLattice k M σ α).symm) U')) =
          pullPermute N M σ (pureRGDecimate k U'))) ∧
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ),
      let Lk := rgScaleLattice k M
      let w0 := boltzmannWeight (N := N) (L := Lk) β
      let wk := iteratedPushWeight k w0
      (∀ V : GaugeConfig N M, wk (chargeConjConfig V) = wk V) ∧
      (∀ (i : Fin 3) (V : GaugeConfig N M), wk (spatialReflectConfig i V) = wk V) ∧
      (∀ {F : GaugeConfig N Lk → ℝ},
        Continuous F →
        (∀ (Γ : Site4D Lk → SUN N) U, F (gaugeTransform Γ U) = F U) →
        (∀ V : GaugeConfig N M,
          iteratedCondExpectation k w0 (F ∘ chargeConjConfig) V =
            iteratedCondExpectation k w0 F (chargeConjConfig V)) ∧
        (∀ (i : Fin 3) (V : GaugeConfig N M),
          iteratedCondExpectation k w0 (F ∘ spatialReflectConfig i) V =
            iteratedCondExpectation k w0 F (spatialReflectConfig i V))) ∧
      (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
        (∀ V, G (chargeConjConfig V) = -G V) →
        weightedExpectation wk G = 0 ∧
        ∀ {F : GaugeConfig N M → ℝ}, Continuous F →
          (∀ V, F (chargeConjConfig V) = F V) →
          ∀ τ : ℕ,
            weightedCovariance wk F (fun V => G (timeShiftConfig ((τ : ZMod (M 0))) V)) = 0) ∧
      (∀ (σ : Equiv.Perm (Fin 4)),
        let M' := permuteDim σ M
        let Lk' := rgScaleLattice k M'
        let w0' := boltzmannWeight (N := N) (L := Lk') β
        let wk' := iteratedPushWeight k w0'
        ∀ V' : GaugeConfig N M', wk (pullPermute N M σ V') = wk' V')) ∧
    (∀ (k : ℕ) {L₀ L_s : ℕ} [NeZero L₀] [NeZero L_s] (β : ℝ),
      let M := spIsoTorus L₀ L_s
      let Lsp := spIsoTorus (2 ^ k * L₀) (2 ^ k * L_s)
      let Lk := rgScaleLattice k M
      let hsp := spIsoTorus_eq_rgScaleLattice k L₀ L_s
      let w0 := boltzmannWeight (N := N) (L := Lk) β
      let wk := iteratedPushWeight k w0
      (∀ (gc : OctahedralChargeGroup96) (U : GaugeConfig N Lsp),
        spIsoPureRGDecimate k (octahedralChargeActConfig gc U) =
          octahedralChargeActConfig gc (spIsoPureRGDecimate k U)) ∧
      (∀ (gc : OctahedralChargeGroup96) (V : GaugeConfig N M),
        wk (octahedralChargeActConfig gc V) = wk V) ∧
      (∀ {F : GaugeConfig N Lsp → ℝ},
        Continuous F →
        (∀ (Γ : Site4D Lsp → SUN N) U, F (gaugeTransform Γ U) = F U) →
        (∀ (gc : OctahedralChargeGroup96) (U : GaugeConfig N Lsp),
          F (octahedralChargeActConfig gc U) = F U) →
        let F_rg : GaugeConfig N Lk → ℝ :=
          F ∘ reindexGaugeConfig (fun α => (hsp α).symm)
        let Ek := iteratedCondExpectation k w0 F_rg
        ∀ (gc : OctahedralChargeGroup96) (V : GaugeConfig N M),
          Ek (octahedralChargeActConfig gc V) = Ek V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k M _
    exact ⟨pureRGDecimate_chargeConjConfig_m48 k,
      prolongRGScale_chargeConjConfig_m48 k,
      fun i => pureRGDecimate_spatialReflectConfig_m48 k i,
      fun σ => pureRGDecimate_pullPermute_m48 k σ⟩
  · intro k M _ β Lk w0 wk
    have : ∀ α, NeZero (Lk α) := rgScaleLattice_neZero_m48 k
    have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
    have hw0_pos : ∀ U, 0 < w0 U := boltzmannWeight_pos β
    have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U, w0 (gaugeTransform Γ U) = w0 U := by
      intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hwk_cont : Continuous wk :=
      ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).1
    have hC := iteratedPushWeight_and_condExpectation_equivariant_m48 k
      (Tf := chargeConjConfig) (Tc := chargeConjConfig) (Tc_inv := chargeConjConfig)
      continuous_chargeConjConfig_m48 (measurePreserving_chargeConj_raw_m48 N Lk)
      continuous_chargeConjConfig_m48 continuous_chargeConjConfig_m48
      (measurePreserving_chargeConj_raw_m48 N M) chargeConjConfig_involutive
      (pureRGDecimate_chargeConjConfig_m48 k)
      hw0_cont hw0_pos hw0_g hw0_cont hw0_pos hw0_g
      (fun U => by dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_chargeConjConfig])
    have hR : ∀ i : Fin 3,
        (∀ V : GaugeConfig N M, wk (spatialReflectConfig i V) = wk V) ∧
        (∀ {F : GaugeConfig N Lk → ℝ},
          Continuous F →
          (∀ (Γ : Site4D Lk → SUN N) U, F (gaugeTransform Γ U) = F U) →
          ∀ V : GaugeConfig N M,
            iteratedCondExpectation k w0 (F ∘ spatialReflectConfig i) V =
              iteratedCondExpectation k w0 F (spatialReflectConfig i V)) := by
      intro i
      have hi := iteratedPushWeight_and_condExpectation_equivariant_m48 k
        (Tf := spatialReflectConfig i) (Tc := spatialReflectConfig i)
        (Tc_inv := spatialReflectConfig i)
        (continuous_spatialReflectConfig_m48 i) (measurePreserving_spatialReflect_raw_m48 N Lk i)
        (continuous_spatialReflectConfig_m48 i) (continuous_spatialReflectConfig_m48 i)
        (measurePreserving_spatialReflect_raw_m48 N M i) (spatialReflectConfig_involutive i)
        (pureRGDecimate_spatialReflectConfig_m48 k i)
        hw0_cont hw0_pos hw0_g hw0_cont hw0_pos hw0_g
        (fun U => by dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_spatialReflectConfig])
      exact ⟨hi.1, fun hF hFg => hi.2 hF hFg (fun Γ U => by
        rw [gaugeTransform_spatialReflectConfig_m48]; exact hFg _ _)⟩
    have hsup := coarse_chargeConj_superselection_m48 (w := wk) hwk_cont hC.1
    refine ⟨hC.1, fun i => (hR i).1, fun {F} hF hFg => ⟨?_, fun i => (hR i).2 hF hFg⟩,
      fun {G} hGc hG => ⟨hsup.1 hGc hG, fun {F} hFc hF τ => hsup.2 hFc hGc hF hG τ⟩,
      fun σ => ?_⟩
    · exact hC.2 hF hFg (fun Γ U => by
        rw [gaugeTransform_chargeConjConfig_m48]; exact hFg _ _)
    · intro M' Lk' w0' wk'
      have : ∀ α, NeZero (M' α) := fun α => inferInstanceAs (NeZero (M (σ.symm α)))
      have : ∀ α, NeZero (Lk' α) := rgScaleLattice_neZero_m48 k
      let Tf : GaugeConfig N Lk' → GaugeConfig N Lk :=
        (pullPermute N Lk σ) ∘
          reindexGaugeConfig (fun α => (permuteDim_rgScaleLattice k M σ α).symm)
      have hTf_cont : Continuous Tf :=
        (continuous_pullPermute N Lk σ).comp (continuous_reindexGaugeConfig_m48 _)
      have hTf_mp : MeasurePreserving Tf (configHaar N Lk') (configHaar N Lk) :=
        (measurePreserving_pullPermute N Lk σ).comp (measurePreserving_reindexGaugeConfig_m48 _)
      have hTc_cont : Continuous (pullPermute N M σ) := continuous_pullPermute N M σ
      let Tc_inv : GaugeConfig N M → GaugeConfig N M' :=
        fun V e' => V ((permuteLinkEquiv σ M).symm e')
      have hTc_inv_cont : Continuous Tc_inv :=
        continuous_pi fun e' => continuous_apply ((permuteLinkEquiv σ M).symm e')
      have hTc_left : ∀ V' : GaugeConfig N M', Tc_inv (pullPermute N M σ V') = V' := by
        intro V'; funext ⟨x', μ'⟩
        dsimp only [Tc_inv]
        have hlink : (permuteLinkEquiv σ M).symm (x', μ') =
            ((permuteSiteEquiv σ M).symm x', σ.symm μ') := rfl
        rw [hlink, pullPermute_apply, (permuteSiteEquiv σ M).apply_symm_apply, σ.apply_symm_apply]
      have hw0'_cont : Continuous w0' := continuous_boltzmannWeight β
      have hw0'_pos : ∀ U, 0 < w0' U := boltzmannWeight_pos β
      have hw0'_g : ∀ (Γ : Site4D Lk' → SUN N) U, w0' (gaugeTransform Γ U) = w0' U := by
        intro Γ U; dsimp only [w0']; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
      have hP := iteratedPushWeight_and_condExpectation_equivariant_m48 k
        (M₁ := M') (M₂ := M)
        (Tf := Tf) (Tc := pullPermute N M σ) (Tc_inv := Tc_inv)
        hTf_cont hTf_mp hTc_cont hTc_inv_cont (measurePreserving_pullPermute N M σ)
        hTc_left (pureRGDecimate_pullPermute_m48 k σ)
        hw0'_cont hw0'_pos hw0'_g hw0_cont hw0_pos hw0_g
        (fun U' => by
          dsimp only [w0, w0', Tf, Function.comp_apply]
          unfold boltzmannWeight
          rw [wilsonAction_pullPermute, wilsonAction_reindexGaugeConfig_m48])
      exact hP.1
  · intro k L₀ L_s _ _ β M Lsp Lk hsp w0 wk
    have : NeZero (2 ^ k * L₀) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L₀)⟩
    have : NeZero (2 ^ k * L_s) := ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne L_s)⟩
    have : ∀ α, NeZero (Lk α) := rgScaleLattice_neZero_m48 k
    have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
    have hw0_pos : ∀ U, 0 < w0 U := boltzmannWeight_pos β
    have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U, w0 (gaugeTransform Γ U) = w0 U := by
      intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hsp_eq : ∀ gc : OctahedralChargeGroup96,
        let Tf : GaugeConfig N Lk → GaugeConfig N Lk :=
          reindexGaugeConfig hsp ∘ octahedralChargeActConfig gc ∘
            reindexGaugeConfig (fun α => (hsp α).symm)
        (∀ V : GaugeConfig N M, wk (octahedralChargeActConfig gc V) = wk V) ∧
        (∀ {F₂ : GaugeConfig N Lk → ℝ},
          Continuous F₂ →
          (∀ (Γ : Site4D Lk → SUN N) U, F₂ (gaugeTransform Γ U) = F₂ U) →
          (∀ (Γ₁ : Site4D Lk → SUN N) U₁, F₂ (Tf (gaugeTransform Γ₁ U₁)) = F₂ (Tf U₁)) →
          ∀ V : GaugeConfig N M,
            iteratedCondExpectation k w0 (F₂ ∘ Tf) V =
              iteratedCondExpectation k w0 F₂ (octahedralChargeActConfig gc V)) := by
      intro gc Tf
      have hTf_cont : Continuous Tf :=
        (continuous_reindexGaugeConfig_m48 hsp).comp
          ((continuous_octahedralChargeActConfig_m48 gc).comp
            (continuous_reindexGaugeConfig_m48 _))
      have hTf_mp : MeasurePreserving Tf (configHaar N Lk) (configHaar N Lk) :=
        (measurePreserving_reindexGaugeConfig_m48 hsp).comp
          ((measurePreserving_octahedralChargeActConfig_m48 N (2 ^ k * L₀) (2 ^ k * L_s) gc).comp
            (measurePreserving_reindexGaugeConfig_m48 _))
      have hTc_left : ∀ V : GaugeConfig N M,
          octahedralChargeActConfig gc⁻¹ (octahedralChargeActConfig gc V) = V := by
        intro V
        rw [← octahedralChargeActConfig_mul, mul_inv_cancel, octahedralChargeActConfig_one]
      have hinter : ∀ U : GaugeConfig N Lk,
          pureRGDecimate k (Tf U) = octahedralChargeActConfig gc (pureRGDecimate k U) := by
        intro U
        dsimp only [Tf, Function.comp_apply]
        change spIsoPureRGDecimate k
            (octahedralChargeActConfig gc (reindexGaugeConfig (fun α => (hsp α).symm) U)) = _
        rw [spIsoPureRGDecimate_octahedralChargeActConfig_m48]
        unfold spIsoPureRGDecimate
        rw [reindexGaugeConfig_left_inv_m48 (fun α => (hsp α).symm) U]
      exact iteratedPushWeight_and_condExpectation_equivariant_m48 k
        (Tf := Tf) (Tc := octahedralChargeActConfig gc) (Tc_inv := octahedralChargeActConfig gc⁻¹)
        hTf_cont hTf_mp
        (continuous_octahedralChargeActConfig_m48 gc)
        (continuous_octahedralChargeActConfig_m48 gc⁻¹)
        (measurePreserving_octahedralChargeActConfig_m48 N L₀ L_s gc)
        hTc_left hinter
        hw0_cont hw0_pos hw0_g hw0_cont hw0_pos hw0_g
        (fun U => by
          dsimp only [w0, Tf, Function.comp_apply]
          unfold boltzmannWeight
          rw [wilsonAction_reindexGaugeConfig_m48, wilsonAction_octahedralChargeActConfig_m48,
            wilsonAction_reindexGaugeConfig_m48])
    refine ⟨fun gc => spIsoPureRGDecimate_octahedralChargeActConfig_m48 k gc,
      fun gc => (hsp_eq gc).1, ?_⟩
    intro F hF hFg hF_oct F_rg Ek gc V
    have hFrg_cont : Continuous F_rg := hF.comp (continuous_reindexGaugeConfig_m48 _)
    have hFrg_g : ∀ (Γ : Site4D Lk → SUN N) U, F_rg (gaugeTransform Γ U) = F_rg U := by
      intro Γ U
      dsimp only [F_rg, Function.comp_apply]
      have hgt2 : reindexGaugeConfig (fun α => (hsp α).symm) (gaugeTransform Γ U) =
          gaugeTransform (fun x => Γ (reindexSite hsp x))
            (reindexGaugeConfig (fun α => (hsp α).symm) U) := by
        funext ⟨x, μ⟩
        unfold reindexGaugeConfig gaugeTransform
        dsimp only
        rw [reindexSite_shiftSite_m48 hsp x μ]
      rw [hgt2, hFg]
    let Tf : GaugeConfig N Lk → GaugeConfig N Lk :=
      reindexGaugeConfig hsp ∘ octahedralChargeActConfig gc ∘
        reindexGaugeConfig (fun α => (hsp α).symm)
    have hFTf : F_rg ∘ Tf = F_rg := by
      funext U
      dsimp only [F_rg, Tf, Function.comp_apply]
      rw [reindexGaugeConfig_left_inv_m48 hsp, hF_oct gc]
    have hTf_g : ∀ (Γ₁ : Site4D Lk → SUN N) U₁,
        F_rg (Tf (gaugeTransform Γ₁ U₁)) = F_rg (Tf U₁) := by
      intro Γ₁ U₁
      change (F_rg ∘ Tf) (gaugeTransform Γ₁ U₁) = (F_rg ∘ Tf) U₁
      rw [hFTf, hFrg_g]
    have heq := (hsp_eq gc).2 hFrg_cont hFrg_g hTf_g V
    rw [hFTf] at heq
    exact heq.symm

/-! ## Section 2: 4D-Volume-Uniform `Ω_N(2^k / β²)` Coarse Effective-RG `S_3`-Cubic & `A_1^{++}`
`O_h`-Octahedral Glueball Coercivity, Multi-Loop Localized Bochner–Fourier Transfer, All-Time
Polynomial Survival, and Macroscopic-Lag (`2^k · τ`) Fine Step-Ratio Bounds -/

/-- Explicit `(M, β)`-independent `2^k`-perimeter variance prefactor
`2^k * (N^2 - 1) / (5184 * N^2)` for the `k`-scale coarse effective-RG `S_3`-cubic glueball
observable `zeroSliceCubicScalarPlaquette y` (`y 0 = 0`). -/
noncomputable def coarseCubicGlueballVarianceConst (N k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2))

/-- Explicit `(M, β)`-independent `2^k`-perimeter variance prefactor
`2^k * (N^2 - 1) / (20736 * N^2)` for the `k`-scale coarse effective-RG 96-element `A_1^{++}`
(`O_h × ℤ_2^{(C)}`) octahedral clover glueball observable `zeroSliceOctahedralScalarPlaquette y`
(`y 0 = 0`). -/
noncomputable def coarseOctahedralGlueballVarianceConst (N k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2))

/-- 4D chessboard spatial-box replication rate `c_box = 16 / (7 * (4 * 2^k + 3)^3)` for the
`[0, 2^k]^3` cubic spatial box (`b_sp = fun _ => 2^k + 1`). -/
noncomputable def coarseCubicBoxRate (k : ℕ) : ℝ :=
  (16 : ℝ) / (7 * (4 * ((2 : ℝ) ^ k) + 3) ^ 3)

/-- 4D chessboard spatial-box replication rate `c_box = 16 / (7 * (8 * 2^k + 3)^3)` for the
`[-2^k, 2^k]^3` octahedral clover spatial box (`b_sp = fun _ => 2 * 2^k + 1`). -/
noncomputable def coarseOctahedralBoxRate (k : ℕ) : ℝ :=
  (16 : ℝ) / (7 * (8 * ((2 : ℝ) ^ k) + 3) ^ 3)

/-- Explicit `(M, β)`-independent polynomial prefactor in the `Real.log β ≤ L`-free localized
multi-loop Bochner–Fourier inequality for `zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k`. -/
noncomputable def coarseCubicGlueballPolyConst (N k : ℕ) : ℝ :=
  Real.exp (24 * ((2 : ℝ) ^ k) + (6 / coarseCubicBoxRate k) * freeEnergyLieLowerOffset N) *
    (2 + 2 * ((2 * (N : ℝ)) ^ (12 * (2 ^ k)) / ((N : ℝ) ^ 2)))

/-- Explicit `(M, β)`-independent polynomial degree in `β` in the `Real.log β ≤ L`-free localized
multi-loop Bochner–Fourier inequality for `zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k`. -/
noncomputable def coarseCubicGlueballPolyDeg (N k : ℕ) : ℕ :=
  12 * (2 ^ k) * N ^ 2 + Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / coarseCubicBoxRate k)

/-- Explicit `(M, β)`-independent polynomial prefactor in the `Real.log β ≤ L`-free localized
multi-loop Bochner–Fourier inequality for `zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k`. -/
noncomputable def coarseOctahedralGlueballPolyConst (N k : ℕ) : ℝ :=
  Real.exp (96 * ((2 : ℝ) ^ k) + (6 / coarseOctahedralBoxRate k) * freeEnergyLieLowerOffset N) *
    (2 + 2 * ((2 * (N : ℝ)) ^ (12 * (2 ^ k)) / ((N : ℝ) ^ 2)))

/-- Explicit `(M, β)`-independent polynomial degree in `β` in the `Real.log β ≤ L`-free localized
multi-loop Bochner–Fourier inequality for `zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k`. -/
noncomputable def coarseOctahedralGlueballPolyDeg (N k : ℕ) : ℕ :=
  48 * (2 ^ k) * N ^ 2 + Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / coarseOctahedralBoxRate k)

private theorem coarseCubicGlueballVarianceConst_pos_m48 {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < coarseCubicGlueballVarianceConst N k := by
  unfold coarseCubicGlueballVarianceConst
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  exact mul_pos (by positivity) (div_pos hN21 (by positivity))

private theorem coarseOctahedralGlueballVarianceConst_pos_m48 {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < coarseOctahedralGlueballVarianceConst N k := by
  unfold coarseOctahedralGlueballVarianceConst
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  exact mul_pos (by positivity) (div_pos hN21 (by positivity))

private theorem coarseCubicGlueballPolyConst_pos_m48 {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < coarseCubicGlueballPolyConst N k := by
  unfold coarseCubicGlueballPolyConst
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (Real.exp_pos _) (by positivity)

private theorem coarseOctahedralGlueballPolyConst_pos_m48 {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < coarseOctahedralGlueballPolyConst N k := by
  unfold coarseOctahedralGlueballPolyConst
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (Real.exp_pos _) (by positivity)

private theorem rgScaleLattice_eq_pow_mul_m48 (k : ℕ) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)]
    (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α := by
  rw [(multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := 1) k (M := M)).1.1 α]
  rfl

private theorem embedEvenSite_val_m48 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedEvenSite z α).val = 2 * (z α).val := by
  have hz : (z α).val < M α := (z α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem embedRGScaleSite_val_m48 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (α : Fin 4) :
    (embedRGScaleSite k z α).val = 2 ^ k * (z α).val := by
  induction k with
  | zero =>
      dsimp only [rgScaleLattice, embedRGScaleSite]
      simp
  | succ k ih =>
      exact (embedEvenSite_val_m48 (embedRGScaleSite k z) α).trans
        (by rw [ih, pow_succ']; ring)

private theorem embedRGScaleSite_zero_coord_m48
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {y : Site4D M} (hy0 : y 0 = 0) :
    embedRGScaleSite k y 0 = 0 := by
  apply ZMod.val_injective
  rw [embedRGScaleSite_val_m48, hy0, ZMod.val_zero, mul_zero, ZMod.val_zero]

private theorem shiftSiteN_coord_self_m48 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    shiftSiteN z μ m μ = z μ + (m : ZMod (L μ)) := by
  induction m with
  | zero => simp [shiftSiteN]
  | succ m ih =>
      change shiftSite (shiftSiteN z μ m) μ μ = z μ + ((m + 1 : ℕ) : ZMod (L μ))
      simp only [shiftSite, Function.update_self, ih, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem shiftSiteN_coord_other_m48 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ ν : Fin 4) (h : ν ≠ μ) (m : ℕ) :
    shiftSiteN z μ m ν = z ν := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change shiftSite (shiftSiteN z μ m) μ ν = z ν
      simp [shiftSite, Function.update_of_ne h, ih]

private theorem shiftSiteN_embedRGScaleSite_2pow_m48
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D M) (μ : Fin 4) :
    shiftSiteN (embedRGScaleSite k x) μ (2 ^ k) =
      embedRGScaleSite k (shiftSite x μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    rw [shiftSiteN_coord_self_m48]
    have hLμ : rgScaleLattice k M α = 2 ^ k * M α := rgScaleLattice_eq_pow_mul_m48 k M α
    have hx_lt : (x α).val < M α := (x α).val_lt
    have hbase :
        embedRGScaleSite k x α =
          ((2 ^ k * (x α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m48 k x α, ZMod.natCast_zmod_val]
    have hrhs :
        embedRGScaleSite k (shiftSite x α) α =
          ((2 ^ k * (shiftSite x α α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
      rw [← embedRGScaleSite_val_m48 k (shiftSite x α) α, ZMod.natCast_zmod_val]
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
  · rw [shiftSiteN_coord_other_m48 _ μ α hα]
    apply ZMod.val_injective
    rw [embedRGScaleSite_val_m48, embedRGScaleSite_val_m48]
    have hsh : shiftSite x μ α = x α := by simp [shiftSite, hα]
    rw [hsh]

/-! ### Signed Perimeter Edge Lists & Update-Independence of `planarRectWilsonLoopRe` -/

private def signedLinkEval_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (step : Link4D L × Bool) : SUN N :=
  if step.2 then (U step.1)⁻¹ else U step.1

private def signedLinkProd_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : List (Link4D L × Bool) → SUN N
  | [] => 1
  | step :: rest => signedLinkEval_m48 U step * signedLinkProd_m48 U rest

private theorem signedLinkProd_append_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l₁ l₂ : List (Link4D L × Bool)) :
    signedLinkProd_m48 U (l₁ ++ l₂) = signedLinkProd_m48 U l₁ * signedLinkProd_m48 U l₂ := by
  induction l₁ with
  | nil => simp [signedLinkProd_m48]
  | cons s rest ih => simp only [List.cons_append, signedLinkProd_m48, ih, mul_assoc]

private def reverseInvList_m48 {L : Fin 4 → ℕ} :
    List (Link4D L × Bool) → List (Link4D L × Bool)
  | [] => []
  | (e, b) :: rest => reverseInvList_m48 rest ++ [(e, !b)]

private theorem signedLinkProd_reverseInvList_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l : List (Link4D L × Bool)) :
    signedLinkProd_m48 U (reverseInvList_m48 l) = (signedLinkProd_m48 U l)⁻¹ := by
  induction l with
  | nil => simp [reverseInvList_m48, signedLinkProd_m48]
  | cons s rest ih =>
      rcases s with ⟨e, b⟩
      simp only [reverseInvList_m48, signedLinkProd_append_m48, ih, signedLinkProd_m48, mul_one,
        _root_.mul_inv_rev]
      congr 1
      cases b <;> simp [signedLinkEval_m48]

private theorem length_reverseInvList_m48 {L : Fin 4 → ℕ}
    (l : List (Link4D L × Bool)) :
    (reverseInvList_m48 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih => rcases s with ⟨e, b⟩; simp [reverseInvList_m48, ih]

private theorem map_fst_reverseInvList_m48 {L : Fin 4 → ℕ}
    (l : List (Link4D L × Bool)) :
    (reverseInvList_m48 l).map Prod.fst = (l.map Prod.fst).reverse := by
  induction l with
  | nil => rfl
  | cons s rest ih => rcases s with ⟨e, b⟩; simp [reverseInvList_m48, ih]

private def forwardEdgeList_m48 {L : Fin 4 → ℕ} (z : Site4D L) (μ : Fin 4) :
    ℕ → List (Link4D L × Bool)
  | 0 => []
  | m + 1 => forwardEdgeList_m48 z μ m ++ [((shiftSiteN z μ m, μ), false)]

private theorem signedLinkProd_forwardEdgeList_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    signedLinkProd_m48 U (forwardEdgeList_m48 z μ m) = lineHolonomy z μ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [forwardEdgeList_m48, signedLinkProd_append_m48, ih, signedLinkProd_m48,
        signedLinkEval_m48, Bool.false_eq_true, ↓reduceIte, mul_one]
      rfl

private theorem length_forwardEdgeList_m48 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    (forwardEdgeList_m48 z μ m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [forwardEdgeList_m48, ih]

private theorem mem_map_fst_forwardEdgeList_m48 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) (e : Link4D L) :
    e ∈ (forwardEdgeList_m48 z μ m).map Prod.fst ↔
      ∃ i < m, e = (shiftSiteN z μ i, μ) := by
  induction m with
  | zero => simp [forwardEdgeList_m48]
  | succ m ih =>
      simp only [forwardEdgeList_m48, List.map_append, List.mem_append, ih, List.map_cons,
        List.map_nil, List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨m, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, rfl⟩
        · exact Or.inr rfl

private theorem zmod_natCast_inj_of_lt_m48 {K : ℕ} [NeZero K]
    {a b : ℕ} (ha : a < K) (hb : b < K)
    (heq : (a : ZMod K) = (b : ZMod K)) : a = b := by
  have hva := ZMod.val_natCast_of_lt ha
  have hvb := ZMod.val_natCast_of_lt hb
  rw [← hva, ← hvb, heq]

private theorem nodup_map_fst_forwardEdgeList_m48 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) (μ : Fin 4) {m : ℕ} (hm : m ≤ L μ) :
    ((forwardEdgeList_m48 z μ m).map Prod.fst).Nodup := by
  induction m with
  | zero => simp [forwardEdgeList_m48]
  | succ m ih =>
      simp only [forwardEdgeList_m48, List.map_append, List.map_cons, List.map_nil,
        List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, true_and]
      refine ⟨ih (by omega), ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [mem_map_fst_forwardEdgeList_m48] at hx
      rcases hx with ⟨i, hi, rfl⟩
      intro heq
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [shiftSiteN_coord_self_m48, add_right_inj] at hcoord
      have him : i = m := zmod_natCast_inj_of_lt_m48 (by omega) (by omega) hcoord
      omega

private def rectBoundaryList_m48 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) : List (Link4D L × Bool) :=
  (forwardEdgeList_m48 x₀ μ R ++ forwardEdgeList_m48 (shiftSiteN x₀ μ R) ν T) ++
    (reverseInvList_m48 (forwardEdgeList_m48 (shiftSiteN x₀ ν T) μ R) ++
      reverseInvList_m48 (forwardEdgeList_m48 x₀ ν T))

private theorem signedLinkProd_rectBoundaryList_m48 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    signedLinkProd_m48 U (rectBoundaryList_m48 x₀ μ ν R T) =
      planarRectLoopHolonomy x₀ μ ν R T U := by
  unfold rectBoundaryList_m48 planarRectLoopHolonomy
  simp only [signedLinkProd_append_m48, signedLinkProd_forwardEdgeList_m48,
    signedLinkProd_reverseInvList_m48, mul_assoc]

private theorem length_rectBoundaryList_m48 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    (rectBoundaryList_m48 x₀ μ ν R T).length = 2 * (R + T) := by
  unfold rectBoundaryList_m48
  simp only [List.length_append, length_reverseInvList_m48, length_forwardEdgeList_m48]
  omega

private theorem nodup_map_fst_rectBoundaryList_m48 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (_hR1 : 1 ≤ R) (hRL : R < L μ) (_hT1 : 1 ≤ T) (hTL : T < L ν) :
    ((rectBoundaryList_m48 x₀ μ ν R T).map Prod.fst).Nodup := by
  unfold rectBoundaryList_m48
  simp only [List.map_append, map_fst_reverseInvList_m48]
  have hnbot := nodup_map_fst_forwardEdgeList_m48 x₀ μ (le_of_lt hRL)
  have hnright := nodup_map_fst_forwardEdgeList_m48 (shiftSiteN x₀ μ R) ν (le_of_lt hTL)
  have hntop : (((forwardEdgeList_m48 (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m48 (shiftSiteN x₀ ν T) μ (le_of_lt hRL))
  have hnleft : (((forwardEdgeList_m48 x₀ ν T).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m48 x₀ ν (le_of_lt hTL))
  have h12 : ((forwardEdgeList_m48 x₀ μ R).map Prod.fst ++
      (forwardEdgeList_m48 (shiftSiteN x₀ μ R) ν T).map Prod.fst).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnbot, hnright, fun e₁ h1 e₂ h2 heq => ?_⟩
    rcases (mem_map_fst_forwardEdgeList_m48 _ _ _ _).mp h1 with ⟨_, _, rfl⟩
    rcases (mem_map_fst_forwardEdgeList_m48 _ _ _ _).mp h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  have h34 : ((((forwardEdgeList_m48 (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse) ++
      (((forwardEdgeList_m48 x₀ ν T).map Prod.fst).reverse)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hntop, hnleft, fun e₁ h1 e₂ h2 heq => ?_⟩
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  rw [List.nodup_append]
  refine ⟨h12, h34, fun e₁ h12m e₂ h34m heq => ?_⟩
  rw [List.mem_append] at h12m h34m
  rcases h12m with hbot | hright <;> rcases h34m with htop | hleft
  · rw [mem_map_fst_forwardEdgeList_m48] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at htop
    rcases hbot with ⟨i₁, _, rfl⟩
    rcases htop with ⟨i₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
    simp only [shiftSiteN_coord_other_m48 _ μ ν hμν.symm, shiftSiteN_coord_self_m48] at hcoord
    have hT0 : ((0 : ℕ) : ZMod (L ν)) = (T : ZMod (L ν)) := by
      have := congrArg (fun z => z - x₀ ν) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m48 (K := L ν) (by omega) hTL hT0
    omega
  · rw [mem_map_fst_forwardEdgeList_m48] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hleft
    rcases hbot with ⟨_, _, rfl⟩
    rcases hleft with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  · rw [mem_map_fst_forwardEdgeList_m48] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at htop
    rcases hright with ⟨_, _, rfl⟩
    rcases htop with ⟨_, _, rfl⟩
    exact hμν.symm (congrArg Prod.snd heq)
  · rw [mem_map_fst_forwardEdgeList_m48] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hleft
    rcases hright with ⟨j₁, _, rfl⟩
    rcases hleft with ⟨j₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
    simp only [shiftSiteN_coord_other_m48 _ ν μ hμν, shiftSiteN_coord_self_m48] at hcoord
    have hR0 : (R : ZMod (L μ)) = ((0 : ℕ) : ZMod (L μ)) := by
      have := congrArg (fun z => z - x₀ μ) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m48 (K := L μ) hRL (by omega) hR0
    omega

private theorem planarRectWilsonLoopRe_update_of_notMem_m48 {N : ℕ} {L : Fin 4 → ℕ}
    [DecidableEq (Link4D L)]
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) {e₀ : Link4D L}
    (hnot : e₀ ∉ (rectBoundaryList_m48 x₀ μ ν R T).map Prod.fst)
    (U : GaugeConfig N L) (V : SUN N) :
    planarRectWilsonLoopRe x₀ μ ν R T (Function.update U e₀ V) =
      planarRectWilsonLoopRe x₀ μ ν R T U := by
  unfold planarRectWilsonLoopRe
  rw [← signedLinkProd_rectBoundaryList_m48 (Function.update U e₀ V) x₀ μ ν R T,
    ← signedLinkProd_rectBoundaryList_m48 U x₀ μ ν R T]
  have hprod :
      ∀ l : List (Link4D L × Bool),
        e₀ ∉ l.map Prod.fst →
        signedLinkProd_m48 (Function.update U e₀ V) l = signedLinkProd_m48 U l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons s rest ih =>
        intro hnm
        rw [List.map_cons, List.mem_cons, not_or] at hnm
        have h1 : signedLinkEval_m48 (Function.update U e₀ V) s = signedLinkEval_m48 U s := by
          unfold signedLinkEval_m48
          rw [Function.update_of_ne (Ne.symm hnm.1)]
        simp only [signedLinkProd_m48, h1, ih hnm.2]
  rw [hprod _ hnot]

/-! ### Coarse Loop Decompositions & Collinear `2^k` Axis-`1` Dyson–Schwinger Casimir Coercivity -/

private theorem update_zero_of_zero_m48 {L : Fin 4 → ℕ} {y : Site4D L} (hy0 : y 0 = 0) :
    Function.update y 0 0 = y := by
  ext α
  by_cases hα : α = 0
  · subst hα; simp [hy0]
  · simp [hα]

private def cloverCoarseBaseSite_m48 {M : Fin 4 → ℕ} (y : Site4D M) (c : CloverIdx) : Site4D M :=
  unshiftSiteIf (unshiftSiteIf (Function.update y 0 0) c.1.1.1.succ c.2.1) c.1.1.2.succ c.2.2

private theorem cloverCoarseBaseSite_zero_m48 {M : Fin 4 → ℕ} (y : Site4D M) (c : CloverIdx) :
    cloverCoarseBaseSite_m48 y c 0 = 0 := by
  unfold cloverCoarseBaseSite_m48 unshiftSiteIf
  have h1 : c.1.1.1.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have h2 : c.1.1.2.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  cases c.2.2 <;> cases c.2.1 <;>
    simp [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

private theorem zeroSliceCubic_pureRGDecimate_eq_avg_m48
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y : Site4D M} (hy0 : y 0 = 0) (U : GaugeConfig N (rgScaleLattice k M)) :
    zeroSliceCubicScalarPlaquette y (pureRGDecimate k U) =
      (1 / 3 : ℝ) *
        ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          planarRectWilsonLoopRe (embedRGScaleSite k y) q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k) U := by
  have hm45 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).1 k
  unfold zeroSliceCubicScalarPlaquette
  have hdiv :
      (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy (pureRGDecimate k U)
            (zeroSliceSpatialPlanePlaquette y q)).1.trace.re) / (3 * (N : ℝ)) =
        (1 / 3 : ℝ) *
          ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy (pureRGDecimate k U)
              (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ) := by
    rw [← Finset.sum_div]; ring
  rw [hdiv]
  apply congrArg ((1 / 3 : ℝ) * ·)
  refine Finset.sum_congr rfl fun q _ => ?_
  have hr := hm45.2.2.1 (zeroSliceSpatialPlanePlaquette y q) U
  have hsite : (zeroSliceSpatialPlanePlaquette y q).1.1 = y := by
    unfold zeroSliceSpatialPlanePlaquette; dsimp only; exact update_zero_of_zero_m48 hy0
  have hd1 : (zeroSliceSpatialPlanePlaquette y q).1.2.1 = q.1.1.succ := rfl
  have hd2 : (zeroSliceSpatialPlanePlaquette y q).1.2.2 = q.1.2.succ := rfl
  rw [hsite, hd1, hd2] at hr
  exact hr

private theorem zeroSliceOctahedral_pureRGDecimate_eq_avg_m48
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (U : GaugeConfig N (rgScaleLattice k M)) :
    zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) =
      (1 / 12 : ℝ) *
        ∑ c : CloverIdx,
          planarRectWilsonLoopRe (embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
            c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k) U := by
  have hm45 := (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)).1 k
  unfold zeroSliceOctahedralScalarPlaquette
  have hdiv :
      (∑ c : CloverIdx,
          (plaquetteHolonomy (pureRGDecimate k U)
            (zeroSliceCloverPlaquette y c)).1.trace.re) / (12 * (N : ℝ)) =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            (plaquetteHolonomy (pureRGDecimate k U)
              (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ) := by
    rw [← Finset.sum_div]; ring
  rw [hdiv]
  apply congrArg ((1 / 12 : ℝ) * ·)
  refine Finset.sum_congr rfl fun c _ => ?_
  exact hm45.2.2.1 (zeroSliceCloverPlaquette y c) U

private def singleSiteBackbone1Link_m48 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (s : Fin (2 ^ k)) : Link4D (rgScaleLattice k M) :=
  (shiftSiteN (embedRGScaleSite k y) 1 s.1, 1)

private theorem singleSiteBackbone1Link_coords_m48 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y : Site4D M} (hy0 : y 0 = 0) (s : Fin (2 ^ k)) :
    (singleSiteBackbone1Link_m48 k y s).2 = 1 ∧
    (singleSiteBackbone1Link_m48 k y s).1 0 = 0 ∧
    ((singleSiteBackbone1Link_m48 k y s).1 0).val = 0 ∧
    ((singleSiteBackbone1Link_m48 k y s).1 1).val = 2 ^ k * (y 1).val + s.1 := by
  have hc0 : (singleSiteBackbone1Link_m48 k y s).1 0 = 0 := by
    unfold singleSiteBackbone1Link_m48; dsimp only
    rw [shiftSiteN_coord_other_m48 _ 1 0 (by decide), embedRGScaleSite_zero_coord_m48 k hy0]
  have hc1 : ((singleSiteBackbone1Link_m48 k y s).1 1).val = 2 ^ k * (y 1).val + s.1 := by
    unfold singleSiteBackbone1Link_m48; dsimp only
    rw [shiftSiteN_coord_self_m48]
    have hL1 : rgScaleLattice k M 1 = 2 ^ k * M 1 := rgScaleLattice_eq_pow_mul_m48 k M 1
    have hy1_lt : (y 1).val < M 1 := (y 1).val_lt
    have hs_lt : s.1 < 2 ^ k := s.2
    have hsum_lt : 2 ^ k * (y 1).val + s.1 < rgScaleLattice k M 1 := by
      rw [hL1]; nlinarith
    have hcast :
        embedRGScaleSite k y 1 =
          ((2 ^ k * (y 1).val : ℕ) : ZMod (rgScaleLattice k M 1)) := by
      rw [← embedRGScaleSite_val_m48 k y 1, ZMod.natCast_zmod_val]
    rw [hcast, ← Nat.cast_add]
    exact ZMod.val_natCast_of_lt hsum_lt
  exact ⟨rfl, hc0, by rw [hc0, ZMod.val_zero], hc1⟩

private theorem singleSiteBackbone1Link_injective_m48 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y : Site4D M} (hy0 : y 0 = 0) :
    Function.Injective (singleSiteBackbone1Link_m48 k y) := by
  intro s₁ s₂ heq
  have hv1 := (singleSiteBackbone1Link_coords_m48 k hy0 s₁).2.2.2
  have hv2 := (singleSiteBackbone1Link_coords_m48 k hy0 s₂).2.2.2
  have hval : ((singleSiteBackbone1Link_m48 k y s₁).1 1).val =
      ((singleSiteBackbone1Link_m48 k y s₂).1 1).val := by rw [heq]
  rw [hv1, hv2] at hval
  exact Fin.ext (by omega)

/-- Any two distinct collinear `1`-directed links on the same `1`-axis line never share an incident
plaquette across **all** dyadic scale depths `k : ℕ` (including `k = 0`, zero checkerboard loss). -/
private theorem singleSiteBackbone1Link_sharedIncidentPlaquettes_empty_m48
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y : Site4D M} (hy0 : y 0 = 0) {s₁ s₂ : Fin (2 ^ k)} (hne : s₁ ≠ s₂) :
    sharedIncidentPlaquettes
      (singleSiteBackbone1Link_m48 k y s₁) (singleSiteBackbone1Link_m48 k y s₂) = ∅ := by
  set e₁ := singleSiteBackbone1Link_m48 k y s₁
  set e₂ := singleSiteBackbone1Link_m48 k y s₂
  have hc1_ne : e₁.1 1 ≠ e₂.1 1 := by
    intro hc_eq
    have hv1 := (singleSiteBackbone1Link_coords_m48 k hy0 s₁).2.2.2
    have hv2 := (singleSiteBackbone1Link_coords_m48 k hy0 s₂).2.2.2
    have hval : (e₁.1 1).val = (e₂.1 1).val := congrArg ZMod.val hc_eq
    rw [hv1, hv2] at hval
    exact hne (Fin.ext (by omega))
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  unfold sharedIncidentPlaquettes incidentPlaquettes at hp
  rw [Finset.mem_filter, Finset.mem_filter] at hp
  rcases p with ⟨⟨w, σ, τ⟩, hστ⟩
  have hcoord1 : ∀ {e : Link4D (rgScaleLattice k M)},
      e ∈ boundaryFinset ⟨(w, (σ, τ)), hστ⟩ → e.2 = 1 → e.1 1 = w 1 := by
    intro e he hed
    rcases Finset.mem_image.mp he with ⟨idx, _, hidx⟩
    fin_cases idx
    · dsimp only [plaquetteBoundaryLinks] at hidx
      rw [← congrArg Prod.fst hidx]
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have ht : τ = 1 := (congrArg Prod.snd hidx).trans hed
      have hσ_ne1 : σ ≠ 1 := by rw [← ht]; exact ne_of_lt hστ
      rw [← congrArg Prod.fst hidx]
      simp [shiftSite, Function.update_of_ne (Ne.symm hσ_ne1)]
    · dsimp only [plaquetteBoundaryLinks] at hidx
      have hs : σ = 1 := (congrArg Prod.snd hidx).trans hed
      have hτ_ne1 : τ ≠ 1 := by rw [← hs]; exact ne_of_gt hστ
      rw [← congrArg Prod.fst hidx]
      simp [shiftSite, Function.update_of_ne (Ne.symm hτ_ne1)]
    · dsimp only [plaquetteBoundaryLinks] at hidx
      rw [← congrArg Prod.fst hidx]
  have hw1 := hcoord1 hp.1.2 rfl
  have hw2 := hcoord1 hp.2 rfl
  exact hc1_ne (hw1.trans hw2.symm)

private theorem wilsonCovariance_const_mul_left_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β c : ℝ)
    (h g : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun U => c * h U) g =
      c * wilsonCovariance N L β h g := by
  unfold wilsonCovariance
  rw [wilsonExpectation_const_mul β c h]
  have hpt :
      (fun U => (c * h U - c * wilsonExpectation N L β h) *
        (g U - wilsonExpectation N L β g)) =
      fun U => c * ((h U - wilsonExpectation N L β h) *
        (g U - wilsonExpectation N L β g)) := by
    funext U; ring
  rw [hpt, wilsonExpectation_const_mul]

private theorem wilsonCovariance_add_left_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {h₁ h₂ g : GaugeConfig N L → ℝ}
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂) (hg : Continuous g) :
    wilsonCovariance N L β (fun U => h₁ U + h₂ U) g =
      wilsonCovariance N L β h₁ g + wilsonCovariance N L β h₂ g := by
  unfold wilsonCovariance
  rw [wilsonExpectation_add β hh₁ hh₂]
  have hc1 : Continuous (fun U => (h₁ U - wilsonExpectation N L β h₁) *
      (g U - wilsonExpectation N L β g)) :=
    continuous_mul_fn_m48 (continuous_sub_fn_m48 hh₁ continuous_const)
      (continuous_sub_fn_m48 hg continuous_const)
  have hc2 : Continuous (fun U => (h₂ U - wilsonExpectation N L β h₂) *
      (g U - wilsonExpectation N L β g)) :=
    continuous_mul_fn_m48 (continuous_sub_fn_m48 hh₂ continuous_const)
      (continuous_sub_fn_m48 hg continuous_const)
  have hpt :
      (fun U => ((h₁ U + h₂ U) - (wilsonExpectation N L β h₁ + wilsonExpectation N L β h₂)) *
        (g U - wilsonExpectation N L β g)) =
      fun U =>
        (h₁ U - wilsonExpectation N L β h₁) * (g U - wilsonExpectation N L β g) +
          (h₂ U - wilsonExpectation N L β h₂) * (g U - wilsonExpectation N L β g) := by
    funext U; ring
  rw [hpt, wilsonExpectation_add β hc1 hc2]

private theorem wilsonCovariance_zero_left_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (g : GaugeConfig N L → ℝ) :
    wilsonCovariance N L β (fun _ => 0) g = 0 := by
  have h0 : (fun _ : GaugeConfig N L => (0 : ℝ)) = fun U => (0 : ℝ) * g U := by
    funext _; ring
  rw [h0, wilsonCovariance_const_mul_left_m48, zero_mul]

private theorem wilsonCovariance_finset_sum_left_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N L → ℝ)
    (hFc : ∀ i ∈ s, Continuous (F i))
    {g : GaugeConfig N L → ℝ} (hg : Continuous g) :
    wilsonCovariance N L β (fun U => ∑ i ∈ s, F i U) g =
      ∑ i ∈ s, wilsonCovariance N L β (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact wilsonCovariance_zero_left_m48 β g
  | insert a s ha ih =>
      have hfn : (fun U => ∑ i ∈ insert a s, F i U) =
          fun U => F a U + ∑ i ∈ s, F i U := by
        funext U; exact Finset.sum_insert ha
      rw [hfn,
        wilsonCovariance_add_left_m48 β (hFc a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hFc i (Finset.mem_insert_of_mem hi)) hg,
        Finset.sum_insert ha,
        ih (fun i hi => hFc i (Finset.mem_insert_of_mem hi))]

private theorem zmod_sub_one_val_ne_self_m48 {m : ℕ} [NeZero m] (hm : 2 ≤ m) (z : ZMod m) :
    (z - 1).val ≠ z.val := by
  intro heq
  have hz : z - 1 = z := ZMod.val_injective m heq
  have h10 : (1 : ZMod m) = 0 := by
    have := congrArg (fun w => z - w) hz
    simpa using this
  have hv : (1 : ZMod m).val = (0 : ZMod m).val := congrArg ZMod.val h10
  have hone : (1 : ZMod m).val = 1 := by
    rw [← Nat.cast_one]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [hone, ZMod.val_zero] at hv
  omega

private theorem coarseCubic_dsCasimirKernel_cov_formula_m48
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (β : ℝ) {y : Site4D M} (hy0 : y 0 = 0) (s : Fin (2 ^ k)) :
    let Lk := rgScaleLattice k M
    let F_cub : GaugeConfig N Lk → ℝ := zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k
    let e₀ := singleSiteBackbone1Link_m48 k y s
    let z₀ := embedRGScaleSite k y
    wilsonCovariance N Lk β F_cub (dsCasimirKernel β e₀) =
      -(1 / 3 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        (wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k)) +
          wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k))) := by
  classical
  intro Lk F_cub e₀ z₀
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  have h2k_lt : ∀ α : Fin 4, 2 ^ k < Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  have hcas := planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)
  have hK_cont : Continuous (dsCasimirKernel (N := N) (L := Lk) β e₀) :=
    continuous_dsCasimirKernel β e₀
  have hF_eq : F_cub = fun U =>
      (1 / 3 : ℝ) *
        (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k) U +
          planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k) U +
          planarRectWilsonLoopRe z₀ 2 3 (2 ^ k) (2 ^ k) U) := by
    funext U
    dsimp only [F_cub, Function.comp_apply, z₀]
    rw [zeroSliceCubic_pureRGDecimate_eq_avg_m48 k hy0 U]
    have huniv : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) =
        {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    change (1 / 3 : ℝ) *
      (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k) U +
        (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k) U +
          planarRectWilsonLoopRe z₀ 2 3 (2 ^ k) (2 ^ k) U)) = _
    ring
  rw [hF_eq, wilsonCovariance_const_mul_left_m48,
    wilsonCovariance_add_left_m48 β
      (continuous_add_fn_m48
        (continuous_planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k))
        (continuous_planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k)))
      (continuous_planarRectWilsonLoopRe z₀ 2 3 (2 ^ k) (2 ^ k))
      hK_cont,
    wilsonCovariance_add_left_m48 β
      (continuous_planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k))
      (continuous_planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k))
      hK_cont]
  have hc12 :
      wilsonCovariance N Lk β (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k))
        (dsCasimirKernel β e₀) =
      -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k)) :=
    (hcas.2.2.1 hN1 hLk2 β e₀).1 _
      (((hcas.2.1 hN1 z₀ (by decide : (1 : Fin 4) ≠ 2) hpow1 (h2k_lt 1) hpow1 (h2k_lt 2)).1
        s.2).1)
  have hc13 :
      wilsonCovariance N Lk β (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k))
        (dsCasimirKernel β e₀) =
      -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k)) :=
    (hcas.2.2.1 hN1 hLk2 β e₀).1 _
      (((hcas.2.1 hN1 z₀ (by decide : (1 : Fin 4) ≠ 3) hpow1 (h2k_lt 1) hpow1 (h2k_lt 3)).1
        s.2).1)
  have hc23 :
      wilsonCovariance N Lk β (planarRectWilsonLoopRe z₀ 2 3 (2 ^ k) (2 ^ k))
        (dsCasimirKernel β e₀) = 0 := by
    refine (hcas.2.2.1 hN1 hLk2 β e₀).2
      (continuous_planarRectWilsonLoopRe z₀ 2 3 (2 ^ k) (2 ^ k)) ?_
    refine planarRectWilsonLoopRe_update_of_notMem_m48 z₀ 2 3 (2 ^ k) (2 ^ k) ?_
    intro hmem
    unfold rectBoundaryList_m48 at hmem
    simp only [List.map_append, map_fst_reverseInvList_m48, List.mem_append,
      List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hmem
    have he2 : e₀.2 = 1 := rfl
    rcases hmem with (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
      { have hd := congrArg Prod.snd h; dsimp only at hd; rw [he2] at hd; exact absurd hd (by decide) }
  rw [hc12, hc13, hc23]
  ring

private theorem coarseOctahedral_dsCasimirKernel_cov_formula_m48
    {N : ℕ} (hN1 : 1 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (β : ℝ) {y : Site4D M} (hy0 : y 0 = 0) (s : Fin (2 ^ k)) :
    let Lk := rgScaleLattice k M
    let F_oct : GaugeConfig N Lk → ℝ := zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
    let e₀ := singleSiteBackbone1Link_m48 k y s
    let c12_ff : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    let c12_ft : CloverIdx := (⟨(0, 1), by decide⟩, false, true)
    let c13_ff : CloverIdx := (⟨(0, 2), by decide⟩, false, false)
    let c13_ft : CloverIdx := (⟨(0, 2), by decide⟩, false, true)
    let W_of : CloverIdx → GaugeConfig N Lk → ℝ := fun c =>
      planarRectWilsonLoopRe (embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
        c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k)
    wilsonCovariance N Lk β F_oct (dsCasimirKernel β e₀) =
      -(1 / 12 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) *
        (wilsonExpectation N Lk β (W_of c12_ff) +
          wilsonExpectation N Lk β (W_of c12_ft) +
          wilsonExpectation N Lk β (W_of c13_ff) +
          wilsonExpectation N Lk β (W_of c13_ft)) := by
  classical
  intro Lk F_oct e₀ c12_ff c12_ft c13_ff c13_ft W_of
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  have h2k_lt : ∀ α : Fin 4, 2 ^ k < Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  have hcas := planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)
  have hK_cont : Continuous (dsCasimirKernel (N := N) (L := Lk) β e₀) :=
    continuous_dsCasimirKernel β e₀
  have hF_eq : F_oct = fun U => (1 / 12 : ℝ) * ∑ c : CloverIdx, W_of c U := by
    funext U
    dsimp only [F_oct, W_of, Function.comp_apply]
    exact zeroSliceOctahedral_pureRGDecimate_eq_avg_m48 k y U
  rw [hF_eq, wilsonCovariance_const_mul_left_m48,
    wilsonCovariance_finset_sum_left_m48 β Finset.univ W_of
      (fun c _ => continuous_planarRectWilsonLoopRe _ _ _ _ _) hK_cont]
  -- Evaluate `wilsonCovariance N Lk β (W_of c) (dsCasimirKernel β e₀)` for every `c : CloverIdx`:
  have hper_c : ∀ c : CloverIdx,
      wilsonCovariance N Lk β (W_of c) (dsCasimirKernel β e₀) =
        if c = c12_ff ∨ c = c12_ft ∨ c = c13_ff ∨ c = c13_ft then
          -(((N : ℝ) ^ 2 - 1) / (N : ℝ)) * wilsonExpectation N Lk β (W_of c)
        else 0 := by
    rintro ⟨q, b₁, b₂⟩
    have hy_upd : Function.update y 0 0 = y := update_zero_of_zero_m48 hy0
    have hq_cases : q = ⟨(0, 1), by decide⟩ ∨ q = ⟨(0, 2), by decide⟩ ∨
        q = ⟨(1, 2), by decide⟩ := by
      have hm : q ∈ ({⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} :
          Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) := by
        have huniv : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }) =
            {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(1, 2), by decide⟩} := by decide
        rw [← huniv]; exact Finset.mem_univ q
      simpa using hm
    rcases hq_cases with rfl | rfl | rfl
    · -- Plane `(1, 2)` (`q = ⟨(0, 1), _⟩`):
      cases b₁ with
      | false =>
          cases b₂ with
          | false =>
              have hbase : cloverCoarseBaseSite_m48 y (⟨(0, 1), by decide⟩, false, false) = y := by
                unfold cloverCoarseBaseSite_m48 unshiftSiteIf; simp [hy_upd]
              simp only [c12_ff, true_or, ↓reduceIte]
              dsimp only [W_of]
              rw [hbase]
              exact (hcas.2.2.1 hN1 hLk2 β e₀).1 _
                (((hcas.2.1 hN1 (embedRGScaleSite k y) (by decide : (1 : Fin 4) ≠ 2)
                  hpow1 (h2k_lt 1) hpow1 (h2k_lt 2)).1 s.2).1)
          | true =>
              have hsh :
                  shiftSite (cloverCoarseBaseSite_m48 y (⟨(0, 1), by decide⟩, false, true)) 2 =
                    y := by
                unfold cloverCoarseBaseSite_m48 unshiftSiteIf
                simp only [hy_upd, Bool.false_eq_true, ↓reduceIte]
                ext α
                by_cases hα : α = 2
                · subst hα; simp [shiftSite]
                · simp [shiftSite, hα]
              have htop_link :
                  e₀ = (shiftSiteN (shiftSiteN
                    (embedRGScaleSite k
                      (cloverCoarseBaseSite_m48 y (⟨(0, 1), by decide⟩, false, true)))
                    2 (2 ^ k)) 1 s.1, 1) := by
                dsimp only [e₀, singleSiteBackbone1Link_m48]
                rw [shiftSiteN_embedRGScaleSite_2pow_m48, hsh]
              have hcond :
                  ((⟨(0, 1), by decide⟩, false, true) : CloverIdx) = c12_ff ∨
                    ((⟨(0, 1), by decide⟩, false, true) : CloverIdx) = c12_ft ∨
                    ((⟨(0, 1), by decide⟩, false, true) : CloverIdx) = c13_ff ∨
                    ((⟨(0, 1), by decide⟩, false, true) : CloverIdx) = c13_ft :=
                Or.inr (Or.inl rfl)
              simp only [hcond, ↓reduceIte]
              dsimp only [W_of]
              rw [htop_link]
              exact (hcas.2.2.1 hN1 hLk2 β _).1 _
                (((hcas.2.1 hN1 _ (by decide : (1 : Fin 4) ≠ 2)
                  hpow1 (h2k_lt 1) hpow1 (h2k_lt 2)).1 s.2).2)
      | true =>
          have hnot_cond :
              ¬(((⟨(0, 1), by decide⟩, true, b₂) : CloverIdx) = c12_ff ∨
                ((⟨(0, 1), by decide⟩, true, b₂) : CloverIdx) = c12_ft ∨
                ((⟨(0, 1), by decide⟩, true, b₂) : CloverIdx) = c13_ff ∨
                ((⟨(0, 1), by decide⟩, true, b₂) : CloverIdx) = c13_ft) := by
            cases b₂ <;> decide
          simp only [hnot_cond, ↓reduceIte]
          refine (hcas.2.2.1 hN1 hLk2 β e₀).2
            (continuous_planarRectWilsonLoopRe _ _ _ _ _) ?_
          refine planarRectWilsonLoopRe_update_of_notMem_m48 _ _ _ _ _ ?_
          intro hmem
          let yc := cloverCoarseBaseSite_m48 y (⟨(0, 1), by decide⟩, true, b₂)
          have hyc1 : yc 1 = y 1 - 1 := by
            dsimp only [yc]
            unfold cloverCoarseBaseSite_m48 unshiftSiteIf
            cases b₂ <;> simp [hy_upd]
          have he0_1 : (e₀.1 1).val = 2 ^ k * (y 1).val + s.1 :=
            (singleSiteBackbone1Link_coords_m48 k hy0 s).2.2.2
          have he0_2 : e₀.2 = 1 := rfl
          unfold rectBoundaryList_m48 at hmem
          simp only [List.map_append, map_fst_reverseInvList_m48, List.mem_append,
            List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hmem
          have hval_shift1 :
              ∀ (z : Site4D Lk) (t : ℕ), t < 2 ^ k → (z 1).val = 2 ^ k * (yc 1).val →
                (shiftSiteN z 1 t 1).val = 2 ^ k * (yc 1).val + t := by
            intro z t ht hz1
            rw [shiftSiteN_coord_self_m48]
            have hcast : z 1 = (((z 1).val : ℕ) : ZMod (Lk 1)) := (ZMod.natCast_zmod_val _).symm
            rw [hcast, hz1, ← Nat.cast_add]
            have hL1 : Lk 1 = 2 ^ k * M 1 := rgScaleLattice_eq_pow_mul_m48 k M 1
            have hyc_lt : (yc 1).val < M 1 := (yc 1).val_lt
            exact ZMod.val_natCast_of_lt (by rw [hL1]; nlinarith)
          rcases hmem with (⟨t, ht, h⟩ | ⟨_, _, h⟩) | (⟨t, ht, h⟩ | ⟨_, _, h⟩)
          · have hv := congrArg (fun l : Link4D Lk => (l.1 1).val) h
            dsimp only at hv
            change (e₀.1 1).val = (shiftSiteN (embedRGScaleSite k yc) 1 t 1).val at hv
            rw [he0_1, hval_shift1 _ t ht (embedRGScaleSite_val_m48 k yc 1)] at hv
            have hs_lt : s.1 < 2 ^ k := s.2
            have heq_yc : (yc 1).val = (y 1).val := by nlinarith
            rw [hyc1] at heq_yc
            exact zmod_sub_one_val_ne_self_m48 (hM2 1) (y 1) heq_yc
          · have hd := congrArg Prod.snd h; dsimp only at hd; rw [he0_2] at hd; exact absurd hd (by decide)
          · have hv := congrArg (fun l : Link4D Lk => (l.1 1).val) h
            dsimp only at hv
            have hz1 : (shiftSiteN (embedRGScaleSite k yc) 2 (2 ^ k) 1).val =
                2 ^ k * (yc 1).val := by
              rw [shiftSiteN_coord_other_m48 _ 2 1 (by decide), embedRGScaleSite_val_m48]
            change (e₀.1 1).val =
              (shiftSiteN (shiftSiteN (embedRGScaleSite k yc) 2 (2 ^ k)) 1 t 1).val at hv
            rw [he0_1, hval_shift1 _ t ht hz1] at hv
            have hs_lt : s.1 < 2 ^ k := s.2
            have heq_yc : (yc 1).val = (y 1).val := by nlinarith
            rw [hyc1] at heq_yc
            exact zmod_sub_one_val_ne_self_m48 (hM2 1) (y 1) heq_yc
          · have hd := congrArg Prod.snd h; dsimp only at hd; rw [he0_2] at hd; exact absurd hd (by decide)
    · -- Plane `(1, 3)` (`q = ⟨(0, 2), _⟩`):
      cases b₁ with
      | false =>
          cases b₂ with
          | false =>
              have hbase : cloverCoarseBaseSite_m48 y (⟨(0, 2), by decide⟩, false, false) = y := by
                unfold cloverCoarseBaseSite_m48 unshiftSiteIf; simp [hy_upd]
              have hcond :
                  ((⟨(0, 2), by decide⟩, false, false) : CloverIdx) = c12_ff ∨
                    ((⟨(0, 2), by decide⟩, false, false) : CloverIdx) = c12_ft ∨
                    ((⟨(0, 2), by decide⟩, false, false) : CloverIdx) = c13_ff ∨
                    ((⟨(0, 2), by decide⟩, false, false) : CloverIdx) = c13_ft :=
                Or.inr (Or.inr (Or.inl rfl))
              simp only [hcond, ↓reduceIte]
              dsimp only [W_of]
              rw [hbase]
              exact (hcas.2.2.1 hN1 hLk2 β e₀).1 _
                (((hcas.2.1 hN1 (embedRGScaleSite k y) (by decide : (1 : Fin 4) ≠ 3)
                  hpow1 (h2k_lt 1) hpow1 (h2k_lt 3)).1 s.2).1)
          | true =>
              have hsh :
                  shiftSite (cloverCoarseBaseSite_m48 y (⟨(0, 2), by decide⟩, false, true)) 3 =
                    y := by
                unfold cloverCoarseBaseSite_m48 unshiftSiteIf
                simp only [hy_upd, Bool.false_eq_true, ↓reduceIte]
                ext α
                by_cases hα : α = 3
                · subst hα; simp [shiftSite]
                · simp [shiftSite, hα]
              have htop_link :
                  e₀ = (shiftSiteN (shiftSiteN
                    (embedRGScaleSite k
                      (cloverCoarseBaseSite_m48 y (⟨(0, 2), by decide⟩, false, true)))
                    3 (2 ^ k)) 1 s.1, 1) := by
                dsimp only [e₀, singleSiteBackbone1Link_m48]
                rw [shiftSiteN_embedRGScaleSite_2pow_m48, hsh]
              have hcond :
                  ((⟨(0, 2), by decide⟩, false, true) : CloverIdx) = c12_ff ∨
                    ((⟨(0, 2), by decide⟩, false, true) : CloverIdx) = c12_ft ∨
                    ((⟨(0, 2), by decide⟩, false, true) : CloverIdx) = c13_ff ∨
                    ((⟨(0, 2), by decide⟩, false, true) : CloverIdx) = c13_ft :=
                Or.inr (Or.inr (Or.inr rfl))
              simp only [hcond, ↓reduceIte]
              dsimp only [W_of]
              rw [htop_link]
              exact (hcas.2.2.1 hN1 hLk2 β _).1 _
                (((hcas.2.1 hN1 _ (by decide : (1 : Fin 4) ≠ 3)
                  hpow1 (h2k_lt 1) hpow1 (h2k_lt 3)).1 s.2).2)
      | true =>
          have hnot_cond :
              ¬(((⟨(0, 2), by decide⟩, true, b₂) : CloverIdx) = c12_ff ∨
                ((⟨(0, 2), by decide⟩, true, b₂) : CloverIdx) = c12_ft ∨
                ((⟨(0, 2), by decide⟩, true, b₂) : CloverIdx) = c13_ff ∨
                ((⟨(0, 2), by decide⟩, true, b₂) : CloverIdx) = c13_ft) := by
            cases b₂ <;> decide
          simp only [hnot_cond, ↓reduceIte]
          refine (hcas.2.2.1 hN1 hLk2 β e₀).2
            (continuous_planarRectWilsonLoopRe _ _ _ _ _) ?_
          refine planarRectWilsonLoopRe_update_of_notMem_m48 _ _ _ _ _ ?_
          intro hmem
          let yc := cloverCoarseBaseSite_m48 y (⟨(0, 2), by decide⟩, true, b₂)
          have hyc1 : yc 1 = y 1 - 1 := by
            dsimp only [yc]
            unfold cloverCoarseBaseSite_m48 unshiftSiteIf
            cases b₂ <;> simp [hy_upd]
          have he0_1 : (e₀.1 1).val = 2 ^ k * (y 1).val + s.1 :=
            (singleSiteBackbone1Link_coords_m48 k hy0 s).2.2.2
          have he0_2 : e₀.2 = 1 := rfl
          unfold rectBoundaryList_m48 at hmem
          simp only [List.map_append, map_fst_reverseInvList_m48, List.mem_append,
            List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hmem
          have hval_shift1 :
              ∀ (z : Site4D Lk) (t : ℕ), t < 2 ^ k → (z 1).val = 2 ^ k * (yc 1).val →
                (shiftSiteN z 1 t 1).val = 2 ^ k * (yc 1).val + t := by
            intro z t ht hz1
            rw [shiftSiteN_coord_self_m48]
            have hcast : z 1 = (((z 1).val : ℕ) : ZMod (Lk 1)) := (ZMod.natCast_zmod_val _).symm
            rw [hcast, hz1, ← Nat.cast_add]
            have hL1 : Lk 1 = 2 ^ k * M 1 := rgScaleLattice_eq_pow_mul_m48 k M 1
            have hyc_lt : (yc 1).val < M 1 := (yc 1).val_lt
            exact ZMod.val_natCast_of_lt (by rw [hL1]; nlinarith)
          rcases hmem with (⟨t, ht, h⟩ | ⟨_, _, h⟩) | (⟨t, ht, h⟩ | ⟨_, _, h⟩)
          · have hv := congrArg (fun l : Link4D Lk => (l.1 1).val) h
            dsimp only at hv
            change (e₀.1 1).val = (shiftSiteN (embedRGScaleSite k yc) 1 t 1).val at hv
            rw [he0_1, hval_shift1 _ t ht (embedRGScaleSite_val_m48 k yc 1)] at hv
            have hs_lt : s.1 < 2 ^ k := s.2
            have heq_yc : (yc 1).val = (y 1).val := by nlinarith
            rw [hyc1] at heq_yc
            exact zmod_sub_one_val_ne_self_m48 (hM2 1) (y 1) heq_yc
          · have hd := congrArg Prod.snd h; dsimp only at hd; rw [he0_2] at hd; exact absurd hd (by decide)
          · have hv := congrArg (fun l : Link4D Lk => (l.1 1).val) h
            dsimp only at hv
            have hz1 : (shiftSiteN (embedRGScaleSite k yc) 3 (2 ^ k) 1).val =
                2 ^ k * (yc 1).val := by
              rw [shiftSiteN_coord_other_m48 _ 3 1 (by decide), embedRGScaleSite_val_m48]
            change (e₀.1 1).val =
              (shiftSiteN (shiftSiteN (embedRGScaleSite k yc) 3 (2 ^ k)) 1 t 1).val at hv
            rw [he0_1, hval_shift1 _ t ht hz1] at hv
            have hs_lt : s.1 < 2 ^ k := s.2
            have heq_yc : (yc 1).val = (y 1).val := by nlinarith
            rw [hyc1] at heq_yc
            exact zmod_sub_one_val_ne_self_m48 (hM2 1) (y 1) heq_yc
          · have hd := congrArg Prod.snd h; dsimp only at hd; rw [he0_2] at hd; exact absurd hd (by decide)
    · -- Plane `(2, 3)` (`q = ⟨(1, 2), _⟩`):
      have hnot_cond :
          ¬(((⟨(1, 2), by decide⟩, b₁, b₂) : CloverIdx) = c12_ff ∨
            ((⟨(1, 2), by decide⟩, b₁, b₂) : CloverIdx) = c12_ft ∨
            ((⟨(1, 2), by decide⟩, b₁, b₂) : CloverIdx) = c13_ff ∨
            ((⟨(1, 2), by decide⟩, b₁, b₂) : CloverIdx) = c13_ft) := by
        cases b₁ <;> cases b₂ <;> decide
      simp only [hnot_cond, ↓reduceIte]
      refine (hcas.2.2.1 hN1 hLk2 β e₀).2
        (continuous_planarRectWilsonLoopRe _ _ _ _ _) ?_
      refine planarRectWilsonLoopRe_update_of_notMem_m48 _ _ _ _ _ ?_
      intro hmem
      unfold rectBoundaryList_m48 at hmem
      simp only [List.map_append, map_fst_reverseInvList_m48, List.mem_append,
        List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hmem
      have he0_2 : e₀.2 = 1 := rfl
      rcases hmem with (⟨_, _, h⟩ | ⟨_, _, h⟩) | (⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
        { have hd := congrArg Prod.snd h; dsimp only at hd; rw [he0_2] at hd; exact absurd hd (by decide) }
  simp_rw [hper_c]
  let S4 : Finset CloverIdx := {c12_ff, c12_ft, c13_ff, c13_ft}
  have hmem_S4 : ∀ c : CloverIdx,
      (c = c12_ff ∨ c = c12_ft ∨ c = c13_ff ∨ c = c13_ft) ↔ c ∈ S4 := by
    intro c; simp [S4]
  simp_rw [hmem_S4]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hn1 : c12_ff ∉ ({c12_ft, c13_ff, c13_ft} : Finset CloverIdx) := by decide
  have hn2 : c12_ft ∉ ({c13_ff, c13_ft} : Finset CloverIdx) := by decide
  have hn3 : c13_ff ∉ ({c13_ft} : Finset CloverIdx) := by decide
  dsimp only [S4]
  rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_insert hn3, Finset.sum_singleton]
  ring

/-! ### `Ω_N(2^k / β²)` Folded-Transfer Fluctuation, Positive-Time Drop, and Two-Sided Variance
Sandwiches for Coarse `S_3`-Cubic & `A_1^{++}` `O_h`-Octahedral Glueballs -/

private theorem sq_finset_sum_le_card_mul_sum_sq_m48
    {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hinner : ∀ i : ι,
      (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
    intro i
    have hpt : ∀ j : ι, (f i - f j) ^ 2 = ((f i) ^ 2 - 2 * f i * f j) + (f j) ^ 2 :=
      fun j => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [hinner] at hnn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at hnn
  have hmid : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ x : ι, 2 * f x * (∑ j ∈ s, f j) = (2 * ∑ j ∈ s, f j) * f x :=
      fun x => by ring
    simp_rw [h1]
    rw [← Finset.mul_sum]
    ring
  rw [hmid] at hnn
  linarith

private theorem wilsonVariance_le_expect_sq_sub_const_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β c : ℝ) {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F) :
    wilsonVariance N L β F ≤ wilsonExpectation N L β (fun U => (F U - c) ^ 2) := by
  let μ := wilsonExpectation N L β F
  have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
    unfold wilsonExpectation partitionFunction
    simp only [one_mul]; exact div_self (ne_of_gt (partitionFunction_pos N L β))
  have hsub : Continuous (fun U => F U - μ) := continuous_sub_fn_m48 hF_cont continuous_const
  have hpt : (fun U => (F U - c) ^ 2) =
      fun U => (F U - μ) ^ 2 + ((2 * (μ - c)) * (F U - μ) + (μ - c) ^ 2 * (1 : ℝ)) := by
    funext U; ring
  have hlin0 : wilsonExpectation N L β (fun U => F U - μ) = 0 := by
    have hp : (fun U => F U - μ) = fun U => F U + (-μ) * (1 : ℝ) := by funext U; ring
    rw [hp, wilsonExpectation_add β hF_cont (continuous_const_mul_fn_m48 (-μ) continuous_const),
      wilsonExpectation_const_mul, hone]
    dsimp only [μ]; ring
  have hexp :
      wilsonExpectation N L β (fun U => (F U - c) ^ 2) =
        wilsonVariance N L β F + (μ - c) ^ 2 := by
    rw [hpt,
      wilsonExpectation_add β (continuous_sq_fn_m48 hsub)
        (continuous_add_fn_m48 (continuous_const_mul_fn_m48 _ hsub)
          (continuous_const_mul_fn_m48 _ continuous_const)),
      wilsonExpectation_add β (continuous_const_mul_fn_m48 _ hsub)
        (continuous_const_mul_fn_m48 _ continuous_const),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, hlin0, hone]
    unfold wilsonVariance
    dsimp only [μ]; ring
  linarith [sq_nonneg (μ - c)]

private theorem multiRectAvg_mean_and_variance_bounds_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (x_c : ι → Site4D (rgScaleLattice k M))
    (μ_c ν_c : ι → Fin 4) (hμν_lt : ∀ i, μ_c i < ν_c i) :
    let Lk := rgScaleLattice k M
    let F : GaugeConfig N Lk → ℝ := fun U =>
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U
    (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β F ∧
      wilsonVariance N Lk β F ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  classical
  intro Lk F
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hcas : ∀ {μ ν : Fin 4}, μ < ν → ∀ x₀ : Site4D Lk,
      (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k)) ∧
      wilsonExpectation N Lk β
        (fun U => (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k) U - 1) ^ 2) ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 :=
    fun hμν x₀ =>
      (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
        hN k heven_M hMh2 hβ_thr hlogLs hμν x₀
  have hfin_sum :
      ∀ (g : ι → GaugeConfig N Lk → ℝ),
        (∀ i : ι, Continuous (g i)) →
        wilsonExpectation N Lk β (fun U => ∑ i : ι, g i U) =
          ∑ i : ι, wilsonExpectation N Lk β (g i) := by
    intro g hgc
    have : ∀ s : Finset ι,
        wilsonExpectation N Lk β (fun U => ∑ i ∈ s, g i U) =
          ∑ i ∈ s, wilsonExpectation N Lk β (g i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => unfold wilsonExpectation; simp
      | insert a s ha ih =>
          have hfn : (fun U => ∑ i ∈ insert a s, g i U) =
              fun U => g a U + ∑ i ∈ s, g i U := by
            funext U; exact Finset.sum_insert ha
          rw [hfn, wilsonExpectation_add β (hgc a) (continuous_finsetSum s fun i _ => hgc i),
            Finset.sum_insert ha, ih]
    exact this Finset.univ
  have hmean : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β F := by
    dsimp only [F]
    rw [wilsonExpectation_const_mul,
      hfin_sum _ (fun i => continuous_planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) _ _)]
    have hsum_ge :
        (Fintype.card ι : ℝ) * (1 / 2 : ℝ) ≤
          ∑ i : ι,
            wilsonExpectation N Lk β
              (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k)) := by
      calc (Fintype.card ι : ℝ) * (1 / 2 : ℝ)
          = ∑ _i : ι, (1 / 2 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : ι,
              wilsonExpectation N Lk β
                (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k)) :=
            Finset.sum_le_sum fun i _ => (hcas (hμν_lt i) (x_c i)).1
    calc (1 / 2 : ℝ)
        = (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * (1 / 2 : ℝ)) := by
            field_simp [hm_ne]
      _ ≤ (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι,
              wilsonExpectation N Lk β
                (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k)) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hF_cont : Continuous F :=
    continuous_const_mul_fn_m48 _
      (continuous_finsetSum _ fun i _ =>
        continuous_planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) _ _)
  have hvar :
      wilsonVariance N Lk β F ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
    refine (wilsonVariance_le_expect_sq_sub_const_m48 β 1 hF_cont).trans ?_
    have hpt_le : ∀ U : GaugeConfig N Lk,
        (F U - 1) ^ 2 ≤
          (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι,
              (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2 := by
      intro U
      have hdiff :
          F U - 1 =
            (1 / (Fintype.card ι : ℝ)) *
              ∑ i : ι,
                (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) := by
        dsimp only [F]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        field_simp [hm_ne]
      rw [hdiff, mul_pow]
      have hcs := sq_finset_sum_le_card_mul_sum_sq_m48 (Finset.univ : Finset ι)
        (fun i => planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1)
      rw [Finset.card_univ] at hcs
      calc (1 / (Fintype.card ι : ℝ)) ^ 2 *
              (∑ i : ι,
                (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1)) ^ 2
          ≤ (1 / (Fintype.card ι : ℝ)) ^ 2 *
              ((Fintype.card ι : ℝ) *
                ∑ i : ι,
                  (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = (1 / (Fintype.card ι : ℝ)) *
              ∑ i : ι,
                (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2 := by
            field_simp [hm_ne]
    have hmono :
        wilsonExpectation N Lk β (fun U => (F U - 1) ^ 2) ≤
          wilsonExpectation N Lk β
            (fun U =>
              (1 / (Fintype.card ι : ℝ)) *
                ∑ i : ι,
                  (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N Lk β))
      have hc1 : Continuous (fun U => (F U - 1) ^ 2) :=
        continuous_sq_fn_m48 (continuous_sub_fn_m48 hF_cont continuous_const)
      have hc2 : Continuous (fun U : GaugeConfig N Lk =>
          (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι,
              (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2) :=
        continuous_const_mul_fn_m48 _
          (continuous_finsetSum _ fun i _ =>
            continuous_sq_fn_m48
              (continuous_sub_fn_m48
                (continuous_planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) _ _)
                continuous_const))
      exact integral_mono
        ((hc1.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hc2.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hpt_le U) (le_of_lt (boltzmannWeight_pos β U))
    refine hmono.trans ?_
    rw [wilsonExpectation_const_mul,
      hfin_sum _ (fun i =>
        continuous_sq_fn_m48
          (continuous_sub_fn_m48
            (continuous_planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) _ _)
            continuous_const))]
    let B : ℝ := (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2
    have hsum_le :
        (∑ i : ι,
          wilsonExpectation N Lk β
            (fun U =>
              (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2)) ≤
          (Fintype.card ι : ℝ) * B := by
      calc (∑ i : ι,
              wilsonExpectation N Lk β
                (fun U =>
                  (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2))
          ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (hcas (hμν_lt i) (x_c i)).2
        _ = (Fintype.card ι : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    calc (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι,
              wilsonExpectation N Lk β
                (fun U =>
                  (planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U - 1) ^ 2)
        ≤ (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B := by field_simp [hm_ne]
  exact ⟨hmean, hvar⟩

private theorem list_length_mul_le_sum_map_m48
    {α : Type*} (l : List α) (g : α → ℝ) (c : ℝ)
    (hle : ∀ x ∈ l, c ≤ g x) :
    (l.length : ℝ) * c ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
      have ha : c ≤ g a := hle a List.mem_cons_self
      have hr : (rest.length : ℝ) * c ≤ (rest.map g).sum :=
        ih fun x hx => hle x (List.mem_cons_of_mem a hx)
      nlinarith

/-- Unified `2^k`-collinear Casimir folded-transfer fluctuation & positive-time drop deduction on
`rgScaleLattice k M` from a per-backbone-link `dsCasimirKernel` covariance square lower bound. -/
private theorem singleSiteBackbone1_fluct_and_drop_of_cov_sq_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_pos : 0 < β)
    {y : Site4D M} (hy0 : y 0 = 0)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ_c V) = O V)
    (hO_cont : Continuous O)
    {c_link : ℝ} (_hc_nn : 0 ≤ c_link)
    (hper_link :
      ∀ s : Fin (2 ^ k),
        c_link ≤
          (wilsonCovariance N (rgScaleLattice k M) β (O ∘ pureRGDecimate k)
              (dsCasimirKernel β (singleSiteBackbone1Link_m48 k y s))) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let F : GaugeConfig N Lk → ℝ := O ∘ pureRGDecimate k
    ((2 : ℝ) ^ k) * c_link ≤
      wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) ∧
    (∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
      ((2 : ℝ) ^ k) * (c_link / 2) ≤
        sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F t) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 : ℝ) ^ k) * (c_link / 2) ≤
        weightedConnectedCorrelator wk O 0 - weightedConnectedCorrelator wk O τ) ∧
    ((2 : ℝ) ^ k) * (c_link / 2) ≤ weightedVariance wk O := by
  intro Lk Mfine wk F
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine2 : 2 ≤ Mfine := by dsimp only [Mfine]; have := hMh2 0; nlinarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m48 k M 0, heven_M 0]; ring
  have hLk2 : ∀ α : Fin 4, 2 ≤ Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  have hβ0 : 0 ≤ β := le_of_lt hβ_pos
  have hF_zs : IsZeroSliceSpatialObservable F :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hF_cont : Continuous F :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F (gaugeTransform Γ U) = F U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F, Function.comp_apply]; rw [hγ, hO_gauge γ_c]
  have hF_past : ∀ U₁ U₂ : GaugeConfig N Lk,
      (∀ e : Link4D Lk, IsPastFoldedLink Mfine 0 e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine hF_zs U₁ U₂ fun e he2 he0 => heq e ?_
    unfold IsPastFoldedLink; simp [he2, he0]
  let es : List (Link4D Lk) := (List.finRange (2 ^ k)).map (singleSiteBackbone1Link_m48 k y)
  have hnd : es.Nodup := (List.nodup_finRange _).map (singleSiteBackbone1Link_injective_m48 k hy0)
  have hdisj : ∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁ ≠ e₂ → sharedIncidentPlaquettes e₁ e₂ = ∅ := by
    intro e₁ h1 e₂ h2 hne
    rcases List.mem_map.mp h1 with ⟨s₁, _, rfl⟩
    rcases List.mem_map.mp h2 with ⟨s₂, _, rfl⟩
    exact singleSiteBackbone1Link_sharedIncidentPlaquettes_empty_m48 k hy0 fun h =>
      hne (congrArg (singleSiteBackbone1Link_m48 k y) h)
  have hes_past : ∀ e ∈ es, IsPastFoldedLink Mfine (0 + 1 - 1) e := by
    intro e he
    rcases List.mem_map.mp he with ⟨s, _, rfl⟩
    have hc := singleSiteBackbone1Link_coords_m48 k hy0 s
    unfold IsPastFoldedLink; simp [hc.1, hc.2.2.1]
  have hT1_eq : blockFoldedTransfer Mfine 0 β 1 F = foldedTransfer Mfine 0 β F := rfl
  have hsum_le_fluct :
      (es.map (fun e =>
        (wilsonCovariance N Lk β F (dsCasimirKernel β e)) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))).sum ≤
        wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) :=
    (pastLinkGibbsFluctSum_ge_sum_dsCasimirKernel_cov_sq_div hN hLk2 hβ_pos es hdisj hnd
      hF_cont).trans
      (by
        have hpb := pastLinkGibbsFluctSum_le_blockFoldedTransfer_fluct
          (k := 0) (ℓ := 1) heven_Lk0 (le_refl 1)
          (by omega : 0 + 1 ≤ Mfine) es hes_past β hF_cont hF_past
        rwa [hT1_eq] at hpb)
  have hlist_lb := list_length_mul_le_sum_map_m48 es
    (fun e => (wilsonCovariance N Lk β F (dsCasimirKernel β e)) ^ 2 /
      (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2))
    c_link (by
      intro e he
      rcases List.mem_map.mp he with ⟨s, _, rfl⟩
      exact hper_link s)
  have hlen : (es.length : ℝ) = (2 : ℝ) ^ k := by
    dsimp only [es]; rw [List.length_map, List.length_finRange]; push_cast; rfl
  rw [hlen] at hlist_lb
  have hfluct_lb : ((2 : ℝ) ^ k) * c_link ≤
      wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) :=
    hlist_lb.trans hsum_le_fluct
  -- Convert folded-transfer fluctuation to positive-time correlator drop `(1/2) * fluct ≤ C 0 - C t`:
  have hpyth := wilsonVariance_foldedTransfer_pythagoras heven_Lk0 (by omega : 0 < Mfine)
    β hF_cont hF_past
  have hratio := (wilsonVariance_blockFoldedTransfer_ge_correlator_ratio heven_Lk0
    (le_refl 1) hMfine2 β hF_zs hF_cont).2.2.2.1
  rw [hT1_eq] at hratio
  have hvar0 : wilsonVariance N Lk β F = sliceConnectedCorrelator N Lk β F 0 := by
    unfold sliceConnectedCorrelator wilsonVariance
    simp_rw [Nat.cast_zero, timeShiftConfig_zero, sq]
  have hhalf_le1 :
      (1 / 2 : ℝ) * wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) ≤
        sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F 1 := by
    have hV1_nn : 0 ≤ wilsonVariance N Lk β (foldedTransfer Mfine 0 β F) := by
      unfold wilsonVariance wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N Lk β))
    have hC2_le : sliceConnectedCorrelator N Lk β F 2 ≤ sliceConnectedCorrelator N Lk β F 0 :=
      sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
        (by omega : 0 ≤ 2) hMfine2
    have h2 : 2 * (sliceConnectedCorrelator N Lk β F 1) ^ 2 ≤
        (sliceConnectedCorrelator N Lk β F 0 + sliceConnectedCorrelator N Lk β F 2) *
          wilsonVariance N Lk β (foldedTransfer Mfine 0 β F) := by
      simpa only [mul_one] using hratio
    have hle2C0 : 2 * (sliceConnectedCorrelator N Lk β F 1) ^ 2 ≤
        (2 * sliceConnectedCorrelator N Lk β F 0) *
          wilsonVariance N Lk β (foldedTransfer Mfine 0 β F) :=
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hV1_nn)
    have hC1_nn : 0 ≤ sliceConnectedCorrelator N Lk β F 1 :=
      sliceConnectedCorrelator_nonneg_all_times heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont 1
    have hC0_nn : 0 ≤ sliceConnectedCorrelator N Lk β F 0 :=
      sliceConnectedCorrelator_nonneg_all_times heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont 0
    by_cases hC0_zero : sliceConnectedCorrelator N Lk β F 0 = 0
    · have hV0 : wilsonVariance N Lk β F = 0 := hvar0.trans hC0_zero
      have hfl0 : wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) = 0 := by
        have hfl_nn : 0 ≤ wilsonExpectation N Lk β
            (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) := by
          unfold wilsonExpectation
          exact div_nonneg
            (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
            (le_of_lt (partitionFunction_pos N Lk β))
        linarith
      have hC1_le : sliceConnectedCorrelator N Lk β F 1 ≤ sliceConnectedCorrelator N Lk β F 0 :=
        sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
          (by omega : 0 ≤ 1) (by omega : 1 ≤ Mfine)
      linarith
    · have hC0_pos : 0 < sliceConnectedCorrelator N Lk β F 0 :=
        lt_of_le_of_ne hC0_nn (Ne.symm hC0_zero)
      have hV1_ge :
          (sliceConnectedCorrelator N Lk β F 1) ^ 2 / sliceConnectedCorrelator N Lk β F 0 ≤
            wilsonVariance N Lk β (foldedTransfer Mfine 0 β F) := by
        rw [div_le_iff₀ hC0_pos]; nlinarith
      have hfl_le :
          wilsonExpectation N Lk β (fun U => (F U - foldedTransfer Mfine 0 β F U) ^ 2) ≤
            sliceConnectedCorrelator N Lk β F 0 -
              (sliceConnectedCorrelator N Lk β F 1) ^ 2 / sliceConnectedCorrelator N Lk β F 0 := by
        linarith [hpyth, hvar0, hV1_ge]
      have hquad :
          sliceConnectedCorrelator N Lk β F 0 -
              (sliceConnectedCorrelator N Lk β F 1) ^ 2 / sliceConnectedCorrelator N Lk β F 0 ≤
            2 * (sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F 1) := by
        have hne : sliceConnectedCorrelator N Lk β F 0 ≠ 0 := ne_of_gt hC0_pos
        have hdiff :
            2 * (sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F 1) -
              (sliceConnectedCorrelator N Lk β F 0 -
                (sliceConnectedCorrelator N Lk β F 1) ^ 2 / sliceConnectedCorrelator N Lk β F 0) =
              (sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F 1) ^ 2 /
                sliceConnectedCorrelator N Lk β F 0 := by
          field_simp [hne]; ring
        have hnn : 0 ≤ (sliceConnectedCorrelator N Lk β F 0 -
            sliceConnectedCorrelator N Lk β F 1) ^ 2 /
            sliceConnectedCorrelator N Lk β F 0 := div_nonneg (sq_nonneg _) (le_of_lt hC0_pos)
        linarith
      linarith
  have hdrop_fine : ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 * Mfine - 1 →
      ((2 : ℝ) ^ k) * (c_link / 2) ≤
        sliceConnectedCorrelator N Lk β F 0 - sliceConnectedCorrelator N Lk β F t := by
    intro t ht1 ht_hi
    have h1_ge_t : sliceConnectedCorrelator N Lk β F t ≤ sliceConnectedCorrelator N Lk β F 1 := by
      by_cases htM : t ≤ Mfine
      · exact sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
          ht1 htM
      · have hrefl :=
          (temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
            heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont).2.1 (show t ≤ Lk 0 by omega)
        rw [← hrefl]
        exact sliceConnectedCorrelator_unit_antitone heven_Lk0 hMfine2 hβ0 hF_zs hF_gauge hF_cont
          (by omega : 1 ≤ Lk 0 - t) (by omega : Lk 0 - t ≤ Mfine)
    linarith [hfluct_lb, hhalf_le1]
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) hβ0 hO_zs hO_gauge hO_cont
  have hdrop_coarse : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      ((2 : ℝ) ^ k) * (c_link / 2) ≤
        weightedConnectedCorrelator wk O 0 - weightedConnectedCorrelator wk O τ := by
    intro τ hτ1 hτ_hi
    rw [hm45_os.1.2.2 0, hm45_os.1.2.2 τ, Nat.mul_zero]
    have ht1 : 1 ≤ 2 ^ k * τ := by nlinarith
    have ht_hi : 2 ^ k * τ ≤ 2 * Mfine - 1 := by
      have h2Mf : 2 * Mfine = 2 ^ k * M 0 := by
        dsimp only [Mfine]; rw [heven_M 0]; ring
      have hM0_pos : 2 ≤ M 0 := hM2 0
      have hle_sub : 2 ^ k * τ ≤ 2 ^ k * (M 0 - 1) := Nat.mul_le_mul_left (2 ^ k) hτ_hi
      have hmul_sub : 2 ^ k * (M 0 - 1) = 2 ^ k * M 0 - 2 ^ k * 1 := Nat.mul_sub_left_distrib _ _ _
      omega
    exact hdrop_fine ht1 ht_hi
  have hvar_lb : ((2 : ℝ) ^ k) * (c_link / 2) ≤ weightedVariance wk O := by
    have hd1 := hdrop_coarse (τ := 1) le_rfl (by have := hM2 0; omega)
    have hC1_nn : 0 ≤ weightedConnectedCorrelator wk O 1 := hm45_os.2.1 1
    have hC0_var : weightedConnectedCorrelator wk O 0 = weightedVariance wk O := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero, ← hvar0]
    linarith
  exact ⟨hfluct_lb, hdrop_fine, hdrop_coarse, hvar_lb⟩

private theorem coarseCubic_coercivity_and_variance_sandwich_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_cub := zeroSliceCubicScalarPlaquette (N := N) y
    let F_cub : GaugeConfig N Lk → ℝ := O_cub ∘ pureRGDecimate k
    (1 / 2 : ℝ) ≤ weightedExpectation wk O_cub ∧
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N Lk β (fun U => (F_cub U - foldedTransfer Mfine 0 β F_cub U) ^ 2) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      coarseCubicGlueballVarianceConst N k / β ^ 2 ≤
        weightedConnectedCorrelator wk O_cub 0 - weightedConnectedCorrelator wk O_cub τ) ∧
    coarseCubicGlueballVarianceConst N k / β ^ 2 ≤ weightedVariance wk O_cub ∧
    weightedVariance wk O_cub ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk Mfine wk O_cub F_cub
  have hN1 : 1 ≤ N := by omega
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2m1_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hN2m1_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2m1_pos
  let ι3 := { q : Fin 3 × Fin 3 // q.1 < q.2 }
  have : Nonempty ι3 := ⟨⟨(0, 1), by decide⟩⟩
  have hcard3 : Fintype.card ι3 = 3 := by decide
  have hF_avg :
      F_cub = fun U =>
        (1 / (Fintype.card ι3 : ℝ)) *
          ∑ q : ι3,
            planarRectWilsonLoopRe (embedRGScaleSite k y) q.1.1.succ q.1.2.succ (2 ^ k) (2 ^ k) U := by
    funext U
    dsimp only [F_cub, O_cub, Function.comp_apply]
    rw [zeroSliceCubic_pureRGDecimate_eq_avg_m48 k hy0 U, hcard3]
    push_cast; rfl
  rcases multiRectAvg_mean_and_variance_bounds_m48 (N := N) hN k heven_M hMh2 hβ_thr hlogLs
    (fun _ : ι3 => embedRGScaleSite k y)
    (fun q : ι3 => q.1.1.succ) (fun q : ι3 => q.1.2.succ)
    (fun q => Fin.succ_lt_succ_iff.mpr q.2) with ⟨hmean_fine, hvar_fine⟩
  rw [← hF_avg] at hmean_fine hvar_fine
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
      (zeroSliceCubicScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceCubicScalarPlaquette y)
  have hcas_align : ∀ {μ ν : Fin 4}, μ < ν → ∀ x₀ : Site4D Lk,
      (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k)) ∧
      wilsonExpectation N Lk β
        (fun U => (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k) U - 1) ^ 2) ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 :=
    fun hμν x₀ =>
      (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
        hN k heven_M hMh2 hβ_thr hlogLs hμν x₀
  let c_link : ℝ := ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)
  have hc_nn : 0 ≤ c_link := by dsimp only [c_link]; positivity
  have hper_link : ∀ s : Fin (2 ^ k),
      c_link ≤
        (wilsonCovariance N Lk β F_cub
            (dsCasimirKernel β (singleSiteBackbone1Link_m48 k y s))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro s
    have hcov := coarseCubic_dsCasimirKernel_cov_formula_m48 (N := N) hN1 k hM2 β hy0 s
    dsimp only at hcov
    rw [hcov]
    let z₀ := embedRGScaleSite k y
    let S2 : ℝ :=
      wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k)) +
        wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k))
    have h1 : (1 / 2 : ℝ) ≤
        wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 2 (2 ^ k) (2 ^ k)) :=
      (hcas_align (by decide : (1 : Fin 4) < 2) z₀).1
    have h2 : (1 / 2 : ℝ) ≤
        wilsonExpectation N Lk β (planarRectWilsonLoopRe z₀ 1 3 (2 ^ k) (2 ^ k)) :=
      (hcas_align (by decide : (1 : Fin 4) < 3) z₀).1
    have hS2 : (1 : ℝ) ≤ S2 := by dsimp only [S2]; linarith
    have hS2_sq : (1 : ℝ) ≤ S2 ^ 2 := by nlinarith
    change c_link ≤ (-(1 / 3 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S2) ^ 2 /
      (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)
    have halg :
        (-(1 / 3 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S2) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
          S2 ^ 2 * c_link := by
      dsimp only [c_link]
      field_simp [hNr_ne, hN2m1_ne, hβ_ne]
      ring
    rw [halg]
    nlinarith
  rcases singleSiteBackbone1_fluct_and_drop_of_cov_sq_m48 hN k heven_M hMh2 hβ_pos hy0
    (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
    (zeroSliceCubicScalarPlaquette_gaugeTransform y)
    (continuous_zeroSliceCubicScalarPlaquette y)
    hc_nn hper_link with ⟨hfluct, _, hdrop_c, hvar_lb⟩
  have hconst_eq : ((2 : ℝ) ^ k) * (c_link / 2) =
      coarseCubicGlueballVarianceConst N k / β ^ 2 := by
    dsimp only [c_link, coarseCubicGlueballVarianceConst]
    field_simp [hNr_ne, hβ_ne]
    ring
  rw [hconst_eq] at hvar_lb
  exact ⟨hm45_os.1.1.symm ▸ hmean_fine, hfluct,
    fun hτ1 hτ_hi => hconst_eq ▸ hdrop_c hτ1 hτ_hi,
    hvar_lb, hm45_os.1.2.1.symm ▸ hvar_fine⟩

private theorem coarseOctahedral_coercivity_and_variance_sandwich_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let Mfine := 2 ^ k * M_half 0
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let O_oct := zeroSliceOctahedralScalarPlaquette (N := N) y
    let F_oct : GaugeConfig N Lk → ℝ := O_oct ∘ pureRGDecimate k
    (1 / 2 : ℝ) ≤ weightedExpectation wk O_oct ∧
    ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
      wilsonExpectation N Lk β (fun U => (F_oct U - foldedTransfer Mfine 0 β F_oct U) ^ 2) ∧
    (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
      coarseOctahedralGlueballVarianceConst N k / β ^ 2 ≤
        weightedConnectedCorrelator wk O_oct 0 - weightedConnectedCorrelator wk O_oct τ) ∧
    coarseOctahedralGlueballVarianceConst N k / β ^ 2 ≤ weightedVariance wk O_oct ∧
    weightedVariance wk O_oct ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk Mfine wk O_oct F_oct
  have hN1 : 1 ≤ N := by omega
  have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
  have hβ_pos : 0 < β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2m1_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hN2m1_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hN2m1_pos
  have : Nonempty CloverIdx := ⟨(⟨(0, 1), by decide⟩, false, false)⟩
  have hF_avg :
      F_oct = fun U =>
        (1 / (Fintype.card CloverIdx : ℝ)) *
          ∑ c : CloverIdx,
            planarRectWilsonLoopRe (embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
              c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k) U := by
    funext U
    dsimp only [F_oct, O_oct, Function.comp_apply]
    rw [zeroSliceOctahedral_pureRGDecimate_eq_avg_m48 k y U, card_cloverIdx]
    push_cast; rfl
  rcases multiRectAvg_mean_and_variance_bounds_m48 (N := N) hN k heven_M hMh2 hβ_thr hlogLs
    (fun c : CloverIdx => embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
    (fun c : CloverIdx => c.1.1.1.succ) (fun c : CloverIdx => c.1.1.2.succ)
    (fun c => Fin.succ_lt_succ_iff.mpr c.1.2) with ⟨hmean_fine, hvar_fine⟩
  rw [← hF_avg] at hmean_fine hvar_fine
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k (heven_M 0) (hMh2 0) (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceOctahedralScalarPlaquette y)
  have hcas_align : ∀ {μ ν : Fin 4}, μ < ν → ∀ x₀ : Site4D Lk,
      (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k)) ∧
      wilsonExpectation N Lk β
        (fun U => (planarRectWilsonLoopRe x₀ μ ν (2 ^ k) (2 ^ k) U - 1) ^ 2) ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 :=
    fun hμν x₀ =>
      (planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
        hN k heven_M hMh2 hβ_thr hlogLs hμν x₀
  let c_link : ℝ := ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)
  have hc_nn : 0 ≤ c_link := by dsimp only [c_link]; positivity
  have hper_link : ∀ s : Fin (2 ^ k),
      c_link ≤
        (wilsonCovariance N Lk β F_oct
            (dsCasimirKernel β (singleSiteBackbone1Link_m48 k y s))) ^ 2 /
          (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) := by
    intro s
    have hcov := coarseOctahedral_dsCasimirKernel_cov_formula_m48 (N := N) hN1 k hM2 β hy0 s
    dsimp only at hcov
    rw [hcov]
    let c12_ff : CloverIdx := (⟨(0, 1), by decide⟩, false, false)
    let c12_ft : CloverIdx := (⟨(0, 1), by decide⟩, false, true)
    let c13_ff : CloverIdx := (⟨(0, 2), by decide⟩, false, false)
    let c13_ft : CloverIdx := (⟨(0, 2), by decide⟩, false, true)
    let W_of : CloverIdx → GaugeConfig N Lk → ℝ := fun c =>
      planarRectWilsonLoopRe (embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
        c.1.1.1.succ c.1.1.2.succ (2 ^ k) (2 ^ k)
    let S4 : ℝ :=
      wilsonExpectation N Lk β (W_of c12_ff) +
        wilsonExpectation N Lk β (W_of c12_ft) +
        wilsonExpectation N Lk β (W_of c13_ff) +
        wilsonExpectation N Lk β (W_of c13_ft)
    have h1 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (W_of c12_ff) :=
      (hcas_align (Fin.succ_lt_succ_iff.mpr c12_ff.1.2) _).1
    have h2 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (W_of c12_ft) :=
      (hcas_align (Fin.succ_lt_succ_iff.mpr c12_ft.1.2) _).1
    have h3 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (W_of c13_ff) :=
      (hcas_align (Fin.succ_lt_succ_iff.mpr c13_ff.1.2) _).1
    have h4 : (1 / 2 : ℝ) ≤ wilsonExpectation N Lk β (W_of c13_ft) :=
      (hcas_align (Fin.succ_lt_succ_iff.mpr c13_ft.1.2) _).1
    have hS4 : (2 : ℝ) ≤ S4 := by dsimp only [S4]; linarith
    have hS4_sq : (4 : ℝ) ≤ S4 ^ 2 := by nlinarith
    change c_link ≤ (-(1 / 12 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S4) ^ 2 /
      (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2)
    have halg :
        (-(1 / 12 : ℝ) * (((N : ℝ) ^ 2 - 1) / (N : ℝ)) * S4) ^ 2 /
            (288 * ((N : ℝ) ^ 2 - 1) * β ^ 2) =
          (S4 ^ 2 / 4) * c_link := by
      dsimp only [c_link]
      field_simp [hNr_ne, hN2m1_ne, hβ_ne]
      ring
    rw [halg]
    have h1le : (1 : ℝ) ≤ S4 ^ 2 / 4 := by linarith
    calc c_link = 1 * c_link := (one_mul _).symm
      _ ≤ (S4 ^ 2 / 4) * c_link := mul_le_mul_of_nonneg_right h1le hc_nn
  rcases singleSiteBackbone1_fluct_and_drop_of_cov_sq_m48 hN k heven_M hMh2 hβ_pos hy0
    (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
    (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
    (continuous_zeroSliceOctahedralScalarPlaquette y)
    hc_nn hper_link with ⟨hfluct, _, hdrop_c, hvar_lb⟩
  have hconst_eq : ((2 : ℝ) ^ k) * (c_link / 2) =
      coarseOctahedralGlueballVarianceConst N k / β ^ 2 := by
    dsimp only [c_link, coarseOctahedralGlueballVarianceConst]
    field_simp [hNr_ne, hβ_ne]
    ring
  rw [hconst_eq] at hvar_lb
  exact ⟨hm45_os.1.1.symm ▸ hmean_fine, hfluct,
    fun hτ1 hτ_hi => hconst_eq ▸ hdrop_c hτ1 hτ_hi,
    hvar_lb, hm45_os.1.2.1.symm ▸ hvar_fine⟩

/-! ### Multi-Loop Localized Spatial-Box Bochner–Fourier Inequality (`0` `Real.log β ≤ L`!) -/

private theorem sun_inv_entry_eq_star_m48 {N : ℕ} (W : SUN N) (i j : Fin N) :
    ((W⁻¹).1 i j) = star (W.1 j i) := by
  have hu : W.1 * star W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hinv : (W⁻¹).1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
  have hmat : (W⁻¹).1 = star W.1 := by
    calc (W⁻¹).1 = (W⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (W⁻¹).1 * (W.1 * star W.1) := by rw [hu]
      _ = ((W⁻¹).1 * W.1) * star W.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * star W.1 := by rw [hinv]
      _ = star W.1 := Matrix.one_mul _
  rw [hmat, Matrix.star_apply]

private theorem pcOfZeroSliceLink_inj_m48 {L : Fin 4 → ℕ} (Mf : ℕ)
    {y₁ y₂ : Site4D L} {hy1 : y₁ 0 = 0} {hy2 : y₂ 0 = 0}
    {μ₁ μ₂ : Fin 4} {hμ1 : μ₁ ≠ 0} {hμ2 : μ₂ ≠ 0}
    (heq : pcOfZeroSliceLink Mf y₁ hy1 hμ1 = pcOfZeroSliceLink Mf y₂ hy2 hμ2) :
    (y₁, μ₁) = (y₂, μ₂) := by
  have h1 : (pcOfZeroSliceLink Mf y₁ hy1 hμ1).1.1.1 =
      (pcOfZeroSliceLink Mf y₂ hy2 hμ2).1.1.1 :=
    congrArg (fun pc : CrossingPlaqSub Mf L => pc.1.1.1) heq
  have h2 : (pcOfZeroSliceLink Mf y₁ hy1 hμ1).1.1.2.2 =
      (pcOfZeroSliceLink Mf y₂ hy2 hμ2).1.1.2.2 :=
    congrArg (fun pc : CrossingPlaqSub Mf L => pc.1.1.2.2) heq
  exact Prod.ext h1 h2

private theorem signedLinkEval_entry_cPart_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    {S : Finset (CrossingPlaqSub Mf L)} [DecidableEq (SubCrossEntryIdx N Mf L S)]
    (step : Link4D L × Bool) (he0 : step.1.1 0 = 0) (heμ : step.1.2 ≠ 0)
    (hpc : pcOfZeroSliceLink Mf step.1.1 he0 heμ ∈ S)
    (i j : Fin N) (p : Fin 2) :
    ∃ (sgn : ℝ) (γ : SubCrossEntryIdx N Mf L S),
      |sgn| = 1 ∧
      γ.1.1 = pcOfZeroSliceLink Mf step.1.1 he0 heμ ∧
      ∀ uP : LinkPosSub Mf L → SUN N,
        cPart p
          ((signedLinkEval_m48
              (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) step).1 i j) =
          sgn * subCrossEntryFn heven hMf2 γ uP := by
  rcases step with ⟨⟨y, μ⟩, inv⟩
  dsimp only at he0 heμ hpc ⊢
  let pc := pcOfZeroSliceLink Mf y he0 heμ
  cases inv
  · refine ⟨1, (⟨pc, hpc⟩, i, j, p), by norm_num, rfl, fun uP => ?_⟩
    unfold signedLinkEval_m48 subCrossEntryFn crossEntryFn
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ]
  · by_cases hp0 : p = 0
    · subst hp0
      refine ⟨1, (⟨pc, hpc⟩, j, i, 0), by norm_num, rfl, fun uP => ?_⟩
      unfold signedLinkEval_m48 subCrossEntryFn crossEntryFn
      simp only [↓reduceIte, one_mul]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ, sun_inv_entry_eq_star_m48]
      dsimp only [pc]; simp [cPart]
    · have hp1 : p = 1 := by fin_cases p <;> tauto
      subst hp1
      refine ⟨-1, (⟨pc, hpc⟩, j, i, 1), by norm_num, rfl, fun uP => ?_⟩
      unfold signedLinkEval_m48 subCrossEntryFn crossEntryFn
      simp only [↓reduceIte]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hMf2 uP y he0 heμ, sun_inv_entry_eq_star_m48]
      dsimp only [pc]; simp [cPart]

private theorem signedLinkProd_entry_monomial_expansion_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) [DecidableEq (SubCrossEntryIdx N Mf L S)] :
    ∀ (l : List (Link4D L × Bool)),
      l ≠ [] →
      (l.map Prod.fst).Nodup →
      (∀ s ∈ l, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
        pcOfZeroSliceLink Mf s.1.1 he0 heμ ∈ S) →
      ∀ (i₀ j₀ : Fin N) (p : Fin 2),
        ∃ terms : List (ℝ × Finset (SubCrossEntryIdx N Mf L S)),
          terms.length ≤ (2 * N) ^ (l.length - 1) ∧
          (∀ t ∈ terms,
            |t.1| = 1 ∧
            t.2.card = l.length ∧
            ∀ γ ∈ t.2, ∃ s ∈ l, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
              γ.1.1 = pcOfZeroSliceLink Mf s.1.1 he0 heμ) ∧
          ∀ uP : LinkPosSub Mf L → SUN N,
            cPart p
              ((signedLinkProd_m48
                  (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) l).1 i₀ j₀) =
              (terms.map (fun t =>
                t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
      intro _ hnd hmemS i₀ j₀ p
      rcases hmemS s List.mem_cons_self with ⟨hs0, hsμ, hspc⟩
      by_cases hrest_nil : rest = []
      · subst hrest_nil
        rcases signedLinkEval_entry_cPart_m48 heven hMf2 s hs0 hsμ hspc i₀ j₀ p with
          ⟨sgn, γ₀, hsgn, hγpc, heval⟩
        refine ⟨[(sgn, {γ₀})], by simp, ?_, ?_⟩
        · intro t ht
          rw [List.mem_singleton] at ht; subst ht
          refine ⟨hsgn, Finset.card_singleton γ₀, fun γ hγ => ?_⟩
          rw [Finset.mem_singleton] at hγ; subst hγ
          exact ⟨s, List.mem_cons_self, hs0, hsμ, hγpc⟩
        · intro uP
          simp only [signedLinkProd_m48, mul_one, List.map_cons, List.map_nil,
            Finset.prod_singleton, List.sum_cons, List.sum_nil, add_zero]
          exact heval uP
      · rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hs_not_in_rest, hnd_rest⟩
        have hmem_rest : ∀ s' ∈ rest, ∃ (he0 : s'.1.1 0 = 0) (heμ : s'.1.2 ≠ 0),
            pcOfZeroSliceLink Mf s'.1.1 he0 heμ ∈ S :=
          fun s' hs' => hmemS s' (List.mem_cons_of_mem s hs')
        choose sgnA0 γA0 hsgnA0 hpcA0 hevalA0 using fun k : Fin N =>
          signedLinkEval_entry_cPart_m48 heven hMf2 s hs0 hsμ hspc i₀ k 0
        choose sgnA1 γA1 hsgnA1 hpcA1 hevalA1 using fun k : Fin N =>
          signedLinkEval_entry_cPart_m48 heven hMf2 s hs0 hsμ hspc i₀ k 1
        choose T0 hlenT0 hpropT0 hevalT0 using fun k : Fin N =>
          ih hrest_nil hnd_rest hmem_rest k j₀ 0
        choose T1 hlenT1 hpropT1 hevalT1 using fun k : Fin N =>
          ih hrest_nil hnd_rest hmem_rest k j₀ 1
        let mkPairList : Fin N → List (ℝ × Finset (SubCrossEntryIdx N Mf L S)) := fun k =>
          if p = 0 then
            (T0 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2))
          else
            (T1 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T0 k).map (fun t => (sgnA1 k * t.1, insert (γA1 k) t.2))
        let allTerms := (List.finRange N).flatMap mkPairList
        have hnot_mem_J : ∀ (γh : SubCrossEntryIdx N Mf L S),
            γh.1.1 = pcOfZeroSliceLink Mf s.1.1 hs0 hsμ →
            ∀ {J : Finset (SubCrossEntryIdx N Mf L S)},
              (∀ γ ∈ J, ∃ s' ∈ rest, ∃ (he0 : s'.1.1 0 = 0) (heμ : s'.1.2 ≠ 0),
                γ.1.1 = pcOfZeroSliceLink Mf s'.1.1 he0 heμ) →
              γh ∉ J := by
          intro γh hγh J hJ hmem
          rcases hJ γh hmem with ⟨s', hs'_mem, he0', heμ', hpc'⟩
          have hlink_eq : (s.1.1, s.1.2) = (s'.1.1, s'.1.2) :=
            pcOfZeroSliceLink_inj_m48 Mf (hγh.symm.trans hpc')
          have hfst_eq : s.1 = s'.1 := Prod.ext (congrArg Prod.fst hlink_eq)
            (congrArg Prod.snd hlink_eq)
          exact hs_not_in_rest (hfst_eq ▸ List.mem_map_of_mem (f := Prod.fst) hs'_mem)
        refine ⟨allTerms, ?_, ?_, ?_⟩
        · have hrest_pos : 1 ≤ rest.length := List.length_pos_iff.mpr hrest_nil
          have hpair_len : ∀ k : Fin N, (mkPairList k).length ≤ 2 * (2 * N) ^ (rest.length - 1) := by
            intro k; dsimp only [mkPairList]
            by_cases hp0 : p = 0 <;>
              { simp only [hp0, ↓reduceIte, List.length_append, List.length_map]
                have h0 := hlenT0 k; have h1 := hlenT1 k; omega }
          have hflat_le :
              ∀ ks : List (Fin N),
                (ks.flatMap mkPairList).length ≤ ks.length * (2 * (2 * N) ^ (rest.length - 1)) := by
            intro ks
            induction ks with
            | nil => simp
            | cons k ks' ihk =>
                simp only [List.flatMap_cons, List.length_append, List.length_cons]
                have hk := hpair_len k; nlinarith
          have htot := hflat_le (List.finRange N)
          rw [List.length_finRange] at htot
          calc allTerms.length
              ≤ N * (2 * (2 * N) ^ (rest.length - 1)) := htot
            _ = (2 * N) * (2 * N) ^ (rest.length - 1) := by ring
            _ = (2 * N) ^ ((rest.length - 1) + 1) := (pow_succ' (2 * N) (rest.length - 1)).symm
            _ = (2 * N) ^ ((s :: rest).length - 1) := by
                congr 1; simp only [List.length_cons]; omega
        · intro t ht
          dsimp only [allTerms] at ht
          rw [List.mem_flatMap] at ht
          rcases ht with ⟨k, _, htk⟩
          dsimp only [mkPairList] at htk
          by_cases hp0 : p = 0 <;>
            simp only [hp0, ↓reduceIte, List.mem_append, List.mem_map] at htk
          · rcases htk with ⟨t₀, ht₀, rfl⟩ | ⟨t₁, ht₁, rfl⟩
            · rcases hpropT0 k t₀ ht₀ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA0 k) (hpcA0 k) hdom
              refine ⟨by rw [abs_mul, hsgnA0 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases hpropT1 k t₁ ht₁ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA1 k) (hpcA1 k) hdom
              refine ⟨by rw [abs_neg, abs_mul, hsgnA1 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
          · rcases htk with ⟨t₁, ht₁, rfl⟩ | ⟨t₀, ht₀, rfl⟩
            · rcases hpropT1 k t₁ ht₁ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA0 k) (hpcA0 k) hdom
              refine ⟨by rw [abs_mul, hsgnA0 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases hpropT0 k t₀ ht₀ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA1 k) (hpcA1 k) hdom
              refine ⟨by rw [abs_mul, hsgnA1 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
        · intro uP
          let U1 := timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))
          let fEval : ℝ × Finset (SubCrossEntryIdx N Mf L S) → ℝ := fun t =>
            t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP
          have hflat_sum :
              ∀ ks : List (Fin N),
                ((ks.flatMap mkPairList).map fEval).sum =
                  (ks.map (fun k => ((mkPairList k).map fEval).sum)).sum := by
            intro ks
            induction ks with
            | nil => simp
            | cons k ks' ihk =>
                simp [List.flatMap_cons, List.map_append, List.sum_append, ihk]
          have hmul_sum :
              ∀ (c : ℝ) (γh : SubCrossEntryIdx N Mf L S)
                (ts : List (ℝ × Finset (SubCrossEntryIdx N Mf L S))),
                (∀ t ∈ ts, γh ∉ t.2) →
                ((ts.map (fun t => (c * t.1, insert γh t.2))).map fEval).sum =
                  (c * subCrossEntryFn heven hMf2 γh uP) * (ts.map fEval).sum := by
            intro c γh ts hnm_ts
            induction ts with
            | nil => simp
            | cons t₀ ts' iht =>
                have hnm₀ : γh ∉ t₀.2 := hnm_ts t₀ List.mem_cons_self
                have hnm_rest : ∀ t ∈ ts', γh ∉ t.2 :=
                  fun t ht => hnm_ts t (List.mem_cons_of_mem t₀ ht)
                simp only [List.map_cons, List.sum_cons, iht hnm_rest]
                dsimp only [fEval]; rw [Finset.prod_insert hnm₀]; ring
          have hpair_eval : ∀ k : Fin N,
              ((mkPairList k).map fEval).sum =
                cPart p (((signedLinkEval_m48 U1 s).1 i₀ k) *
                  ((signedLinkProd_m48 U1 rest).1 k j₀)) := by
            intro k
            have hnm00 : ∀ t ∈ T0 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hpropT0 k t ht).2.2
            have hnm11 : ∀ t ∈ T1 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hpropT1 k t ht).2.2
            have hnm01 : ∀ t ∈ T1 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hpropT1 k t ht).2.2
            have hnm10 : ∀ t ∈ T0 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hpropT0 k t ht).2.2
            dsimp only [mkPairList]
            by_cases hp0 : p = 0
            · subst hp0
              simp only [↓reduceIte, List.map_append, List.sum_append]
              have hneg_eq :
                  (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2)) =
                    (T1 k).map (fun t => ((-sgnA1 k) * t.1, insert (γA1 k) t.2)) := by
                refine List.map_congr_left fun t _ => Prod.ext (by ring) rfl
              rw [hneg_eq,
                hmul_sum (sgnA0 k) (γA0 k) (T0 k) hnm00,
                hmul_sum (-sgnA1 k) (γA1 k) (T1 k) hnm11]
              have ha0 := hevalA0 k uP; have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP; have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1]
              have hneg_mul : (-sgnA1 k) * subCrossEntryFn heven hMf2 (γA1 k) uP =
                  -(sgnA1 k * subCrossEntryFn heven hMf2 (γA1 k) uP) := by ring
              rw [hneg_mul, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_re]
              ring
            · have hp1 : p = 1 := by fin_cases p <;> tauto
              subst hp1
              simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte,
                List.map_append, List.sum_append,
                hmul_sum (sgnA0 k) (γA0 k) (T1 k) hnm01,
                hmul_sum (sgnA1 k) (γA1 k) (T0 k) hnm10]
              have ha0 := hevalA0 k uP; have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP; have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_im]
          dsimp only [allTerms]
          rw [hflat_sum]
          have hmap_congr :
              (List.finRange N).map (fun k => ((mkPairList k).map fEval).sum) =
                (List.finRange N).map (fun k =>
                  cPart p (((signedLinkEval_m48 U1 s).1 i₀ k) *
                    ((signedLinkProd_m48 U1 rest).1 k j₀))) :=
            List.map_congr_left fun k _ => hpair_eval k
          rw [hmap_congr, ← Fin.sum_univ_def]
          change cPart p (((signedLinkEval_m48 U1 s * signedLinkProd_m48 U1 rest).1) i₀ j₀) = _
          have hval : (signedLinkEval_m48 U1 s * signedLinkProd_m48 U1 rest).1 i₀ j₀ =
              ∑ k : Fin N, (signedLinkEval_m48 U1 s).1 i₀ k * (signedLinkProd_m48 U1 rest).1 k j₀ :=
            Matrix.mul_apply
          rw [hval]
          by_cases hp0 : p = 0
          · subst hp0; simp [cPart, Complex.re_sum]
          · have hp1 : p = 1 := by fin_cases p <;> tauto
            subst hp1; simp [cPart, Complex.im_sum]

private theorem restPair_one_add_m48 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ)
    {g₁ g₂ : (LinkPosSub Mf L → SUN N) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => g₁ uP + g₂ uP) =
      restPair heven hMf2 S β (fun _ => 1) g₁ + restPair heven hMf2 S β (fun _ => 1) g₂ := by
  let μP : Measure (LinkPosSub Mf L → SUN N) := Measure.pi fun _ => sunHaar N
  have hker := continuous_restKernel (N := N) heven hMf2 S β
  have hi₁ : Integrable (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
      restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m48 hker
      (continuous_const_mul_fn_m48 1 (hg₁.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
      restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m48 hker
      (continuous_const_mul_fn_m48 1 (hg₂.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1))) =
      fun q =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1) +
          restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1) := by
    funext q; ring
  change (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1)) ∂(μP.prod μP)) /
      partitionFunction N L β =
    (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * g₁ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β +
    (∫ q, restKernel heven hMf2 S β q.1 q.2 * (1 * g₂ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β
  rw [hpt, integral_add hi₁ hi₂, add_div]

private theorem restPair_one_const_mul_m48 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β c : ℝ)
    (g : (LinkPosSub Mf L → SUN N) → ℝ) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => c * g uP) =
      c * restPair heven hMf2 S β (fun _ => 1) g := by
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub Mf L → SUN N) × (LinkPosSub Mf L → SUN N) =>
        restKernel heven hMf2 S β q.1 q.2 * (1 * (c * g q.1))) =
      fun q => c * (restKernel heven hMf2 S β q.1 q.2 * (1 * g q.1)) := by
    funext q; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private theorem restPair_one_zero_m48 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ) :
    restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 0) = 0 := by
  unfold restPair; simp only [mul_zero, integral_zero, zero_div]

private theorem restPair_one_finset_sum_m48 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) (β : ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → (LinkPosSub Mf L → SUN N) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    restPair heven hMf2 S β (fun _ => 1) (fun uP => ∑ i ∈ s, g i uP) =
      ∑ i ∈ s, restPair heven hMf2 S β (fun _ => 1) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact restPair_one_zero_m48 heven hMf2 S β
  | insert a s ha ih =>
      have ha_c : Continuous (g a) := hg a (Finset.mem_insert_self a s)
      have hs_c : Continuous (fun uP => ∑ i ∈ s, g i uP) :=
        continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hfn : (fun uP => ∑ i ∈ insert a s, g i uP) =
          fun uP => g a uP + ∑ i ∈ s, g i uP := by
        funext uP; exact Finset.sum_insert ha
      rw [hfn, restPair_one_add_m48 heven hMf2 S β ha_c hs_c,
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem abs_restPair_monomial_list_le_m48
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {Mf : ℕ} (heven : L 0 = 2 * Mf) (hMf2 : 2 ≤ Mf)
    (S : Finset (CrossingPlaqSub Mf L)) [DecidableEq (SubCrossEntryIdx N Mf L S)]
    {β : ℝ} (hβ : 2 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (P : ℕ) :
    let H : (LinkPosSub Mf L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    let BaseB : ℝ :=
      Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N L β O 1
    ∀ terms : List (ℝ × Finset (SubCrossEntryIdx N Mf L S)),
      (∀ t ∈ terms, |t.1| = 1 ∧ t.2.card = P) →
      Continuous (fun uP =>
        (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP) ∧
      |restPair heven hMf2 S β (fun _ => 1)
          (fun uP =>
            (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP)| ≤
        (terms.length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
  intro H BaseB terms
  have hH_cont : Continuous H :=
    continuous_sub_fn_m48
      (hO_cont.comp ((continuous_timeShiftConfig 1).comp
        (continuous_pairLinkCfg_one heven hMf2)))
      continuous_const
  induction terms with
  | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, zero_mul, List.length_nil, Nat.cast_zero]
      refine ⟨continuous_const, ?_⟩
      rw [restPair_one_zero_m48, abs_zero]
  | cons t₀ rest ih =>
      intro hprop
      have ht₀ : |t₀.1| = 1 ∧ t₀.2.card = P := hprop t₀ List.mem_cons_self
      rcases ih (fun t ht => hprop t (List.mem_cons_of_mem t₀ ht)) with ⟨hrest_c, hrest_bd⟩
      let m₀ : (LinkPosSub Mf L → SUN N) → ℝ :=
        fun uP => (∏ γ ∈ t₀.2, subCrossEntryFn heven hMf2 γ uP) * H uP
      have hm₀_c : Continuous m₀ :=
        continuous_mul_fn_m48
          (continuous_finsetProd _ fun γ _ => continuous_subCrossEntryFn heven hMf2 γ)
          hH_cont
      have hhead_c : Continuous (fun uP => t₀.1 * m₀ uP) :=
        continuous_const_mul_fn_m48 t₀.1 hm₀_c
      have hfn :
          (fun uP =>
            (((t₀ :: rest).map
              (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP) =
          fun uP => t₀.1 * m₀ uP +
            ((rest.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP := by
        funext uP; simp only [List.map_cons, List.sum_cons]; dsimp only [m₀]; ring
      rw [hfn]
      refine ⟨continuous_add_fn_m48 hhead_c hrest_c, ?_⟩
      rw [restPair_one_add_m48 heven hMf2 S β hhead_c hrest_c,
        restPair_one_const_mul_m48 heven hMf2 S β t₀.1 m₀]
      have hboch :
          (restPair heven hMf2 S β (fun _ => 1) m₀) ^ 2 ≤
            Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ t₀.2.card *
              β ^ (N ^ 2 * S.card) *
              restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 1) *
              sliceConnectedCorrelator N L β O 1 :=
        restPair_one_monomial_sq_le_bochner hN heven hMf2 S hβ hO hO_gauge hO_cont t₀.2
      have hboch_eq :
          Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ t₀.2.card *
              β ^ (N ^ 2 * S.card) *
              restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 1) *
              sliceConnectedCorrelator N L β O 1 =
            ((2 * (N : ℝ)) ^ P) * BaseB := by
        rw [ht₀.2]; dsimp only [BaseB]; ring
      rw [hboch_eq] at hboch
      have hhead_abs :
          |t₀.1 * restPair heven hMf2 S β (fun _ => 1) m₀| ≤
            Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
        rw [abs_mul, ht₀.1, one_mul]
        exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hboch)
      calc |t₀.1 * restPair heven hMf2 S β (fun _ => 1) m₀ +
              restPair heven hMf2 S β (fun _ => 1)
                (fun uP =>
                  ((rest.map
                    (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP)|
          ≤ |t₀.1 * restPair heven hMf2 S β (fun _ => 1) m₀| +
              |restPair heven hMf2 S β (fun _ => 1)
                (fun uP =>
                  ((rest.map
                    (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum) * H uP)| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) +
              (rest.length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) :=
            add_le_add hhead_abs hrest_bd
        _ = ((t₀ :: rest).length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private def rectLoopCrossSet_m48 {L : Fin 4 → ℕ} (Mf : ℕ) [DecidableEq (CrossingPlaqSub Mf L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    Finset (CrossingPlaqSub Mf L) :=
  ((Finset.range R).image (fun i =>
      pcOfZeroSliceLink Mf (shiftSiteN x₀ μ i)
        (by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0]) hμ0)) ∪
  ((Finset.range T).image (fun j =>
      pcOfZeroSliceLink Mf (shiftSiteN (shiftSiteN x₀ μ R) ν j)
        (by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm,
              shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0]) hν0)) ∪
  ((Finset.range R).image (fun i =>
      pcOfZeroSliceLink Mf (shiftSiteN (shiftSiteN x₀ ν T) μ i)
        (by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm,
              shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0]) hμ0)) ∪
  ((Finset.range T).image (fun j =>
      pcOfZeroSliceLink Mf (shiftSiteN x₀ ν j)
        (by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0]) hν0))

private theorem card_rectLoopCrossSet_le_m48 {L : Fin 4 → ℕ} (Mf : ℕ)
    [DecidableEq (CrossingPlaqSub Mf L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    (rectLoopCrossSet_m48 Mf x₀ hx0 hμ0 hν0 R T).card ≤ 2 * (R + T) := by
  let A₁ : Finset (CrossingPlaqSub Mf L) := (Finset.range R).image (fun i =>
    pcOfZeroSliceLink Mf (shiftSiteN x₀ μ i)
      (by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0]) hμ0)
  let A₂ : Finset (CrossingPlaqSub Mf L) := (Finset.range T).image (fun j =>
    pcOfZeroSliceLink Mf (shiftSiteN (shiftSiteN x₀ μ R) ν j)
      (by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm,
            shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0]) hν0)
  let A₃ : Finset (CrossingPlaqSub Mf L) := (Finset.range R).image (fun i =>
    pcOfZeroSliceLink Mf (shiftSiteN (shiftSiteN x₀ ν T) μ i)
      (by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm,
            shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0]) hμ0)
  let A₄ : Finset (CrossingPlaqSub Mf L) := (Finset.range T).image (fun j =>
    pcOfZeroSliceLink Mf (shiftSiteN x₀ ν j)
      (by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0]) hν0)
  change (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card ≤ 2 * (R + T)
  have h1 : A₁.card ≤ R := le_trans Finset.card_image_le (by simp)
  have h2 : A₂.card ≤ T := le_trans Finset.card_image_le (by simp)
  have h3 : A₃.card ≤ R := le_trans Finset.card_image_le (by simp)
  have h4 : A₄.card ≤ T := le_trans Finset.card_image_le (by simp)
  have u12 : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card := Finset.card_union_le _ _
  have u123 : (A₁ ∪ A₂ ∪ A₃).card ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
  have u1234 : (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card ≤ (A₁ ∪ A₂ ∪ A₃).card + A₄.card :=
    Finset.card_union_le _ _
  omega

private theorem rectBoundaryList_pc_mem_rectLoopCrossSet_m48 {L : Fin 4 → ℕ} (Mf : ℕ)
    [DecidableEq (CrossingPlaqSub Mf L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    ∀ s ∈ rectBoundaryList_m48 x₀ μ ν R T,
      ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
        pcOfZeroSliceLink Mf s.1.1 he0 heμ ∈ rectLoopCrossSet_m48 Mf x₀ hx0 hμ0 hν0 R T := by
  intro s hs
  have hfst : s.1 ∈ (rectBoundaryList_m48 x₀ μ ν R T).map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) hs
  unfold rectBoundaryList_m48 at hfst
  simp only [List.map_append, map_fst_reverseInvList_m48, List.mem_append,
    List.mem_reverse, mem_map_fst_forwardEdgeList_m48] at hfst
  rcases hfst with (⟨i, hi, h1⟩ | ⟨j, hj, h2⟩) | (⟨i, hi, h3⟩ | ⟨j, hj, h4⟩)
  · rw [h1]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0], hμ0, ?_⟩
    unfold rectLoopCrossSet_m48
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)))
  · rw [h2]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm,
      shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm, hx0], hν0, ?_⟩
    unfold rectLoopCrossSet_m48
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))
  · rw [h3]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m48 _ μ 0 hμ0.symm,
      shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0], hμ0, ?_⟩
    unfold rectLoopCrossSet_m48
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  · rw [h4]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m48 _ ν 0 hν0.symm, hx0], hν0, ?_⟩
    unfold rectLoopCrossSet_m48
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

private theorem rectLoopCrossSet_zeroSlice_and_isAxisBlock_m48
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (Mf : ℕ)
    [DecidableEq (CrossingPlaqSub Mf L)]
    (z_anc x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμν : μ ≠ ν)
    (b_len M_off : ℕ)
    (hfit : ∀ j : Fin 3, M_off + b_len < L j.succ)
    (hoff : ∀ j : Fin 3, ∃ off_j ≤ M_off, x₀ j.succ - z_anc j.succ = (off_j : ZMod (L j.succ))) :
    ∀ pc ∈ rectLoopCrossSet_m48 Mf x₀ hx0 hμ0 hν0 b_len b_len,
      pc.1.1.1 0 = 0 ∧
      ∀ j : Fin 3,
        IsAxisBlockPlaquette j.succ (M_off + b_len + 1)
          ((plaquetteTranslateEquiv L z_anc).symm pc.1) := by
  intro pc hpc
  have hcheck :
      ∀ (w : Site4D L) (hw0 : w 0 = 0) (ρ : Fin 4) (hρ0 : ρ ≠ 0),
        (∀ j : Fin 3,
          if ρ = j.succ then ∃ t < b_len, w j.succ - x₀ j.succ = (t : ZMod (L j.succ))
          else ∃ t ≤ b_len, w j.succ - x₀ j.succ = (t : ZMod (L j.succ))) →
        (pcOfZeroSliceLink Mf w hw0 hρ0).1.1.1 0 = 0 ∧
        ∀ j : Fin 3,
          IsAxisBlockPlaquette j.succ (M_off + b_len + 1)
            ((plaquetteTranslateEquiv L z_anc).symm (pcOfZeroSliceLink Mf w hw0 hρ0).1) := by
    intro w hw0 ρ hρ0 hwt
    refine ⟨hw0, fun j => ?_⟩
    rcases hoff j with ⟨off_j, hoff_le, hoff_eq⟩
    have hfit_j := hfit j
    let q' := (plaquetteTranslateEquiv L z_anc).symm (pcOfZeroSliceLink Mf w hw0 hρ0).1
    have hq_site : (q'.1.1 j.succ).val = (w j.succ - z_anc j.succ).val := by
      change (siteTranslate (-z_anc) w j.succ).val = (w j.succ - z_anc j.succ).val
      simp [siteTranslate, sub_eq_add_neg]
    have hq_d1 : q'.1.2.1 = 0 := rfl
    have hq_d2 : q'.1.2.2 = ρ := rfl
    have h0_ne : (0 : Fin 4) ≠ j.succ := (Fin.succ_ne_zero j).symm
    change IsAxisBlockPlaquette j.succ (M_off + b_len + 1) q'
    unfold IsAxisBlockPlaquette
    rw [hq_site, hq_d1, hq_d2]
    have hw_j := hwt j
    by_cases hρj : ρ = j.succ
    · simp only [h0_ne, hρj, or_true, ↓reduceIte] at hw_j ⊢
      rcases hw_j with ⟨t, ht, hwt_eq⟩
      have hsum : w j.succ - z_anc j.succ = ((off_j + t : ℕ) : ZMod (L j.succ)) := by
        calc w j.succ - z_anc j.succ
            = (x₀ j.succ - z_anc j.succ) + (w j.succ - x₀ j.succ) := by ring
          _ = (off_j : ZMod (L j.succ)) + (t : ZMod (L j.succ)) := by rw [hoff_eq, hwt_eq]
          _ = ((off_j + t : ℕ) : ZMod (L j.succ)) := (Nat.cast_add off_j t).symm
      rw [hsum, ZMod.val_natCast_of_lt (by omega)]
      omega
    · simp only [h0_ne, hρj, or_false, ↓reduceIte] at hw_j ⊢
      rcases hw_j with ⟨t, ht, hwt_eq⟩
      have hsum : w j.succ - z_anc j.succ = ((off_j + t : ℕ) : ZMod (L j.succ)) := by
        calc w j.succ - z_anc j.succ
            = (x₀ j.succ - z_anc j.succ) + (w j.succ - x₀ j.succ) := by ring
          _ = (off_j : ZMod (L j.succ)) + (t : ZMod (L j.succ)) := by rw [hoff_eq, hwt_eq]
          _ = ((off_j + t : ℕ) : ZMod (L j.succ)) := (Nat.cast_add off_j t).symm
      rw [hsum, ZMod.val_natCast_of_lt (by omega)]
      omega
  unfold rectLoopCrossSet_m48 at hpc
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hpc
  rcases hpc with (((⟨i, hi, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨l, hl, rfl⟩)
  · refine hcheck (shiftSiteN x₀ μ i) _ μ hμ0 fun j => ?_
    by_cases hμj : μ = j.succ
    · subst hμj; simp only [↓reduceIte]
      exact ⟨i, hi, by rw [shiftSiteN_coord_self_m48, add_sub_cancel_left]⟩
    · simp only [hμj, ↓reduceIte]
      exact ⟨0, Nat.zero_le _,
        by rw [shiftSiteN_coord_other_m48 _ μ j.succ (Ne.symm hμj), sub_self, Nat.cast_zero]⟩
  · refine hcheck (shiftSiteN (shiftSiteN x₀ μ b_len) ν l) _ ν hν0 fun j => ?_
    by_cases hνj : ν = j.succ
    · subst hνj; simp only [↓reduceIte]
      refine ⟨l, hl, ?_⟩
      rw [shiftSiteN_coord_self_m48, shiftSiteN_coord_other_m48 _ μ j.succ hμν.symm, add_sub_cancel_left]
    · simp only [hνj, ↓reduceIte]
      rw [shiftSiteN_coord_other_m48 _ ν j.succ (Ne.symm hνj)]
      by_cases hμj : μ = j.succ
      · subst hμj
        exact ⟨b_len, le_rfl, by rw [shiftSiteN_coord_self_m48, add_sub_cancel_left]⟩
      · exact ⟨0, Nat.zero_le _,
          by rw [shiftSiteN_coord_other_m48 _ μ j.succ (Ne.symm hμj), sub_self, Nat.cast_zero]⟩
  · refine hcheck (shiftSiteN (shiftSiteN x₀ ν b_len) μ i) _ μ hμ0 fun j => ?_
    by_cases hμj : μ = j.succ
    · subst hμj; simp only [↓reduceIte]
      refine ⟨i, hi, ?_⟩
      rw [shiftSiteN_coord_self_m48, shiftSiteN_coord_other_m48 _ ν j.succ hμν, add_sub_cancel_left]
    · simp only [hμj, ↓reduceIte]
      rw [shiftSiteN_coord_other_m48 _ μ j.succ (Ne.symm hμj)]
      by_cases hνj : ν = j.succ
      · subst hνj
        exact ⟨b_len, le_rfl, by rw [shiftSiteN_coord_self_m48, add_sub_cancel_left]⟩
      · exact ⟨0, Nat.zero_le _,
          by rw [shiftSiteN_coord_other_m48 _ ν j.succ (Ne.symm hνj), sub_self, Nat.cast_zero]⟩
  · refine hcheck (shiftSiteN x₀ ν l) _ ν hν0 fun j => ?_
    by_cases hνj : ν = j.succ
    · subst hνj; simp only [↓reduceIte]
      exact ⟨l, hl, by rw [shiftSiteN_coord_self_m48, add_sub_cancel_left]⟩
    · simp only [hνj, ↓reduceIte]
      exact ⟨0, Nat.zero_le _,
        by rw [shiftSiteN_coord_other_m48 _ ν j.succ (Ne.symm hνj), sub_self, Nat.cast_zero]⟩

private theorem abs_planarRectWilsonLoopRe_le_one_m48 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) :
    |planarRectWilsonLoopRe x₀ μ ν R T U| ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold planarRectWilsonLoopRe
  rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
  exact abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (planarRectLoopHolonomy x₀ μ ν R T U).2).1)

private theorem multiRectAvg_correlator_zero_sq_le_poly_one_m48
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {Mf : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * Mf α) (hMf2 : ∀ α : Fin 4, 2 ≤ Mf α)
    {β : ℝ} (hβ : 2 ≤ β)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (x_c : ι → Site4D L) (hx0 : ∀ i, x_c i 0 = 0)
    {μ_c ν_c : ι → Fin 4}
    (hμ0 : ∀ i, μ_c i ≠ 0) (hν0 : ∀ i, ν_c i ≠ 0) (hμν : ∀ i, μ_c i ≠ ν_c i)
    {b_len M_off : ℕ} (hb1 : 1 ≤ b_len)
    (hb_box_le : M_off + b_len + 1 ≤ Mf 1 ∧ M_off + b_len + 1 ≤ Mf 2 ∧ M_off + b_len + 1 ≤ Mf 3)
    (z_anc : Site4D L) (hz_anc0 : z_anc 0 = 0)
    (hoff : ∀ (i : ι) (j : Fin 3),
      ∃ off_j ≤ M_off, x_c i j.succ - z_anc j.succ = (off_j : ZMod (L j.succ)))
    {F : GaugeConfig N L → ℝ}
    (hF_zs : IsZeroSliceSpatialObservable F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_cont : Continuous F)
    (hF_eq : ∀ U : GaugeConfig N L,
      F U = (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len U) :
    let c_box : ℝ := (16 : ℝ) / (7 * (4 * ((M_off + b_len : ℕ) : ℝ) + 3) ^ 3)
    let K : ℝ :=
      Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ) +
          (6 / c_box) * freeEnergyLieLowerOffset N) *
        (2 + 2 * ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2)))
    let D : ℕ :=
      (Fintype.card ι * (4 * b_len)) * N ^ 2 + Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box)
    (sliceConnectedCorrelator N L β F 0) ^ 2 ≤
      K * β ^ D * sliceConnectedCorrelator N L β F 1 := by
  classical
  intro c_box K D
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ‹Nonempty ι›)
  have hm_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hb_box_all : ∀ j : Fin 3, M_off + b_len + 1 ≤ Mf j.succ := by
    intro j; fin_cases j
    · exact hb_box_le.1
    · exact hb_box_le.2.1
    · exact hb_box_le.2.2
  have hfit : ∀ j : Fin 3, M_off + b_len < L j.succ := by
    intro j; have := heven j.succ; have := hb_box_all j; omega
  have hb_lt : ∀ α : Fin 4, α ≠ 0 → b_len < L α :=
    Fin.cases (fun h => absurd rfl h)
      (fun j _ => lt_of_le_of_lt (Nat.le_add_left b_len M_off) (hfit j))
  let S_i : ι → Finset (CrossingPlaqSub (Mf 0) L) := fun i =>
    rectLoopCrossSet_m48 (Mf 0) (x_c i) (hx0 i) (hμ0 i) (hν0 i) b_len b_len
  let S : Finset (CrossingPlaqSub (Mf 0) L) := Finset.univ.biUnion S_i
  have hS_card : S.card ≤ Fintype.card ι * (4 * b_len) := by
    calc S.card
        ≤ ∑ i ∈ (Finset.univ : Finset ι), (S_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset ι), (2 * (b_len + b_len)) :=
          Finset.sum_le_sum fun i _ =>
            card_rectLoopCrossSet_le_m48 (Mf 0) (x_c i) (hx0 i) (hμ0 i) (hν0 i) b_len b_len
      _ = Fintype.card ι * (4 * b_len) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hS_zero : ∀ pc ∈ S, pc.1.1.1 0 = 0 := by
    intro pc hpc
    rcases Finset.mem_biUnion.mp hpc with ⟨i, _, hpci⟩
    exact (rectLoopCrossSet_zeroSlice_and_isAxisBlock_m48 (Mf 0) z_anc (x_c i) (hx0 i)
      (hμ0 i) (hν0 i) (hμν i) b_len M_off hfit (hoff i) pc hpci).1
  have hS_box : ∀ pc ∈ S, ∀ j : Fin 3,
      IsAxisBlockPlaquette j.succ (M_off + b_len + 1)
        ((plaquetteTranslateEquiv L z_anc).symm pc.1) := by
    intro pc hpc j
    rcases Finset.mem_biUnion.mp hpc with ⟨i, _, hpci⟩
    exact (rectLoopCrossSet_zeroSlice_and_isAxisBlock_m48 (Mf 0) z_anc (x_c i) (hx0 i)
      (hμ0 i) (hν0 i) (hμν i) b_len M_off hfit (hoff i) pc hpci).2 j
  -- Bound `|F U| ≤ 1` and `|wilsonExpectation N L β F| ≤ 1`:
  have habs_F : ∀ U : GaugeConfig N L, |F U| ≤ 1 := by
    intro U
    rw [hF_eq U, abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    have hsum :
        |∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len U| ≤
          (Fintype.card ι : ℝ) := by
      calc |∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len U|
          ≤ ∑ i : ι, |planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len U| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ =>
              abs_planarRectWilsonLoopRe_le_one_m48 hN1 (x_c i) (μ_c i) (ν_c i) b_len b_len U
        _ = (Fintype.card ι : ℝ) := by simp
    calc (1 / (Fintype.card ι : ℝ)) *
            |∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len U|
        ≤ (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := by field_simp [hm_ne]
  set μF : ℝ := wilsonExpectation N L β F
  have habs_μF : |μF| ≤ 1 := by
    have hZ_pos := partitionFunction_pos N L β
    have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
      unfold wilsonExpectation partitionFunction
      simp only [one_mul]; exact div_self (ne_of_gt hZ_pos)
    have hneg1 : wilsonExpectation N L β (fun _ => (-1 : ℝ)) = -1 := by
      have h : (fun _ : GaugeConfig N L => (-1 : ℝ)) = fun _ => (-1 : ℝ) * (1 : ℝ) := by
        funext _; ring
      rw [h, wilsonExpectation_const_mul β (-1) (fun _ => (1 : ℝ)), hone]; ring
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← hneg1]; unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hF_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (abs_le.mp (habs_F U)).1
          (le_of_lt (boltzmannWeight_pos β U))
    · rw [← hone]; unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        ((hF_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (abs_le.mp (habs_F U)).2
          (le_of_lt (boltzmannWeight_pos β U))
  let U1Of : (LinkPosSub (Mf 0) L → SUN N) → GaugeConfig N L := fun uP =>
    timeShiftConfig 1 (pairLinkCfg (heven 0) (hMf2 0) uP (fun _ => 1))
  have hU1_cont : Continuous U1Of :=
    (continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one (heven 0) (hMf2 0))
  let F1 : (LinkPosSub (Mf 0) L → SUN N) → ℝ := fun uP => F (U1Of uP)
  have hF1_cont : Continuous F1 := hF_cont.comp hU1_cont
  let H : (LinkPosSub (Mf 0) L → SUN N) → ℝ := fun uP => F1 uP - μF
  have hH_cont : Continuous H := continuous_sub_fn_m48 hF1_cont continuous_const
  have hloc := correlator_zero_and_one_localized_bounds hN1 (heven 0) (hMf2 0) S hβ_nn
    hF_zs hF_gauge hF_cont
  have hH2_split :
      restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => (H uP) ^ 2) =
        restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP) -
          μF * restPair (heven 0) (hMf2 0) S β (fun _ => 1) H := by
    have hpt : (fun uP => (H uP) ^ 2) = fun uP => F1 uP * H uP + (-μF) * H uP := by
      funext uP; dsimp only [H]; ring
    rw [hpt,
      restPair_one_add_m48 (heven 0) (hMf2 0) S β
        (continuous_mul_fn_m48 hF1_cont hH_cont)
        (continuous_const_mul_fn_m48 (-μF) hH_cont),
      restPair_one_const_mul_m48 (heven 0) (hMf2 0) S β (-μF) H]
    ring
  set BaseB : ℝ :=
    Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
      restPair (N := N) (heven 0) (hMf2 0) S β (fun _ => 1) (fun _ => 1) *
      sliceConnectedCorrelator N L β F 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) (hMf2 0) S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hMf2 0) S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (le_of_lt (Real.exp_pos _))
        (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β F 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hMf2 0) hβ_nn hF_zs hF_gauge hF_cont 1
  have hBaseB_nn : 0 ≤ BaseB := by dsimp only [BaseB]; positivity
  have h1H_sq : (restPair (heven 0) (hMf2 0) S β (fun _ => 1) H) ^ 2 ≤ BaseB := by
    have h0 :
        (restPair (heven 0) (hMf2 0) S β (fun _ => 1)
          (fun uP => (∏ γ ∈ (∅ : Finset (SubCrossEntryIdx N (Mf 0) L S)),
            subCrossEntryFn (heven 0) (hMf2 0) γ uP) * H uP)) ^ 2 ≤
          Real.exp (2 * (S.card : ℝ)) *
            (2 * (N : ℝ)) ^ (∅ : Finset (SubCrossEntryIdx N (Mf 0) L S)).card *
            β ^ (N ^ 2 * S.card) *
            restPair (N := N) (heven 0) (hMf2 0) S β (fun _ => 1) (fun _ => 1) *
            sliceConnectedCorrelator N L β F 1 :=
      restPair_one_monomial_sq_le_bochner hN1 (heven 0) (hMf2 0) S hβ hF_zs hF_gauge hF_cont
        (∅ : Finset (SubCrossEntryIdx N (Mf 0) L S))
    simpa only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, mul_one, BaseB] using h0
  let P : ℕ := 2 * (b_len + b_len)
  have h3P : 3 * P = 12 * b_len := by dsimp only [P]; omega
  -- Bound each loop `W_i * H` inside `S`:
  let WiH : ι → (LinkPosSub (Mf 0) L → SUN N) → ℝ := fun i uP =>
    planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len (U1Of uP) * H uP
  have hWiH_bd : ∀ i : ι,
      Continuous (WiH i) ∧
      |restPair (heven 0) (hMf2 0) S β (fun _ => 1) (WiH i)| ≤
        ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
    intro i
    have hWi_c : Continuous (WiH i) :=
      continuous_mul_fn_m48
        ((continuous_planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) b_len b_len).comp hU1_cont)
        hH_cont
    refine ⟨hWi_c, ?_⟩
    let li := rectBoundaryList_m48 (x_c i) (μ_c i) (ν_c i) b_len b_len
    have hlen : li.length = P := length_rectBoundaryList_m48 (x_c i) (μ_c i) (ν_c i) b_len b_len
    have hli_ne : li ≠ [] := by
      intro hnil; have : li.length = 0 := by rw [hnil]; rfl
      omega
    have hli_nd : (li.map Prod.fst).Nodup :=
      nodup_map_fst_rectBoundaryList_m48 (x_c i) (hμν i) hb1 (hb_lt (μ_c i) (hμ0 i))
        hb1 (hb_lt (ν_c i) (hν0 i))
    have hli_S : ∀ s ∈ li, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
        pcOfZeroSliceLink (Mf 0) s.1.1 he0 heμ ∈ S := by
      intro s hs
      rcases rectBoundaryList_pc_mem_rectLoopCrossSet_m48 (Mf 0) (x_c i) (hx0 i)
        (hμ0 i) (hν0 i) b_len b_len s hs with ⟨he0, heμ, hmem_i⟩
      exact ⟨he0, heμ, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem_i⟩⟩
    have hexp_diag : ∀ a : Fin N,
        ∃ terms : List (ℝ × Finset (SubCrossEntryIdx N (Mf 0) L S)),
          terms.length ≤ (2 * N) ^ (P - 1) ∧
          (∀ t ∈ terms, |t.1| = 1 ∧ t.2.card = P) ∧
          ∀ uP : LinkPosSub (Mf 0) L → SUN N,
            cPart 0 ((signedLinkProd_m48 (U1Of uP) li).1 a a) =
              (terms.map (fun t =>
                t.1 * ∏ γ ∈ t.2, subCrossEntryFn (heven 0) (hMf2 0) γ uP)).sum := by
      intro a
      rcases signedLinkProd_entry_monomial_expansion_m48 (heven 0) (hMf2 0) S li
        hli_ne hli_nd hli_S a a 0 with ⟨terms, hlen_t, hprop_t, heval_t⟩
      rw [hlen] at hlen_t
      exact ⟨terms, hlen_t,
        fun t ht => ⟨(hprop_t t ht).1, hlen ▸ (hprop_t t ht).2.1⟩, heval_t⟩
    choose diagTerms hdiagLen hdiagProp hdiagEval using hexp_diag
    let diagFn : Fin N → (LinkPosSub (Mf 0) L → SUN N) → ℝ := fun a uP =>
      ((diagTerms a).map (fun t =>
        t.1 * ∏ γ ∈ t.2, subCrossEntryFn (heven 0) (hMf2 0) γ uP)).sum * H uP
    have hdiag_bd : ∀ a : Fin N,
        Continuous (diagFn a) ∧
        |restPair (heven 0) (hMf2 0) S β (fun _ => 1) (diagFn a)| ≤
          (((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
      intro a
      rcases abs_restPair_monomial_list_le_m48 hN1 (heven 0) (hMf2 0) S hβ hF_zs hF_gauge hF_cont
        P (diagTerms a) (hdiagProp a) with ⟨hc, hbd⟩
      exact ⟨hc, hbd.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdiagLen a)
        (Real.sqrt_nonneg _))⟩
    have hWi_eq : WiH i = fun uP => (1 / (N : ℝ)) * ∑ a : Fin N, diagFn a uP := by
      funext uP
      dsimp only [WiH, diagFn]
      unfold planarRectWilsonLoopRe
      rw [← signedLinkProd_rectBoundaryList_m48 (U1Of uP) (x_c i) (μ_c i) (ν_c i) b_len b_len]
      have htr :
          (signedLinkProd_m48 (U1Of uP) li).1.trace.re =
            ∑ a : Fin N,
              ((diagTerms a).map (fun t =>
                t.1 * ∏ γ ∈ t.2, subCrossEntryFn (heven 0) (hMf2 0) γ uP)).sum := by
        unfold Matrix.trace Matrix.diag
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simpa [cPart] using hdiagEval a uP
      rw [htr, div_mul_eq_mul_div, ← Finset.sum_mul]; ring
    rw [hWi_eq, restPair_one_const_mul_m48,
      restPair_one_finset_sum_m48 (heven 0) (hMf2 0) S β Finset.univ diagFn
        (fun a _ => (hdiag_bd a).1),
      abs_mul, abs_of_pos (one_div_pos.mpr hNr_pos)]
    have hsum_abs :
        |∑ a : Fin N, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (diagFn a)| ≤
          (N : ℝ) *
            ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
      calc |∑ a : Fin N, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (diagFn a)|
          ≤ ∑ a : Fin N, |restPair (heven 0) (hMf2 0) S β (fun _ => 1) (diagFn a)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a : Fin N,
              ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) :=
            Finset.sum_le_sum fun a _ => (hdiag_bd a).2
        _ = (N : ℝ) *
              ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hpow_le : ((((2 * N) ^ (P - 1) : ℕ) : ℝ)) ≤ (2 * (N : ℝ)) ^ P / (N : ℝ) := by
      have hP1 : 1 ≤ P := by dsimp only [P]; omega
      have hsplit : (2 * (N : ℝ)) ^ P = (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (P - 1) := by
        conv_lhs => rw [show P = (P - 1) + 1 by omega, pow_succ']
      rw [hsplit]; push_cast
      have hdiv : ((2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (P - 1)) / (N : ℝ) =
          2 * (2 * (N : ℝ)) ^ (P - 1) := by field_simp [hNr_ne]
      rw [hdiv]
      have : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (P - 1) := by positivity
      linarith
    calc (1 / (N : ℝ)) * |∑ a : Fin N, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (diagFn a)|
        ≤ (1 / (N : ℝ)) *
            ((N : ℝ) *
              ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = ((((2 * N) ^ (P - 1) : ℕ) : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
          field_simp [hNr_ne]
      _ ≤ ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
  have hF1H_eq :
      (fun uP => F1 uP * H uP) = fun uP => (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, WiH i uP := by
    funext uP
    dsimp only [F1, WiH]
    rw [hF_eq (U1Of uP), mul_assoc, Finset.sum_mul]
  have hF1H_abs :
      |restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP)| ≤
        ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
    rw [hF1H_eq, restPair_one_const_mul_m48,
      restPair_one_finset_sum_m48 (heven 0) (hMf2 0) S β Finset.univ WiH
        (fun i _ => (hWiH_bd i).1),
      abs_mul, abs_of_pos (one_div_pos.mpr hm_pos)]
    have hsum :
        |∑ i : ι, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (WiH i)| ≤
          (Fintype.card ι : ℝ) *
            (((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
      calc |∑ i : ι, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (WiH i)|
          ≤ ∑ i : ι, |restPair (heven 0) (hMf2 0) S β (fun _ => 1) (WiH i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι,
              (((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) :=
            Finset.sum_le_sum fun i _ => (hWiH_bd i).2
        _ = (Fintype.card ι : ℝ) *
              (((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc (1 / (Fintype.card ι : ℝ)) *
            |∑ i : ι, restPair (heven 0) (hMf2 0) S β (fun _ => 1) (WiH i)|
        ≤ (1 / (Fintype.card ι : ℝ)) *
            ((Fintype.card ι : ℝ) *
              (((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
          field_simp [hm_ne]
  have hF1H_sq :
      (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP)) ^ 2 ≤
        ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2)) * BaseB := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hF1H_abs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hBaseB_nn)] at hsq
    have h3 : ((2 * (N : ℝ)) ^ P / (N : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ P) =
        (2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2) := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add, show P * 2 + P = 3 * P by omega, h3P]
    calc (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP)) ^ 2
        ≤ ((2 * (N : ℝ)) ^ P / (N : ℝ)) ^ 2 * (((2 * (N : ℝ)) ^ P) * BaseB) := hsq
      _ = ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2)) * BaseB := by rw [← mul_assoc, h3]
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β F 0 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hMf2 0) hβ_nn hF_zs hF_gauge hF_cont 0
  have hC0_sq : (sliceConnectedCorrelator N L β F 0) ^ 2 ≤
      (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => (H uP) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hC0_nn hloc.1 2
  rw [hH2_split] at hC0_sq
  have hμF_sq : μF ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg μF]
  have hquad :
      (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP) -
          μF * restPair (heven 0) (hMf2 0) S β (fun _ => 1) H) ^ 2 ≤
        2 * (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP)) ^ 2 +
          2 * (restPair (heven 0) (hMf2 0) S β (fun _ => 1) H) ^ 2 := by
    have h1 : (μF * restPair (heven 0) (hMf2 0) S β (fun _ => 1) H) ^ 2 ≤
        (restPair (heven 0) (hMf2 0) S β (fun _ => 1) H) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (restPair (heven 0) (hMf2 0) S β (fun _ => 1) H)]
    nlinarith [sq_nonneg (restPair (heven 0) (hMf2 0) S β (fun _ => 1) (fun uP => F1 uP * H uP) +
      μF * restPair (heven 0) (hMf2 0) S β (fun _ => 1) H)]
  have hC0_le_base :
      (sliceConnectedCorrelator N L β F 0) ^ 2 ≤
        (2 + 2 * ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2))) * BaseB := by
    calc (sliceConnectedCorrelator N L β F 0) ^ 2
        ≤ 2 * (((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2)) * BaseB) + 2 * BaseB :=
          hC0_sq.trans (hquad.trans (add_le_add
            (mul_le_mul_of_nonneg_left hF1H_sq (by norm_num))
            (mul_le_mul_of_nonneg_left h1H_sq (by norm_num))))
      _ = (2 + 2 * ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2))) * BaseB := by ring
  -- Apply `restPair_one_one_le_poly_of_spatialBox` (`0` `Real.log β ≤ L` hypothesis!):
  let b_sp : Fin 3 → ℕ := fun _ => M_off + b_len + 1
  have hrest_box0 := restPair_one_one_le_poly_of_spatialBox hN heven hMf2
    (b_sp := b_sp) (fun _ => by dsimp only [b_sp]; omega) hb_box_all hβ1 S z_anc hz_anc0
    hS_zero hS_box
  let c_box_raw : ℝ :=
    ((2 : ℝ) / 7) * (∏ _j : Fin 3, ((2 : ℝ) / (4 * ((M_off + b_len + 1 : ℕ) : ℝ) - 1)))
  have hrest_box :
      restPair (N := N) (heven 0) (hMf2 0) S β (fun _ => 1) (fun _ => 1) ≤
        Real.exp ((6 / c_box_raw) * freeEnergyLieLowerOffset N) *
          β ^ Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box_raw) := hrest_box0
  have hc_box_eq : c_box_raw = c_box := by
    dsimp only [c_box_raw]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [c_box]
    push_cast
    have hd : (4 * (((M_off : ℝ) + (b_len : ℝ)) + 1) - 1) =
        4 * ((M_off : ℝ) + (b_len : ℝ)) + 3 := by ring
    rw [hd]
    have hne : (4 * ((M_off : ℝ) + (b_len : ℝ)) + 3) ≠ 0 := by positivity
    field_simp [hne]; ring
  rw [hc_box_eq] at hrest_box
  have hexp_S :
      Real.exp (2 * (S.card : ℝ)) ≤
        Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hS_card) (by norm_num))
  have hpow_S :
      β ^ (N ^ 2 * S.card) ≤ β ^ ((Fintype.card ι * (4 * b_len)) * N ^ 2) := by
    rw [mul_comm (N ^ 2) S.card]
    exact pow_le_pow_right₀ hβ1 (Nat.mul_le_mul_right (N ^ 2) hS_card)
  have hBaseB_le :
      BaseB ≤
        Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ) +
            (6 / c_box) * freeEnergyLieLowerOffset N) *
          β ^ D *
          sliceConnectedCorrelator N L β F 1 := by
    dsimp only [BaseB]
    have h12 :
        Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
            restPair (N := N) (heven 0) (hMf2 0) S β (fun _ => 1) (fun _ => 1) ≤
          (Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ)) *
              β ^ ((Fintype.card ι * (4 * b_len)) * N ^ 2)) *
            (Real.exp ((6 / c_box) * freeEnergyLieLowerOffset N) *
              β ^ Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box)) :=
      mul_le_mul (mul_le_mul hexp_S hpow_S (by positivity) (by positivity))
        hrest_box hrest_nn (by positivity)
    have hrew :
        (Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ)) *
            β ^ ((Fintype.card ι * (4 * b_len)) * N ^ 2)) *
          (Real.exp ((6 / c_box) * freeEnergyLieLowerOffset N) *
            β ^ Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) / c_box)) =
          Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ) +
              (6 / c_box) * freeEnergyLieLowerOffset N) *
            β ^ D := by
      dsimp only [D]
      rw [Real.exp_add, pow_add]; ring
    rw [hrew] at h12
    exact mul_le_mul_of_nonneg_right h12 hC1_nn
  calc (sliceConnectedCorrelator N L β F 0) ^ 2
      ≤ (2 + 2 * ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2))) * BaseB := hC0_le_base
    _ ≤ (2 + 2 * ((2 * (N : ℝ)) ^ (12 * b_len) / ((N : ℝ) ^ 2))) *
          (Real.exp (2 * ((Fintype.card ι * (4 * b_len) : ℕ) : ℝ) +
              (6 / c_box) * freeEnergyLieLowerOffset N) *
            β ^ D *
            sliceConnectedCorrelator N L β F 1) :=
        mul_le_mul_of_nonneg_left hBaseB_le (by positivity)
    _ = K * β ^ D * sliceConnectedCorrelator N L β F 1 := by
        dsimp only [K]; ring

private theorem embedRGScaleSite_sub_one_m48
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {α : Fin 4} (hMα : 2 ≤ M α) (z : Site4D M) :
    embedRGScaleSite k (Function.update z α (z α - 1)) α =
      embedRGScaleSite k z α - ((2 ^ k : ℕ) : ZMod (rgScaleLattice k M α)) := by
  have hLα : rgScaleLattice k M α = 2 ^ k * M α := rgScaleLattice_eq_pow_mul_m48 k M α
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hlhs :
      embedRGScaleSite k (Function.update z α (z α - 1)) α =
        ((2 ^ k * (z α - 1).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
    have h1 := (ZMod.natCast_zmod_val (embedRGScaleSite k (Function.update z α (z α - 1)) α)).symm
    rw [embedRGScaleSite_val_m48, Function.update_self] at h1
    exact h1
  have hrhs :
      embedRGScaleSite k z α =
        ((2 ^ k * (z α).val : ℕ) : ZMod (rgScaleLattice k M α)) := by
    rw [← embedRGScaleSite_val_m48 k z α, ZMod.natCast_zmod_val]
  rw [hlhs, hrhs]
  apply eq_sub_of_add_eq
  rw [← Nat.cast_add]
  by_cases hz0 : (z α).val = 0
  · have hz_eq : z α = 0 := by apply ZMod.val_injective; simpa using hz0
    have hm1 : z α - 1 = ((M α - 1 : ℕ) : ZMod (M α)) := by
      rw [hz_eq, zero_sub]
      symm; apply eq_neg_of_add_eq_zero_left
      have hsum_m : ((M α - 1 : ℕ) : ZMod (M α)) + 1 = ((M α - 1 + 1 : ℕ) : ZMod (M α)) := by
        push_cast; ring
      rw [hsum_m, show M α - 1 + 1 = M α by omega, ZMod.natCast_self]
    have hval : (z α - 1).val = M α - 1 := by
      rw [hm1]; exact ZMod.val_natCast_of_lt (by omega)
    rw [hval, hz0, mul_zero, Nat.cast_zero,
      show 2 ^ k * (M α - 1) + 2 ^ k = rgScaleLattice k M α by
        rw [hLα]; calc 2 ^ k * (M α - 1) + 2 ^ k = 2 ^ k * ((M α - 1) + 1) := by ring
          _ = 2 ^ k * M α := by congr 1; omega,
      ZMod.natCast_self]
  · have hz_lt : (z α).val < M α := (z α).val_lt
    have hm1 : z α - 1 = (((z α).val - 1 : ℕ) : ZMod (M α)) := by
      symm; apply eq_sub_of_add_eq
      have hsum_z : ((((z α).val - 1 : ℕ) : ZMod (M α))) + 1 =
          ((((z α).val - 1 + 1 : ℕ) : ZMod (M α))) := by push_cast; ring
      rw [hsum_z, show (z α).val - 1 + 1 = (z α).val by omega, ZMod.natCast_zmod_val]
    have hval : (z α - 1).val = (z α).val - 1 := by
      rw [hm1]; exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]
    congr 1
    calc 2 ^ k * ((z α).val - 1) + 2 ^ k = 2 ^ k * (((z α).val - 1) + 1) := by ring
      _ = 2 ^ k * (z α).val := by congr 1; omega

private theorem coarseCubic_correlator_zero_sq_le_poly_one_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 2 ≤ β)
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let F_cub : GaugeConfig N Lk → ℝ := zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k
    (sliceConnectedCorrelator N Lk β F_cub 0) ^ 2 ≤
      coarseCubicGlueballPolyConst N k * β ^ (coarseCubicGlueballPolyDeg N k) *
        sliceConnectedCorrelator N Lk β F_cub 1 := by
  intro Lk F_cub
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let Mfine : Fin 4 → ℕ := fun α => 2 ^ k * M_half α
  have heven_Lk : ∀ α : Fin 4, Lk α = 2 * Mfine α := by
    intro α; dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m48 k M α, heven_M α]; ring
  have hMf2 : ∀ α : Fin 4, 2 ≤ Mfine α := by
    intro α; dsimp only [Mfine]; have := hMh2 α; nlinarith
  have hbox_le : 0 + 2 ^ k + 1 ≤ Mfine 1 ∧ 0 + 2 ^ k + 1 ≤ Mfine 2 ∧ 0 + 2 ^ k + 1 ≤ Mfine 3 := by
    refine ⟨?_, ?_, ?_⟩ <;> { dsimp only [Mfine]; have := hMh2 1; have := hMh2 2; have := hMh2 3; nlinarith }
  let ι3 := { q : Fin 3 × Fin 3 // q.1 < q.2 }
  have : Nonempty ι3 := ⟨⟨(0, 1), by decide⟩⟩
  have hcard3 : Fintype.card ι3 = 3 := by decide
  have hF_zs : IsZeroSliceSpatialObservable F_cub :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
  have hF_cont : Continuous F_cub :=
    (continuous_zeroSliceCubicScalarPlaquette y).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_cub (gaugeTransform Γ U) = F_cub U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F_cub, Function.comp_apply]; rw [hγ, zeroSliceCubicScalarPlaquette_gaugeTransform]
  have hboch := multiRectAvg_correlator_zero_sq_le_poly_one_m48 hN heven_Lk hMf2 hβ
    (fun _ : ι3 => embedRGScaleSite k y)
    (fun _ => embedRGScaleSite_zero_coord_m48 k hy0)
    (μ_c := fun q : ι3 => q.1.1.succ) (ν_c := fun q : ι3 => q.1.2.succ)
    (fun _ => Fin.succ_ne_zero _) (fun _ => Fin.succ_ne_zero _)
    (fun q => ne_of_lt (Fin.succ_lt_succ_iff.mpr q.2))
    (b_len := 2 ^ k) (M_off := 0) hpow1 hbox_le
    (embedRGScaleSite k y) (embedRGScaleSite_zero_coord_m48 k hy0)
    (fun _ _ => ⟨0, le_rfl, by simp⟩)
    hF_zs hF_gauge hF_cont
    (fun U => by
      dsimp only [F_cub, Function.comp_apply]
      rw [zeroSliceCubic_pureRGDecimate_eq_avg_m48 k hy0 U, hcard3]; push_cast; rfl)
  dsimp only at hboch
  have hc_eq :
      (16 : ℝ) / (7 * (4 * ((0 + 2 ^ k : ℕ) : ℝ) + 3) ^ 3) = coarseCubicBoxRate k := by
    unfold coarseCubicBoxRate; simp
  have h24 : (2 * ((Fintype.card ι3 * (4 * 2 ^ k) : ℕ) : ℝ)) = 24 * ((2 : ℝ) ^ k) := by
    rw [hcard3]; push_cast; ring
  have hdeg :
      (Fintype.card ι3 * (4 * 2 ^ k)) * N ^ 2 +
        Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) /
          ((16 : ℝ) / (7 * (4 * ((0 + 2 ^ k : ℕ) : ℝ) + 3) ^ 3))) =
      coarseCubicGlueballPolyDeg N k := by
    rw [hcard3, hc_eq]; unfold coarseCubicGlueballPolyDeg; ring_nf
  have hK_eq :
      Real.exp (2 * ((Fintype.card ι3 * (4 * 2 ^ k) : ℕ) : ℝ) +
          (6 / ((16 : ℝ) / (7 * (4 * ((0 + 2 ^ k : ℕ) : ℝ) + 3) ^ 3))) *
            freeEnergyLieLowerOffset N) *
        (2 + 2 * ((2 * (N : ℝ)) ^ (12 * 2 ^ k) / ((N : ℝ) ^ 2))) =
      coarseCubicGlueballPolyConst N k := by
    rw [h24, hc_eq]; rfl
  rwa [hdeg, hK_eq] at hboch

private theorem coarseOctahedral_correlator_zero_sq_le_poly_one_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh0 : 2 ≤ M_half 0) (hMhs3 : ∀ i : Fin 3, 3 ≤ M_half i.succ)
    {β : ℝ} (hβ : 2 ≤ β)
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let F_oct : GaugeConfig N Lk → ℝ := zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
    (sliceConnectedCorrelator N Lk β F_oct 0) ^ 2 ≤
      coarseOctahedralGlueballPolyConst N k * β ^ (coarseOctahedralGlueballPolyDeg N k) *
        sliceConnectedCorrelator N Lk β F_oct 1 := by
  intro Lk F_oct
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hM2 : ∀ α : Fin 4, 2 ≤ M α :=
    Fin.cases (by have := heven_M 0; omega)
      (fun i => by have := heven_M i.succ; have := hMhs3 i; omega)
  let Mfine : Fin 4 → ℕ := fun α => 2 ^ k * M_half α
  have heven_Lk : ∀ α : Fin 4, Lk α = 2 * Mfine α := by
    intro α; dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m48 k M α, heven_M α]; ring
  have hMf2 : ∀ α : Fin 4, 2 ≤ Mfine α :=
    Fin.cases (by dsimp only [Mfine]; nlinarith)
      (fun i => by dsimp only [Mfine]; have := hMhs3 i; nlinarith)
  have hbox_le :
      2 ^ k + 2 ^ k + 1 ≤ Mfine 1 ∧
      2 ^ k + 2 ^ k + 1 ≤ Mfine 2 ∧
      2 ^ k + 2 ^ k + 1 ≤ Mfine 3 := by
    have h1 : 3 ≤ M_half 1 := hMhs3 0
    have h2 : 3 ≤ M_half 2 := hMhs3 1
    have h3 : 3 ≤ M_half 3 := hMhs3 2
    dsimp only [Mfine] at *; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have : Nonempty CloverIdx := ⟨(⟨(0, 1), by decide⟩, false, false)⟩
  let z_anc : Site4D Lk := fun α =>
    if α = 0 then 0 else embedRGScaleSite k y α - ((2 ^ k : ℕ) : ZMod (Lk α))
  have hz_anc0 : z_anc 0 = 0 := by simp [z_anc]
  have hoff : ∀ (c : CloverIdx) (j : Fin 3),
      ∃ (off_j : ℕ), off_j ≤ 2 ^ k ∧
        embedRGScaleSite k (cloverCoarseBaseSite_m48 y c) j.succ - z_anc j.succ =
          (off_j : ZMod (Lk j.succ)) := by
    intro c j
    have hy_upd : Function.update y 0 0 = y := update_zero_of_zero_m48 hy0
    have hj_ne0 : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
    have hanc_j : z_anc j.succ = embedRGScaleSite k y j.succ - ((2 ^ k : ℕ) : ZMod (Lk j.succ)) := by
      simp [z_anc, hj_ne0]
    -- Because `c.1.1.1 < c.1.1.2`, at most one of `c.1.1.1.succ`, `c.1.1.2.succ` equals `j.succ`:
    have hmu_ne_nu : c.1.1.1.succ ≠ c.1.1.2.succ :=
      ne_of_lt (Fin.succ_lt_succ_iff.mpr c.1.2)
    have hcoord_cases :
        cloverCoarseBaseSite_m48 y c j.succ = y j.succ ∨
          cloverCoarseBaseSite_m48 y c j.succ = y j.succ - 1 := by
      unfold cloverCoarseBaseSite_m48 unshiftSiteIf
      rw [hy_upd]
      by_cases h2 : c.1.1.2.succ = j.succ
      · have h1 : c.1.1.1.succ ≠ j.succ := fun h => hmu_ne_nu (h.trans h2.symm)
        rw [h2]; cases c.2.2 <;> cases c.2.1 <;> simp [Function.update_of_ne (Ne.symm h1)]
      · by_cases h1 : c.1.1.1.succ = j.succ
        · rw [h1]; cases c.2.2 <;> cases c.2.1 <;> simp [Function.update_of_ne (Ne.symm h2)]
        · cases c.2.2 <;> cases c.2.1 <;>
            simp [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
    rcases hcoord_cases with hsame | hsub1
    · refine ⟨2 ^ k, le_rfl, ?_⟩
      have hemb_eq :
          embedRGScaleSite k (cloverCoarseBaseSite_m48 y c) j.succ =
            embedRGScaleSite k y j.succ := by
        apply ZMod.val_injective
        rw [embedRGScaleSite_val_m48, embedRGScaleSite_val_m48, hsame]
      rw [hemb_eq, hanc_j]
      ring
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have hemb_eq :
          embedRGScaleSite k (cloverCoarseBaseSite_m48 y c) j.succ =
            embedRGScaleSite k (Function.update y j.succ (y j.succ - 1)) j.succ := by
        apply ZMod.val_injective
        rw [embedRGScaleSite_val_m48, embedRGScaleSite_val_m48, hsub1]
        simp
      rw [hemb_eq, embedRGScaleSite_sub_one_m48 k (hM2 j.succ) y, hanc_j, sub_self, Nat.cast_zero]
  have hF_zs : IsZeroSliceSpatialObservable F_oct :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
  have hF_cont : Continuous F_oct :=
    (continuous_zeroSliceOctahedralScalarPlaquette y).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_oct (gaugeTransform Γ U) = F_oct U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F_oct, Function.comp_apply]
    rw [hγ, zeroSliceOctahedralScalarPlaquette_gaugeTransform]
  have hboch := multiRectAvg_correlator_zero_sq_le_poly_one_m48 hN heven_Lk hMf2 hβ
    (fun c : CloverIdx => embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
    (fun c => embedRGScaleSite_zero_coord_m48 k (cloverCoarseBaseSite_zero_m48 y c))
    (μ_c := fun c : CloverIdx => c.1.1.1.succ)
    (ν_c := fun c : CloverIdx => c.1.1.2.succ)
    (fun _ => Fin.succ_ne_zero _) (fun _ => Fin.succ_ne_zero _)
    (fun c => ne_of_lt (Fin.succ_lt_succ_iff.mpr c.1.2))
    (b_len := 2 ^ k) (M_off := 2 ^ k) hpow1 hbox_le
    z_anc hz_anc0 hoff
    hF_zs hF_gauge hF_cont
    (fun U => by
      dsimp only [F_oct, Function.comp_apply]
      rw [zeroSliceOctahedral_pureRGDecimate_eq_avg_m48 k y U, card_cloverIdx]; push_cast; rfl)
  dsimp only at hboch
  have hc_eq :
      (16 : ℝ) / (7 * (4 * ((2 ^ k + 2 ^ k : ℕ) : ℝ) + 3) ^ 3) =
        coarseOctahedralBoxRate k := by
    unfold coarseOctahedralBoxRate; push_cast; ring_nf
  have h96 :
      (2 * ((Fintype.card CloverIdx * (4 * 2 ^ k) : ℕ) : ℝ)) = 96 * ((2 : ℝ) ^ k) := by
    rw [card_cloverIdx]; push_cast; ring
  have hdeg :
      (Fintype.card CloverIdx * (4 * 2 ^ k)) * N ^ 2 +
        Nat.ceil ((2 * ((N : ℝ) ^ 2 - 1)) /
          ((16 : ℝ) / (7 * (4 * ((2 ^ k + 2 ^ k : ℕ) : ℝ) + 3) ^ 3))) =
      coarseOctahedralGlueballPolyDeg N k := by
    rw [card_cloverIdx, hc_eq]; unfold coarseOctahedralGlueballPolyDeg; ring_nf
  have hK_eq :
      Real.exp (2 * ((Fintype.card CloverIdx * (4 * 2 ^ k) : ℕ) : ℝ) +
          (6 / ((16 : ℝ) / (7 * (4 * ((2 ^ k + 2 ^ k : ℕ) : ℝ) + 3) ^ 3))) *
            freeEnergyLieLowerOffset N) *
        (2 + 2 * ((2 * (N : ℝ)) ^ (12 * 2 ^ k) / ((N : ℝ) ^ 2))) =
      coarseOctahedralGlueballPolyConst N k := by
    rw [h96, hc_eq]; rfl
  rwa [hdeg, hK_eq] at hboch

/-! ### All-Scale (`∀ k : ℕ`), Weak-Coupling (`2 ≤ β`), All-Time (`∀ τ : ℕ`) Strict Positivity &
Constructive All-Time Polynomial Survival / Macroscopic-Lag Step-Ratio Deduction -/

private theorem plaquette_re_div_oneCfg_eq_one_m48 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    (plaquetteHolonomy (fun _ : Link4D L => (1 : SUN N)) p).1.trace.re / (N : ℝ) = 1 := by
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhol : plaquetteHolonomy (fun _ : Link4D L => (1 : SUN N)) p = 1 := by
    unfold plaquetteHolonomy; simp
  rw [hhol]
  change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1
  simp [Matrix.trace_one, hNr_ne]

private theorem plaquette_re_div_le_one_m48 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} (U : GaugeConfig N L) (p : Plaquette4D L) :
    (plaquetteHolonomy U p).1.trace.re / (N : ℝ) ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hNr_pos]
  exact le_trans (le_abs_self _)
    (abs_re_trace_le_dim_of_mem_unitaryGroup
      ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1))

private theorem coarseCubic_and_octahedral_nonconstant_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    (∀ β : ℝ,
      0 < sliceConnectedCorrelator N Lk β
        (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k) 0) ∧
    (∀ β : ℝ,
      0 < sliceConnectedCorrelator N Lk β
        (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k) 0) := by
  classical
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let V₁ : GaugeConfig N M := fun _ => 1
  rcases zeroSliceSpatialPlaquette_nonconstant (N := N) hN hM2 y with ⟨Ua, Ub, hne_ab⟩
  have hex_lt1 : ∃ V₂ : GaugeConfig N M, zeroSliceSpatialPlaquette y V₂ < 1 := by
    have ha_le : zeroSliceSpatialPlaquette y Ua ≤ 1 := plaquette_re_div_le_one_m48 hN1 Ua _
    have hb_le : zeroSliceSpatialPlaquette y Ub ≤ 1 := plaquette_re_div_le_one_m48 hN1 Ub _
    by_cases ha1 : zeroSliceSpatialPlaquette y Ua < 1
    · exact ⟨Ua, ha1⟩
    · have ha_eq : zeroSliceSpatialPlaquette y Ua = 1 := by linarith
      have hb_ne1 : zeroSliceSpatialPlaquette y Ub ≠ 1 := fun h => hne_ab (ha_eq.trans h.symm)
      exact ⟨Ub, lt_of_le_of_ne hb_le hb_ne1⟩
  rcases hex_lt1 with ⟨V₂, hV₂_lt⟩
  have hy_upd : Function.update y 0 0 = y := update_zero_of_zero_m48 hy0
  -- 1. Cubic non-constancy:
  let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
  have hpl_cub : zeroSlicePlaquette12 y = zeroSliceSpatialPlanePlaquette y q12 :=
    Subtype.ext (Prod.ext rfl rfl)
  have hcub_V1 : zeroSliceCubicScalarPlaquette y V₁ = 1 := by
    unfold zeroSliceCubicScalarPlaquette
    have hdiv :
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy V₁ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re) /
          (3 * (N : ℝ)) =
        (1 / 3 : ℝ) *
          ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy V₁ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ) := by
      rw [← Finset.sum_div]; ring
    rw [hdiv]
    dsimp only [V₁]; simp_rw [plaquette_re_div_oneCfg_eq_one_m48 hN1]
    have hc : (Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).card = 3 := by decide
    rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
  have hcub_V2_lt : zeroSliceCubicScalarPlaquette y V₂ < 1 := by
    unfold zeroSliceCubicScalarPlaquette
    have hdiv :
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy V₂ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re) /
          (3 * (N : ℝ)) =
        (1 / 3 : ℝ) *
          ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy V₂ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ) := by
      rw [← Finset.sum_div]; ring
    rw [hdiv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q12)]
    have hhead :
        (plaquetteHolonomy V₂ (zeroSliceSpatialPlanePlaquette y q12)).1.trace.re / (N : ℝ) < 1 := by
      rw [← hpl_cub]; exact hV₂_lt
    have hrest :
        (∑ q ∈ Finset.univ.erase q12,
          (plaquetteHolonomy V₂ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) ≤ 2 := by
      calc (∑ q ∈ Finset.univ.erase q12,
              (plaquetteHolonomy V₂ (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ))
          ≤ ∑ _q ∈ Finset.univ.erase q12, (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => plaquette_re_div_le_one_m48 hN1 V₂ _
        _ = 2 := by
            have hc : ((Finset.univ : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 }).erase q12).card =
                2 := by decide
            rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
    linarith
  -- 2. Octahedral non-constancy:
  let c0 : CloverIdx := (q12, false, false)
  have hpl_oct : zeroSlicePlaquette12 y = zeroSliceCloverPlaquette y c0 := by
    apply Subtype.ext; apply Prod.ext
    · unfold zeroSlicePlaquette12 zeroSliceCloverPlaquette unshiftSiteIf; simp
    · rfl
  have hoct_V1 : zeroSliceOctahedralScalarPlaquette y V₁ = 1 := by
    unfold zeroSliceOctahedralScalarPlaquette
    have hdiv :
        (∑ c : CloverIdx,
            (plaquetteHolonomy V₁ (zeroSliceCloverPlaquette y c)).1.trace.re) /
          (12 * (N : ℝ)) =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            (plaquetteHolonomy V₁ (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ) := by
      rw [← Finset.sum_div]; ring
    rw [hdiv]
    dsimp only [V₁]; simp_rw [plaquette_re_div_oneCfg_eq_one_m48 hN1]
    rw [Finset.sum_const, Finset.card_univ, card_cloverIdx, nsmul_eq_mul]; norm_num
  have hoct_V2_lt : zeroSliceOctahedralScalarPlaquette y V₂ < 1 := by
    unfold zeroSliceOctahedralScalarPlaquette
    have hdiv :
        (∑ c : CloverIdx,
            (plaquetteHolonomy V₂ (zeroSliceCloverPlaquette y c)).1.trace.re) /
          (12 * (N : ℝ)) =
        (1 / 12 : ℝ) *
          ∑ c : CloverIdx,
            (plaquetteHolonomy V₂ (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ) := by
      rw [← Finset.sum_div]; ring
    rw [hdiv, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
    have hhead :
        (plaquetteHolonomy V₂ (zeroSliceCloverPlaquette y c0)).1.trace.re / (N : ℝ) < 1 := by
      rw [← hpl_oct]; exact hV₂_lt
    have hrest :
        (∑ c ∈ Finset.univ.erase c0,
          (plaquetteHolonomy V₂ (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) ≤ 11 := by
      calc (∑ c ∈ Finset.univ.erase c0,
              (plaquetteHolonomy V₂ (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ))
          ≤ ∑ _c ∈ Finset.univ.erase c0, (1 : ℝ) :=
            Finset.sum_le_sum fun c _ => plaquette_re_div_le_one_m48 hN1 V₂ _
        _ = 11 := by
            have hc : ((Finset.univ : Finset CloverIdx).erase c0).card = 11 := by decide
            rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
    linarith
  have hsec := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).1.2.2.2.1
  have hp_cont := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).1.2.1
  refine ⟨fun β => sliceConnectedCorrelator_zero_pos_of_nonconstant β
      ((continuous_zeroSliceCubicScalarPlaquette y).comp hp_cont)
      ⟨prolongRGScale k V₁, prolongRGScale k V₂, ?_⟩,
    fun β => sliceConnectedCorrelator_zero_pos_of_nonconstant β
      ((continuous_zeroSliceOctahedralScalarPlaquette y).comp hp_cont)
      ⟨prolongRGScale k V₁, prolongRGScale k V₂, ?_⟩⟩
  · dsimp only [Function.comp_apply]; rw [hsec V₁, hsec V₂]; linarith
  · dsimp only [Function.comp_apply]; rw [hsec V₁, hsec V₂]; linarith

private theorem multiRectAvg_allTime_pos_of_zero_pos_m48
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 2 ≤ β)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (x_c : ι → Site4D (rgScaleLattice k M)) (hx0 : ∀ i, x_c i 0 = 0)
    {μ_c ν_c : ι → Fin 4}
    (hμ0 : ∀ i, μ_c i ≠ 0) (hν0 : ∀ i, ν_c i ≠ 0) (hμν : ∀ i, μ_c i ≠ ν_c i)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ_c V) = O V)
    (hO_cont : Continuous O)
    (hF_eq :
      ∀ U : GaugeConfig N (rgScaleLattice k M),
        O (pureRGDecimate k U) =
          (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι, planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) U)
    (hC0_pos :
      0 < sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) 0) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) t) ∧
    (∀ τ : ℕ, 0 < weightedConnectedCorrelator wk O τ) := by
  classical
  intro Lk wk
  have hN1 : 1 ≤ N := by omega
  have hβ_nn : 0 ≤ β := by linarith
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let Mfine := 2 ^ k * M₀
  have hMf2 : 2 ≤ Mfine := by dsimp only [Mfine]; nlinarith
  have heven : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m48 k M 0, heven_M0]; ring
  have h2k_lt : ∀ α : Fin 4, 2 ^ k < Lk α := by
    intro α; dsimp only [Lk]; rw [rgScaleLattice_eq_pow_mul_m48 k M α]; have := hM2 α; nlinarith
  let F : GaugeConfig N Lk → ℝ := O ∘ pureRGDecimate k
  have hF_zs : IsZeroSliceSpatialObservable F :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hF_cont : Continuous F :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F (gaugeTransform Γ U) = F U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F, Function.comp_apply]; rw [hγ, hO_gauge γ_c]
  -- Prove `0 < sliceConnectedCorrelator N Lk β F 1` via `S = Finset.univ`:
  have hC1_pos : 0 < sliceConnectedCorrelator N Lk β F 1 := by
    have hC1_nn : 0 ≤ sliceConnectedCorrelator N Lk β F 1 :=
      sliceConnectedCorrelator_nonneg_all_times heven hMf2 hβ_nn hF_zs hF_gauge hF_cont 1
    by_contra hnot
    have hC1_zero : sliceConnectedCorrelator N Lk β F 1 = 0 := by linarith
    let S : Finset (CrossingPlaqSub Mfine Lk) := Finset.univ
    let BaseB : ℝ :=
      Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N Lk β F 1
    have hBaseB_zero : BaseB = 0 := by dsimp only [BaseB]; rw [hC1_zero]; ring
    let U1Of : (LinkPosSub Mfine Lk → SUN N) → GaugeConfig N Lk := fun uP =>
      timeShiftConfig 1 (pairLinkCfg heven hMf2 uP (fun _ => 1))
    have hU1_cont : Continuous U1Of :=
      (continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one heven hMf2)
    let H : (LinkPosSub Mfine Lk → SUN N) → ℝ := fun uP => F (U1Of uP) - wilsonExpectation N Lk β F
    have hH_cont : Continuous H :=
      continuous_sub_fn_m48 (hF_cont.comp hU1_cont) continuous_const
    have h1H_zero : restPair heven hMf2 S β (fun _ => 1) H = 0 := by
      have h0 :
          (restPair heven hMf2 S β (fun _ => 1)
            (fun uP => (∏ γ ∈ (∅ : Finset (SubCrossEntryIdx N Mfine Lk S)),
              subCrossEntryFn heven hMf2 γ uP) * H uP)) ^ 2 ≤
            Real.exp (2 * (S.card : ℝ)) *
              (2 * (N : ℝ)) ^ (∅ : Finset (SubCrossEntryIdx N Mfine Lk S)).card *
              β ^ (N ^ 2 * S.card) *
              restPair (N := N) heven hMf2 S β (fun _ => 1) (fun _ => 1) *
              sliceConnectedCorrelator N Lk β F 1 :=
        restPair_one_monomial_sq_le_bochner hN1 heven hMf2 S hβ hF_zs hF_gauge hF_cont
          (∅ : Finset (SubCrossEntryIdx N Mfine Lk S))
      rw [hC1_zero, mul_zero] at h0
      simpa only [Finset.prod_empty, one_mul] using sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
    let P : ℕ := 2 * (2 ^ k + 2 ^ k)
    let WiH : ι → (LinkPosSub Mfine Lk → SUN N) → ℝ := fun i uP =>
      planarRectWilsonLoopRe (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k) (U1Of uP) * H uP
    have hWiH_z : ∀ i : ι,
        Continuous (WiH i) ∧ restPair heven hMf2 S β (fun _ => 1) (WiH i) = 0 := by
      intro i
      refine ⟨continuous_mul_fn_m48
        ((continuous_planarRectWilsonLoopRe _ _ _ _ _).comp hU1_cont) hH_cont, ?_⟩
      let li := rectBoundaryList_m48 (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k)
      have hlen : li.length = P := length_rectBoundaryList_m48 _ _ _ _ _
      have hli_ne : li ≠ [] := by
        intro hnil; have : li.length = 0 := by rw [hnil]; rfl
        omega
      have hli_nd : (li.map Prod.fst).Nodup :=
        nodup_map_fst_rectBoundaryList_m48 (x_c i) (hμν i) hpow1 (h2k_lt _) hpow1 (h2k_lt _)
      have hli_S : ∀ s ∈ li, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
          pcOfZeroSliceLink Mfine s.1.1 he0 heμ ∈ S := by
        intro s hs
        rcases rectBoundaryList_pc_mem_rectLoopCrossSet_m48 Mfine (x_c i) (hx0 i)
          (hμ0 i) (hν0 i) (2 ^ k) (2 ^ k) s hs with ⟨he0, heμ, _⟩
        exact ⟨he0, heμ, Finset.mem_univ _⟩
      choose diagTerms _ hdiagProp hdiagEval using fun a : Fin N =>
        signedLinkProd_entry_monomial_expansion_m48 heven hMf2 S li hli_ne hli_nd hli_S a a 0
      let diagFn : Fin N → (LinkPosSub Mfine Lk → SUN N) → ℝ := fun a uP =>
        ((diagTerms a).map (fun t =>
          t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum * H uP
      have hdiag0 : ∀ a : Fin N,
          Continuous (diagFn a) ∧ restPair heven hMf2 S β (fun _ => 1) (diagFn a) = 0 := by
        intro a
        rcases abs_restPair_monomial_list_le_m48 hN1 heven hMf2 S hβ hF_zs hF_gauge hF_cont
          P (diagTerms a)
          (fun t ht => ⟨(hdiagProp a t ht).1, hlen ▸ (hdiagProp a t ht).2.1⟩) with ⟨hc, hbd⟩
        change |restPair heven hMf2 S β (fun _ => 1) (diagFn a)| ≤
          (diagTerms a).length * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) at hbd
        rw [hBaseB_zero, mul_zero, Real.sqrt_zero, mul_zero] at hbd
        exact ⟨hc, abs_nonpos_iff.mp hbd⟩
      have hWi_eq : WiH i = fun uP => (1 / (N : ℝ)) * ∑ a : Fin N, diagFn a uP := by
        funext uP; dsimp only [WiH, diagFn]; unfold planarRectWilsonLoopRe
        rw [← signedLinkProd_rectBoundaryList_m48 (U1Of uP) (x_c i) (μ_c i) (ν_c i) (2 ^ k) (2 ^ k)]
        have htr :
            (signedLinkProd_m48 (U1Of uP) li).1.trace.re =
              ∑ a : Fin N,
                ((diagTerms a).map (fun t =>
                  t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hMf2 γ uP)).sum := by
          unfold Matrix.trace Matrix.diag; rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simpa [cPart] using hdiagEval a uP
        rw [htr, div_mul_eq_mul_div, ← Finset.sum_mul]; ring
      rw [hWi_eq, restPair_one_const_mul_m48,
        restPair_one_finset_sum_m48 heven hMf2 S β Finset.univ diagFn
          (fun a _ => (hdiag0 a).1),
        Finset.sum_eq_zero (fun a _ => (hdiag0 a).2), mul_zero]
    have hF1H_eq :
        (fun uP => F (U1Of uP) * H uP) =
          fun uP => (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, WiH i uP := by
      funext uP; dsimp only [F, Function.comp_apply, WiH]
      rw [hF_eq (U1Of uP), mul_assoc, Finset.sum_mul]
    have hF1H_zero : restPair heven hMf2 S β (fun _ => 1) (fun uP => F (U1Of uP) * H uP) = 0 := by
      rw [hF1H_eq, restPair_one_const_mul_m48,
        restPair_one_finset_sum_m48 heven hMf2 S β Finset.univ WiH (fun i _ => (hWiH_z i).1),
        Finset.sum_eq_zero (fun i _ => (hWiH_z i).2), mul_zero]
    have hH2_zero : restPair heven hMf2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) = 0 := by
      have hpt : (fun uP => (H uP) ^ 2) =
          fun uP => F (U1Of uP) * H uP + (-wilsonExpectation N Lk β F) * H uP := by
        funext uP; dsimp only [H]; ring
      have hc_f1h : Continuous (fun uP => F (U1Of uP) * H uP) :=
        continuous_mul_fn_m48 (hF_cont.comp hU1_cont) hH_cont
      rw [hpt,
        restPair_one_add_m48 heven hMf2 S β hc_f1h (continuous_const_mul_fn_m48 _ hH_cont),
        restPair_one_const_mul_m48, hF1H_zero, h1H_zero]
      ring
    have hloc : sliceConnectedCorrelator N Lk β F 0 ≤
        restPair heven hMf2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) :=
      (correlator_zero_and_one_localized_bounds hN1 heven hMf2 S hβ_nn
        hF_zs hF_gauge hF_cont).1
    linarith [hC0_pos]
  -- Upgrade `0 < C 0` and `0 < C 1` to `∀ t : ℕ, 0 < C t` using periodicity + unit-ratio power:
  have hall_fine : ∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β F t := by
    intro t
    have hper : sliceConnectedCorrelator N Lk β F (t % Lk 0) =
        sliceConnectedCorrelator N Lk β F t := by
      unfold sliceConnectedCorrelator
      simp only [ZMod.natCast_mod]
    rw [← hper]
    have hLk0_pos : 0 < Lk 0 := by omega
    let r := t % Lk 0
    have hr_lt : r < 2 * Mfine := by rw [← heven]; exact Nat.mod_lt t hLk0_pos
    by_cases hrM : r ≤ Mfine
    · have hpow := sliceConnectedCorrelator_ge_pow_unit_ratio heven hMf2 hβ_nn
        hF_zs hF_gauge hF_cont hrM
      exact lt_of_lt_of_le (mul_pos hC0_pos (pow_pos (div_pos hC1_pos hC0_pos) r)) hpow
    · have hrefl :=
        (temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
          heven hMf2 hβ_nn hF_zs hF_gauge hF_cont).2.1 (show r ≤ Lk 0 by omega)
      rw [← hrefl]
      have hpow := sliceConnectedCorrelator_ge_pow_unit_ratio heven hMf2 hβ_nn
        hF_zs hF_gauge hF_cont (show Lk 0 - r ≤ Mfine by omega)
      exact lt_of_lt_of_le
        (mul_pos hC0_pos (pow_pos (div_pos hC1_pos hC0_pos) (Lk 0 - r))) hpow
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont
  exact ⟨hall_fine, fun τ => by rw [hm45_os.1.2.2 τ]; exact hall_fine (2 ^ k * τ)⟩

private theorem pow_antitone_of_pos_le_one_m48 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : r ^ b ≤ r ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  have hd_le : r ^ d ≤ 1 := pow_le_one₀ hr0 hr1
  have ha_nn : 0 ≤ r ^ a := pow_nonneg hr0 a
  calc r ^ a * r ^ d ≤ r ^ a * 1 := mul_le_mul_of_nonneg_left hd_le ha_nn
    _ = r ^ a := mul_one _

private theorem coarseGlueball_survival_and_stepRatio_of_bochner_m48
    {N : ℕ} (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M0 : M 0 = 2 * M_half 0) (hMh0 : 2 ≤ M_half 0)
    {β c_var K C_var_ub : ℝ} {D : ℕ}
    (hβ1 : 1 ≤ β) (hc_var : 0 < c_var) (hK : 0 < K)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ_c V) = O V)
    (hO_cont : Continuous O)
    (hvar_lb :
      c_var / β ^ 2 ≤
        weightedVariance
          (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O)
    (hvar_ub :
      weightedVariance
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O ≤
        C_var_ub / β ^ 2)
    (hboch :
      (sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) 0) ^ 2 ≤
        K * β ^ D *
          sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) 1) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let C_c := weightedConnectedCorrelator wk O
    let F : GaugeConfig N Lk → ℝ := O ∘ pureRGDecimate k
    let C_F := sliceConnectedCorrelator N Lk β F
    let r_fine : ℝ := (c_var / K) / β ^ (D + 2)
    let r_coarse : ℝ := r_fine ^ (2 ^ k)
    (0 < r_fine ∧ r_fine ≤ 1 ∧ 0 < r_coarse ∧ r_coarse ≤ 1) ∧
    (∀ {τ : ℕ}, τ ≤ M_half 0 →
      (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
      0 < C_c τ ∧
      Real.log (C_c 0 / C_c τ) ≤
        ((2 ^ k * τ : ℕ) : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β)) ∧
    (∀ {τ : ℕ}, τ ≤ M 0 →
      (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
      (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ) ∧
    (∀ {τ : ℕ}, τ < M_half 0 →
      r_coarse ≤ C_c (τ + 1) / C_c τ ∧ C_c (τ + 1) / C_c τ ≤ 1 ∧
      ∀ {s : ℕ}, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ) ∧
    (iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F = 0 ∧
      ∀ {τ : ℕ}, 1 ≤ τ → τ < M_half 0 →
        r_fine ≤ C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
        Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
        C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
        ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M_half 0 →
          r_fine ^ s ≤ C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ) ∧
          (Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) /
            ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
            C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ)) := by
  intro Lk wk C_c F C_F r_fine r_coarse
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  let Mfine := 2 ^ k * M_half 0
  have hMf2 : 2 ≤ Mfine := by dsimp only [Mfine]; nlinarith
  have heven_Lk0 : Lk 0 = 2 * Mfine := by
    dsimp only [Lk, Mfine]; rw [rgScaleLattice_eq_pow_mul_m48 k M 0, heven_M0]; ring
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hMh0 hβ_nn hO_zs hO_gauge hO_cont
  have hF_zs : IsZeroSliceSpatialObservable F :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k).1 hO_zs
  have hF_cont : Continuous F :=
    hO_cont.comp (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.1
  have hF_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F (gaugeTransform Γ U) = F U := by
    intro Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F, Function.comp_apply]; rw [hγ, hO_gauge γ_c]
  have hCF0_eq : C_F 0 = weightedVariance wk O := by
    have h0 : C_F 0 = wilsonVariance N Lk β F := by
      dsimp only [C_F]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    exact h0.trans hm45_os.1.2.1.symm
  have hCF0_lb : c_var / β ^ 2 ≤ C_F 0 := hCF0_eq.symm ▸ hvar_lb
  have hCF0_ub : C_F 0 ≤ C_var_ub / β ^ 2 := hCF0_eq.symm ▸ hvar_ub
  have hCF0_pos : 0 < C_F 0 := lt_of_lt_of_le (by positivity) hCF0_lb
  have hKD_pos : 0 < K * β ^ D := mul_pos hK (pow_pos hβ_pos D)
  have hsq_lb : (c_var / β ^ 2) ^ 2 ≤ K * β ^ D * C_F 1 :=
    (pow_le_pow_left₀ (by positivity) hCF0_lb 2).trans hboch
  have hCF1_pos : 0 < C_F 1 :=
    lt_of_lt_of_le (div_pos (pow_pos (by positivity) 2) hKD_pos)
      ((div_le_iff₀' hKD_pos).mpr hsq_lb)
  have hrat_ub : C_F 0 / C_F 1 ≤ (K / c_var) * β ^ (D + 2) := by
    rw [div_le_iff₀ hCF1_pos]
    have h1 : C_F 0 * (c_var / β ^ 2) ≤ K * β ^ D * C_F 1 := by
      have hm := mul_le_mul_of_nonneg_left hCF0_lb (le_of_lt hCF0_pos)
      change C_F 0 * (c_var / β ^ 2) ≤ C_F 0 * C_F 0 at hm
      rw [← sq] at hm; exact hm.trans hboch
    have h2 : C_F 0 ≤ (K * β ^ D * C_F 1) / (c_var / β ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr h1
    have h3 : (K * β ^ D * C_F 1) / (c_var / β ^ 2) = (K / c_var) * β ^ (D + 2) * C_F 1 := by
      rw [pow_add]; field_simp [ne_of_gt hc_var, ne_of_gt hβ_pos]
    rwa [h3] at h2
  have hlog1 :
      Real.log (C_F 0 / C_F 1) ≤ Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β := by
    have h := Real.log_le_log (div_pos hCF0_pos hCF1_pos) hrat_ub
    rwa [Real.log_mul (ne_of_gt (div_pos hK hc_var)) (ne_of_gt (pow_pos hβ_pos _)),
      Real.log_pow] at h
  have hrf_lb : r_fine ≤ C_F 1 / C_F 0 := by
    have hinv := inv_anti₀ (div_pos hCF0_pos hCF1_pos) hrat_ub
    rw [inv_div] at hinv
    have hrew : ((K / c_var) * β ^ (D + 2))⁻¹ = r_fine := by
      dsimp only [r_fine]; field_simp [ne_of_gt hK, ne_of_gt hc_var, ne_of_gt hβ_pos]
    rwa [hrew] at hinv
  have hCF1_le0 : C_F 1 ≤ C_F 0 :=
    sliceConnectedCorrelator_unit_antitone heven_Lk0 hMf2 hβ_nn hF_zs hF_gauge hF_cont
      (Nat.zero_le 1) (by omega : 1 ≤ Mfine)
  have hrf_pos : 0 < r_fine := by dsimp only [r_fine]; positivity
  have hrf_le1 : r_fine ≤ 1 := hrf_lb.trans ((div_le_one hCF0_pos).mpr hCF1_le0)
  have hrc_pos : 0 < r_coarse := pow_pos hrf_pos (2 ^ k)
  have hrc_le1 : r_coarse ≤ 1 := pow_le_one₀ (le_of_lt hrf_pos) hrf_le1
  -- Fine all-time (`t ≤ Mfine`) survival & step ratios:
  have hfine_all : ∀ {t : ℕ}, t ≤ Mfine →
      (c_var / β ^ 2) * r_fine ^ t ≤ C_F t ∧
      0 < C_F t ∧
      Real.log (C_F 0 / C_F t) ≤
        (t : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
    intro t ht
    have hpow_t := sliceConnectedCorrelator_ge_pow_unit_ratio heven_Lk0 hMf2 hβ_nn
      hF_zs hF_gauge hF_cont ht
    change C_F 0 * (C_F 1 / C_F 0) ^ t ≤ C_F t at hpow_t
    have hlb : (c_var / β ^ 2) * r_fine ^ t ≤ C_F t :=
      (mul_le_mul hCF0_lb (pow_le_pow_left₀ (le_of_lt hrf_pos) hrf_lb t)
        (le_of_lt (pow_pos hrf_pos t)) (le_of_lt hCF0_pos)).trans hpow_t
    have hpos_t : 0 < C_F t := lt_of_lt_of_le (by positivity) hlb
    have hdiv_t : C_F 0 / C_F t ≤ (C_F 0 / C_F 1) ^ t := by
      have hp_pos : 0 < (C_F 1 / C_F 0) ^ t := pow_pos (div_pos hCF1_pos hCF0_pos) t
      have h1 : C_F 0 / C_F t ≤ C_F 0 / (C_F 0 * (C_F 1 / C_F 0) ^ t) :=
        div_le_div_of_nonneg_left (le_of_lt hCF0_pos) (mul_pos hCF0_pos hp_pos) hpow_t
      have h2 : C_F 0 / (C_F 0 * (C_F 1 / C_F 0) ^ t) = (C_F 0 / C_F 1) ^ t := by
        rw [div_mul_eq_div_div, div_self (ne_of_gt hCF0_pos), one_div, ← inv_pow, inv_div]
      rwa [h2] at h1
    have hlog_t :
        Real.log (C_F 0 / C_F t) ≤
          (t : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
      have h1 := Real.log_le_log (div_pos hCF0_pos hpos_t) hdiv_t
      rw [Real.log_pow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg t))
    exact ⟨hlb, hpos_t, hlog_t⟩
  have hos_fine :=
    temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
      heven_Lk0 hMf2 hβ_nn hF_zs hF_gauge hF_cont
  have hfine_step : ∀ {t : ℕ}, t < Mfine →
      r_fine ≤ C_F (t + 1) / C_F t ∧
      C_F (t + 1) / C_F t ≤ 1 ∧
      ∀ {s : ℕ}, t + s ≤ Mfine → r_fine ^ s ≤ C_F (t + s) / C_F t := by
    intro t ht_lt
    have hsucc_pos : 0 < C_F (t + 1) := (hfine_all (by omega : t + 1 ≤ Mfine)).2.1
    have hhier := hos_fine.2.2.2.1 (τ₁ := t) (τ₂ := t) le_rfl ht_lt hsucc_pos
    refine ⟨hrf_lb.trans hhier.2.2.2.2.2.1, hhier.2.2.2.2.2.2.2, fun {s} hs => ?_⟩
    induction s with
    | zero =>
        simp only [pow_zero, Nat.add_zero]
        rw [div_self (ne_of_gt (hfine_all (le_of_lt ht_lt)).2.1)]
    | succ s ihs =>
        have hs_lt : t + s < Mfine := by omega
        have hnext_pos : 0 < C_F (t + s + 1) := (hfine_all (by omega : t + s + 1 ≤ Mfine)).2.1
        have hh_next := hos_fine.2.2.2.1 (τ₁ := 0) (τ₂ := t + s) (Nat.zero_le _) hs_lt hnext_pos
        have hstep_next : r_fine ≤ C_F (t + s + 1) / C_F (t + s) :=
          hrf_lb.trans (by simpa using hh_next.2.2.2.2.2.2.1)
        have hCt_pos : 0 < C_F t := (hfine_all (le_of_lt ht_lt)).2.1
        have hCts_pos : 0 < C_F (t + s) := (hfine_all (le_of_lt hs_lt)).2.1
        calc r_fine ^ (s + 1)
            = r_fine ^ s * r_fine := pow_succ _ _
          _ ≤ (C_F (t + s) / C_F t) * (C_F (t + s + 1) / C_F (t + s)) :=
              mul_le_mul (ihs (le_of_lt hs_lt)) hstep_next (le_of_lt hrf_pos)
                (le_of_lt (div_pos hCts_pos hCt_pos))
          _ = C_F (t + (s + 1)) / C_F t := by
              rw [show t + (s + 1) = t + s + 1 by omega]
              field_simp [ne_of_gt hCt_pos, ne_of_gt hCts_pos]
  -- Coarse half-torus (`τ ≤ M_half 0`) bounds:
  have hcoarse_half : ∀ {τ : ℕ}, τ ≤ M_half 0 →
      (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
      0 < C_c τ ∧
      Real.log (C_c 0 / C_c τ) ≤
        ((2 ^ k * τ : ℕ) : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
    intro τ hτ
    have ht_le : 2 ^ k * τ ≤ Mfine := Nat.mul_le_mul_left (2 ^ k) hτ
    rcases hfine_all ht_le with ⟨hlb, hpos, hlog⟩
    have hpow_eq : r_fine ^ (2 ^ k * τ) = r_coarse ^ τ := pow_mul r_fine (2 ^ k) τ
    have hc0 : C_c 0 = C_F 0 := by
      dsimp only [C_c, C_F, wk, F, Lk]; rw [hm45_os.1.2.2 0, Nat.mul_zero]
    have hcτ : C_c τ = C_F (2 ^ k * τ) := hm45_os.1.2.2 τ
    rw [← hcτ, hpow_eq] at hlb
    rw [← hcτ] at hpos
    rw [← hc0, ← hcτ] at hlog
    exact ⟨hlb, hpos, hlog⟩
  -- Coarse full-period (`τ ≤ M 0`) bounds via coarse midpoint reflection:
  have hcoarse_full : ∀ {τ : ℕ}, τ ≤ M 0 →
      (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
      (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ := by
    intro τ hτ
    by_cases hle : τ ≤ M_half 0
    · have hmin : min τ (M 0 - τ) = τ := min_eq_left (by omega)
      rw [hmin]
      exact ⟨(hcoarse_half hle).1, (hcoarse_half hle).1⟩
    · have hsub_le : M 0 - τ ≤ M_half 0 := by omega
      have hmin : min τ (M 0 - τ) = M 0 - τ := min_eq_right (by omega)
      have hrefl : C_c (M 0 - τ) = C_c τ := hm45_os.2.2.1 hτ
      have h1 : (c_var / β ^ 2) * r_coarse ^ (M 0 - τ) ≤ C_c τ := by
        rw [← hrefl]; exact (hcoarse_half hsub_le).1
      rw [hmin]
      refine ⟨h1, ?_⟩
      refine (mul_le_mul_of_nonneg_left
        (pow_antitone_of_pos_le_one_m48 (le_of_lt hrc_pos) hrc_le1 (by omega : M 0 - τ ≤ τ))
        (by positivity)).trans h1
  -- Coarse consecutive & `s`-step ratios (`τ < M_half 0`):
  have hcoarse_step : ∀ {τ : ℕ}, τ < M_half 0 →
      r_coarse ≤ C_c (τ + 1) / C_c τ ∧
      C_c (τ + 1) / C_c τ ≤ 1 ∧
      ∀ {s : ℕ}, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ := by
    intro τ hτ_lt
    have ht_lt : 2 ^ k * τ < Mfine := Nat.mul_lt_mul_of_pos_left hτ_lt (by omega)
    have h1 := (hfine_step ht_lt).2.2 (s := 2 ^ k)
      (show 2 ^ k * τ + 2 ^ k ≤ Mfine by dsimp only [Mfine]; nlinarith)
    have hadd1 : 2 ^ k * τ + 2 ^ k = 2 ^ k * (τ + 1) := by ring
    dsimp only [C_F, F, Lk] at h1
    rw [hadd1, ← hm45_os.1.2.2 (τ + 1), ← hm45_os.1.2.2 τ] at h1
    have hsucc_pos : 0 < C_c (τ + 1) := (hcoarse_half (by omega : τ + 1 ≤ M_half 0)).2.1
    have hle1 : C_c (τ + 1) / C_c τ ≤ 1 :=
      (hm45_os.2.2.2.2.2.2 le_rfl hτ_lt hsucc_pos).2.2.2.2.2.2
    refine ⟨h1, hle1, fun {s} hs => ?_⟩
    have hs_fine := (hfine_step ht_lt).2.2 (s := 2 ^ k * s)
      (show 2 ^ k * τ + 2 ^ k * s ≤ Mfine by dsimp only [Mfine]; nlinarith)
    have hadds : 2 ^ k * τ + 2 ^ k * s = 2 ^ k * (τ + s) := by ring
    have hpow_s : r_fine ^ (2 ^ k * s) = r_coarse ^ s := pow_mul r_fine (2 ^ k) s
    dsimp only [C_F, F, Lk] at hs_fine
    rw [hadds, hpow_s, ← hm45_os.1.2.2 (τ + s), ← hm45_os.1.2.2 τ] at hs_fine
    exact hs_fine
  -- Zero UV variance & closed-loop macroscopic-lag (`2^k * τ`) fine step-ratio bridge:
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  rcases hcas.2.1 (continuous_boltzmannWeight β) (boltzmannWeight_pos β) hw0_g with
    ⟨_, _, _, _, hk_pull, hkF⟩
  have hEk_eq : iteratedCondExpectation k (boltzmannWeight (N := N) (L := Lk) β) F = O := by
    funext V; exact (hk_pull hO_cont).2 V
  have huv_zero :
      iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F = 0 := by
    have hcorr_cas := (hcas.2.2 β hF_cont hF_gauge).2.1
    rw [← hcorr_cas, hEk_eq]
    have hzero_fn : (fun U : GaugeConfig N Lk => F U - O (pureRGDecimate k U)) = fun _ => 0 := by
      funext U; dsimp only [F, Function.comp_apply]; ring
    rw [hzero_fn]
    unfold wilsonVariance wilsonExpectation
    simp
  have hbridge :=
    (multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge (N := N)).2.1
      k heven_M0 hMh0 hβ_pos hF_zs hF_gauge hF_cont hCF0_ub
      (C_uv_ub := 0) (by rw [huv_zero, zero_div])
  dsimp only at hbridge
  rw [hEk_eq] at hbridge
  refine ⟨⟨hrf_pos, hrf_le1, hrc_pos, hrc_le1⟩, hcoarse_half, hcoarse_full, hcoarse_step,
    huv_zero, fun {τ} hτ1 hτ_lt => ?_⟩
  let c_IR : ℝ := c_var * r_coarse ^ τ
  have hc_IR_pos : 0 < c_IR := mul_pos hc_var (pow_pos hrc_pos τ)
  have hc_IR_le : 0 + c_IR ≤ β ^ 2 * C_c τ := by
    rw [zero_add]
    have h := (hcoarse_half (le_of_lt hτ_lt)).1
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg β)
    have hrew : β ^ 2 * ((c_var / β ^ 2) * r_coarse ^ τ) = c_IR := by
      dsimp only [c_IR]; field_simp [ne_of_gt hβ_pos]
    rwa [hrew] at hmul
  have hbr := hbridge.2 hτ1 hτ_lt hc_IR_pos hc_IR_le
  have ht_lt : 2 ^ k * τ < Mfine := Nat.mul_lt_mul_of_pos_left hτ_lt (by omega)
  have hfs := hfine_step ht_lt
  exact ⟨hfs.1, hbr.2.2.2.1, hbr.2.2.2.2.1,
    fun {s} hs => ⟨hfs.2.2 hs, hbr.2.2.2.2.2 hs⟩⟩

/-- **Flagship Theorem 2 (4D-Volume-Uniform `Ω_N(2^k / β²)` Coarse Effective-RG `S_3`-Cubic &
`A_1^{++}` `O_h`-Octahedral Glueball Coercivity, `Real.log β ≤ L`-Free Multi-Loop Localized
Bochner–Fourier Transfer, All-Time Polynomial Survival, and Unconditional Macroscopic-Lag
`2^k · τ` Fine Step-Ratio Bounds)**:
Across every `2 ≤ N` and every dyadic RG scale depth `k : ℕ`:
1. **`Real.log β ≤ L`-Free Multi-Loop Localized Spatial-Box Bochner–Fourier Inequalities &
   All-Scale (`∀ k : ℕ`) Weak-Coupling (`2 ≤ β`) All-Time (`∀ τ : ℕ`) Strict Positivity**:
   - On every coarse torus `M` with `M 0 = 2 * M₀`, `2 ≤ M₀`, `∀ α, 2 ≤ M α`, `2 ≤ β`, and
     `y 0 = 0`, **both** `zeroSliceCubicScalarPlaquette y` and the full 96-element `A_1^{++}`
     `zeroSliceOctahedralScalarPlaquette y` satisfy strict positivity
     `0 < sliceConnectedCorrelator N (rgScaleLattice k M) β (O ∘ pureRGDecimate k) t` (`∀ t : ℕ`)
     and `0 < weightedConnectedCorrelator wk O τ` (`∀ τ : ℕ`);
   - Whenever `∀ α, M α = 2 * M_half α` and `2 ≤ β` (**with zero `Real.log β ≤ L` hypothesis!**),
     `(C_{F_cub}(0))² ≤ coarseCubicGlueballPolyConst N k * β ^ (coarseCubicGlueballPolyDeg N k) * C_{F_cub}(1)`
     provided `∀ α, 2 ≤ M_half α`, and
     `(C_{F_oct}(0))² ≤ coarseOctahedralGlueballPolyConst N k * β ^ (coarseOctahedralGlueballPolyDeg N k) * C_{F_oct}(1)`
     provided `2 ≤ M_half 0` and `∀ i : Fin 3, 3 ≤ M_half i.succ`.
2. **Constructive (`∃ β₀`-Free) 4D-Volume-Uniform `Ω_N(2^k / β²)` Coercivity, All-Time Polynomial
   Survival, and Unconditional Macroscopic-Lag (`2^k · τ`) Fine Step-Ratio Bounds for Coarse
   `zeroSliceCubicScalarPlaquette y`**:
   Under `∀ α, M α = 2 * M_half α`, `∀ α, 2 ≤ M_half α`,
   `constructiveMultiscaleThreshold N k ≤ β`, `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`,
   and `y 0 = 0`:
   - `1 / 2 ≤ weightedExpectation wk O_cub`,
   - `2^k * ((N² - 1) / (2592 N² β²)) ≤ ⟨(F_cub - foldedTransfer Mfine 0 β F_cub)²⟩_β`,
   - `coarseCubicGlueballVarianceConst N k / β² ≤ C_c(0) - C_c(τ)` (`1 ≤ τ ≤ M 0 - 1`),
   - `coarseCubicGlueballVarianceConst N k / β² ≤ weightedVariance wk O_cub ≤ (2 * 256^k * exp(stage1CancelRate N)) / β²`,
   - all-time (`0 ≤ τ ≤ M_half 0` and full-period `0 ≤ τ ≤ M 0`) polynomial lower bounds, coarse
     step-ratio bounds, and unconditional closed-loop macroscopic-lag (`2^k * τ`) fine single-step
     & `s`-step ratio lower bounds.
3. **Constructive (`∃ β₀`-Free) 4D-Volume-Uniform `Ω_N(2^k / β²)` Coercivity, All-Time Polynomial
   Survival, and Unconditional Macroscopic-Lag (`2^k · τ`) Fine Step-Ratio Bounds for the Full
   96-Element `A_1^{++}` (`O_h × ℤ_2^{(C)}`) `zeroSliceOctahedralScalarPlaquette y`**:
   Under `∀ α, M α = 2 * M_half α`, `2 ≤ M_half 0`, `∀ i : Fin 3, 3 ≤ M_half i.succ`,
   `constructiveMultiscaleThreshold N k ≤ β`, `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`,
   and `y 0 = 0`, the exact same suite of `Ω_N(2^k / β²)` coercivity, two-sided variance sandwich
   (`8×` sharper at `k = 0` than single-link clover bounds!), all-time polynomial survival, and
   closed-loop macroscopic-lag (`2^k * τ`) fine step-ratio bounds holds for
   `O_oct = zeroSliceOctahedralScalarPlaquette y`. -/
theorem coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ((∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 2 ≤ β → ∀ {y : Site4D M}, y 0 = 0 →
          let Lk := rgScaleLattice k M
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
          (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β
            (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k) t) ∧
          (∀ τ : ℕ, 0 < weightedConnectedCorrelator wk (zeroSliceCubicScalarPlaquette y) τ) ∧
          (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β
            (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k) t) ∧
          (∀ τ : ℕ, 0 < weightedConnectedCorrelator wk
            (zeroSliceOctahedralScalarPlaquette y) τ)) ∧
      (∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) → (∀ α : Fin 4, 2 ≤ M_half α) →
        ∀ {β : ℝ}, 2 ≤ β → ∀ {y : Site4D M}, y 0 = 0 →
          let Lk := rgScaleLattice k M
          let F_cub : GaugeConfig N Lk → ℝ := zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k
          0 < coarseCubicGlueballPolyConst N k ∧
          (sliceConnectedCorrelator N Lk β F_cub 0) ^ 2 ≤
            coarseCubicGlueballPolyConst N k * β ^ (coarseCubicGlueballPolyDeg N k) *
              sliceConnectedCorrelator N Lk β F_cub 1) ∧
      (∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ α : Fin 4, M α = 2 * M_half α) →
        2 ≤ M_half 0 → (∀ i : Fin 3, 3 ≤ M_half i.succ) →
        ∀ {β : ℝ}, 2 ≤ β → ∀ {y : Site4D M}, y 0 = 0 →
          let Lk := rgScaleLattice k M
          let F_oct : GaugeConfig N Lk → ℝ :=
            zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
          0 < coarseOctahedralGlueballPolyConst N k ∧
          (sliceConnectedCorrelator N Lk β F_oct 0) ^ 2 ≤
            coarseOctahedralGlueballPolyConst N k * β ^ (coarseOctahedralGlueballPolyDeg N k) *
              sliceConnectedCorrelator N Lk β F_oct 1)) ∧
    (∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) → (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ {y : Site4D M}, y 0 = 0 →
        let Lk := rgScaleLattice k M
        let Mfine := 2 ^ k * M_half 0
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_cub := zeroSliceCubicScalarPlaquette (N := N) y
        let C_c := weightedConnectedCorrelator wk O_cub
        let F_cub : GaugeConfig N Lk → ℝ := O_cub ∘ pureRGDecimate k
        let C_F := sliceConnectedCorrelator N Lk β F_cub
        let c_var := coarseCubicGlueballVarianceConst N k
        let K_k := coarseCubicGlueballPolyConst N k
        let D_k := coarseCubicGlueballPolyDeg N k
        let r_fine : ℝ := (c_var / K_k) / β ^ (D_k + 2)
        let r_coarse : ℝ := r_fine ^ (2 ^ k)
        let C_var_ub : ℝ := 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)
        (0 < c_var ∧ 0 < K_k ∧ 0 < r_fine ∧ r_fine ≤ 1 ∧ 0 < r_coarse ∧ r_coarse ≤ 1) ∧
        ((1 / 2 : ℝ) ≤ weightedExpectation wk O_cub ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            wilsonExpectation N Lk β (fun U => (F_cub U - foldedTransfer Mfine 0 β F_cub U) ^ 2) ∧
          (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → c_var / β ^ 2 ≤ C_c 0 - C_c τ) ∧
          c_var / β ^ 2 ≤ weightedVariance wk O_cub ∧
          weightedVariance wk O_cub ≤ C_var_ub / β ^ 2) ∧
        (∀ τ : ℕ, 0 < C_c τ) ∧
        (∀ {τ : ℕ}, τ ≤ M_half 0 →
          (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
          Real.log (C_c 0 / C_c τ) ≤
            ((2 ^ k * τ : ℕ) : ℝ) *
              (Real.log (K_k / c_var) + ((D_k + 2 : ℕ) : ℝ) * Real.log β)) ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
          (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ) ∧
        (∀ {τ : ℕ}, τ < M_half 0 →
          r_coarse ≤ C_c (τ + 1) / C_c τ ∧ C_c (τ + 1) / C_c τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ) ∧
        (iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F_cub = 0 ∧
          ∀ {τ : ℕ}, 1 ≤ τ → τ < M_half 0 →
            r_fine ≤ C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
            Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) /
              ((2 ^ k * τ : ℕ) : ℝ)) ≤
              C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
            C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
            ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M_half 0 →
              r_fine ^ s ≤ C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ) ∧
              (Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) /
                ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) ∧
    (∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      2 ≤ M_half 0 → (∀ i : Fin 3, 3 ≤ M_half i.succ) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
      ∀ {y : Site4D M}, y 0 = 0 →
        let Lk := rgScaleLattice k M
        let Mfine := 2 ^ k * M_half 0
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_oct := zeroSliceOctahedralScalarPlaquette (N := N) y
        let C_c := weightedConnectedCorrelator wk O_oct
        let F_oct : GaugeConfig N Lk → ℝ := O_oct ∘ pureRGDecimate k
        let C_F := sliceConnectedCorrelator N Lk β F_oct
        let c_var := coarseOctahedralGlueballVarianceConst N k
        let K_k := coarseOctahedralGlueballPolyConst N k
        let D_k := coarseOctahedralGlueballPolyDeg N k
        let r_fine : ℝ := (c_var / K_k) / β ^ (D_k + 2)
        let r_coarse : ℝ := r_fine ^ (2 ^ k)
        let C_var_ub : ℝ := 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)
        (0 < c_var ∧ 0 < K_k ∧ 0 < r_fine ∧ r_fine ≤ 1 ∧ 0 < r_coarse ∧ r_coarse ≤ 1) ∧
        ((1 / 2 : ℝ) ≤ weightedExpectation wk O_oct ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            wilsonExpectation N Lk β (fun U => (F_oct U - foldedTransfer Mfine 0 β F_oct U) ^ 2) ∧
          (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → c_var / β ^ 2 ≤ C_c 0 - C_c τ) ∧
          c_var / β ^ 2 ≤ weightedVariance wk O_oct ∧
          weightedVariance wk O_oct ≤ C_var_ub / β ^ 2) ∧
        (∀ τ : ℕ, 0 < C_c τ) ∧
        (∀ {τ : ℕ}, τ ≤ M_half 0 →
          (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
          Real.log (C_c 0 / C_c τ) ≤
            ((2 ^ k * τ : ℕ) : ℝ) *
              (Real.log (K_k / c_var) + ((D_k + 2 : ℕ) : ℝ) * Real.log β)) ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
          (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ) ∧
        (∀ {τ : ℕ}, τ < M_half 0 →
          r_coarse ≤ C_c (τ + 1) / C_c τ ∧ C_c (τ + 1) / C_c τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ) ∧
        (iteratedExpectedUVVarianceSum k (boltzmannWeight (N := N) (L := Lk) β) F_oct = 0 ∧
          ∀ {τ : ℕ}, 1 ≤ τ → τ < M_half 0 →
            r_fine ≤ C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
            Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) /
              ((2 ^ k * τ : ℕ) : ℝ)) ≤
              C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
            C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
            ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M_half 0 →
              r_fine ^ s ≤ C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ) ∧
              (Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) /
                ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
                C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ))) := by
  have hN1 : 1 ≤ N := by omega
  have hall_pos :
      ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 2 ≤ β → ∀ {y : Site4D M}, y 0 = 0 →
          let Lk := rgScaleLattice k M
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
          (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β
            (zeroSliceCubicScalarPlaquette y ∘ pureRGDecimate k) t) ∧
          (∀ τ : ℕ, 0 < weightedConnectedCorrelator wk (zeroSliceCubicScalarPlaquette y) τ) ∧
          (∀ t : ℕ, 0 < sliceConnectedCorrelator N Lk β
            (zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k) t) ∧
          (∀ τ : ℕ, 0 < weightedConnectedCorrelator wk
            (zeroSliceOctahedralScalarPlaquette y) τ) := by
    intro M _ M₀ hev0 hM₀ hM2 β hβ y hy0
    rcases coarseCubic_and_octahedral_nonconstant_m48 (N := N) hN k hM2 hy0 with
      ⟨hcub0, hoct0⟩
    let ι3 := { q : Fin 3 × Fin 3 // q.1 < q.2 }
    have : Nonempty ι3 := ⟨⟨(0, 1), by decide⟩⟩
    have hcard3 : Fintype.card ι3 = 3 := by decide
    have : Nonempty CloverIdx := ⟨(⟨(0, 1), by decide⟩, false, false)⟩
    rcases multiRectAvg_allTime_pos_of_zero_pos_m48 hN k hev0 hM₀ hM2 hβ
      (fun _ : ι3 => embedRGScaleSite k y)
      (fun _ => embedRGScaleSite_zero_coord_m48 k hy0)
      (μ_c := fun q : ι3 => q.1.1.succ) (ν_c := fun q : ι3 => q.1.2.succ)
      (fun _ => Fin.succ_ne_zero _) (fun _ => Fin.succ_ne_zero _)
      (fun q => ne_of_lt (Fin.succ_lt_succ_iff.mpr q.2))
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
      (zeroSliceCubicScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceCubicScalarPlaquette y)
      (fun U => by
        rw [zeroSliceCubic_pureRGDecimate_eq_avg_m48 k hy0 U, hcard3]; push_cast; rfl)
      (hcub0 β) with ⟨hcub_f, hcub_c⟩
    rcases multiRectAvg_allTime_pos_of_zero_pos_m48 hN k hev0 hM₀ hM2 hβ
      (fun c : CloverIdx => embedRGScaleSite k (cloverCoarseBaseSite_m48 y c))
      (fun c => embedRGScaleSite_zero_coord_m48 k (cloverCoarseBaseSite_zero_m48 y c))
      (μ_c := fun c : CloverIdx => c.1.1.1.succ)
      (ν_c := fun c : CloverIdx => c.1.1.2.succ)
      (fun _ => Fin.succ_ne_zero _) (fun _ => Fin.succ_ne_zero _)
      (fun c => ne_of_lt (Fin.succ_lt_succ_iff.mpr c.1.2))
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceOctahedralScalarPlaquette y)
      (fun U => by
        rw [zeroSliceOctahedral_pureRGDecimate_eq_avg_m48 k y U, card_cloverIdx]; push_cast; rfl)
      (hoct0 β) with ⟨hoct_f, hoct_c⟩
    exact ⟨hcub_f, hcub_c, hoct_f, hoct_c⟩
  refine ⟨⟨hall_pos,
      fun {_M _Mh} _ hev hMh2 {_β} hβ {_y} hy0 =>
        ⟨coarseCubicGlueballPolyConst_pos_m48 hN1 k,
         coarseCubic_correlator_zero_sq_le_poly_one_m48 hN k hev hMh2 hβ hy0⟩,
      fun {_M _Mh} _ hev hMh0 hMhs3 {_β} hβ {_y} hy0 =>
        ⟨coarseOctahedralGlueballPolyConst_pos_m48 hN1 k,
         coarseOctahedral_correlator_zero_sq_le_poly_one_m48 hN k hev hMh0 hMhs3 hβ hy0⟩⟩,
    ?_, ?_⟩
  · -- Part 2: Constructive `zeroSliceCubicScalarPlaquette y` suite
    intro M M_half _ hev hMh2 β hβ_thr hlogLs y hy0
    have hβ2 : (2 : ℝ) ≤ β :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ_thr)
    have hβ1 : (1 : ℝ) ≤ β := by linarith
    have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := hev α; have := hMh2 α; omega
    have hcoerc := coarseCubic_coercivity_and_variance_sandwich_m48 hN k hev hMh2 hβ_thr hlogLs hy0
    have hboch := coarseCubic_correlator_zero_sq_le_poly_one_m48 hN k hev hMh2 hβ2 hy0
    have hc_var_pos := coarseCubicGlueballVarianceConst_pos_m48 hN k
    have hK_pos := coarseCubicGlueballPolyConst_pos_m48 hN1 k
    have hsurv := coarseGlueball_survival_and_stepRatio_of_bochner_m48
      (N := N) k (hev 0) (hMh2 0) hβ1 hc_var_pos hK_pos
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette y)
      (zeroSliceCubicScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceCubicScalarPlaquette y)
      hcoerc.2.2.2.1 hcoerc.2.2.2.2 hboch
    have hpos_all := (hall_pos (hev 0) (hMh2 0) hM2 hβ2 hy0).2.1
    exact ⟨⟨hc_var_pos, hK_pos, hsurv.1.1, hsurv.1.2.1, hsurv.1.2.2.1, hsurv.1.2.2.2⟩,
      hcoerc, hpos_all,
      fun hτ => ⟨(hsurv.2.1 hτ).1, (hsurv.2.1 hτ).2.2⟩,
      hsurv.2.2.1, hsurv.2.2.2.1, hsurv.2.2.2.2⟩
  · -- Part 3: Constructive 96-element `A_1^{++}` `zeroSliceOctahedralScalarPlaquette y` suite
    intro M M_half _ hev hMh0 hMhs3 β hβ_thr hlogLs y hy0
    have hβ2 : (2 : ℝ) ≤ β :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ_thr)
    have hβ1 : (1 : ℝ) ≤ β := by linarith
    have hMh2 : ∀ α : Fin 4, 2 ≤ M_half α :=
      Fin.cases hMh0 (fun i => le_trans (by decide : 2 ≤ 3) (hMhs3 i))
    have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := hev α; have := hMh2 α; omega
    have hcoerc := coarseOctahedral_coercivity_and_variance_sandwich_m48
      hN k hev hMh2 hβ_thr hlogLs hy0
    have hboch := coarseOctahedral_correlator_zero_sq_le_poly_one_m48
      hN k hev hMh0 hMhs3 hβ2 hy0
    have hc_var_pos := coarseOctahedralGlueballVarianceConst_pos_m48 hN k
    have hK_pos := coarseOctahedralGlueballPolyConst_pos_m48 hN1 k
    have hsurv := coarseGlueball_survival_and_stepRatio_of_bochner_m48
      (N := N) k (hev 0) hMh0 hβ1 hc_var_pos hK_pos
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
      (continuous_zeroSliceOctahedralScalarPlaquette y)
      hcoerc.2.2.2.1 hcoerc.2.2.2.2 hboch
    have hpos_all := (hall_pos (hev 0) hMh0 hM2 hβ2 hy0).2.2.2
    exact ⟨⟨hc_var_pos, hK_pos, hsurv.1.1, hsurv.1.2.1, hsurv.1.2.2.1, hsurv.1.2.2.2⟩,
      hcoerc, hpos_all,
      fun hτ => ⟨(hsurv.2.1 hτ).1, (hsurv.2.1 hτ).2.2⟩,
      hsurv.2.2.1, hsurv.2.2.2.1, hsurv.2.2.2.2⟩

/-! ## Section 3: Canonical Dyadic Physical RG Scale Selector (`dyadicPhysicalRGScale d_RG a`) and
`huv_log`-Free / `htemp_log_sched`-Free Multi-Scale Effective-RG to `A_1^{++}`-Certified
Continuous-Time Continuum Mass-Gap Bridge -/

instance instNeZeroTwoPowMul (k m : ℕ) [hm : NeZero m] : NeZero (2 ^ k * m) :=
  ⟨Nat.mul_ne_zero (ne_of_gt (Nat.one_le_pow k 2 (by decide))) (NeZero.ne m)⟩

private theorem dyadicFloorLog2_spec_m48 (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (dyadicFloorLog2 m) ≤ m ∧ m < 2 ^ (dyadicFloorLog2 m + 1) := by
  rw [dyadicFloorLog2]
  by_cases hle : m ≤ 1
  · simp only [hle, ↓reduceIte]
    omega
  · simp only [hle, ↓reduceIte]
    rcases dyadicFloorLog2_spec_m48 (m / 2) (by omega) with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [pow_succ']
      omega
    · rw [pow_succ' 2 (dyadicFloorLog2 (m / 2) + 1)]
      omega
termination_by m
decreasing_by omega

private theorem pow2_mono_m48 {a b : ℕ} (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
      rw [pow_succ']
      omega

private theorem le_dyadicFloorLog2_of_pow_le_m48 {K m : ℕ} (hpow : 2 ^ K ≤ m) :
    K ≤ dyadicFloorLog2 m := by
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow K 2 (by decide)) hpow
  have hlt : 2 ^ K < 2 ^ (dyadicFloorLog2 m + 1) :=
    lt_of_le_of_lt hpow (dyadicFloorLog2_spec_m48 m hm1).2
  by_contra hgt
  push Not at hgt
  have hle : 2 ^ (dyadicFloorLog2 m + 1) ≤ 2 ^ K := pow2_mono_m48 hgt
  omega

private theorem dyadicPhysicalRGScale_window_m48 {d_RG a : ℝ}
    (ha_pos : 0 < a) (had : a ≤ d_RG) :
    d_RG / 2 < ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) * a ∧
      ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) * a ≤ d_RG := by
  let m : ℕ := Nat.floor (d_RG / a)
  have h1_le_div : (1 : ℝ) ≤ d_RG / a := (one_le_div ha_pos).mpr had
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast h1_le_div)
  rcases dyadicFloorLog2_spec_m48 m hm1 with ⟨hlo, hhi⟩
  change 2 ^ (dyadicPhysicalRGScale d_RG a) ≤ m at hlo
  change m < 2 ^ (dyadicPhysicalRGScale d_RG a + 1) at hhi
  have hd_nn : 0 ≤ d_RG := le_trans (le_of_lt ha_pos) had
  have hlo_r : ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) ≤ d_RG / a :=
    le_trans (by exact_mod_cast hlo) (Nat.floor_le (div_nonneg hd_nn (le_of_lt ha_pos)))
  have hub : ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) * a ≤ d_RG :=
    (le_div_iff₀ ha_pos).mp hlo_r
  have hm1_le : m + 1 ≤ 2 * 2 ^ (dyadicPhysicalRGScale d_RG a) := by
    rw [pow_succ'] at hhi; omega
  have hlt_fl : d_RG / a < (m : ℝ) + 1 := Nat.lt_floor_add_one (d_RG / a)
  have hm1_r : (m : ℝ) + 1 ≤ 2 * ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) := by
    exact_mod_cast hm1_le
  have hdiv_lt : d_RG / a < 2 * ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) :=
    lt_of_lt_of_le hlt_fl hm1_r
  have hmul_lt : d_RG < (2 * ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ)) * a :=
    (div_lt_iff₀ ha_pos).mp hdiv_lt
  exact ⟨by linarith, hub⟩

private theorem tendsto_dyadicPhysicalRGScale_atTop_m48
    {N : ℕ} (hN1 : 1 ≤ N) {Λ_L d_RG : ℝ} (hΛ : 0 < Λ_L) (hd : 0 < d_RG)
    {βseq : ℕ → ℝ} (hβ_top : Tendsto βseq atTop atTop) :
    Tendsto
      (fun n => dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
      atTop atTop := by
  let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  rw [Filter.tendsto_atTop]
  intro K
  have h2K_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow K 2 (by decide)
  have hε : 0 < d_RG / ((2 ^ K : ℕ) : ℝ) := div_pos hd h2K_pos
  filter_upwards [ha0.eventually (gt_mem_nhds hε), ha_pos_ev] with n hlt hap
  have hmul : aseq n * ((2 ^ K : ℕ) : ℝ) ≤ d_RG := le_of_lt ((lt_div_iff₀ h2K_pos).mp hlt)
  have h2K_le : ((2 ^ K : ℕ) : ℝ) ≤ d_RG / aseq n :=
    (le_div_iff₀ hap).mpr (by linarith)
  exact le_dyadicFloorLog2_of_pow_le_m48 (Nat.le_floor h2K_le)

private theorem le_of_pow_le_pow_pos_m48 {a b : ℝ} {n : ℕ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 1 ≤ n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hstrict : ∀ m : ℕ, 1 ≤ m → b ^ m < a ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ihr =>
        cases r with
        | zero => simpa using hlt
        | succ r' =>
            have hr1 : b ^ (r' + 1) < a ^ (r' + 1) := ihr (by omega)
            have ha_pos : 0 < a := lt_of_le_of_lt hb hlt
            have har_pos : 0 < a ^ (r' + 1) := pow_pos ha_pos _
            calc b ^ (r' + 1 + 1)
                = b ^ (r' + 1) * b := pow_succ _ _
              _ ≤ a ^ (r' + 1) * b := mul_le_mul_of_nonneg_right (le_of_lt hr1) hb
              _ < a ^ (r' + 1) * a := mul_lt_mul_of_pos_left hlt har_pos
              _ = a ^ (r' + 1 + 1) := (pow_succ _ _).symm
  exact not_lt_of_ge h (hstrict n hn)

/-- **Coarse Effective-RG OS Midpoint-to-All-Time Exponential Upgrade**:
On any coarse torus `M` (`M 0 = 2 * M₀`, `2 ≤ M₀`, `0 ≤ β`) at any dyadic RG depth `k : ℕ`,
3-point OS log-convexity of `weightedConnectedCorrelator wk O` automatically upgrades a
**single-point coarse midpoint bound** `C^{w_k}_O(M₀) ≤ q_RG^{M₀} Var_{w_k}(O)` (`0 ≤ q_RG`) to
all-time exponential decay `C^{w_k}_O(τ) ≤ q_RG^τ Var_{w_k}(O)` across `0 ≤ τ ≤ M₀` and
reflection-symmetric full-period decay `C^{w_k}_O(τ) ≤ q_RG^{min(τ, M_0 - τ)} Var_{w_k}(O)` across
`0 ≤ τ ≤ M 0`. -/
private theorem coarseEffectiveOS_midpoint_to_allTime_exponential_m48
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ_nn : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O)
    {q_RG : ℝ} (hq_nn : 0 ≤ q_RG)
    (hmid :
      weightedConnectedCorrelator
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O M₀ ≤
      q_RG ^ M₀ *
        weightedVariance
          (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    (∀ {τ : ℕ}, τ ≤ M₀ →
      weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
    (∀ {τ : ℕ}, τ ≤ M 0 →
      weightedConnectedCorrelator wk O τ ≤
        q_RG ^ (min τ (M 0 - τ)) * weightedVariance wk O) := by
  intro wk
  let Lk := rgScaleLattice k M
  let C_c : ℕ → ℝ := weightedConnectedCorrelator wk O
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont
  have hCc0 : C_c 0 = weightedVariance wk O := by
    have h1 : C_c 0 = sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 := by
      dsimp only [C_c, wk, Lk]
      rw [hm45_os.1.2.2 0, Nat.mul_zero]
    have h2 : sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 =
        wilsonVariance N Lk β (O ∘ pureRGDecimate k) := by
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    exact (h1.trans h2).trans hm45_os.1.2.1.symm
  have hhalf : ∀ {τ : ℕ}, τ ≤ M₀ → C_c τ ≤ q_RG ^ τ * weightedVariance wk O := by
    intro τ hτ
    rcases eq_or_lt_of_le (hm45_os.2.1 0) with h0_eq | h0_pos
    · have hle0 : C_c τ ≤ 0 := (hm45_os.2.2.2.2.1 (Nat.zero_le τ) hτ).trans h0_eq.symm.le
      change 0 = C_c 0 at h0_eq
      rw [← hCc0, ← h0_eq, mul_zero]
      exact hle0
    · have hlc := logConvex_pow_le_endpoints (f := C_c) (K := M₀) (by omega : 1 ≤ M₀)
        (fun j _ => hm45_os.2.1 j)
        (fun j hj1 hjK => hm45_os.2.2.2.1 hj1 (by omega : j ≤ M₀))
        hτ
      have hmid' : C_c M₀ ≤ q_RG ^ M₀ * C_c 0 := by
        change C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O at hmid
        rwa [← hCc0] at hmid
      have hpow_mid : (C_c M₀) ^ τ ≤ (q_RG ^ M₀ * C_c 0) ^ τ :=
        pow_le_pow_left₀ (hm45_os.2.1 M₀) hmid' τ
      have hcomb : (C_c τ) ^ M₀ ≤ (q_RG ^ τ * C_c 0) ^ M₀ := by
        calc (C_c τ) ^ M₀
            ≤ (C_c 0) ^ (M₀ - τ) * (C_c M₀) ^ τ := hlc
          _ ≤ (C_c 0) ^ (M₀ - τ) * (q_RG ^ M₀ * C_c 0) ^ τ :=
              mul_le_mul_of_nonneg_left hpow_mid (pow_nonneg (le_of_lt h0_pos) _)
          _ = (q_RG ^ τ * C_c 0) ^ M₀ := by
              rw [mul_pow (q_RG ^ M₀) (C_c 0) τ, ← pow_mul q_RG M₀ τ,
                Nat.mul_comm M₀ τ, pow_mul q_RG τ M₀]
              have hring :
                  (C_c 0) ^ (M₀ - τ) * ((q_RG ^ τ) ^ M₀ * (C_c 0) ^ τ) =
                    (q_RG ^ τ) ^ M₀ * ((C_c 0) ^ (M₀ - τ) * (C_c 0) ^ τ) := by ring
              rw [hring, ← pow_add, Nat.sub_add_cancel hτ, ← mul_pow]
      rw [← hCc0]
      exact le_of_pow_le_pow_pos_m48 (hm45_os.2.1 τ)
        (mul_nonneg (pow_nonneg hq_nn τ) (le_of_lt h0_pos)) (by omega) hcomb
  refine ⟨hhalf, fun {τ} hτ => ?_⟩
  by_cases hle : τ ≤ M₀
  · rw [min_eq_left (by omega)]
    exact hhalf hle
  · have hsub : M 0 - τ ≤ M₀ := by omega
    rw [min_eq_right (by omega)]
    have hrefl_τ : C_c (M 0 - τ) = C_c τ := hm45_os.2.2.1 hτ
    change C_c τ ≤ _
    rw [← hrefl_τ]
    exact hhalf hsub

/-- OS secant-to-single-step upgrade on the fine lattice: a macroscopic survival bound
`c_step * C(0) ≤ C(m)` (`0 < c_step`, `0 < C(m)`, `1 ≤ m`, `m + 1 ≤ Mfine`) implies
`exp(-((-ln c_step) / m)) * C(m) ≤ C(m + 1)`. -/
private theorem fineSingleStep_of_secantSurvival_m48
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {Mfine : ℕ}
    (heven : L 0 = 2 * Mfine) (hMf2 : 2 ≤ Mfine)
    {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N L → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_le : m + 1 ≤ Mfine)
    {c_step : ℝ} (hc_pos : 0 < c_step)
    (hCm_pos : 0 < sliceConnectedCorrelator N L β O m)
    (hsurv : c_step * sliceConnectedCorrelator N L β O 0 ≤ sliceConnectedCorrelator N L β O m) :
    0 < sliceConnectedCorrelator N L β O (m + 1) ∧
      Real.exp (-((-Real.log c_step) / (m : ℝ))) * sliceConnectedCorrelator N L β O m ≤
        sliceConnectedCorrelator N L β O (m + 1) := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hnn : ∀ j, j ≤ m + 1 → 0 ≤ C j := fun j _ =>
    sliceConnectedCorrelator_nonneg_all_times heven hMf2 hβ hO_zs hO_gauge hO_cont j
  have hlc : ∀ j, 1 ≤ j → j + 1 ≤ m + 1 → (C j) ^ 2 ≤ C (j - 1) * C (j + 1) := fun j hj1 hj2 =>
    sliceConnectedCorrelator_unit_logConvex heven hMf2 hβ hO_zs hO_gauge hO_cont hj1 (by omega)
  have hend := logConvex_pow_le_endpoints (f := C) (K := m + 1) (by omega) hnn hlc
    (t := m) (by omega : m ≤ m + 1)
  rw [show m + 1 - m = 1 by omega, pow_one] at hend
  have hmul : C m * (c_step * (C m) ^ m) ≤ C m * (C (m + 1)) ^ m := by
    calc C m * (c_step * (C m) ^ m)
        = c_step * (C m) ^ (m + 1) := by rw [pow_succ']; ring
      _ ≤ c_step * (C 0 * (C (m + 1)) ^ m) :=
          mul_le_mul_of_nonneg_left hend (le_of_lt hc_pos)
      _ = (c_step * C 0) * (C (m + 1)) ^ m := by ring
      _ ≤ C m * (C (m + 1)) ^ m :=
          mul_le_mul_of_nonneg_right hsurv (pow_nonneg (hnn (m + 1) le_rfl) m)
  have hpow_ge : c_step * (C m) ^ m ≤ (C (m + 1)) ^ m :=
    le_of_mul_le_mul_left hmul hCm_pos
  have hpow_pos : 0 < (C (m + 1)) ^ m :=
    lt_of_lt_of_le (mul_pos hc_pos (pow_pos hCm_pos m)) hpow_ge
  have hCm1_pos : 0 < C (m + 1) :=
    lt_of_le_of_ne (hnn (m + 1) le_rfl) fun h0 =>
      ne_of_gt hpow_pos (by rw [← h0, zero_pow (by omega)])
  have hrat_pow : c_step ≤ (C (m + 1) / C m) ^ m := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hCm_pos m)).mpr hpow_ge
  have hlog : Real.log c_step ≤ (m : ℝ) * Real.log (C (m + 1) / C m) := by
    simpa only [Real.log_pow] using Real.log_le_log hc_pos hrat_pow
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hdiv_log : -((-Real.log c_step) / (m : ℝ)) ≤ Real.log (C (m + 1) / C m) := by
    rw [neg_div, neg_neg]
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  have hexp := Real.exp_le_exp.mpr hdiv_log
  rw [Real.exp_log (div_pos hCm1_pos hCm_pos)] at hexp
  exact ⟨hCm1_pos, (le_div_iff₀ hCm_pos).mp hexp⟩

private theorem isZeroSliceSpatialObservable_reindexGaugeConfig_m48
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α)
    {F : GaugeConfig N L₂ → ℝ} (hF : IsZeroSliceSpatialObservable F) :
    IsZeroSliceSpatialObservable (fun U => F (reindexGaugeConfig hL U)) := by
  intro U₁ U₂ heq
  apply hF
  intro e he2 he0
  unfold reindexGaugeConfig
  apply heq _ he2
  apply ZMod.val_injective
  rw [reindexSite_val_m48, he0, ZMod.val_zero, ZMod.val_zero]

private theorem gaugeTransform_reindexGaugeConfig_m48
    {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α)
    (Γ : Site4D L₁ → SUN N) (U : GaugeConfig N L₁) :
    reindexGaugeConfig hL (gaugeTransform Γ U) =
      gaugeTransform (fun x => Γ (reindexSite (fun α => (hL α).symm) x))
        (reindexGaugeConfig hL U) := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig gaugeTransform
  dsimp only
  rw [reindexSite_shiftSite_m48 (fun α => (hL α).symm) x μ]

/-- Unified `huv_log`-free, `htemp_log_sched`-free, `hsingle_step`-free continuum extraction on
`Lseq n = spIsoTorus (2^{k_n} * (2 * M0_n)) (2^{k_n} * Ls_n)` at the canonical physical dyadic RG
scale `k_n = dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))`, with sharp
factor-2-free Lipschitz constant `(-ln c_step) / δ_RG`. -/
private theorem spIso_dyadicScale_continuum_massGap_of_correlator_ratios_m48
    {N : ℕ} (hN : 2 ≤ N) {Λ_L d_RG q_RG c_step : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG)
    (hq_pos : 0 < q_RG) (hq_lt1 : q_RG < 1)
    (hc_pos : 0 < c_step) (hc_lt1 : c_step < 1)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (hphys_time : Tendsto
      (fun n =>
        ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            (2 * M0_seq n) : ℕ) : ℝ) *
          twoLoopLatticeSpacing N Λ_L (βseq n))
      atTop atTop)
    (hphys_space : Tendsto
      (fun n =>
        ((2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            Ls_seq n : ℕ) : ℝ) *
          twoLoopLatticeSpacing N Λ_L (βseq n))
      atTop atTop)
    (Oseq : ∀ n,
      GaugeConfig N
        (spIsoTorus
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            (2 * M0_seq n))
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            Ls_seq n)) → ℝ)
    (hO_zs : ∀ n, IsZeroSliceSpatialObservable (Oseq n))
    (hO_gauge : ∀ (n : ℕ) g U, Oseq n (gaugeTransform g U) = Oseq n U)
    (hO_cont : ∀ n, Continuous (Oseq n))
    (hCm_pos : ∀ᶠ n in atTop,
      0 < sliceConnectedCorrelator N
        (spIsoTorus
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            (2 * M0_seq n))
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            Ls_seq n))
        (βseq n) (Oseq n)
        (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))))
    (hsurv : ∀ᶠ n in atTop,
      c_step *
        sliceConnectedCorrelator N
          (spIsoTorus
            (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n))
            (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              Ls_seq n))
          (βseq n) (Oseq n) 0 ≤
      sliceConnectedCorrelator N
        (spIsoTorus
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            (2 * M0_seq n))
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            Ls_seq n))
        (βseq n) (Oseq n)
        (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))))
    (hdecay : ∃ C_pref : ℝ, 0 ≤ C_pref ∧ ∀ r : ℕ, ∀ᶠ n in atTop,
      sliceConnectedCorrelator N
        (spIsoTorus
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            (2 * M0_seq n))
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
            Ls_seq n))
        (βseq n) (Oseq n)
        ((r + 1) *
          2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))) ≤
      C_pref * q_RG ^ r *
        sliceConnectedCorrelator N
          (spIsoTorus
            (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              (2 * M0_seq n))
            (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))) *
              Ls_seq n))
          (βseq n) (Oseq n)
          (2 ^ (dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))))) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Lseq : ℕ → Fin 4 → ℕ := fun n =>
      spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
    ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ),
      StrictMono φ ∧
      d_RG / 2 ≤ δ_RG ∧
      δ_RG ≤ d_RG ∧
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
      Continuous H_cont ∧
      (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        0 ≤ H_cont s - H_cont t ∧
          H_cont s - H_cont t ≤ ((-Real.log c_step) / δ_RG) * (t - s)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
            (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
      (∀ r : ℕ,
        Tendsto
          (fun j =>
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                ((r + 1) * 2 ^ (kseq (φ j))) /
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                (2 ^ (kseq (φ j))))
          atTop (nhds (H_cont ((r : ℝ) * δ_RG)))) ∧
      (∀ Δt : ℝ, 0 < Δt →
        IsStieltjesHankelPositiveCorrelator (fun r : ℕ => H_cont ((r : ℝ) * Δt))) ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < H_cont t ∧
          Real.exp (-((-Real.log c_step) / δ_RG) * t) ≤ H_cont t ∧
          H_cont t ≤ Real.exp (-((-Real.log q_RG) / δ_RG) * t)) ∧
      (∃ m_gap : ℝ,
        0 < (-Real.log q_RG) / d_RG ∧
        (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
        (-Real.log q_RG) / δ_RG ≤ m_gap ∧
        m_gap ≤ (-Real.log c_step) / δ_RG ∧
        (-Real.log c_step) / δ_RG ≤ (2 * (-Real.log c_step)) / d_RG ∧
        Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
        ∀ Δt : ℝ, 0 < Δt →
          Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
            atTop (nhds m_gap)) := by
  intro aseq kseq Lseq
  have hN1 : 1 ≤ N := by omega
  let Mfine : ℕ → ℕ := fun n => 2 ^ (kseq n) * M0_seq n
  have heven : ∀ n : ℕ, Lseq n 0 = 2 * Mfine n := fun n => by
    change 2 ^ (kseq n) * (2 * M0_seq n) = 2 * (2 ^ (kseq n) * M0_seq n)
    ring
  have hphys_vol : ∀ μ : Fin 4, Tendsto (fun n => (Lseq n μ : ℝ) * aseq n) atTop atTop := by
    intro μ
    rcases μ with ⟨m, hm⟩
    cases m with
    | zero => exact hphys_time
    | succ _ => exact hphys_space
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have ha_le_ev : ∀ᶠ n in atTop, aseq n ≤ d_RG :=
    (ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ha_le_ev).mono fun n ⟨hp, hle⟩ => dyadicPhysicalRGScale_window_m48 hp hle
  -- Extract subsequence `ψ₁` on which `(2^{k_n} : ℝ) * a_n → δ_RG ∈ [d_RG / 2, d_RG]`:
  obtain ⟨N_win, hN_win⟩ := Filter.eventually_atTop.mp hwin_ev
  let xseq : ℕ → ℝ := fun n =>
    if N_win ≤ n then ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n else d_RG
  have hx_mem : ∀ n : ℕ, xseq n ∈ Set.Icc (d_RG / 2) d_RG := by
    intro n
    dsimp only [xseq]
    split_ifs with hn
    · exact ⟨le_of_lt (hN_win n hn).1, (hN_win n hn).2⟩
    · exact ⟨by linarith, le_rfl⟩
  obtain ⟨δ_RG, hδ_mem, ψ₁, hψ₁_mono, hψ₁_lim⟩ := isCompact_Icc.tendsto_subseq hx_mem
  have hδ_lo : d_RG / 2 ≤ δ_RG := hδ_mem.1
  have hδ_hi : δ_RG ≤ d_RG := hδ_mem.2
  have hδ_pos : 0 < δ_RG := by linarith
  have hmesh_ψ₁ :
      Tendsto (fun i => ((2 ^ (kseq (ψ₁ i)) : ℕ) : ℝ) * aseq (ψ₁ i)) atTop (nhds δ_RG) := by
    refine hψ₁_lim.congr' ?_
    filter_upwards [hψ₁_mono.tendsto_atTop.eventually_ge_atTop N_win] with i hi
    change xseq (ψ₁ i) = _
    dsimp only [xseq]
    simp only [hi, ↓reduceIte]
  -- Macroscopic temporal volume divergence forces `M0_seq → +∞`:
  have hM0_top : Tendsto M0_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hpt hwn
    have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (M0_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have hcmp : 2 * ((R : ℝ) + 1) * d_RG ≤ (2 * (M0_seq n : ℝ)) * d_RG := by linarith
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
      le_of_mul_le_mul_right hcmp hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
  -- Discharge `hsingle_step` automatically via `fineSingleStep_of_secantSurvival_m48`:
  have hneg_log_c_pos : 0 < -Real.log c_step := by
    have h := Real.log_neg hc_pos hc_lt1; linarith
  have hneg_log_q_pos : 0 < -Real.log q_RG := by
    have h := Real.log_neg hq_pos hq_lt1; linarith
  let K_coarse : ℝ := (2 * (-Real.log c_step)) / d_RG
  have hKc_nn : 0 ≤ K_coarse := div_nonneg (by linarith) (le_of_lt hd_RG)
  have hraw_step_ev : ∀ᶠ n in atTop,
      Real.exp (-((-Real.log c_step) / ((2 ^ (kseq n) : ℕ) : ℝ))) *
        sliceConnectedCorrelator N (Lseq n) (βseq n) (Oseq n) (2 ^ (kseq n)) ≤
      sliceConnectedCorrelator N (Lseq n) (βseq n) (Oseq n) (2 ^ (kseq n) + 1) := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_gt_atTop 0, hCm_pos, hsurv]
      with n hM02 hβp hCmp hsr
    have hpow1 : 1 ≤ 2 ^ (kseq n) := Nat.one_le_pow (kseq n) 2 (by decide)
    have hMf2 : 2 ≤ Mfine n := by dsimp only [Mfine]; nlinarith
    have hm1_le : 2 ^ (kseq n) + 1 ≤ Mfine n := by dsimp only [Mfine]; nlinarith
    exact (fineSingleStep_of_secantSurvival_m48 (heven n) hMf2 (le_of_lt hβp)
      (hO_zs n) (hO_gauge n) (hO_cont n) hpow1 hm1_le hc_pos hCmp hsr).2
  have hcoarse_step_ev : ∀ᶠ n in atTop,
      Real.exp (-K_coarse * aseq n) *
        sliceConnectedCorrelator N (Lseq n) (βseq n) (Oseq n) (2 ^ (kseq n)) ≤
      sliceConnectedCorrelator N (Lseq n) (βseq n) (Oseq n) (2 ^ (kseq n) + 1) := by
    filter_upwards [hraw_step_ev, hwin_ev, ha_pos_ev, hCm_pos] with n hraw hwn hap hCmp
    have hrate_le : (-Real.log c_step) / ((2 ^ (kseq n) : ℕ) : ℝ) ≤ K_coarse * aseq n := by
      calc (-Real.log c_step) / ((2 ^ (kseq n) : ℕ) : ℝ)
          = ((-Real.log c_step) * aseq n) / (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) :=
              (mul_div_mul_right _ _ (ne_of_gt hap)).symm
        _ ≤ ((-Real.log c_step) * aseq n) / (d_RG / 2) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (le_of_lt hneg_log_c_pos) (le_of_lt hap))
                (half_pos hd_RG) (le_of_lt hwn.1)
        _ = K_coarse * aseq n := by dsimp only [K_coarse]; ring
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hCmp)) hraw
    exact Real.exp_le_exp.mpr (by linarith)
  -- Continuous-time Helly/Arzelà–Ascoli compactness along `ψ₁`:
  obtain ⟨ψ₂, H_cont, hψ₂_mono, hH_nonpos, hH_lip_coarse, hunif_ψ, hdisc_ψ, hH_stieltjes⟩ :=
    exists_subseq_continuousTime_positiveTimeOrigin_compactness_of_singleStep
      hN hΛ hδ_pos hKc_nn
      (fun i => Lseq (ψ₁ i))
      (fun i => Mfine (ψ₁ i))
      (fun i => heven (ψ₁ i))
      (fun i => βseq (ψ₁ i))
      (hβ_top.comp hψ₁_mono.tendsto_atTop)
      (fun μ => (hphys_vol μ).comp hψ₁_mono.tendsto_atTop)
      (fun i => 2 ^ (kseq (ψ₁ i)))
      hmesh_ψ₁
      (fun i => Oseq (ψ₁ i))
      (fun i => hO_zs (ψ₁ i))
      (fun i => hO_gauge (ψ₁ i))
      (fun i => hO_cont (ψ₁ i))
      (hψ₁_mono.tendsto_atTop.eventually hCm_pos)
      (hψ₁_mono.tendsto_atTop.eventually hcoarse_step_ev)
  let φ : ℕ → ℕ := fun j => ψ₁ (ψ₂ j)
  have hφ_mono : StrictMono φ := hψ₁_mono.comp hψ₂_mono
  have hmesh_φ : Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j))
      atTop (nhds δ_RG) := hmesh_ψ₁.comp hψ₂_mono.tendsto_atTop
  have ha0_φ : Tendsto (fun j => aseq (φ j)) atTop (nhds 0) :=
    ha0.comp hφ_mono.tendsto_atTop
  -- Sharp factor-2-free Lipschitz upgrade from `K_coarse` to `L_sharp = (-ln c_step) / δ_RG`:
  let L_sharp : ℝ := (-Real.log c_step) / δ_RG
  have hLs_nn : 0 ≤ L_sharp := div_nonneg (le_of_lt hneg_log_c_pos) (le_of_lt hδ_pos)
  have hH_lip_sharp : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      0 ≤ H_cont s - H_cont t ∧ H_cont s - H_cont t ≤ L_sharp * (t - s) := by
    intro s t hs hst
    refine ⟨(hH_lip_coarse hs hst).1, ?_⟩
    have hfor_eps : ∀ ε : ℝ, 0 < ε → H_cont s - H_cont t ≤ (L_sharp + ε) * (t - s) := by
      intro ε hε
      let K_ε : ℝ := L_sharp + ε
      have hKε_nn : 0 ≤ K_ε := by dsimp only [K_ε]; linarith
      have hquot_lim :
          Tendsto
            (fun j => (-Real.log c_step) / (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))
            atTop (nhds L_sharp) :=
        tendsto_const_nhds.div hmesh_φ (ne_of_gt hδ_pos)
      have hquot_lt : ∀ᶠ j in atTop,
          (-Real.log c_step) / (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) < K_ε :=
        hquot_lim.eventually (gt_mem_nhds (by dsimp only [K_ε]; linarith))
      let Hk_φ : ℕ → ℝ → ℝ := fun j u =>
        posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
          (2 ^ (kseq (φ j))) (aseq (φ j)) u
      have ht_nn : 0 ≤ t := le_trans hs hst
      have hs_lim : Tendsto (fun j => Hk_φ j s) atTop (nhds (H_cont s)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        refine (hunif_ψ t ht_nn η hη).mono fun j hj => ?_
        rw [Real.dist_eq]
        exact hj s ⟨hs, hst⟩
      have ht_lim : Tendsto (fun j => Hk_φ j t) atTop (nhds (H_cont t)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        refine (hunif_ψ t ht_nn η hη).mono fun j hj => ?_
        rw [Real.dist_eq]
        exact hj t ⟨ht_nn, le_rfl⟩
      have hrhs_lim : Tendsto (fun j => K_ε * ((t - s) + aseq (φ j)))
          atTop (nhds (K_ε * (t - s))) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := t - s)).add ha0_φ).const_mul K_ε
      have hMa_φ : Tendsto (fun j => (Mfine (φ j) : ℝ) * aseq (φ j)) atTop atTop := by
        rw [Filter.tendsto_atTop]
        intro B
        filter_upwards [(hphys_time.comp hφ_mono.tendsto_atTop).eventually_ge_atTop (2 * B)]
          with j hj
        change 2 * B ≤ ((2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) : ℕ) : ℝ) * aseq (φ j) at hj
        have h2 : ((2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) : ℕ) : ℝ) * aseq (φ j) =
            2 * ((Mfine (φ j) : ℝ) * aseq (φ j)) := by
          dsimp only [Mfine]; push_cast; ring
        linarith
      have hev_step : ∀ᶠ j in atTop,
          Hk_φ j s - Hk_φ j t ≤ K_ε * ((t - s) + aseq (φ j)) := by
        filter_upwards [hquot_lt,
          hφ_mono.tendsto_atTop.eventually hraw_step_ev,
          hφ_mono.tendsto_atTop.eventually ha_pos_ev,
          hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2),
          hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_gt_atTop 0),
          hφ_mono.tendsto_atTop.eventually hCm_pos,
          hmesh_φ.eventually (gt_mem_nhds (by linarith : δ_RG < δ_RG + 1)),
          hMa_φ.eventually_ge_atTop (δ_RG + t + 3)]
          with j hqj hrawj hapj hM0j hβj hCmpj hmj hMaj
        have hMf2j : 2 ≤ Mfine (φ j) := by
          have h1 : 1 ≤ 2 ^ (kseq (φ j)) := Nat.one_le_pow _ 2 (by decide)
          dsimp only [Mfine]; nlinarith
        have h2k_pos : (0 : ℝ) < ((2 ^ (kseq (φ j)) : ℕ) : ℝ) :=
          by exact_mod_cast Nat.one_le_pow (kseq (φ j)) 2 (by decide)
        have hden_pos : 0 < ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j) :=
          mul_pos h2k_pos hapj
        have hrate_le : (-Real.log c_step) / ((2 ^ (kseq (φ j)) : ℕ) : ℝ) ≤ K_ε * aseq (φ j) := by
          have h1 : -Real.log c_step ≤ K_ε * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) :=
            le_of_lt ((div_lt_iff₀ hden_pos).mp hqj)
          rw [div_le_iff₀ h2k_pos]
          linarith
        have hstep_Kε :
            Real.exp (-K_ε * aseq (φ j)) *
              sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
                (2 ^ (kseq (φ j))) ≤
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
              (2 ^ (kseq (φ j)) + 1) := by
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (le_of_lt hCmpj)) hrawj
          exact Real.exp_le_exp.mpr (by linarith)
        have hfl_le : 2 ^ (kseq (φ j)) + Nat.floor (t / aseq (φ j)) ≤ Mfine (φ j) := by
          have hflt : (Nat.floor (t / aseq (φ j)) : ℝ) * aseq (φ j) ≤ t :=
            (le_div_iff₀ hapj).mp (Nat.floor_le (div_nonneg ht_nn (le_of_lt hapj)))
          have hprod :
              ((2 ^ (kseq (φ j)) + Nat.floor (t / aseq (φ j)) : ℕ) : ℝ) * aseq (φ j) ≤
                (Mfine (φ j) : ℝ) * aseq (φ j) := by
            rw [Nat.cast_add, add_mul]; linarith
          exact_mod_cast le_of_mul_le_mul_right hprod hapj
        exact ((sliceConnectedCorrelator_posTime_uniform_step_and_equicontinuity_of_singleStep
          (heven (φ j)) hMf2j (le_of_lt hβj) (hO_zs (φ j)) (hO_gauge (φ j)) (hO_cont (φ j))
          (2 ^ (kseq (φ j))) hKε_nn hapj hCmpj hstep_Kε).2.2 hs hst hfl_le).2
      exact le_of_tendsto_of_tendsto (hs_lim.sub ht_lim) hrhs_lim hev_step
    by_contra hgt
    push Not at hgt
    by_cases hts0 : t - s = 0
    · have h1 := hfor_eps 1 zero_lt_one
      rw [hts0, mul_zero] at h1 hgt
      linarith
    · have hts_pos : 0 < t - s := lt_of_le_of_ne (sub_nonneg.mpr hst) (Ne.symm hts0)
      let ε₀ : ℝ := (H_cont s - H_cont t - L_sharp * (t - s)) / (2 * (t - s))
      have hε₀ : 0 < ε₀ := div_pos (by linarith) (by positivity)
      have h1 := hfor_eps ε₀ hε₀
      have h2 : (L_sharp + ε₀) * (t - s) =
          L_sharp * (t - s) + (H_cont s - H_cont t - L_sharp * (t - s)) / 2 := by
        dsimp only [ε₀]; rw [add_mul]; congr 1
        field_simp [ne_of_gt hts_pos]
      linarith
  -- Strip `C_pref` on mesh `δ_RG` via `IsContinuumOSCorrelator.le_mul_exp_of_eventually_le`:
  let m_phys : ℝ := (-Real.log q_RG) / δ_RG
  have hm_phys_pos : 0 < m_phys := div_pos hneg_log_q_pos hδ_pos
  have hH0 : H_cont 0 = 1 := hH_nonpos 0 le_rfl
  have hOS_δ : IsContinuumOSCorrelator (fun r : ℕ => H_cont ((r : ℝ) * δ_RG)) := by
    refine ((hH_stieltjes δ_RG hδ_pos).isContinuumOSCorrelator fun r => ?_).1
    simp only [Nat.cast_zero, zero_mul]
    have hnn : 0 ≤ (r : ℝ) * δ_RG := mul_nonneg (Nat.cast_nonneg r) (le_of_lt hδ_pos)
    linarith [(hH_lip_sharp le_rfl hnn).1]
  rcases hdecay with ⟨C_pref, _hCp_nn, hdec_r⟩
  have hH_raw_bd : ∀ r : ℕ,
      H_cont ((r : ℝ) * δ_RG) ≤ C_pref * Real.exp (-(-Real.log q_RG) * (r : ℝ)) := by
    intro r
    have hq_pow : q_RG ^ r = Real.exp (-(-Real.log q_RG) * (r : ℝ)) := by
      conv_lhs => rw [← Real.exp_log hq_pos]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [← hq_pow]
    have hev_rat : ∀ᶠ j in atTop,
        sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
            ((r + 1) * 2 ^ (kseq (φ j))) /
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (Oseq (φ j))
            (2 ^ (kseq (φ j))) ≤ C_pref * q_RG ^ r := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (hdec_r r),
        hφ_mono.tendsto_atTop.eventually hCm_pos] with j hdj hCmpj
      exact (div_le_iff₀ hCmpj).mpr hdj
    exact le_of_tendsto (hdisc_ψ r) hev_rat
  have hH_upper_δ : ∀ r : ℕ,
      H_cont ((r : ℝ) * δ_RG) ≤ Real.exp (-m_phys * ((r : ℝ) * δ_RG)) := by
    intro r
    have h1 := hOS_δ.le_mul_exp_of_eventually_le (Filter.Eventually.of_forall hH_raw_bd) r
    simp only [Nat.cast_zero, zero_mul, hH0, one_mul] at h1
    have hexp_eq : -(-Real.log q_RG) * (r : ℝ) = -m_phys * ((r : ℝ) * δ_RG) := by
      dsimp only [m_phys]
      field_simp [ne_of_gt hδ_pos]
    rwa [hexp_eq] at h1
  rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
      hδ_pos hm_phys_pos hLs_nn hH_nonpos hH_lip_sharp hH_stieltjes hH_upper_δ with
    ⟨hH_cont, hH_twoSided, ⟨m_gap, hm_lo, hm_hi, hm_t, hm_mesh⟩⟩
  have hm_d_pos : 0 < (-Real.log q_RG) / d_RG := div_pos hneg_log_q_pos hd_RG
  have hm_d_le : (-Real.log q_RG) / d_RG ≤ m_phys :=
    div_le_div_of_nonneg_left (le_of_lt hneg_log_q_pos) hδ_pos hδ_hi
  have hL_le_2d : L_sharp ≤ (2 * (-Real.log c_step)) / d_RG := by
    have h1 : L_sharp ≤ (-Real.log c_step) / (d_RG / 2) :=
      div_le_div_of_nonneg_left (le_of_lt hneg_log_c_pos) (half_pos hd_RG) hδ_lo
    have h2 : (-Real.log c_step) / (d_RG / 2) = (2 * (-Real.log c_step)) / d_RG := by ring
    rwa [h2] at h1
  exact ⟨φ, δ_RG, H_cont, hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hH_cont, hH_nonpos, hH_lip_sharp,
    hunif_ψ, hdisc_ψ, hH_stieltjes, hH_twoSided,
    ⟨m_gap, hm_d_pos, hm_d_le, hm_lo, hm_hi, hL_le_2d, hm_t, hm_mesh⟩⟩

/-- **Flagship Theorem 3 (Canonical Dyadic Physical RG Scale Selector `dyadicPhysicalRGScale d_RG a`,
Coarse Effective-RG OS Midpoint-to-All-Time Exponential Upgrade, and `huv_log`-Free /
`htemp_log_sched`-Free / `hsingle_step`-Free Multi-Scale Effective-RG to `A_1^{++}`-Certified
Continuous-Time Continuum Mass-Gap Bridge)**:
1. **Canonical Physical Dyadic RG Scale Selector & Coarse OS Midpoint-to-All-Time Upgrade**:
   - `2 ^ (dyadicFloorLog2 m) ≤ m < 2 ^ (dyadicFloorLog2 m + 1)` for all `1 ≤ m`;
   - `d_RG / 2 < (2 ^ (dyadicPhysicalRGScale d_RG a) : ℝ) * a ≤ d_RG` for all `0 < a ≤ d_RG`, and
     `dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)) → +∞` as `βseq n → +∞`;
   - On any coarse torus `M` (`M 0 = 2 * M₀`, `2 ≤ M₀`, `0 ≤ β`, `k : ℕ`), a **single-point coarse
     midpoint bound** `C^{w_k}_O(M₀) ≤ q_RG^{M₀} Var_{w_k}(O)` (`0 ≤ q_RG`) upgrades automatically
     to all-time exponential decay `C^{w_k}_O(τ) ≤ q_RG^τ Var_{w_k}(O)` (`0 ≤ τ ≤ M₀`) and
     `C^{w_k}_O(τ) ≤ q_RG^{min(τ, M_0 - τ)} Var_{w_k}(O)` (`0 ≤ τ ≤ M 0`).
2. **Macroscopic Physical-Scale (`d_RG × d_RG`) RG-Decimated `A_1^{++}` Glueball Continuum
   Mass-Gap Bridge (Zero `huv_log`, Zero `htemp_log_sched`, Zero `hsingle_step`)**:
   For `2 ≤ N`, `0 < Λ_L`, `0 < d_RG`, `0 < q_RG < 1`, `0 < c_RG < 1`, `βseq → +∞`,
   `k_n := dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))`, and macroscopic 4D
   physical torus volumes `(2^{k_n} (2 M0_n)) a_n → +∞`, `(2^{k_n} Ls_n) a_n → +∞`, under **only**
   dimensionless coarse unit-step survival `c_RG * Var_{w_{k_n}}(O_oct) ≤ C^{w_{k_n}}_{O_oct}(1)`
   and single-point coarse midpoint decay
   `C^{w_{k_n}}_{O_oct}(M0_n) ≤ q_RG^{M0_n} Var_{w_{k_n}}(O_oct)`, the physical-scale RG-decimated
   glueball `F_phys n = O_oct n ∘ spIsoPureRGDecimate (k_n)` is 96-element `A_1^{++}`-certified,
   strictly orthogonal to all `C = -1` sectors, eventually strictly positive across all integer
   lags `t : ℕ`, and admits a subsequence `φ`, physical RG block spacing `δ_RG ∈ [d_RG / 2, d_RG]`,
   continuous-time `A_1^{++}` OS correlator `H_cont : ℝ → ℝ` with sharp factor-2-free Lipschitz
   constant `(-ln c_RG) / δ_RG`, two-sided unit-prefactor exponential bounds, and a
   mesh-independent continuum mass gap
   `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ m_gap ≤ (-ln c_RG) / δ_RG ≤ (2 (-ln c_RG)) / d_RG`.
3. **Microscopic `1 × 1` `zeroSliceOctahedralScalarPlaquette 0` Continuum `A_1^{++}` Mass-Gap
   Bridge via `k_n`-Scale Conditional RG Projection `E_n = iteratedCondExpectation (k_n) w0_n F0_n`
   (Zero `huv_log`, Zero `htemp_log_sched`, Zero `hsingle_step`)**:
   Every `k_n`-step conditional RG projection `E_n` preserves all `96` elements of
   `OctahedralChargeGroup96 = O_h × ℤ_2^{(C)}` (`A_1^{++}`) and splits the microscopic correlator
   at physical lags `2^{k_n} τ` into `C^{w_{k_n}}_{E_n}(τ) + C_{F_{UV, n}}(2^{k_n} τ)`; under
   coarse RG survival/clustering on `E_n` together with relative UV-to-IR variance `C_tot ≥ 1` and
   block-scale UV fluctuation bounds (`0 ≤ δ_uv < c_RG`, `0 ≤ C_uv`), extracts a continuous-time
   `A_1^{++}` OS correlator `H_cont` for the **microscopic `1 × 1` `zeroSliceOctahedralScalarPlaquette 0`**
   and a mesh-independent continuum mass gap
   `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ m_gap ≤ (-ln ((c_RG - δ_uv) / C_tot)) / δ_RG`. -/
theorem dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge
    {N : ℕ} :
    ((∀ m : ℕ, 1 ≤ m → 2 ^ (dyadicFloorLog2 m) ≤ m ∧ m < 2 ^ (dyadicFloorLog2 m + 1)) ∧
      (∀ {d_RG a : ℝ}, 0 < a → a ≤ d_RG →
        d_RG / 2 < ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) * a ∧
          ((2 ^ (dyadicPhysicalRGScale d_RG a) : ℕ) : ℝ) * a ≤ d_RG) ∧
      (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
        ∀ {βseq : ℕ → ℝ}, Tendsto βseq atTop atTop →
          Tendsto
            (fun n => dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n)))
            atTop atTop) ∧
      (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β : ℝ}, 0 ≤ β →
        ∀ {O : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          Continuous O →
          ∀ {q_RG : ℝ}, 0 ≤ q_RG →
          weightedConnectedCorrelator
            (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O M₀ ≤
          q_RG ^ M₀ *
            weightedVariance
              (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O →
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
          (∀ {τ : ℕ}, τ ≤ M₀ →
            weightedConnectedCorrelator wk O τ ≤ q_RG ^ τ * weightedVariance wk O) ∧
          (∀ {τ : ℕ}, τ ≤ M 0 →
            weightedConnectedCorrelator wk O τ ≤
              q_RG ^ (min τ (M 0 - τ)) * weightedVariance wk O))) ∧
    (2 ≤ N → ∀ {Λ_L d_RG q_RG c_RG : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < q_RG → q_RG < 1 → 0 < c_RG → c_RG < 1 →
      ∀ (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let Lseq : ℕ → Fin 4 → ℕ := fun n =>
          spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
        let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
        let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
          O_oct n ∘ spIsoPureRGDecimate (kseq n)
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
        (∀ᶠ n in atTop,
          c_RG * weightedVariance (wk_seq n) (O_oct n) ≤
            weightedConnectedCorrelator (wk_seq n) (O_oct n) 1) →
        (∀ᶠ n in atTop,
          weightedConnectedCorrelator (wk_seq n) (O_oct n) (M0_seq n) ≤
            q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (O_oct n)) →
        Fintype.card OctahedralGroup48 = 48 ∧
        Fintype.card OctahedralChargeGroup96 = 96 ∧
        (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
          F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
        (∀ (n : ℕ) (G : GaugeConfig N (Lseq n) → ℝ) (τ : ℕ),
          (∀ U, G (chargeConjConfig U) = -G U) →
            osCrossCorrelator N (Lseq n) (βseq n) (F_phys n) G τ = 0) ∧
        (∀ᶠ n in atTop, ∀ t : ℕ,
          0 < sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) t) ∧
        ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ),
          StrictMono φ ∧
          d_RG / 2 ≤ δ_RG ∧
          δ_RG ≤ d_RG ∧
          Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
          Continuous H_cont ∧
          (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
          (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
            0 ≤ H_cont s - H_cont t ∧
              H_cont s - H_cont t ≤ ((-Real.log c_RG) / δ_RG) * (t - s)) ∧
          (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
          (∀ r : ℕ,
            Tendsto
              (fun j =>
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                    ((r + 1) * 2 ^ (kseq (φ j))) /
                  sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                    (2 ^ (kseq (φ j))))
              atTop (nhds (H_cont ((r : ℝ) * δ_RG)))) ∧
          (∀ Δt : ℝ, 0 < Δt →
            IsStieltjesHankelPositiveCorrelator (fun r : ℕ => H_cont ((r : ℝ) * Δt))) ∧
          (∀ t : ℝ, 0 ≤ t →
            0 < H_cont t ∧
              Real.exp (-((-Real.log c_RG) / δ_RG) * t) ≤ H_cont t ∧
              H_cont t ≤ Real.exp (-((-Real.log q_RG) / δ_RG) * t)) ∧
          (∃ m_gap : ℝ,
            0 < (-Real.log q_RG) / d_RG ∧
            (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
            (-Real.log q_RG) / δ_RG ≤ m_gap ∧
            m_gap ≤ (-Real.log c_RG) / δ_RG ∧
            (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG ∧
            Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
            ∀ Δt : ℝ, 0 < Δt →
              Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                atTop (nhds m_gap))) ∧
    (2 ≤ N → ∀ {Λ_L d_RG q_RG c_RG C_IR C_tot δ_uv C_uv : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < q_RG → q_RG < 1 → 0 < c_RG → c_RG < 1 →
      0 ≤ C_IR → 1 ≤ C_tot → 0 ≤ δ_uv → δ_uv < c_RG → 0 ≤ C_uv →
      ∀ (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
      ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)],
        let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
        let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
        let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
        let Lseq : ℕ → Fin 4 → ℕ := fun n =>
          spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
        let w0_seq : ∀ n, GaugeConfig N (Lk_seq n) → ℝ := fun n =>
          boltzmannWeight (N := N) (L := Lk_seq n) (βseq n)
        let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedPushWeight (kseq n) (w0_seq n)
        let F0_rg : ∀ n, GaugeConfig N (Lk_seq n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lk_seq n))
        let E_eff : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
          iteratedCondExpectation (kseq n) (w0_seq n) (F0_rg n)
        let F_uv : ∀ n, GaugeConfig N (Lk_seq n) → ℝ := fun n U =>
          F0_rg n U - E_eff n (pureRGDecimate (kseq n) U)
        let F_micro : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
          zeroSliceOctahedralScalarPlaquette (0 : Site4D (Lseq n))
        Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
        Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
        (∀ᶠ n in atTop, 0 < weightedVariance (wk_seq n) (E_eff n)) →
        (∀ᶠ n in atTop,
          c_RG * weightedVariance (wk_seq n) (E_eff n) ≤
            weightedConnectedCorrelator (wk_seq n) (E_eff n) 1) →
        (∀ᶠ n in atTop, ∀ τ : ℕ, 1 ≤ τ → τ ≤ M0_seq n →
          weightedConnectedCorrelator (wk_seq n) (E_eff n) τ ≤
            C_IR * q_RG ^ τ * weightedVariance (wk_seq n) (E_eff n)) →
        (∀ᶠ n in atTop,
          wilsonVariance N (Lk_seq n) (βseq n) (F0_rg n) ≤
            C_tot * weightedVariance (wk_seq n) (E_eff n)) →
        (∀ᶠ n in atTop,
          -δ_uv * weightedVariance (wk_seq n) (E_eff n) ≤
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n))) →
        (∀ᶠ n in atTop, ∀ τ : ℕ, 1 ≤ τ → τ ≤ M0_seq n →
          sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n) * τ) ≤
            C_uv * q_RG ^ τ * weightedVariance (wk_seq n) (E_eff n)) →
        (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (V : GaugeConfig N (Mseq_c n)),
          E_eff n (octahedralChargeActConfig gc V) = E_eff n V) ∧
        (∀ (n τ : ℕ),
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n) * τ) =
            weightedConnectedCorrelator (wk_seq n) (E_eff n) τ +
              sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n) * τ)) ∧
        ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ),
          StrictMono φ ∧
          d_RG / 2 ≤ δ_RG ∧
          δ_RG ≤ d_RG ∧
          Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
          Continuous H_cont ∧
          (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
          (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
            0 ≤ H_cont s - H_cont t ∧
              H_cont s - H_cont t ≤
                ((-Real.log ((c_RG - δ_uv) / C_tot)) / δ_RG) * (t - s)) ∧
          (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_micro (φ j))
                (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
          (∀ r : ℕ,
            Tendsto
              (fun j =>
                sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_micro (φ j))
                    ((r + 1) * 2 ^ (kseq (φ j))) /
                  sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_micro (φ j))
                    (2 ^ (kseq (φ j))))
              atTop (nhds (H_cont ((r : ℝ) * δ_RG)))) ∧
          (∀ Δt : ℝ, 0 < Δt →
            IsStieltjesHankelPositiveCorrelator (fun r : ℕ => H_cont ((r : ℝ) * Δt))) ∧
          (∀ t : ℝ, 0 ≤ t →
            0 < H_cont t ∧
              Real.exp (-((-Real.log ((c_RG - δ_uv) / C_tot)) / δ_RG) * t) ≤ H_cont t ∧
              H_cont t ≤ Real.exp (-((-Real.log q_RG) / δ_RG) * t)) ∧
          (∃ m_gap : ℝ,
            0 < (-Real.log q_RG) / d_RG ∧
            (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
            (-Real.log q_RG) / δ_RG ≤ m_gap ∧
            m_gap ≤ (-Real.log ((c_RG - δ_uv) / C_tot)) / δ_RG ∧
            (-Real.log ((c_RG - δ_uv) / C_tot)) / δ_RG ≤
              (2 * (-Real.log ((c_RG - δ_uv) / C_tot))) / d_RG ∧
            Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
            ∀ Δt : ℝ, 0 < Δt →
              Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                atTop (nhds m_gap))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1:
    exact ⟨dyadicFloorLog2_spec_m48,
      fun ha had => dyadicPhysicalRGScale_window_m48 ha had,
      fun hN1 {_ _} hΛ hd {_} hβ => tendsto_dyadicPhysicalRGScale_atTop_m48 hN1 hΛ hd hβ,
      fun k {_} _ {_} hev hM₀ {_} hβ {_} hzs hg hc {_} hq hmid =>
        coarseEffectiveOS_midpoint_to_allTime_exponential_m48 k hev hM₀ hβ hzs hg hc hq hmid⟩
  · -- Part 2: Macroscopic physical-scale `O_oct n ∘ spIsoPureRGDecimate (kseq n)`
    intro hN Λ_L d_RG q_RG c_RG hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1
      βseq hβ_top M0_seq Ls_seq _ _ aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys
      hphys_time hphys_space hcoarse_surv hcoarse_mid
    have hN1 : 1 ≤ N := by omega
    let hsp : ∀ n α, Lseq n α = Lk_seq n α := fun n =>
      spIsoTorus_eq_rgScaleLattice (kseq n) (2 * M0_seq n) (Ls_seq n)
    let F_rg : ∀ n, GaugeConfig N (Lk_seq n) → ℝ := fun n =>
      O_oct n ∘ pureRGDecimate (kseq n)
    have hFrg_cont : ∀ n, Continuous (F_rg n) := fun n =>
      (continuous_zeroSliceOctahedralScalarPlaquette _).comp
        (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
          (N := N) (kseq n) (M := Mseq_c n)).1.2.1
    have hFrg_zs : ∀ n, IsZeroSliceSpatialObservable (F_rg n) := fun n =>
      ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).1 (kseq n)).1
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
    have hFrg_gauge : ∀ (n : ℕ) Γ U, F_rg n (gaugeTransform Γ U) = F_rg n U := by
      intro n Γ U
      rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
      dsimp only [F_rg, O_oct, Function.comp_apply]
      rw [hγ, zeroSliceOctahedralScalarPlaquette_gaugeTransform]
    have hF_eq : ∀ n, F_phys n = fun U => F_rg n (reindexGaugeConfig (hsp n) U) :=
      fun _ => rfl
    have hF_cont : ∀ n, Continuous (F_phys n) := fun n =>
      (hFrg_cont n).comp (continuous_reindexGaugeConfig_m48 (hsp n))
    have hF_zs : ∀ n, IsZeroSliceSpatialObservable (F_phys n) := fun n =>
      isZeroSliceSpatialObservable_reindexGaugeConfig_m48 (hsp n) (hFrg_zs n)
    have hF_gauge : ∀ (n : ℕ) Γ U, F_phys n (gaugeTransform Γ U) = F_phys n U := by
      intro n Γ U
      change F_rg n (reindexGaugeConfig (hsp n) (gaugeTransform Γ U)) = _
      rw [gaugeTransform_reindexGaugeConfig_m48 (hsp n), hFrg_gauge n]
      rfl
    have hF_oct : ∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
        F_phys n (octahedralChargeActConfig gc U) = F_phys n U := by
      intro n gc U
      dsimp only [F_phys, O_oct, Function.comp_apply]
      rw [spIsoPureRGDecimate_octahedralChargeActConfig_m48,
        zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig]
    have hF_super : ∀ (n : ℕ) (G : GaugeConfig N (Lseq n) → ℝ) (τ : ℕ),
        (∀ U, G (chargeConjConfig U) = -G U) →
          osCrossCorrelator N (Lseq n) (βseq n) (F_phys n) G τ = 0 := by
      intro n G τ hGC
      refine (osCrossCorrelator_eq_zero_of_chargeConj_even_odd (βseq n) ?_ hGC τ).2
      intro U
      dsimp only [F_phys, O_oct, Function.comp_apply]
      unfold spIsoPureRGDecimate
      rw [← chargeConjConfig_reindexGaugeConfig_m48, pureRGDecimate_chargeConjConfig_m48,
        zeroSliceOctahedralScalarPlaquette_chargeConjConfig]
    have hcorr_eq : ∀ n t,
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) t =
          sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_rg n) t := fun n t =>
      sliceConnectedCorrelator_reindexGaugeConfig_m48 (hsp n) (βseq n) (hFrg_cont n) t
    -- Automatic divergence of `M0_seq` and `Ls_seq` from macroscopic physical 4D torus volume:
    have ha0 : Tendsto aseq atTop (nhds 0) :=
      (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
    have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
      (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
    have hwin_ev : ∀ᶠ n in atTop,
        d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
          ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
      (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
        fun _ ⟨hp, hle⟩ => dyadicPhysicalRGScale_window_m48 hp hle
    have hM0_top : Tendsto M0_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
        with n hpt hwn
      have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
          (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
        push_cast; ring
      have hle_d :
          (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
            (2 * (M0_seq n : ℝ)) * d_RG :=
        mul_le_mul_of_nonneg_left hwn.2 (by positivity)
      have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hd_RG
      exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
    have hLs_top : Tendsto Ls_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      filter_upwards [hphys_space.eventually_ge_atTop (((R : ℝ) + 1) * d_RG), hwin_ev]
        with n hps hwn
      have hprod : ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n =
          (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
        push_cast; ring
      have hle_d :
          (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ (Ls_seq n : ℝ) * d_RG :=
        mul_le_mul_of_nonneg_left hwn.2 (Nat.cast_nonneg _)
      have h1 : (R : ℝ) + 1 ≤ (Ls_seq n : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hd_RG
      exact_mod_cast (show (R : ℝ) ≤ (Ls_seq n : ℝ) by linarith)
    have hall_pos_ev : ∀ᶠ n in atTop,
        (∀ t : ℕ, 0 < sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) t) ∧
          (∀ τ : ℕ, 0 < weightedConnectedCorrelator (wk_seq n) (O_oct n) τ) := by
      filter_upwards [hM0_top.eventually_ge_atTop 2, hLs_top.eventually_ge_atTop 2,
        hβ_top.eventually_ge_atTop 2] with n hM02 hLs2 hβ2
      have hMc2 : ∀ α : Fin 4, 2 ≤ Mseq_c n α := by
        intro α; rcases α with ⟨m, hm⟩
        cases m with
        | zero => change 2 ≤ 2 * M0_seq n; omega
        | succ _ => exact hLs2
      have hp := ((coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival
        hN (kseq n)).1.1 (M := Mseq_c n) (M₀ := M0_seq n) rfl hM02 hMc2 hβ2
        (y := (0 : Site4D (Mseq_c n))) rfl).2.2
      exact ⟨fun t => by rw [hcorr_eq n t]; exact hp.1 t, hp.2⟩
    have hcoarse_id_ev : ∀ᶠ n in atTop,
        weightedVariance (wk_seq n) (O_oct n) =
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) 0 ∧
        ∀ τ : ℕ, weightedConnectedCorrelator (wk_seq n) (O_oct n) τ =
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) (2 ^ (kseq n) * τ) := by
      filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_gt_atTop 0]
        with n hM02 hβp
      have hm45 :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 (le_of_lt hβp)
          (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
          (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
          (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
      have h0 : sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_rg n) 0 =
          wilsonVariance N (Lk_seq n) (βseq n) (F_rg n) := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      refine ⟨?_, fun τ => ?_⟩
      · rw [hcorr_eq n 0, h0]
        exact hm45.1.2.1
      · rw [hcorr_eq n (2 ^ (kseq n) * τ)]
        exact hm45.1.2.2 τ
    have hCm_pos : ∀ᶠ n in atTop,
        0 < sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) (2 ^ (kseq n)) :=
      hall_pos_ev.mono fun n hn => hn.1 (2 ^ (kseq n))
    have hsurv_fine : ∀ᶠ n in atTop,
        c_RG * sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) 0 ≤
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) (2 ^ (kseq n)) := by
      filter_upwards [hcoarse_surv, hcoarse_id_ev] with n hcs hid
      have h1 := hid.2 1
      rw [Nat.mul_one] at h1
      rwa [hid.1, h1] at hcs
    have hdecay_fine : ∃ C_pref : ℝ, 0 ≤ C_pref ∧ ∀ r : ℕ, ∀ᶠ n in atTop,
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) ((r + 1) * 2 ^ (kseq n)) ≤
          C_pref * q_RG ^ r *
            sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) (2 ^ (kseq n)) := by
      refine ⟨q_RG / c_RG, div_nonneg (le_of_lt hq_pos) (le_of_lt hc_pos), fun r => ?_⟩
      filter_upwards [hM0_top.eventually_ge_atTop (max 2 (r + 1)),
        hβ_top.eventually_gt_atTop 0, hcoarse_surv, hcoarse_mid, hcoarse_id_ev]
        with n hM0r hβp hcs hcm hid
      have hM02 : 2 ≤ M0_seq n := le_trans (le_max_left _ _) hM0r
      have hr1_le : r + 1 ≤ M0_seq n := le_trans (le_max_right _ _) hM0r
      have hall_exp := (coarseEffectiveOS_midpoint_to_allTime_exponential_m48
        (kseq n) (M := Mseq_c n) (M₀ := M0_seq n) rfl hM02 (le_of_lt hβp)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform _)
        (continuous_zeroSliceOctahedralScalarPlaquette _)
        (le_of_lt hq_pos) hcm).1 hr1_le
      have hmul_comm_nat : (r + 1) * 2 ^ (kseq n) = 2 ^ (kseq n) * (r + 1) := Nat.mul_comm _ _
      rw [hmul_comm_nat, ← hid.2 (r + 1)]
      have h1_eq := hid.2 1
      rw [Nat.mul_one] at h1_eq
      rw [← h1_eq]
      calc weightedConnectedCorrelator (wk_seq n) (O_oct n) (r + 1)
          ≤ q_RG ^ (r + 1) * weightedVariance (wk_seq n) (O_oct n) := hall_exp
        _ = ((q_RG / c_RG) * q_RG ^ r) * (c_RG * weightedVariance (wk_seq n) (O_oct n)) := by
            rw [pow_succ']; field_simp [ne_of_gt hc_pos]
        _ ≤ (q_RG / c_RG) * q_RG ^ r * weightedConnectedCorrelator (wk_seq n) (O_oct n) 1 :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
    exact ⟨card_octahedralGroup48, card_octahedralChargeGroup96, hF_oct, hF_super,
      hall_pos_ev.mono fun _ h => h.1,
      spIso_dyadicScale_continuum_massGap_of_correlator_ratios_m48
        hN hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1 βseq hβ_top M0_seq Ls_seq
        hphys_time hphys_space F_phys hF_zs hF_gauge hF_cont hCm_pos hsurv_fine hdecay_fine⟩
  · -- Part 3: Microscopic `1 × 1` `zeroSliceOctahedralScalarPlaquette 0` via `E_eff n`
    intro hN Λ_L d_RG q_RG c_RG C_IR C_tot δ_uv C_uv
      hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1 hCIR_nn hCtot1 hδuv_nn hδuv_lt hCuv_nn
      βseq hβ_top M0_seq Ls_seq _ _ aseq kseq Mseq_c Lk_seq Lseq w0_seq wk_seq
      F0_rg E_eff F_uv F_micro hphys_time hphys_space
      hvarE_pos hE_surv hE_clust htot_var huv_1 huv_clust
    have hN1 : 1 ≤ N := by omega
    let hsp : ∀ n α, Lseq n α = Lk_seq n α := fun n =>
      spIsoTorus_eq_rgScaleLattice (kseq n) (2 * M0_seq n) (Ls_seq n)
    -- 1. 96-element `A_1^{++}` invariance of `E_eff n`:
    have hE_oct : ∀ (n : ℕ) (gc : OctahedralChargeGroup96) (V : GaugeConfig N (Mseq_c n)),
        E_eff n (octahedralChargeActConfig gc V) = E_eff n V := by
      intro n gc V
      have hsym := (multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).2.2 (kseq n) (L₀ := 2 * M0_seq n) (L_s := Ls_seq n) (βseq n)
      have hF_rg_eq : F_micro n ∘ reindexGaugeConfig (fun α => (hsp n α).symm) = F0_rg n := by
        funext U
        exact zeroSliceOctahedral_zero_reindexGaugeConfig_m48 (fun α => (hsp n α).symm) U
      have h1 := hsym.2.2
        (continuous_zeroSliceOctahedralScalarPlaquette _)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform _)
        (fun gc' U' => zeroSliceOctahedralScalarPlaquette_octahedralChargeActConfig gc' U')
        gc V
      rwa [hF_rg_eq] at h1
    -- 2. Exact `k_n`-scale IR + UV correlator decomposition for `F_micro n`:
    have hmicro_decomp : ∀ (n τ : ℕ),
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n) * τ) =
          weightedConnectedCorrelator (wk_seq n) (E_eff n) τ +
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n) * τ) := by
      intro n τ
      have hF_eq : F_micro n = fun U => F0_rg n (reindexGaugeConfig (hsp n) U) := by
        funext U
        exact (zeroSliceOctahedral_zero_reindexGaugeConfig_m48 (hsp n) U).symm
      rw [hF_eq, sliceConnectedCorrelator_reindexGaugeConfig_m48 (hsp n) (βseq n)
        (continuous_zeroSliceOctahedralScalarPlaquette _) (2 ^ (kseq n) * τ)]
      exact (((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).2.2 (βseq n)
        (continuous_zeroSliceOctahedralScalarPlaquette _)
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform _)).2.2 τ).1
    -- 3. Continuum extraction via `spIso_dyadicScale_continuum_massGap_of_correlator_ratios_m48`:
    let c_step : ℝ := (c_RG - δ_uv) / C_tot
    have hc_diff_pos : 0 < c_RG - δ_uv := by linarith
    have hc_tot_pos : 0 < C_tot := by linarith
    have hc_step_pos : 0 < c_step := div_pos hc_diff_pos hc_tot_pos
    have hc_step_lt1 : c_step < 1 := by
      dsimp only [c_step]
      rw [div_lt_one hc_tot_pos]
      linarith
    have ha0 : Tendsto aseq atTop (nhds 0) :=
      (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
    have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
      (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
    have hwin_ev : ∀ᶠ n in atTop,
        d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
          ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
      (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
        fun _ ⟨hp, hle⟩ => dyadicPhysicalRGScale_window_m48 hp hle
    have hM0_top : Tendsto M0_seq atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro R
      filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
        with n hpt hwn
      have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
          (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
        push_cast; ring
      have hle_d :
          (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
            (2 * (M0_seq n : ℝ)) * d_RG :=
        mul_le_mul_of_nonneg_left hwn.2 (by positivity)
      have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
        le_of_mul_le_mul_right (by linarith) hd_RG
      exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
    have hC1_floor : ∀ᶠ n in atTop,
        (c_RG - δ_uv) * weightedVariance (wk_seq n) (E_eff n) ≤
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n)) := by
      filter_upwards [hE_surv, huv_1] with n hEs huv1
      have hd := hmicro_decomp n 1
      rw [Nat.mul_one] at hd
      rw [hd]
      linarith
    have hCm_pos : ∀ᶠ n in atTop,
        0 < sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n)) := by
      filter_upwards [hvarE_pos, hC1_floor] with n hvp hfl
      exact lt_of_lt_of_le (mul_pos hc_diff_pos hvp) hfl
    have hsurv_micro : ∀ᶠ n in atTop,
        c_step * sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) 0 ≤
          sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n)) := by
      filter_upwards [htot_var, hC1_floor] with n htv hfl
      have h0_eq : sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) 0 =
          wilsonVariance N (Lk_seq n) (βseq n) (F0_rg n) := by
        have hF_eq : F_micro n = fun U => F0_rg n (reindexGaugeConfig (hsp n) U) := by
          funext U
          exact (zeroSliceOctahedral_zero_reindexGaugeConfig_m48 (hsp n) U).symm
        rw [hF_eq, sliceConnectedCorrelator_reindexGaugeConfig_m48 (hsp n) (βseq n)
          (continuous_zeroSliceOctahedralScalarPlaquette _) 0]
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
        rfl
      rw [h0_eq]
      calc c_step * wilsonVariance N (Lk_seq n) (βseq n) (F0_rg n)
          ≤ c_step * (C_tot * weightedVariance (wk_seq n) (E_eff n)) :=
            mul_le_mul_of_nonneg_left htv (le_of_lt hc_step_pos)
        _ = (c_RG - δ_uv) * weightedVariance (wk_seq n) (E_eff n) := by
            dsimp only [c_step]
            field_simp [ne_of_gt hc_tot_pos]
        _ ≤ _ := hfl
    have hdecay_micro : ∃ C_pref : ℝ, 0 ≤ C_pref ∧ ∀ r : ℕ, ∀ᶠ n in atTop,
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) ((r + 1) * 2 ^ (kseq n)) ≤
          C_pref * q_RG ^ r *
            sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n)) := by
      let C_pref : ℝ := ((C_IR + C_uv) * q_RG) / (c_RG - δ_uv)
      refine ⟨C_pref, div_nonneg (mul_nonneg (by linarith) (le_of_lt hq_pos))
        (le_of_lt hc_diff_pos), fun r => ?_⟩
      filter_upwards [hM0_top.eventually_ge_atTop (r + 1), hE_clust, huv_clust, hC1_floor]
        with n hrM hEc huvc hfl
      have hr1 : 1 ≤ r + 1 := by omega
      have hcomm : (r + 1) * 2 ^ (kseq n) = 2 ^ (kseq n) * (r + 1) := Nat.mul_comm _ _
      rw [hcomm, hmicro_decomp n (r + 1)]
      have hsum_le :
          weightedConnectedCorrelator (wk_seq n) (E_eff n) (r + 1) +
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n) * (r + 1)) ≤
          (C_IR + C_uv) * q_RG ^ (r + 1) * weightedVariance (wk_seq n) (E_eff n) := by
        have h1 := hEc (r + 1) hr1 hrM
        have h2 := huvc (r + 1) hr1 hrM
        linarith
      calc weightedConnectedCorrelator (wk_seq n) (E_eff n) (r + 1) +
            sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F_uv n) (2 ^ (kseq n) * (r + 1))
          ≤ (C_IR + C_uv) * q_RG ^ (r + 1) * weightedVariance (wk_seq n) (E_eff n) := hsum_le
        _ = (C_pref * q_RG ^ r) * ((c_RG - δ_uv) * weightedVariance (wk_seq n) (E_eff n)) := by
            dsimp only [C_pref]; rw [pow_succ']; field_simp [ne_of_gt hc_diff_pos]
        _ ≤ C_pref * q_RG ^ r *
            sliceConnectedCorrelator N (Lseq n) (βseq n) (F_micro n) (2 ^ (kseq n)) :=
            mul_le_mul_of_nonneg_left hfl (by positivity)
    exact ⟨hE_oct, hmicro_decomp,
      spIso_dyadicScale_continuum_massGap_of_correlator_ratios_m48
        hN hΛ hd_RG hq_pos hq_lt1 hc_step_pos hc_step_lt1 βseq hβ_top M0_seq Ls_seq
        hphys_time hphys_space F_micro
        (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
        (fun _ => zeroSliceOctahedralScalarPlaquette_gaugeTransform _)
        (fun _ => continuous_zeroSliceOctahedralScalarPlaquette _)
        hCm_pos hsurv_micro hdecay_micro⟩

end TruthMines.YangMills4DMassGap
