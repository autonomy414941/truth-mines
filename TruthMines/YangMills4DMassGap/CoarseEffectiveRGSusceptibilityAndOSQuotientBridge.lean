module

public import TruthMines.YangMills4DMassGap.OctahedralRGSymmetryAndMultiscaleContinuumBridge

/-!
# Coarse Effective-RG 4D/3D Spacetime Susceptibility, Mass-Tilted Susceptibility-to-Exponential-Decay Equivalence, Spatial-Direction Coarse OS Positivity, and Unshifted `δ_RG` Multi-Channel `OSQuotientSpace` Continuum Mass-Gap Bridge

This module advances the multi-scale Wilson–Balaban `2^k`-decimated effective renormalization-group
tower (`rgScaleLattice k`, `pureRGDecimate k`, `iteratedPushWeight k`, `iteratedCondExpectation k`)
at physical block spacing `2^{k_n} a(\beta_n) \in (d_{\mathrm{RG}}/2, d_{\mathrm{RG}}]` by
establishing **exact 4D spacetime and 3D spatial coarse effective-RG susceptibility identities,
two-way equivalence between uniform finite mass-tilted coarse RG susceptibility and uniform
exponential coarse midpoint clustering, spatial-direction (`\mu \in \mathrm{Fin}\,4`) coarse
Osterwalder–Schrader reflection positivity and 4D hypercubic isotropy, closed-form `V_{3,c}`-free
zero-momentum `0^{++}` glueball multiplicative contraction under equal-time spatial clustering, and
the unshifted-`\delta_{\mathrm{RG}}` multi-channel Hilbert-space `OSQuotientSpace h\Gamma`
continuum mass-gap bridge**:

1. **All-Scale (`\forall k : \mathbb{N}`) 4D Coarse Translation Equivariance, Exact 4D-to-3D Coarse
   Temporal Susceptibility Identity, Mass-Tilted Susceptibility `\leftrightarrow` Exponential
   Clustering Equivalence, and Spatial-Direction (`\mu \in \mathrm{Fin}\,4`) Coarse OS Positivity
   & 4D Hypercubic Isotropy** (`coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence`):
   - Proves exact all-scale (`\forall k : \mathbb{N}`) equivariance of `pureRGDecimate k`,
     `iteratedPushWeight k (boltzmannWeight \beta)`, and `iteratedCondExpectation k (boltzmannWeight \beta)`
     under 4D periodic lattice translations `configTranslate z` (`z : Site4D M`);
   - Defines `coarseTimeSumObservable`, `coarseTemporalSusceptibility`, and
     `coarseMassTiltedSusceptibility`, proving the exact 4D-to-3D coarse susceptibility identity
     `\chi^{\mathrm{RG}}_k(O) = \sum_{\tau < M_0} C^{w_k}_O(\tau)`, reflection-folded decomposition
     `C_c(0) + C_c(M_0) + 2 \sum_{1 \le \tau < M_0} C_c(\tau)` (`M 0 = 2 M_0`), sharp periodic
     Cosh/Sinh susceptibility ceiling `\chi^{\mathrm{RG}}_k(O) \le ((1 + q_{\mathrm{RG}})/(1 - q_{\mathrm{RG}})) \operatorname{Var}_{w_k}(O)`
     from single-point midpoint decay, and converse Markov–OS algebraic decay
     `C^{w_k}_O(\tau) \le (\Xi_{\mathrm{RG}} / (2 \tau)) \operatorname{Var}_{w_k}(O)` (`1 \le \tau \le M_0`)
     from `\chi^{\mathrm{RG}}_k(O) \le \Xi_{\mathrm{RG}} \operatorname{Var}_{w_k}(O)`;
   - Establishes the **exact two-way (`\leftrightarrow`) equivalence** along any `M_{0,n} \to +\infty`
     scaling sequence between uniform exponential coarse midpoint decay
     (`\exists q_{\mathrm{RG}} \in (0, 1),\, C^{w_{k_n}}_O(M_{0,n}) \le q_{\mathrm{RG}}^{M_{0,n}} \operatorname{Var}(O)`)
     and uniform finite mass-tilted coarse RG susceptibility
     (`\exists \mu_{\mathrm{RG}} > 0, \Xi_{\mathrm{exp}} > 0,\, \chi^{\mathrm{RG}}_{k_n, \mu_{\mathrm{RG}}}(O) \le \Xi_{\mathrm{exp}} \operatorname{Var}(O)`);
   - Transports coarse effective-RG OS spectral positivity along `Equiv.swap 0 \mu` to every
     spacetime axis `\mu : Fin 4` (`weightedAxisConnectedCorrelator`), proving all-distance spatial
     non-negativity, 3-point coarse spatial log-convexity, spatial half-torus monotonicity, spatial
     midpoint-to-all-distance exponential clustering, and exact 4D hypercubic spacetime isotropy on
     symmetric coarse tori `M = fun _ => L_0`.

2. **Exact 3D Spatial Two-Point Covariance & 4D Susceptibility Identities for the Zero-Momentum
   `0^{++}` Glueball `sliceZeroMomentumOctahedralClover 0`, Unconditional `\Omega_N(2^k / \beta^2)`
   Coarse Susceptibility Floors, and Closed-Form `V_{3,c}`-Free Multiplicative Contraction**
   (`coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction`):
   - Proves `C^{w_k}_{O_{\mathrm{zm}}}(\tau) = \sum_{\mathbf{z} \in V_{3,c}} \operatorname{Cov}_{w_k}(O_{\mathrm{oct}}(0), O_{\mathrm{oct}}(0) \circ \tau_{\mathbf{z}} \circ \theta_\tau)`
     and `\operatorname{Var}_{w_k}(O_{\mathrm{zm}}) = \sum_{\mathbf{z} \in V_{3,c}} \operatorname{Cov}_{w_k}(O_{\mathrm{oct}}(0), O_{\mathrm{oct}}(0) \circ \tau_{\mathbf{z}})`
     across all `k, \tau : \mathbb{N}`, yielding unconditional constructive `\Omega_N(2^k / \beta^2)`
     4D-volume-uniform floors on both 3D spatial and 4D spacetime coarse `0^{++}` susceptibilities;
   - Proves the universal (`M_1, M_2, M_3`-independent) 3D periodic torus geometric-sum inequality
     `\sum_{\mathbf{z} \in V_{3,c}} q_{\mathrm{sp}}^{\mathrm{torusSpatialL1Dist}(\mathbf{z})} \le ((1 + q_{\mathrm{sp}})/(1 - q_{\mathrm{sp}}))^3`
     (`0 \le q_{\mathrm{sp}} < 1`), discharging `\chi_{\max}` in closed form under equal-time
     exponential spatial clustering to yield a `V_{3,c}`-free zero-momentum susceptibility ceiling
     and 4D-volume-uniform `\beta`-independent multiplicative contraction of `O_{\mathrm{zm}}`.

3. **Unshifted-`\delta_{\mathrm{RG}}` Multi-Channel Hilbert-Space `OSQuotientSpace h\Gamma` +
   Continuous-Time `H_{\mathrm{cont}}` Physical-Scale RG Continuum Mass-Gap Bridge and
   `\Xi_{\mathrm{exp}}`-Free Mass-Tilted Susceptibility Master Corollary**
   (`dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge`):
   - Exploits dyadic evenness `2^{k_n} = 2 \cdot 2^{k_n - 1}` (`k_n \ge 1`) at
     `k_n = dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N \Lambda_L (\beta_n))` to shift any
     finite family `\iota` of lifted coarse zero-slice RG channels into positive Euclidean time by
     `a_n = 2^{k_n - 1}`, automatically discharging `hR_phys`, `hos_bd`, and `huv_os` (`2^{k_n}`
     cancelling identically in `huv_os`, with **zero `huv_log`, zero `htemp_sched`, and zero
     `hsingle_step`**) and aligning `\Gamma\,\mathrm{none}\,\mathrm{none}\,r = H_{\mathrm{cont}}(r \delta_{\mathrm{RG}})`
     at **unshifted `\delta_{\mathrm{RG}} \in [d_{\mathrm{RG}}/2, d_{\mathrm{RG}}]`**;
   - Establishes `c_{\mathrm{RG}} \le \|T_1\|_{\mathrm{op}} \le q_{\mathrm{RG}} < 1`, exact
     `C = +1` vs. `C = -1` Hilbert-space superselection orthogonality in `OSQuotientSpace h\Gamma`,
     all-state Hilbert-space exponential decay, and the sharp factor-2-free spectral-gap sandwich
     `0 < (-\ln q_{\mathrm{RG}})/d_{\mathrm{RG}} \le (-\ln q_{\mathrm{RG}})/\delta_{\mathrm{RG}} \le \Delta_{\mathrm{OS}}(\delta_{\mathrm{RG}}) \le m_{\mathrm{gap}} \le (-\ln c_{\mathrm{RG}})/\delta_{\mathrm{RG}}`,
     plus the `\Xi_{\mathrm{exp}}`-free mass-tilted susceptibility corollary
     `0 < \mu_{\mathrm{RG}}/d_{\mathrm{RG}} \le \mu_{\mathrm{RG}}/\delta_{\mathrm{RG}} \le \Delta_{\mathrm{OS}}(\delta_{\mathrm{RG}}) \le m_{\mathrm{gap}} \le (-\ln c_{\mathrm{RG}})/\delta_{\mathrm{RG}}`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology BigOperators

/-! ## Public Definitions for Coarse Torus Distances, 4D/3D Coarse Effective-RG Susceptibilities,
and Spatial-Axis Coarse Correlators -/

/-- Periodic 1D cycle distance `\min(u, m - u)` of `u : ZMod m` from `0`. -/
def torusAxisDist {m : ℕ} (u : ZMod m) : ℕ :=
  min u.val (m - u.val)

/-- Periodic 3D spatial `L^1` (Lee–Yang / Manhattan) distance on
`ZMod (M 1) × ZMod (M 2) × ZMod (M 3)`. -/
def torusSpatialL1Dist {M : Fin 4 → ℕ}
    (z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) : ℕ :=
  torusAxisDist z.1 + torusAxisDist z.2.1 + torusAxisDist z.2.2

/-- Temporal-summed coarse observable `\sum_{r \in \mathbb{Z}/M_0\mathbb{Z}} O \circ \theta_r` on
`GaugeConfig N M`. -/
noncomputable def coarseTimeSumObservable {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (O : GaugeConfig N M → ℝ) (V : GaugeConfig N M) : ℝ :=
  ∑ r : ZMod (M 0), O (timeShiftConfig r V)

/-- Coarse effective-RG 4D temporal susceptibility
`\chi^{\mathrm{RG}}(w, O) := \operatorname{Var}_w(\sum_{r \in \mathbb{Z}/M_0\mathbb{Z}} O \circ \theta_r) / M_0`. -/
noncomputable def coarseTemporalSusceptibility {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (O : GaugeConfig N M → ℝ) : ℝ :=
  weightedVariance w (coarseTimeSumObservable O) / (M 0 : ℝ)

/-- Mass-tilted (exponentially weighted) coarse effective-RG temporal susceptibility
`\chi^{\mathrm{RG}}_{\mu_{\mathrm{RG}}}(w, O) := \sum_{\tau < M_0} e^{\mu_{\mathrm{RG}} \min(\tau, M_0 - \tau)} C^w_O(\tau)`. -/
noncomputable def coarseMassTiltedSusceptibility {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (μ_RG : ℝ) (O : GaugeConfig N M → ℝ) : ℝ :=
  ∑ τ ∈ Finset.range (M 0),
    Real.exp (μ_RG * ((min τ (M 0 - τ) : ℕ) : ℝ)) * weightedConnectedCorrelator w O τ

/-- Coarse effective-RG connected two-point correlator along spacetime axis `\mu : Fin 4` at
coarse lattice separation `r : \mathbb{N}`. -/
noncomputable def weightedAxisConnectedCorrelator {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (μ : Fin 4) (O : GaugeConfig N M → ℝ) (r : ℕ) : ℝ :=
  weightedCovariance w O (fun V => O (axisShiftConfig μ (r : ZMod (M μ)) V))

/-! ## Section 1: All-Scale (`\forall k : \mathbb{N}`) 4D Coarse Translation Equivariance, Exact
4D-to-3D Coarse Susceptibility Identity, Mass-Tilted Susceptibility `\leftrightarrow` Exponential
Decay Equivalence, and Spatial-Direction (`\mu \in \mathrm{Fin}\,4`) Coarse OS Positivity -/

private theorem continuous_const_mul_fn_m49
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem continuous_add_fn_m49
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x + g x) :=
  continuous_add.comp (hf.prodMk hg)

private theorem continuous_sub_fn_m49
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x - g x) :=
  continuous_sub.comp (hf.prodMk hg)

private theorem continuous_mul_fn_m49
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x * g x) :=
  continuous_mul.comp (hf.prodMk hg)

private theorem continuous_sq_fn_m49
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  hf.pow 2

private theorem integral_comp_measurePreserving_cont_m49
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

private theorem eq_of_forall_continuous_integral_mul_eq_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {f₁ f₂ : GaugeConfig N L → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq : ∀ φ : GaugeConfig N L → ℝ, Continuous φ →
      (∫ V : GaugeConfig N L, φ V * f₁ V ∂(configHaar N L)) =
        ∫ V : GaugeConfig N L, φ V * f₂ V ∂(configHaar N L)) :
    ∀ V : GaugeConfig N L, f₁ V = f₂ V := by
  let δ : GaugeConfig N L → ℝ := fun V => f₁ V - f₂ V
  have hδ_cont : Continuous δ := continuous_sub_fn_m49 hf₁ hf₂
  let g : GaugeConfig N L → ℝ := fun V => (δ V) ^ 2
  have hg_cont : Continuous g := continuous_sq_fn_m49 hδ_cont
  have hg_int : Integrable g (configHaar N L) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_zero : (∫ V : GaugeConfig N L, g V ∂(configHaar N L)) = 0 := by
    have h1 := heq δ hδ_cont
    have hint1 : Integrable (fun V => δ V * f₁ V) (configHaar N L) :=
      (continuous_mul_fn_m49 hδ_cont hf₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun V => δ V * f₂ V) (configHaar N L) :=
      (continuous_mul_fn_m49 hδ_cont hf₂).integrable_of_hasCompactSupport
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
      (integrableOn_const hμ_top) hg_int.integrableOn hS_open.measurableSet
      (fun _ hV => le_of_lt hV)
  have hle2 : (∫ V in S_open, g V ∂(configHaar N L)) ≤ ∫ V, g V ∂(configHaar N L) :=
    setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  linarith [mul_pos hε_pos hμr_pos]

private theorem weight_integral_pos_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V) :
    0 < ∫ V : GaugeConfig N L, w V ∂(configHaar N L) := by
  let ε : ℝ := w (fun _ => 1) / 2
  have hε_pos : 0 < ε := by have := hw_pos (fun _ => 1); dsimp [ε]; linarith
  let S_open : Set (GaugeConfig N L) := {V | ε < w V}
  have hS_open : IsOpen S_open := isOpen_lt continuous_const hw_cont
  have hS_ne : S_open.Nonempty :=
    ⟨fun _ => 1, by change ε < w (fun _ => 1); dsimp [ε]; linarith [hw_pos (fun _ => 1)]⟩
  have hμ_pos := hS_open.measure_pos (configHaar N L) hS_ne
  have hμ_top := measure_ne_top (configHaar N L) S_open
  have hμr_pos : 0 < (configHaar N L).real S_open := ENNReal.toReal_pos (ne_of_gt hμ_pos) hμ_top
  have hw_int : Integrable w (configHaar N L) :=
    hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ε * (configHaar N L).real S_open ≤ ∫ V in S_open, w V ∂(configHaar N L) := by
    have hc : (∫ _V in S_open, ε ∂(configHaar N L)) = ε * (configHaar N L).real S_open := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const hμ_top) hw_int.integrableOn
      hS_open.measurableSet (fun _ hV => le_of_lt hV)
  have h2 : (∫ V in S_open, w V ∂(configHaar N L)) ≤ ∫ V, w V ∂(configHaar N L) :=
    setIntegral_le_integral hw_int (Filter.Eventually.of_forall fun V => le_of_lt (hw_pos V))
  linarith [mul_pos hε_pos hμr_pos]

private theorem weightedExpectation_add_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weightedExpectation w (fun V => f V + g V) =
      weightedExpectation w f + weightedExpectation w g := by
  unfold weightedExpectation
  have hif : Integrable (fun V => f V * w V) (configHaar N L) :=
    (continuous_mul_fn_m49 hf hw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hig : Integrable (fun V => g V * w V) (configHaar N L) :=
    (continuous_mul_fn_m49 hg hw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun V => (f V + g V) * w V) = fun V => f V * w V + g V * w V := by
    funext V; ring
  rw [hpt, integral_add hif hig, add_div]

private theorem weightedExpectation_sub_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weightedExpectation w (fun V => f V - g V) =
      weightedExpectation w f - weightedExpectation w g := by
  unfold weightedExpectation
  have hif : Integrable (fun V => f V * w V) (configHaar N L) :=
    (continuous_mul_fn_m49 hf hw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hig : Integrable (fun V => g V * w V) (configHaar N L) :=
    (continuous_mul_fn_m49 hg hw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : (fun V => (f V - g V) * w V) = fun V => f V * w V - g V * w V := by
    funext V; ring
  rw [hpt, integral_sub hif hig, sub_div]

private theorem weightedExpectation_const_mul_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (w : GaugeConfig N L → ℝ) (c : ℝ) (f : GaugeConfig N L → ℝ) :
    weightedExpectation w (fun V => c * f V) = c * weightedExpectation w f := by
  unfold weightedExpectation
  have hpt : (fun V => (c * f V) * w V) = fun V => c * (f V * w V) := by
    funext V; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private theorem weightedExpectation_const_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V) (c : ℝ) :
    weightedExpectation w (fun _ => c) = c := by
  unfold weightedExpectation
  have hZ : (∫ V : GaugeConfig N L, w V ∂(configHaar N L)) ≠ 0 :=
    ne_of_gt (weight_integral_pos_m49 hw_cont hw_pos)
  rw [integral_const_mul, mul_div_cancel_right₀ c hZ]

private theorem weightedExpectation_finset_sum_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {w : GaugeConfig N L → ℝ} (hw_cont : Continuous w)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N L → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i)) :
    weightedExpectation w (fun V => ∑ i ∈ s, F i V) =
      ∑ i ∈ s, weightedExpectation w (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold weightedExpectation
      simp
  | insert a s ha ih =>
      have hfn : (fun V => ∑ i ∈ insert a s, F i V) =
          fun V => F a V + ∑ i ∈ s, F i V := by
        funext V; exact Finset.sum_insert ha
      rw [hfn,
        weightedExpectation_add_m49 hw_cont (hF a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha,
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]

/-! ### All-Scale (`\forall k : \mathbb{N}`) 4D Lattice Translation (`configTranslate`) Equivariance -/

private theorem continuous_configTranslate_m49 {N : ℕ} {L : Fin 4 → ℕ} (z : Site4D L) :
    Continuous (configTranslate (N := N) (L := L) z) := by
  refine continuous_pi fun e => ?_
  rcases e with ⟨x, μ⟩
  have h : (fun U : GaugeConfig N L => configTranslate z U (x, μ)) =
      fun U => U (siteTranslate z x, μ) := by
    funext U; exact configTranslate_apply z U x μ
  rw [h]
  exact continuous_apply _

private theorem measurePreserving_configTranslate_m49 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (z : Site4D L) :
    MeasurePreserving (configTranslate (N := N) (L := L) z)
      (configHaar N L) (configHaar N L) :=
  measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) (linkTranslateEquiv L z).symm

private theorem configTranslate_neg_left_inv_m49 {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (U : GaugeConfig N L) :
    configTranslate (-z) (configTranslate z U) = U := by
  funext ⟨x, μ⟩
  rw [configTranslate_apply, configTranslate_apply]
  congr 1
  ext1
  · funext α; simp [siteTranslate]
  · rfl

private theorem siteTranslate_shiftSite_m49 {L : Fin 4 → ℕ}
    (z x : Site4D L) (μ : Fin 4) :
    siteTranslate z (shiftSite x μ) = shiftSite (siteTranslate z x) μ := by
  funext ν
  unfold siteTranslate shiftSite
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self, Function.update_self]
    ring
  · rw [Function.update_of_ne h, Function.update_of_ne h]

private theorem gaugeTransform_configTranslate_m49 {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (Γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    configTranslate z (gaugeTransform Γ U) =
      gaugeTransform (fun x => Γ (siteTranslate z x)) (configTranslate z U) := by
  funext ⟨x, μ⟩
  rw [configTranslate_apply, gaugeTransform, gaugeTransform, configTranslate_apply,
    siteTranslate_shiftSite_m49]

private theorem embedEvenSite_siteTranslate_m49 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z y : Site4D M) :
    embedEvenSite (siteTranslate z y) =
      siteTranslate (embedEvenSite z) (embedEvenSite y) := by
  funext α
  unfold embedEvenSite siteTranslate
  let u : ℕ := (y α).val
  let v : ℕ := (z α).val
  have hu : u < M α := (y α).val_lt
  have hv : v < M α := (z α).val_lt
  have hsum_cast : y α + z α = ((u + v : ℕ) : ZMod (M α)) := by
    dsimp only [u, v]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  by_cases hlt : u + v < M α
  · have hval : (y α + z α).val = u + v := by
      rw [hsum_cast, ZMod.val_natCast_of_lt hlt]
    rw [hval]
    change ((2 * (u + v) : ℕ) : ZMod (2 * M α)) =
      ((2 * u : ℕ) : ZMod (2 * M α)) + ((2 * v : ℕ) : ZMod (2 * M α))
    rw [← Nat.cast_add]
    congr 1
    ring
  · have hsub_lt : u + v - M α < M α := by omega
    let w : ℕ := u + v - M α
    have huv_eq : u + v = w + M α := by dsimp only [w]; omega
    have hwrap : y α + z α = ((w : ℕ) : ZMod (M α)) := by
      rw [hsum_cast, huv_eq, Nat.cast_add, ZMod.natCast_self, add_zero]
    have hval : (y α + z α).val = u + v - M α := by
      rw [hwrap, ZMod.val_natCast_of_lt hsub_lt]
    rw [hval]
    change ((2 * (u + v - M α) : ℕ) : ZMod (2 * M α)) =
      ((2 * u : ℕ) : ZMod (2 * M α)) + ((2 * v : ℕ) : ZMod (2 * M α))
    rw [← Nat.cast_add]
    have h2 : 2 * u + 2 * v = 2 * (u + v - M α) + 2 * M α := by omega
    rw [h2, Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem pureDecimatedGaugeConfig_configTranslate_m49 {N : ℕ}
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (z : Site4D M) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (configTranslate (embedEvenSite z) U) =
      configTranslate z (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig
  rw [configTranslate_apply, configTranslate_apply, configTranslate_apply]
  dsimp only
  rw [siteTranslate_shiftSite_m49, ← embedEvenSite_siteTranslate_m49]

private theorem embedRGScaleSite_siteTranslate_m49 :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (z y : Site4D M),
      embedRGScaleSite k (siteTranslate z y) =
        siteTranslate (embedRGScaleSite k z) (embedRGScaleSite k y)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, z, y => by
      change embedEvenSite (embedRGScaleSite k (siteTranslate z y)) =
        siteTranslate (embedEvenSite (embedRGScaleSite k z))
          (embedEvenSite (embedRGScaleSite k y))
      rw [embedRGScaleSite_siteTranslate_m49 k z y, embedEvenSite_siteTranslate_m49]

private theorem pureRGDecimate_configTranslate_m49 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      (z : Site4D M) (U : GaugeConfig N (rgScaleLattice k M)),
      pureRGDecimate k (configTranslate (embedRGScaleSite k z) U) =
        configTranslate z (pureRGDecimate k U)
  | 0, _, _, _, _ => rfl
  | k + 1, M, _, z, U => by
      exact (congrArg (pureRGDecimate k)
        (pureDecimatedGaugeConfig_configTranslate_m49 (M := rgScaleLattice k M)
          (embedRGScaleSite k z) U)).trans
        (pureRGDecimate_configTranslate_m49 k z (pureDecimatedGaugeConfig U))

private theorem iteratedPushWeight_and_condExpectation_configTranslate_m49
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (z : Site4D M) :
    let Lk := rgScaleLattice k M
    let w0 := boltzmannWeight (N := N) (L := Lk) β
    let wk := iteratedPushWeight k w0
    let zf : Site4D Lk := embedRGScaleSite k z
    (∀ V : GaugeConfig N M, wk (configTranslate z V) = wk V) ∧
    (∀ {F : GaugeConfig N Lk → ℝ},
      Continuous F →
      (∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk), F (gaugeTransform Γ U) = F U) →
      ∀ V : GaugeConfig N M,
        iteratedCondExpectation k w0 (fun U => F (configTranslate zf U)) V =
          iteratedCondExpectation k w0 F (configTranslate z V)) := by
  intro Lk w0 wk zf
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < w0 U := boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U, w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hm := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g
  have hwk_cont : Continuous wk := hm.1
  have hwk_pos : ∀ V, 0 < wk V := hm.2.1
  have hZ_eq : (∫ V, wk V ∂(configHaar N M)) = ∫ U, w0 U ∂(configHaar N Lk) := hm.2.2.1
  have hZ_pos : 0 < ∫ U, w0 U ∂(configHaar N Lk) :=
    hZ_eq ▸ weight_integral_pos_m49 hwk_cont hwk_pos
  have hp_cont := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).1.2.1
  have hpush : ∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      (∫ V, O V * wk V ∂(configHaar N M)) =
        ∫ U, O (pureRGDecimate k U) * w0 U ∂(configHaar N Lk) := by
    intro O hO
    have hexp := (hm.2.2.2.2.1 hO).1
    unfold weightedExpectation at hexp
    rw [hZ_eq, div_eq_div_iff (ne_of_gt hZ_pos) (ne_of_gt hZ_pos)] at hexp
    exact (mul_left_inj' (ne_of_gt hZ_pos)).mp hexp.symm
  have hTf_cont : Continuous (configTranslate (N := N) zf) := continuous_configTranslate_m49 zf
  have hTf_mp : MeasurePreserving (configTranslate (N := N) zf) (configHaar N Lk) (configHaar N Lk) :=
    measurePreserving_configTranslate_m49 zf
  have hTc_cont : Continuous (configTranslate (N := N) z) := continuous_configTranslate_m49 z
  have hTc_inv_cont : Continuous (configTranslate (N := N) (-z)) := continuous_configTranslate_m49 (-z)
  have hTc_mp : MeasurePreserving (configTranslate (N := N) z) (configHaar N M) (configHaar N M) :=
    measurePreserving_configTranslate_m49 z
  have hw0_tr : ∀ U : GaugeConfig N Lk, w0 (configTranslate zf U) = w0 U := by
    intro U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_configTranslate]
  have hwk_tr : ∀ V : GaugeConfig N M, wk (configTranslate z V) = wk V := by
    refine eq_of_forall_continuous_integral_mul_eq_m49 (hwk_cont.comp hTc_cont) hwk_cont ?_
    intro φ hφ
    let ψ : GaugeConfig N M → ℝ := fun V => φ (configTranslate (-z) V)
    have hψ_cont : Continuous ψ := hφ.comp hTc_inv_cont
    calc (∫ V, φ V * wk (configTranslate z V) ∂(configHaar N M))
        = ∫ V, (fun W => ψ W * wk W) (configTranslate z V) ∂(configHaar N M) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          dsimp only [ψ]; rw [configTranslate_neg_left_inv_m49]
      _ = ∫ W, ψ W * wk W ∂(configHaar N M) :=
          integral_comp_measurePreserving_cont_m49 hTc_cont hTc_mp
            (continuous_mul_fn_m49 hψ_cont hwk_cont)
      _ = ∫ U, ψ (pureRGDecimate k U) * w0 U ∂(configHaar N Lk) := hpush hψ_cont
      _ = ∫ U, ψ (pureRGDecimate k (configTranslate zf U)) * w0 (configTranslate zf U)
            ∂(configHaar N Lk) :=
          (integral_comp_measurePreserving_cont_m49 hTf_cont hTf_mp
            (continuous_mul_fn_m49 (hψ_cont.comp hp_cont) hw0_cont)).symm
      _ = ∫ U, φ (pureRGDecimate k U) * w0 U ∂(configHaar N Lk) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only [ψ, zf]
          rw [pureRGDecimate_configTranslate_m49, configTranslate_neg_left_inv_m49, hw0_tr]
      _ = ∫ V, φ V * wk V ∂(configHaar N M) := (hpush hφ).symm
  refine ⟨hwk_tr, fun {F} hF hFg => ?_⟩
  let F₁ : GaugeConfig N Lk → ℝ := fun U => F (configTranslate zf U)
  have hF₁_cont : Continuous F₁ := hF.comp hTf_cont
  have hF₁_g : ∀ (Γ : Site4D Lk → SUN N) U, F₁ (gaugeTransform Γ U) = F₁ U := by
    intro Γ U; dsimp only [F₁]; rw [gaugeTransform_configTranslate_m49, hFg]
  have hc1 := hm.2.2.2.2.2 hF₁_cont hF₁_g
  have hc2 := hm.2.2.2.2.2 hF hFg
  let E₁ := iteratedCondExpectation k w0 F₁
  let E₂ := iteratedCondExpectation k w0 F
  have hE₁_cont : Continuous E₁ := hc1.1
  have hE₂_cont : Continuous E₂ := hc2.1
  have hchar : ∀ {G : GaugeConfig N Lk → ℝ} (hGc : Continuous G)
      (hGg : ∀ (Γ : Site4D Lk → SUN N) U, G (gaugeTransform Γ U) = G U)
      {O : GaugeConfig N M → ℝ}, Continuous O →
      (∫ V, O V * (iteratedCondExpectation k w0 G V * wk V) ∂(configHaar N M)) =
        ∫ U, O (pureRGDecimate k U) * (G U * w0 U) ∂(configHaar N Lk) := by
    intro G hGc hGg O hO
    have hcG := hm.2.2.2.2.2 hGc hGg
    let EG := iteratedCondExpectation k w0 G
    have hEG_cont : Continuous EG := hcG.1
    have horth := hcG.2.2.2.2.1 hO
    unfold weightedExpectation at horth
    have hnum0 :
        (∫ U, ((G U - EG (pureRGDecimate k U)) * O (pureRGDecimate k U)) * w0 U
          ∂(configHaar N Lk)) = 0 :=
      (div_eq_zero_iff.mp horth).resolve_right (ne_of_gt hZ_pos)
    have hi1 : Integrable (fun U => O (pureRGDecimate k U) * (G U * w0 U)) (configHaar N Lk) :=
      (continuous_mul_fn_m49 (hO.comp hp_cont)
        (continuous_mul_fn_m49 hGc hw0_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun U => (O (pureRGDecimate k U) * EG (pureRGDecimate k U)) * w0 U)
        (configHaar N Lk) :=
      (continuous_mul_fn_m49
        (continuous_mul_fn_m49 (hO.comp hp_cont) (hEG_cont.comp hp_cont))
        hw0_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt :
        (fun U => ((G U - EG (pureRGDecimate k U)) * O (pureRGDecimate k U)) * w0 U) =
        fun U => O (pureRGDecimate k U) * (G U * w0 U) -
          (O (pureRGDecimate k U) * EG (pureRGDecimate k U)) * w0 U := by
      funext U; ring
    rw [hpt, integral_sub hi1 hi2] at hnum0
    rw [sub_eq_zero.mp hnum0]
    simpa only [mul_assoc] using hpush (O := fun V => O V * EG V)
      (continuous_mul_fn_m49 hO hEG_cont)
  have hprod_eq : ∀ V : GaugeConfig N M, E₁ V * wk V = E₂ (configTranslate z V) * wk V := by
    refine eq_of_forall_continuous_integral_mul_eq_m49
      (continuous_mul_fn_m49 hE₁_cont hwk_cont)
      (continuous_mul_fn_m49 (hE₂_cont.comp hTc_cont) hwk_cont) ?_
    intro φ hφ
    let ψ : GaugeConfig N M → ℝ := fun V => φ (configTranslate (-z) V)
    have hψ_cont : Continuous ψ := hφ.comp hTc_inv_cont
    rw [hchar hF₁_cont hF₁_g hφ]
    symm
    calc (∫ V, φ V * (E₂ (configTranslate z V) * wk V) ∂(configHaar N M))
        = ∫ V, (fun W => ψ W * (E₂ W * wk W)) (configTranslate z V) ∂(configHaar N M) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          dsimp only [ψ]; rw [configTranslate_neg_left_inv_m49, hwk_tr V]
      _ = ∫ W, ψ W * (E₂ W * wk W) ∂(configHaar N M) :=
          integral_comp_measurePreserving_cont_m49 hTc_cont hTc_mp
            (continuous_mul_fn_m49 hψ_cont (continuous_mul_fn_m49 hE₂_cont hwk_cont))
      _ = ∫ U, ψ (pureRGDecimate k U) * (F U * w0 U) ∂(configHaar N Lk) :=
          hchar hF hFg hψ_cont
      _ = ∫ U, ψ (pureRGDecimate k (configTranslate zf U)) *
            (F (configTranslate zf U) * w0 (configTranslate zf U)) ∂(configHaar N Lk) :=
          (integral_comp_measurePreserving_cont_m49 hTf_cont hTf_mp
            (continuous_mul_fn_m49 (hψ_cont.comp hp_cont)
              (continuous_mul_fn_m49 hF hw0_cont))).symm
      _ = ∫ U, φ (pureRGDecimate k U) * (F₁ U * w0 U) ∂(configHaar N Lk) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only [ψ, F₁, zf]
          rw [pureRGDecimate_configTranslate_m49, configTranslate_neg_left_inv_m49, hw0_tr]
  intro V
  exact (mul_left_inj' (ne_of_gt (hwk_pos V))).mp (hprod_eq V)

private theorem weightedExpectation_configTranslate_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w)
    (hw_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), w (configTranslate z V) = w V)
    (z : Site4D M) {F : GaugeConfig N M → ℝ} (hF : Continuous F) :
    weightedExpectation w (fun V => F (configTranslate z V)) = weightedExpectation w F := by
  unfold weightedExpectation
  congr 1
  calc (∫ V, F (configTranslate z V) * w V ∂(configHaar N M))
      = ∫ V, (fun W => F W * w W) (configTranslate z V) ∂(configHaar N M) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        dsimp only; rw [hw_tr z V]
    _ = ∫ W, F W * w W ∂(configHaar N M) :=
        integral_comp_measurePreserving_cont_m49
          (continuous_configTranslate_m49 z) (measurePreserving_configTranslate_m49 z)
          (continuous_mul_fn_m49 hF hw_cont)

private theorem weightedCovariance_configTranslate_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w)
    (hw_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), w (configTranslate z V) = w V)
    (z : Site4D M) {F G : GaugeConfig N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    weightedCovariance w (fun V => F (configTranslate z V)) (fun V => G (configTranslate z V)) =
      weightedCovariance w F G := by
  unfold weightedCovariance
  rw [weightedExpectation_configTranslate_m49 hw_cont hw_tr z hF,
    weightedExpectation_configTranslate_m49 hw_cont hw_tr z hG]
  let P : GaugeConfig N M → ℝ :=
    fun W => (F W - weightedExpectation w F) * (G W - weightedExpectation w G)
  have hP_cont : Continuous P :=
    continuous_mul_fn_m49 (continuous_sub_fn_m49 hF continuous_const)
      (continuous_sub_fn_m49 hG continuous_const)
  exact weightedExpectation_configTranslate_m49 hw_cont hw_tr z hP_cont

private theorem timeShiftConfig_eq_configTranslate_m49
    {N : ℕ} {M : Fin 4 → ℕ} (r : ZMod (M 0)) (V : GaugeConfig N M) :
    timeShiftConfig r V = configTranslate (Function.update (0 : Site4D M) 0 r) V := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply, configTranslate_apply]
  congr 1
  ext1
  · funext α
    unfold timeShiftSite siteTranslate
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  · rfl

private theorem axisShiftConfig_eq_configTranslate_m49
    {N : ℕ} {M : Fin 4 → ℕ} (μ : Fin 4) (r : ZMod (M μ)) (V : GaugeConfig N M) :
    axisShiftConfig μ r V = configTranslate (Function.update (0 : Site4D M) μ r) V := by
  funext ⟨x, ν⟩
  rw [axisShiftConfig_apply, configTranslate_apply]
  congr 1
  ext1
  · funext α
    unfold axisShiftSite siteTranslate
    by_cases hα : α = μ
    · subst hα; simp
    · simp [hα]
  · rfl

private theorem weightedCovariance_eq_sub_mul_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    {F G : GaugeConfig N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    weightedCovariance w F G =
      weightedExpectation w (fun V => F V * G V) -
        weightedExpectation w F * weightedExpectation w G := by
  let μF := weightedExpectation w F
  let μG := weightedExpectation w G
  unfold weightedCovariance
  have hpt :
      (fun V => (F V - μF) * (G V - μG)) =
        fun V => (F V * G V - μF * G V) + ((-μG) * F V + μF * μG) := by
    funext V; ring
  change weightedExpectation w (fun V => (F V - μF) * (G V - μG)) = _
  rw [hpt,
    weightedExpectation_add_m49 hw_cont
      (continuous_sub_fn_m49 (continuous_mul_fn_m49 hF hG) (continuous_const_mul_fn_m49 μF hG))
      (continuous_add_fn_m49 (continuous_const_mul_fn_m49 (-μG) hF) continuous_const),
    weightedExpectation_sub_m49 hw_cont (continuous_mul_fn_m49 hF hG)
      (continuous_const_mul_fn_m49 μF hG),
    weightedExpectation_add_m49 hw_cont (continuous_const_mul_fn_m49 (-μG) hF) continuous_const,
    weightedExpectation_const_mul_m49, weightedExpectation_const_mul_m49,
    weightedExpectation_const_m49 hw_cont hw_pos]
  dsimp only [μF, μG]
  ring

private theorem weightedConnectedCorrelator_eq_weightedCovariance_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    (hw_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), w (configTranslate z V) = w V)
    {O : GaugeConfig N M → ℝ} (hO : Continuous O) (τ : ℕ) :
    weightedConnectedCorrelator w O τ =
      weightedCovariance w O (fun V => O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
  have hshift_c : Continuous (fun V : GaugeConfig N M =>
      O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) :=
    hO.comp (continuous_timeShiftConfig _)
  rw [weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hO hshift_c]
  have hmean :
      weightedExpectation w (fun V => O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        weightedExpectation w O := by
    have hfn : (fun V => O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) =
        fun V => O (configTranslate (Function.update (0 : Site4D M) 0 ((τ : ℕ) : ZMod (M 0))) V) := by
      funext V; rw [timeShiftConfig_eq_configTranslate_m49]
    rw [hfn]
    exact weightedExpectation_configTranslate_m49 hw_cont hw_tr _ hO
  rw [hmean, ← sq]
  rfl

/-! ### Exact 4D-to-3D Coarse Temporal Susceptibility Identity, Reflection-Folded Decomposition,
Poisson-Resummed `(1 + q_RG) / (1 - q_RG)` Ceiling, and Converse Markov–OS `Ξ_RG / (2 τ)` Decay -/

private theorem coarseTemporalSusceptibility_eq_sum_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    (hw_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), w (configTranslate z V) = w V)
    {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O) :
    coarseTemporalSusceptibility w O =
      ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator w O τ ∧
    coarseTemporalSusceptibility w O = coarseMassTiltedSusceptibility w 0 O := by
  have hM0_pos : (0 : ℝ) < (M 0 : ℝ) := by
    exact_mod_cast (NeZero.pos (M 0))
  have hcov_shift : ∀ r₁ r₂ : ZMod (M 0),
      weightedCovariance w (fun V => O (timeShiftConfig r₁ V))
          (fun V => O (timeShiftConfig r₂ V)) =
        weightedCovariance w O (fun V => O (timeShiftConfig (r₂ - r₁) V)) := by
    intro r₁ r₂
    let z₁ : Site4D M := Function.update (0 : Site4D M) 0 (-r₁)
    have htr := weightedCovariance_configTranslate_m49 hw_cont hw_tr z₁
      (F := fun V => O (timeShiftConfig r₁ V))
      (G := fun V => O (timeShiftConfig r₂ V))
      (hO_cont.comp (continuous_timeShiftConfig r₁))
      (hO_cont.comp (continuous_timeShiftConfig r₂))
    rw [← htr]
    have h1 : (fun V => O (timeShiftConfig r₁ (configTranslate z₁ V))) = O := by
      funext V
      rw [← timeShiftConfig_eq_configTranslate_m49 (-r₁) V, timeShiftConfig_add,
        neg_add_cancel, timeShiftConfig_zero]
    have h2 : (fun V => O (timeShiftConfig r₂ (configTranslate z₁ V))) =
        fun V => O (timeShiftConfig (r₂ - r₁) V) := by
      funext V
      rw [← timeShiftConfig_eq_configTranslate_m49 (-r₁) V, timeShiftConfig_add,
        show -r₁ + r₂ = r₂ - r₁ by abel]
    rw [h1, h2]
  have hE_S :
      weightedExpectation w (coarseTimeSumObservable O) =
        ∑ r : ZMod (M 0), weightedExpectation w (fun V => O (timeShiftConfig r V)) := by
    unfold coarseTimeSumObservable
    exact weightedExpectation_finset_sum_m49 hw_cont Finset.univ _
      (fun r _ => hO_cont.comp (continuous_timeShiftConfig r))
  let dO : ZMod (M 0) → GaugeConfig N M → ℝ := fun r V =>
    O (timeShiftConfig r V) - weightedExpectation w (fun W => O (timeShiftConfig r W))
  have hdO_cont : ∀ r : ZMod (M 0), Continuous (dO r) := fun r =>
    continuous_sub_fn_m49 (hO_cont.comp (continuous_timeShiftConfig r)) continuous_const
  have hvar_sum :
      weightedVariance w (coarseTimeSumObservable O) =
        ∑ r₁ : ZMod (M 0), ∑ r₂ : ZMod (M 0),
          weightedCovariance w (fun V => O (timeShiftConfig r₁ V))
            (fun V => O (timeShiftConfig r₂ V)) := by
    unfold weightedVariance weightedCovariance
    have hdiff_eq : ∀ V : GaugeConfig N M,
        coarseTimeSumObservable O V - weightedExpectation w (coarseTimeSumObservable O) =
          ∑ r : ZMod (M 0), dO r V := by
      intro V
      rw [hE_S]
      unfold coarseTimeSumObservable
      rw [Finset.sum_sub_distrib]
    have hsq_eq :
        (fun V =>
          (coarseTimeSumObservable O V - weightedExpectation w (coarseTimeSumObservable O)) ^ 2) =
        fun V => ∑ r₁ : ZMod (M 0), ∑ r₂ : ZMod (M 0), dO r₁ V * dO r₂ V := by
      funext V
      rw [sq, hdiff_eq V, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
    rw [hsq_eq,
      weightedExpectation_finset_sum_m49 hw_cont Finset.univ
        (fun r₁ V => ∑ r₂ : ZMod (M 0), dO r₁ V * dO r₂ V)
        (fun r₁ _ => continuous_finsetSum Finset.univ fun r₂ _ =>
          continuous_mul_fn_m49 (hdO_cont r₁) (hdO_cont r₂))]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    exact weightedExpectation_finset_sum_m49 hw_cont Finset.univ
      (fun r₂ V => dO r₁ V * dO r₂ V)
      (fun r₂ _ => continuous_mul_fn_m49 (hdO_cont r₁) (hdO_cont r₂))
  have hchi_eq :
      coarseTemporalSusceptibility w O =
        ∑ τ ∈ Finset.range (M 0), weightedConnectedCorrelator w O τ := by
    unfold coarseTemporalSusceptibility
    rw [hvar_sum]
    have hinner : ∀ r₁ : ZMod (M 0),
        (∑ r₂ : ZMod (M 0),
          weightedCovariance w (fun V => O (timeShiftConfig r₁ V))
            (fun V => O (timeShiftConfig r₂ V))) =
        ∑ r : ZMod (M 0), weightedCovariance w O (fun V => O (timeShiftConfig r V)) := by
      intro r₁
      simp_rw [hcov_shift r₁]
      exact Fintype.sum_equiv (Equiv.subRight r₁) _ _ (fun _ => rfl)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hM0_pos)]
    refine Finset.sum_bij (fun (r : ZMod (M 0)) _ => r.val) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_range.mpr (ZMod.val_lt r)
    · intro r₁ _ r₂ _ h; exact ZMod.val_injective (M 0) h
    · intro τ hτ
      have hlt : τ < M 0 := Finset.mem_range.mp hτ
      exact ⟨(τ : ZMod (M 0)), Finset.mem_univ _, ZMod.val_natCast_of_lt hlt⟩
    · intro r _
      rw [weightedConnectedCorrelator_eq_weightedCovariance_m49 hw_cont hw_pos hw_tr hO_cont r.val,
        ZMod.natCast_zmod_val]
  refine ⟨hchi_eq, ?_⟩
  rw [hchi_eq]
  unfold coarseMassTiltedSusceptibility
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp

private theorem sum_range_two_mul_reflect_m49 {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    (f : ℕ → ℝ) (hrefl : ∀ {τ : ℕ}, τ ≤ 2 * M₀ → f (2 * M₀ - τ) = f τ) :
    (∑ τ ∈ Finset.range (2 * M₀), f τ) =
      f 0 + f M₀ + 2 * ∑ τ ∈ Finset.Ico 1 M₀, f τ := by
  have hsplit1 :
      (∑ τ ∈ Finset.range (2 * M₀), f τ) =
        (∑ τ ∈ Finset.range M₀, f τ) + ∑ j ∈ Finset.range M₀, f (M₀ + j) := by
    rw [show 2 * M₀ = M₀ + M₀ by omega, Finset.sum_range_add]
  have hfirst :
      (∑ τ ∈ Finset.range M₀, f τ) = f 0 + ∑ τ ∈ Finset.Ico 1 M₀, f τ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M₀)]
  have hsecond :
      (∑ j ∈ Finset.range M₀, f (M₀ + j)) = f M₀ + ∑ τ ∈ Finset.Ico 1 M₀, f τ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M₀), Nat.add_zero]
    congr 1
    refine Finset.sum_bij (fun (j : ℕ) _ => M₀ - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Ico] at hj₁ hj₂
      omega
    · intro τ hτ
      rw [Finset.mem_Ico] at hτ
      refine ⟨M₀ - τ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Ico] at hj
      have hr := hrefl (τ := M₀ + j) (by omega)
      have hsub : 2 * M₀ - (M₀ + j) = M₀ - j := by omega
      rw [hsub] at hr
      exact hr.symm
  rw [hsplit1, hfirst, hsecond]
  ring

private theorem sum_Ico_one_pow_le_m49 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    (1 : ℝ) + q ^ M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, q ^ τ) ≤ (1 + q) / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hgeom : (1 - q) * (∑ τ ∈ Finset.range M₀, q ^ τ) = 1 - q ^ M₀ := by
    have h := mul_geom_sum q M₀; linarith
  have hsplit : (∑ τ ∈ Finset.range M₀, q ^ τ) = 1 + ∑ τ ∈ Finset.Ico 1 M₀, q ^ τ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M₀),
      pow_zero]
  have hqM_nn : 0 ≤ q ^ M₀ := pow_nonneg hq0 M₀
  have hIco_le : (1 - q) * (∑ τ ∈ Finset.Ico 1 M₀, q ^ τ) = q - q ^ M₀ := by
    rw [hsplit] at hgeom; linarith
  rw [le_div_iff₀ h1mq]
  have hq_mul_nn : 0 ≤ q * q ^ M₀ := mul_nonneg hq0 hqM_nn
  nlinarith

private theorem coarseSusceptibility_bounds_and_markov_decay_m49
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ_nn : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let C_c := weightedConnectedCorrelator wk O
    let χ_k := coarseTemporalSusceptibility wk O
    χ_k = ∑ τ ∈ Finset.range (M 0), C_c τ ∧
    χ_k = C_c 0 + C_c M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, C_c τ) ∧
    weightedVariance wk O ≤ χ_k ∧
    χ_k ≤ (M 0 : ℝ) * weightedVariance wk O ∧
    (∀ {q_RG : ℝ}, 0 ≤ q_RG → q_RG < 1 →
      C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O →
        χ_k ≤ ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O) ∧
    (∀ {Ξ_RG : ℝ}, χ_k ≤ Ξ_RG * weightedVariance wk O →
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ →
        C_c τ ≤ (Ξ_RG / (2 * (τ : ℝ))) * weightedVariance wk O) := by
  intro Lk wk C_c χ_k
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) := continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U := boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hm := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g
  have hwk_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), wk (configTranslate z V) = wk V :=
    fun z => (iteratedPushWeight_and_condExpectation_configTranslate_m49 k β z).1
  have hchi_sum := (coarseTemporalSusceptibility_eq_sum_m49 hm.1 hm.2.1 hwk_tr hO_cont).1
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont
  have hCc0 : C_c 0 = weightedVariance wk O := by
    have h1 : C_c 0 = sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 := by
      dsimp only [C_c, wk, Lk]; rw [hm45_os.1.2.2 0, Nat.mul_zero]
    have h2 : sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 =
        wilsonVariance N Lk β (O ∘ pureRGDecimate k) := by
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    exact (h1.trans h2).trans hm45_os.1.2.1.symm
  have hrefl_2M0 : ∀ {τ : ℕ}, τ ≤ 2 * M₀ → C_c (2 * M₀ - τ) = C_c τ := by
    intro τ hτ
    have hr := hm45_os.2.2.1 (show τ ≤ M 0 by omega)
    rwa [heven_M0] at hr
  have hchi_fold : χ_k = C_c 0 + C_c M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, C_c τ) := by
    dsimp only [χ_k]
    rw [hchi_sum, heven_M0]
    exact sum_range_two_mul_reflect_m49 (by omega) C_c hrefl_2M0
  have hvar_nn : 0 ≤ weightedVariance wk O := hCc0 ▸ hm45_os.2.1 0
  have hlb : weightedVariance wk O ≤ χ_k := by
    rw [← hCc0, hchi_fold]
    have hsum_nn : 0 ≤ ∑ τ ∈ Finset.Ico 1 M₀, C_c τ :=
      Finset.sum_nonneg fun τ _ => hm45_os.2.1 τ
    have hM_nn : 0 ≤ C_c M₀ := hm45_os.2.1 M₀
    linarith
  have hub : χ_k ≤ (M 0 : ℝ) * weightedVariance wk O := by
    rw [hchi_fold, ← hCc0, heven_M0]
    have hCM_le : C_c M₀ ≤ C_c 0 := hm45_os.2.2.2.2.1 (Nat.zero_le M₀) le_rfl
    have hsum_le : (∑ τ ∈ Finset.Ico 1 M₀, C_c τ) ≤ ((M₀ - 1 : ℕ) : ℝ) * C_c 0 := by
      calc (∑ τ ∈ Finset.Ico 1 M₀, C_c τ)
          ≤ ∑ _τ ∈ Finset.Ico 1 M₀, C_c 0 :=
            Finset.sum_le_sum fun τ hτ =>
              hm45_os.2.2.2.2.1 (Nat.zero_le τ) (le_of_lt (Finset.mem_Ico.mp hτ).2)
        _ = ((M₀ - 1 : ℕ) : ℝ) * C_c 0 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcast : ((2 * M₀ : ℕ) : ℝ) = 2 + 2 * ((M₀ - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ M₀)]
      push_cast; ring
    rw [hcast]
    nlinarith
  refine ⟨hchi_sum, hchi_fold, hlb, hub, ?_, ?_⟩
  · -- Poisson-resummed Cosh/Sinh ceiling `χ_k ≤ ((1 + q_RG) / (1 - q_RG)) * Var(O)`:
    intro q_RG hq0 hq1 hmid
    have hup := (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.2
      k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont hq0 hmid
    dsimp only at hup
    rw [hchi_fold]
    have h0_le : C_c 0 ≤ 1 * weightedVariance wk O := by rw [hCc0, one_mul]
    have hM_le : C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O := hup.1 le_rfl
    have hIco_le :
        (∑ τ ∈ Finset.Ico 1 M₀, C_c τ) ≤
          (∑ τ ∈ Finset.Ico 1 M₀, q_RG ^ τ) * weightedVariance wk O := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun τ hτ => hup.1 (le_of_lt (Finset.mem_Ico.mp hτ).2)
    calc C_c 0 + C_c M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, C_c τ)
        ≤ (1 + q_RG ^ M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, q_RG ^ τ)) * weightedVariance wk O := by
            linarith
      _ ≤ ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O :=
          mul_le_mul_of_nonneg_right (sum_Ico_one_pow_le_m49 hq0 hq1 (by omega : 1 ≤ M₀)) hvar_nn
  · -- Converse Markov–OS `Ξ_RG / (2 τ)` algebraic decay across `1 ≤ τ ≤ M₀`:
    intro Ξ_RG hΞ τ hτ1 hτM
    have h2τ_pos : (0 : ℝ) < 2 * (τ : ℝ) := by
      have : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ1
      linarith
    have h2τ_le_chi : (2 * (τ : ℝ)) * C_c τ ≤ χ_k := by
      rw [hchi_fold]
      have h0_ge : C_c τ ≤ C_c 0 := hm45_os.2.2.2.2.1 (Nat.zero_le τ) hτM
      by_cases hτ_eq : τ = M₀
      · subst τ
        have hIco_ge : (((M₀ - 1 : ℕ) : ℝ) * C_c M₀) ≤ ∑ s ∈ Finset.Ico 1 M₀, C_c s := by
          calc (((M₀ - 1 : ℕ) : ℝ) * C_c M₀)
              = ∑ _s ∈ Finset.Ico 1 M₀, C_c M₀ := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ s ∈ Finset.Ico 1 M₀, C_c s :=
                  Finset.sum_le_sum fun s hs =>
                    hm45_os.2.2.2.2.1 (le_of_lt (Finset.mem_Ico.mp hs).2) le_rfl
        have hcast : 2 * (M₀ : ℝ) = 2 + 2 * ((M₀ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ M₀)]
          push_cast; ring
        rw [hcast]
        nlinarith
      · have hτ_lt : τ < M₀ := lt_of_le_of_ne hτM hτ_eq
        have hsub_set : Finset.Ico 1 (τ + 1) ⊆ Finset.Ico 1 M₀ := by
          intro s hs
          rw [Finset.mem_Ico] at hs ⊢
          omega
        have hsum_sub :
            (∑ s ∈ Finset.Ico 1 (τ + 1), C_c s) ≤ ∑ s ∈ Finset.Ico 1 M₀, C_c s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_set fun s _ _ => hm45_os.2.1 s
        have hIco_ge : (τ : ℝ) * C_c τ ≤ ∑ s ∈ Finset.Ico 1 (τ + 1), C_c s := by
          calc (τ : ℝ) * C_c τ
              = ∑ _s ∈ Finset.Ico 1 (τ + 1), C_c τ := by
                  rw [Finset.sum_const, Nat.card_Ico, show τ + 1 - 1 = τ by omega, nsmul_eq_mul]
            _ ≤ ∑ s ∈ Finset.Ico 1 (τ + 1), C_c s :=
                  Finset.sum_le_sum fun s hs =>
                    hm45_os.2.2.2.2.1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2) hτM
        have hM_nn : 0 ≤ C_c M₀ := hm45_os.2.1 M₀
        have h0_nn : 0 ≤ C_c 0 := hm45_os.2.1 0
        nlinarith
    have hcomb : (2 * (τ : ℝ)) * C_c τ ≤ Ξ_RG * weightedVariance wk O :=
      h2τ_le_chi.trans hΞ
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' h2τ_pos).mpr hcomb

/-! ### Mass-Tilted Coarse Effective-RG Susceptibility Bounds & Two-Way (`↔`) Equivalence -/

private theorem coarseMassTiltedSusceptibility_bounds_m49
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ_nn : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let C_c := weightedConnectedCorrelator wk O
    (∀ {q_RG μ_RG : ℝ}, 0 < q_RG → q_RG < 1 → 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
      C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O →
        let r := Real.exp μ_RG * q_RG
        0 < r ∧ r < 1 ∧
        coarseMassTiltedSusceptibility wk μ_RG O ≤
          ((1 + r) / (1 - r)) * weightedVariance wk O) ∧
    (∀ {μ_RG Ξ_exp : ℝ}, 0 ≤ Ξ_exp →
      coarseMassTiltedSusceptibility wk μ_RG O ≤ Ξ_exp * weightedVariance wk O →
        C_c M₀ ≤ Ξ_exp * Real.exp (-μ_RG * (M₀ : ℝ)) * weightedVariance wk O ∧
        ∀ {τ : ℕ}, τ ≤ M₀ →
          (C_c τ) ^ M₀ ≤
            Ξ_exp ^ τ * Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) *
              (weightedVariance wk O) ^ M₀) := by
  intro Lk wk C_c
  have hm45_os :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont
  have hCc0 : C_c 0 = weightedVariance wk O := by
    have h1 : C_c 0 = sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 := by
      dsimp only [C_c, wk, Lk]; rw [hm45_os.1.2.2 0, Nat.mul_zero]
    have h2 : sliceConnectedCorrelator N Lk β (O ∘ pureRGDecimate k) 0 =
        wilsonVariance N Lk β (O ∘ pureRGDecimate k) := by
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    exact (h1.trans h2).trans hm45_os.1.2.1.symm
  have hvar_nn : 0 ≤ weightedVariance wk O := hCc0 ▸ hm45_os.2.1 0
  refine ⟨?_, ?_⟩
  · -- Forward: `C_c M₀ ≤ q_RG ^ M₀ * Var(O)` => `χ_{μ_RG} ≤ ((1 + r) / (1 - r)) * Var(O)`:
    intro q_RG μ_RG hq_pos _hq_lt1 _hμ_nn hμ_lt hmid r
    have hr_pos : 0 < r := mul_pos (Real.exp_pos _) hq_pos
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      have hq_exp : q_RG = Real.exp (Real.log q_RG) := (Real.exp_log hq_pos).symm
      rw [hq_exp, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨hr_pos, hr_lt1, ?_⟩
    have hup := (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge
      (N := N)).1.2.2.2 k heven_M0 hM₀ hβ_nn hO_zs hO_gauge hO_cont (le_of_lt hq_pos) hmid
    dsimp only at hup
    let f : ℕ → ℝ := fun τ =>
      Real.exp (μ_RG * ((min τ (2 * M₀ - τ) : ℕ) : ℝ)) * C_c τ
    have hf_refl : ∀ {τ : ℕ}, τ ≤ 2 * M₀ → f (2 * M₀ - τ) = f τ := by
      intro τ hτ
      dsimp only [f]
      have hmin_eq : min (2 * M₀ - τ) (2 * M₀ - (2 * M₀ - τ)) = min τ (2 * M₀ - τ) := by
        rw [show 2 * M₀ - (2 * M₀ - τ) = τ by omega, min_comm]
      have hC_eq : C_c (2 * M₀ - τ) = C_c τ := by
        have hr := hm45_os.2.2.1 (show τ ≤ M 0 by omega)
        rwa [heven_M0] at hr
      rw [hmin_eq, hC_eq]
    have hfold :
        coarseMassTiltedSusceptibility wk μ_RG O =
          f 0 + f M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, f τ) := by
      unfold coarseMassTiltedSusceptibility
      simp_rw [heven_M0]
      exact sum_range_two_mul_reflect_m49 (by omega) f hf_refl
    have hf_le : ∀ {τ : ℕ}, τ ≤ M₀ → f τ ≤ r ^ τ * weightedVariance wk O := by
      intro τ hτ
      have hmin : min τ (2 * M₀ - τ) = τ := min_eq_left (by omega)
      have hminM : min τ (M 0 - τ) = τ := min_eq_left (by omega)
      have hc := hup.2 (τ := τ) (by omega)
      rw [hminM] at hc
      dsimp only [f]
      rw [hmin]
      have hexp_pow : Real.exp (μ_RG * (τ : ℝ)) * q_RG ^ τ = r ^ τ := by
        dsimp only [r]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      calc Real.exp (μ_RG * (τ : ℝ)) * C_c τ
          ≤ Real.exp (μ_RG * (τ : ℝ)) * (q_RG ^ τ * weightedVariance wk O) :=
            mul_le_mul_of_nonneg_left hc (le_of_lt (Real.exp_pos _))
        _ = (Real.exp (μ_RG * (τ : ℝ)) * q_RG ^ τ) * weightedVariance wk O := by ring
        _ = r ^ τ * weightedVariance wk O := by rw [hexp_pow]
    have h0_le : f 0 ≤ 1 * weightedVariance wk O := by simpa using hf_le (Nat.zero_le M₀)
    have hM_le : f M₀ ≤ r ^ M₀ * weightedVariance wk O := hf_le le_rfl
    have hIco_le :
        (∑ τ ∈ Finset.Ico 1 M₀, f τ) ≤
          (∑ τ ∈ Finset.Ico 1 M₀, r ^ τ) * weightedVariance wk O := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun τ hτ => hf_le (le_of_lt (Finset.mem_Ico.mp hτ).2)
    rw [hfold]
    calc f 0 + f M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, f τ)
        ≤ (1 + r ^ M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, r ^ τ)) * weightedVariance wk O := by
            linarith
      _ ≤ ((1 + r) / (1 - r)) * weightedVariance wk O :=
          mul_le_mul_of_nonneg_right
            (sum_Ico_one_pow_le_m49 (le_of_lt hr_pos) hr_lt1 (by omega : 1 ≤ M₀)) hvar_nn
  · -- Converse: `χ_{μ_RG} ≤ Ξ_exp * Var(O)` => midpoint bound + log-convex self-improvement:
    intro μ_RG Ξ_exp hΞ_nn hchi_ub
    have hterm_nn : ∀ τ ∈ Finset.range (M 0),
        0 ≤ Real.exp (μ_RG * ((min τ (M 0 - τ) : ℕ) : ℝ)) * C_c τ :=
      fun τ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hm45_os.2.1 τ)
    have hM_mem : M₀ ∈ Finset.range (M 0) := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum hterm_nn hM_mem
    have hmin_M : min M₀ (M 0 - M₀) = M₀ := by rw [heven_M0]; omega
    rw [hmin_M] at hsingle
    have hprod_le :
        Real.exp (μ_RG * (M₀ : ℝ)) * C_c M₀ ≤ Ξ_exp * weightedVariance wk O :=
      hsingle.trans hchi_ub
    have hmid_bd : C_c M₀ ≤ Ξ_exp * Real.exp (-μ_RG * (M₀ : ℝ)) * weightedVariance wk O := by
      have hm := mul_le_mul_of_nonneg_left hprod_le (le_of_lt (Real.exp_pos (-μ_RG * (M₀ : ℝ))))
      have h1 : Real.exp (-μ_RG * (M₀ : ℝ)) * (Real.exp (μ_RG * (M₀ : ℝ)) * C_c M₀) = C_c M₀ := by
        rw [← mul_assoc, ← Real.exp_add, show -μ_RG * (M₀ : ℝ) + μ_RG * (M₀ : ℝ) = 0 by ring,
          Real.exp_zero, one_mul]
      rw [h1] at hm
      linarith
    refine ⟨hmid_bd, fun {τ} hτ => ?_⟩
    have hlc := logConvex_pow_le_endpoints (f := C_c) (K := M₀) (by omega : 1 ≤ M₀)
      (fun j _ => hm45_os.2.1 j)
      (fun j hj1 hjK => hm45_os.2.2.2.1 hj1 (by omega : j ≤ M₀))
      hτ
    have hpow_mid :
        (C_c M₀) ^ τ ≤ (Ξ_exp * Real.exp (-μ_RG * (M₀ : ℝ)) * weightedVariance wk O) ^ τ :=
      pow_le_pow_left₀ (hm45_os.2.1 M₀) hmid_bd τ
    rw [hCc0] at hlc
    calc (C_c τ) ^ M₀
        ≤ (weightedVariance wk O) ^ (M₀ - τ) * (C_c M₀) ^ τ := hlc
      _ ≤ (weightedVariance wk O) ^ (M₀ - τ) *
            (Ξ_exp * Real.exp (-μ_RG * (M₀ : ℝ)) * weightedVariance wk O) ^ τ :=
          mul_le_mul_of_nonneg_left hpow_mid (pow_nonneg hvar_nn _)
      _ = Ξ_exp ^ τ * Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) * (weightedVariance wk O) ^ M₀ := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          have hexp_eq :
              Real.exp ((τ : ℝ) * (-μ_RG * (M₀ : ℝ))) =
                Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) := by
            congr 1; push_cast; ring
          rw [hexp_eq]
          have hring :
              (weightedVariance wk O) ^ (M₀ - τ) *
                (Ξ_exp ^ τ * Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) *
                  (weightedVariance wk O) ^ τ) =
              Ξ_exp ^ τ * Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) *
                ((weightedVariance wk O) ^ (M₀ - τ) * (weightedVariance wk O) ^ τ) := by
            ring
          rw [hring, ← pow_add, Nat.sub_add_cancel hτ]

private theorem coarseMassTiltedSusceptibility_iff_midpoint_exp_decay_m49
    {N : ℕ} (kseq : ℕ → ℕ)
    (Mseq : ℕ → Fin 4 → ℕ) [∀ n α, NeZero (Mseq n α)]
    (M0_seq : ℕ → ℕ) (heven_M0 : ∀ n, Mseq n 0 = 2 * M0_seq n)
    (hM0_top : Tendsto M0_seq atTop atTop)
    (βseq : ℕ → ℝ) (hβ_nn : ∀ᶠ n in atTop, 0 ≤ βseq n)
    (Oseq : ∀ n, GaugeConfig N (Mseq n) → ℝ)
    (hO_zs : ∀ n, IsZeroSliceSpatialObservable (Oseq n))
    (hO_gauge : ∀ (n : ℕ) γ V, Oseq n (gaugeTransform γ V) = Oseq n V)
    (hO_cont : ∀ n, Continuous (Oseq n)) :
    let wk_seq : ∀ n, GaugeConfig N (Mseq n) → ℝ := fun n =>
      iteratedPushWeight (kseq n)
        (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) (Mseq n)) (βseq n))
    (∃ q_RG : ℝ, 0 < q_RG ∧ q_RG < 1 ∧ ∀ᶠ n in atTop,
      weightedConnectedCorrelator (wk_seq n) (Oseq n) (M0_seq n) ≤
        q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (Oseq n)) ↔
    (∃ (μ_RG Ξ_exp : ℝ), 0 < μ_RG ∧ 0 < Ξ_exp ∧ ∀ᶠ n in atTop,
      coarseMassTiltedSusceptibility (wk_seq n) μ_RG (Oseq n) ≤
        Ξ_exp * weightedVariance (wk_seq n) (Oseq n)) := by
  intro wk_seq
  constructor
  · rintro ⟨q_RG, hq_pos, hq_lt1, hmid_ev⟩
    let μ_RG : ℝ := (-Real.log q_RG) / 2
    have hlog_neg : Real.log q_RG < 0 := Real.log_neg hq_pos hq_lt1
    have hμ_pos : 0 < μ_RG := by dsimp only [μ_RG]; linarith
    have hμ_lt : μ_RG < -Real.log q_RG := by dsimp only [μ_RG]; linarith
    let r : ℝ := Real.exp μ_RG * q_RG
    have hr_pos : 0 < r := mul_pos (Real.exp_pos _) hq_pos
    have hr_lt1 : r < 1 := by
      dsimp only [r]
      rw [(Real.exp_log hq_pos).symm, ← Real.exp_add]
      exact Real.exp_lt_one_iff.mpr (by linarith)
    let Ξ_exp : ℝ := (1 + r) / (1 - r)
    have hΞ_pos : 0 < Ξ_exp := div_pos (by linarith) (by linarith)
    refine ⟨μ_RG, Ξ_exp, hμ_pos, hΞ_pos, ?_⟩
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_nn, hmid_ev] with n hM02 hβn hmidn
    exact ((coarseMassTiltedSusceptibility_bounds_m49 (kseq n) (heven_M0 n) hM02 hβn
      (hO_zs n) (hO_gauge n) (hO_cont n)).1 hq_pos hq_lt1 (le_of_lt hμ_pos) hμ_lt hmidn).2.2
  · rintro ⟨μ_RG, Ξ_exp, hμ_pos, hΞ_pos, hchi_ev⟩
    let q_RG : ℝ := Real.exp (-(μ_RG / 2))
    have hq_pos : 0 < q_RG := Real.exp_pos _
    have hq_lt1 : q_RG < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨q_RG, hq_pos, hq_lt1, ?_⟩
    let M_thr : ℕ := Nat.ceil ((2 * Real.log (max Ξ_exp 1)) / μ_RG) + 2
    filter_upwards [hM0_top.eventually_ge_atTop M_thr, hβ_nn, hchi_ev] with n hM0n hβn hchin
    have hM02 : 2 ≤ M0_seq n := le_trans (by dsimp only [M_thr]; omega) hM0n
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq n)).2.1 (kseq n) (heven_M0 n) hM02 hβn
        (hO_zs n) (hO_gauge n) (hO_cont n)
    have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (Oseq n) := by
      have h1 : weightedConnectedCorrelator (wk_seq n) (Oseq n) 0 =
          sliceConnectedCorrelator N (rgScaleLattice (kseq n) (Mseq n)) (βseq n)
            (Oseq n ∘ pureRGDecimate (kseq n)) 0 := by
        rw [hm45_os.1.2.2 0, Nat.mul_zero]
      have h2 : sliceConnectedCorrelator N (rgScaleLattice (kseq n) (Mseq n)) (βseq n)
          (Oseq n ∘ pureRGDecimate (kseq n)) 0 =
          wilsonVariance N (rgScaleLattice (kseq n) (Mseq n)) (βseq n)
            (Oseq n ∘ pureRGDecimate (kseq n)) := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      have hCc0 : weightedConnectedCorrelator (wk_seq n) (Oseq n) 0 =
          weightedVariance (wk_seq n) (Oseq n) := (h1.trans h2).trans hm45_os.1.2.1.symm
      exact hCc0 ▸ hm45_os.2.1 0
    have hmid0 := ((coarseMassTiltedSusceptibility_bounds_m49 (kseq n) (heven_M0 n) hM02 hβn
      (hO_zs n) (hO_gauge n) (hO_cont n)).2 (le_of_lt hΞ_pos) hchin).1
    have hfactor_le : Ξ_exp * Real.exp (-μ_RG * (M0_seq n : ℝ)) ≤ q_RG ^ (M0_seq n) := by
      let Ξ₁ : ℝ := max Ξ_exp 1
      have hΞ₁_pos : 0 < Ξ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hceil_le : (2 * Real.log Ξ₁) / μ_RG ≤ (M0_seq n : ℝ) := by
        have h1 : (2 * Real.log Ξ₁) / μ_RG ≤ (Nat.ceil ((2 * Real.log Ξ₁) / μ_RG) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil ((2 * Real.log Ξ₁) / μ_RG) : ℝ) ≤ (M0_seq n : ℝ) := by
          exact_mod_cast le_trans (by dsimp only [M_thr, Ξ₁]; omega) hM0n
        exact h1.trans h2
      have hlog_le : Real.log Ξ₁ ≤ (μ_RG / 2) * (M0_seq n : ℝ) := by
        have hm := (div_le_iff₀ hμ_pos).mp hceil_le
        linarith
      calc Ξ_exp * Real.exp (-μ_RG * (M0_seq n : ℝ))
          ≤ Ξ₁ * Real.exp (-μ_RG * (M0_seq n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
        _ = Real.exp (Real.log Ξ₁ + (-μ_RG * (M0_seq n : ℝ))) := by
            rw [Real.exp_add, Real.exp_log hΞ₁_pos]
        _ ≤ Real.exp (-(μ_RG / 2) * (M0_seq n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = q_RG ^ (M0_seq n) := by
            dsimp only [q_RG]
            rw [← Real.exp_nat_mul]
            congr 1; ring
    exact hmid0.trans (mul_le_mul_of_nonneg_right hfactor_le hvar_nn)

/-! ### Spatial-Direction (`\mu \in \mathrm{Fin}\,4`) Coarse OS Positivity, Spatial Log-Convexity,
and 4D Hypercubic Spacetime Isotropy -/

private theorem pullPermute_swap0_timeShiftConfig_m49 {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (r : ℕ) (U' : GaugeConfig N (permuteDim (Equiv.swap (0 : Fin 4) μ) L)) :
    pullPermute N L (Equiv.swap (0 : Fin 4) μ)
        (timeShiftConfig (r : ZMod (permuteDim (Equiv.swap (0 : Fin 4) μ) L 0)) U') =
      axisShiftConfig μ (r : ZMod (L μ))
        (pullPermute N L (Equiv.swap (0 : Fin 4) μ) U') := by
  let σ := Equiv.swap (0 : Fin 4) μ
  have hσ0 : σ.symm 0 = μ := by simp [σ]
  funext ⟨x, ν⟩
  rw [pullPermute_apply, timeShiftConfig_apply, axisShiftConfig_apply, pullPermute_apply]
  congr 1
  ext1
  · funext ρ
    simp only [timeShiftSite, permuteSiteEquiv_apply, axisShiftSite]
    by_cases hρ : ρ = 0
    · subst hρ
      rw [Function.update_self]
      have hsite : (if h : σ.symm 0 = μ then h ▸ (x μ + (r : ZMod (L μ))) else x (σ.symm 0)) =
          hσ0 ▸ (x μ + (r : ZMod (L μ))) := dite_eq_left_iff.mpr fun h => absurd hσ0 h
      rw [hsite]
      change x (σ.symm 0) + (r : ZMod (L (σ.symm 0))) = hσ0 ▸ (x μ + (r : ZMod (L μ)))
      cases hσ0
      rfl
    · have hne : σ.symm ρ ≠ μ := by
        intro heq
        apply hρ
        calc ρ = σ (σ.symm ρ) := (σ.apply_symm_apply ρ).symm
          _ = σ μ := by rw [heq]
          _ = 0 := by simp [σ]
      rw [Function.update_of_ne hρ]
      exact (dite_eq_right_iff.mpr fun h => absurd h hne).symm
  · rfl

private theorem weightedExpectation_pullPermute_m49
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (σ : Equiv.Perm (Fin 4)) (β : ℝ)
    {F : GaugeConfig N M → ℝ} (hF : Continuous F) :
    let M' := permuteDim σ M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let wk' := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M') β)
    weightedExpectation wk' (fun V' => F (pullPermute N M σ V')) =
      weightedExpectation wk F := by
  intro M' wk wk'
  have hwk_perm : ∀ V' : GaugeConfig N M', wk (pullPermute N M σ V') = wk' V' :=
    ((multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry (N := N)).2.1 k β).2.2.2.2 σ
  have hp_cont : Continuous (pullPermute N M σ) := continuous_pullPermute N M σ
  have hp_mp : MeasurePreserving (pullPermute N M σ) (configHaar N M') (configHaar N M) :=
    measurePreserving_pullPermute N M σ
  have hw0_cont : Continuous (boltzmannWeight (N := N) (L := rgScaleLattice k M) β) :=
    continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := rgScaleLattice k M) β U :=
    boltzmannWeight_pos β
  have hw0_g : ∀ (Γ : Site4D (rgScaleLattice k M) → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hwk_cont : Continuous wk :=
    ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).1
  unfold weightedExpectation
  have hnum :
      (∫ V', F (pullPermute N M σ V') * wk' V' ∂(configHaar N M')) =
        ∫ V, F V * wk V ∂(configHaar N M) := by
    calc (∫ V', F (pullPermute N M σ V') * wk' V' ∂(configHaar N M'))
        = ∫ V', (fun V => F V * wk V) (pullPermute N M σ V') ∂(configHaar N M') := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
          dsimp only; rw [hwk_perm V']
      _ = ∫ V, F V * wk V ∂(configHaar N M) :=
          integral_comp_measurePreserving_cont_m49 hp_cont hp_mp
            (continuous_mul_fn_m49 hF hwk_cont)
  have hden :
      (∫ V', wk' V' ∂(configHaar N M')) = ∫ V, wk V ∂(configHaar N M) := by
    calc (∫ V', wk' V' ∂(configHaar N M'))
        = ∫ V', wk (pullPermute N M σ V') ∂(configHaar N M') := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V' => ?_)
          exact (hwk_perm V').symm
      _ = ∫ V, wk V ∂(configHaar N M) :=
          integral_comp_measurePreserving_cont_m49 hp_cont hp_mp hwk_cont
  rw [hnum, hden]

private theorem weightedAxisConnectedCorrelator_eq_swap0_temporal_m49
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (μ : Fin 4) (β : ℝ) {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O) (r : ℕ) :
    let σ := Equiv.swap (0 : Fin 4) μ
    let M' := permuteDim σ M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let wk' := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M') β)
    weightedAxisConnectedCorrelator wk μ O r =
      weightedConnectedCorrelator wk' (fun V' => O (pullPermute N M σ V')) r := by
  intro σ M' wk wk'
  let O' : GaugeConfig N M' → ℝ := fun V' => O (pullPermute N M σ V')
  have hO'_cont : Continuous O' := hO_cont.comp (continuous_pullPermute N M σ)
  have hw0'_cont : Continuous (boltzmannWeight (N := N) (L := rgScaleLattice k M') β) :=
    continuous_boltzmannWeight β
  have hw0'_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := rgScaleLattice k M') β U :=
    boltzmannWeight_pos β
  have hw0'_g : ∀ (Γ : Site4D (rgScaleLattice k M') → SUN N) U,
      boltzmannWeight β (gaugeTransform Γ U) = boltzmannWeight β U := by
    intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hm' := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M')).2.1 hw0'_cont hw0'_pos hw0'_g
  have hwk'_tr : ∀ (z : Site4D M') (V' : GaugeConfig N M'), wk' (configTranslate z V') = wk' V' :=
    fun z => (iteratedPushWeight_and_condExpectation_configTranslate_m49 k β z).1
  rw [weightedConnectedCorrelator_eq_weightedCovariance_m49 hm'.1 hm'.2.1 hwk'_tr hO'_cont r]
  unfold weightedAxisConnectedCorrelator weightedCovariance
  have hmean1 : weightedExpectation wk' O' = weightedExpectation wk O :=
    weightedExpectation_pullPermute_m49 k σ β hO_cont
  have hG_cont : Continuous (fun V : GaugeConfig N M => O (axisShiftConfig μ (r : ZMod (M μ)) V)) := by
    have hfn : (fun V : GaugeConfig N M => O (axisShiftConfig μ (r : ZMod (M μ)) V)) =
        fun V => O (configTranslate (Function.update (0 : Site4D M) μ (r : ZMod (M μ))) V) := by
      funext V; rw [axisShiftConfig_eq_configTranslate_m49]
    rw [hfn]
    exact hO_cont.comp (continuous_configTranslate_m49 _)
  have hshift_eq :
      (fun V' : GaugeConfig N M' => O' (timeShiftConfig ((r : ℕ) : ZMod (M' 0)) V')) =
      fun V' => O (axisShiftConfig μ (r : ZMod (M μ)) (pullPermute N M σ V')) := by
    funext V'
    dsimp only [O']
    rw [pullPermute_swap0_timeShiftConfig_m49 μ r V']
  have hmean2 :
      weightedExpectation wk' (fun V' => O' (timeShiftConfig ((r : ℕ) : ZMod (M' 0)) V')) =
        weightedExpectation wk (fun V => O (axisShiftConfig μ (r : ZMod (M μ)) V)) := by
    rw [hshift_eq]
    exact weightedExpectation_pullPermute_m49 k σ β hG_cont
  rw [hmean1, hmean2]
  let P : GaugeConfig N M → ℝ := fun V =>
    (O V - weightedExpectation wk O) *
      (O (axisShiftConfig μ (r : ZMod (M μ)) V) -
        weightedExpectation wk (fun W => O (axisShiftConfig μ (r : ZMod (M μ)) W)))
  have hP_cont : Continuous P :=
    continuous_mul_fn_m49 (continuous_sub_fn_m49 hO_cont continuous_const)
      (continuous_sub_fn_m49 hG_cont continuous_const)
  have hP_pull :
      (fun V' : GaugeConfig N M' =>
        (O' V' - weightedExpectation wk O) *
          (O' (timeShiftConfig ((r : ℕ) : ZMod (M' 0)) V') -
            weightedExpectation wk (fun W => O (axisShiftConfig μ (r : ZMod (M μ)) W)))) =
      fun V' => P (pullPermute N M σ V') := by
    funext V'
    dsimp only [P, O']
    rw [pullPermute_swap0_timeShiftConfig_m49 μ r V']
  rw [hP_pull]
  exact (weightedExpectation_pullPermute_m49 k σ β hP_cont).symm

private theorem coarseSpatialAxisOS_and_hypercubic_isotropy_m49 {N : ℕ} :
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (μ : Fin 4) {M_μ : ℕ},
      M μ = 2 * M_μ → 2 ≤ M_μ →
      ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N M → ℝ},
        IsAxisZeroSliceObservable μ O →
        (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
        Continuous O →
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        let C_ax := weightedAxisConnectedCorrelator wk μ O
        C_ax 0 = weightedVariance wk O ∧
        (∀ r : ℕ, 0 ≤ C_ax r) ∧
        (∀ {r : ℕ}, r ≤ M μ → C_ax (M μ - r) = C_ax r) ∧
        (∀ {r : ℕ}, 1 ≤ r → r ≤ M_μ → (C_ax r) ^ 2 ≤ C_ax (r - 1) * C_ax (r + 1)) ∧
        (∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ M_μ → C_ax r₂ ≤ C_ax r₁) ∧
        (∀ {q_sp : ℝ}, 0 ≤ q_sp → C_ax M_μ ≤ q_sp ^ M_μ * weightedVariance wk O →
          ∀ {r : ℕ}, r ≤ M_μ → C_ax r ≤ q_sp ^ r * weightedVariance wk O)) ∧
    (∀ (k : ℕ) {L₀ : ℕ} [NeZero L₀] (μ : Fin 4) (β : ℝ) (r : ℕ),
      let M : Fin 4 → ℕ := fun _ => L₀
      let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
      weightedAxisConnectedCorrelator wk μ (axisHyperplanePlaquetteSum μ 0) r =
        weightedConnectedCorrelator wk (axisHyperplanePlaquetteSum 0 0) r) := by
  refine ⟨?_, ?_⟩
  · intro k M _ μ M_μ heven_μ hMμ β hβ O hO_ax hO_g hO_cont wk C_ax
    let σ := Equiv.swap (0 : Fin 4) μ
    let M' := permuteDim σ M
    let wk' := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M') β)
    let O' : GaugeConfig N M' → ℝ := fun V' => O (pullPermute N M σ V')
    have heven' : M' 0 = 2 * M_μ := by
      change M (σ.symm 0) = 2 * M_μ
      simpa [σ] using heven_μ
    have hO'_cont : Continuous O' := hO_cont.comp (continuous_pullPermute N M σ)
    have hO'_g : ∀ (γ' : Site4D M' → SUN N) (V' : GaugeConfig N M'),
        O' (gaugeTransform γ' V') = O' V' := by
      intro γ' V'; dsimp only [O']; rw [gaugeTransform_pullPermute]; exact hO_g _ _
    have hO'_zs : IsZeroSliceSpatialObservable O' := by
      intro U₁' U₂' hagree
      apply hO_ax
      intro x ν hxμ hνμ
      rw [pullPermute_apply, pullPermute_apply]
      have hx' : permuteSiteEquiv σ M x 0 = 0 := by
        change x (σ.symm 0) = 0
        have hsym : σ.symm 0 = μ := by simp [σ]
        cases hsym
        exact hxμ
      have hν' : σ ν ≠ 0 := by
        intro h0
        apply hνμ
        calc ν = σ.symm (σ ν) := (σ.symm_apply_apply ν).symm
          _ = σ.symm 0 := by rw [h0]
          _ = μ := by simp [σ]
      exact hagree (permuteSiteEquiv σ M x, σ ν) hν' hx'
    have hvar_eq : weightedVariance wk' O' = weightedVariance wk O := by
      unfold weightedVariance
      have hm_eq : weightedExpectation wk' O' = weightedExpectation wk O :=
        weightedExpectation_pullPermute_m49 k σ β hO_cont
      rw [hm_eq]
      exact weightedExpectation_pullPermute_m49 k σ β
        (continuous_sq_fn_m49 (continuous_sub_fn_m49 hO_cont continuous_const))
    have hax_eq : ∀ r : ℕ, C_ax r = weightedConnectedCorrelator wk' O' r :=
      weightedAxisConnectedCorrelator_eq_swap0_temporal_m49 k μ β hO_cont
    have hm45' :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := M')).2.1 k heven' hMμ hβ hO'_zs hO'_g hO'_cont
    have hC0' : weightedConnectedCorrelator wk' O' 0 = weightedVariance wk' O' := by
      have h1 := hm45'.1.2.2 0
      rw [Nat.mul_zero] at h1
      have h2 : sliceConnectedCorrelator N (rgScaleLattice k M') β (O' ∘ pureRGDecimate k) 0 =
          wilsonVariance N (rgScaleLattice k M') β (O' ∘ pureRGDecimate k) := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      exact (h1.trans h2).trans hm45'.1.2.1.symm
    have hM'0 : M' 0 = M μ := by change M (σ.symm 0) = M μ; simp [σ]
    refine ⟨(hax_eq 0).trans (hC0'.trans hvar_eq),
      fun r => by rw [hax_eq r]; exact hm45'.2.1 r,
      fun {r} hr => by
        rw [hax_eq (M μ - r), hax_eq r, ← hM'0]
        exact hm45'.2.2.1 (by rwa [hM'0]),
      fun {r} hr1 hrM => by
        rw [hax_eq r, hax_eq (r - 1), hax_eq (r + 1)]
        exact hm45'.2.2.2.1 hr1 hrM,
      fun {r₁ r₂} h12 h2M => by
        rw [hax_eq r₁, hax_eq r₂]
        exact hm45'.2.2.2.2.1 h12 h2M,
      fun {q_sp} hq hmid {r} hr => ?_⟩
    rw [hax_eq r, ← hvar_eq]
    rw [hax_eq M_μ, ← hvar_eq] at hmid
    exact ((dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.2
      k heven' hMμ hβ hO'_zs hO'_g hO'_cont hq hmid).1 hr
  · intro k L₀ _ μ β r M wk
    let σ := Equiv.swap (0 : Fin 4) μ
    have hswap := weightedAxisConnectedCorrelator_eq_swap0_temporal_m49 (N := N) k (M := M) μ β
      (continuous_axisHyperplanePlaquetteSum (N := N) (L := M) μ 0) r
    dsimp only at hswap
    have hperm_M : permuteDim σ M = M := rfl
    have hpull_O :
        (fun V' : GaugeConfig N M => axisHyperplanePlaquetteSum μ 0 (pullPermute N M σ V')) =
        axisHyperplanePlaquetteSum 0 0 := by
      funext V'
      have h := axisHyperplanePlaquetteSum_pullPermute (L := M) σ μ V'
      rw [Equiv.swap_apply_right] at h
      exact h
    change weightedAxisConnectedCorrelator wk μ (axisHyperplanePlaquetteSum μ 0) r = _
    rw [hswap]
    change weightedConnectedCorrelator wk
      (fun V' : GaugeConfig N M => axisHyperplanePlaquetteSum μ 0 (pullPermute N M σ V')) r = _
    rw [hpull_O]

/-- **Flagship Theorem 1 (All-Scale 4D Coarse Lattice Translation Equivariance, Exact 4D-to-3D
Coarse Susceptibility Identity, Mass-Tilted Susceptibility `↔` Exponential Decay Equivalence,
Spatial-Direction `μ ∈ Fin 4` Coarse OS Positivity, and 4D Hypercubic Spacetime Isotropy)**:
1. **All-Scale (`∀ k : ℕ`) 4D Coarse Translation Equivariance**:
   `pureRGDecimate k`, `iteratedPushWeight k (boltzmannWeight β)`, `iteratedCondExpectation k (boltzmannWeight β)`,
   `weightedExpectation`, and `weightedCovariance` are invariant / equivariant under every 4D
   coarse periodic lattice translation `configTranslate z` (`z : Site4D M`).
2. **Exact 4D-to-3D Coarse Temporal Susceptibility Identity, Sharp Periodic `(1 + q_RG)/(1 - q_RG)`
   Ceiling, Converse Markov–OS `Ξ_RG / (2 τ)` Decay, and Mass-Tilted Susceptibility `↔`
   Exponential Clustering Equivalence**:
   - `coarseTemporalSusceptibility wk O = ∑_{τ < M 0} weightedConnectedCorrelator wk O τ = C_c(0) + C_c(M₀) + 2 ∑_{1 ≤ τ < M₀} C_c(τ)` (`M 0 = 2 M₀`, `2 ≤ M₀`, `0 ≤ β`);
   - `Var_{w_k}(O) ≤ χ^{RG}_k(O) ≤ (M 0) Var_{w_k}(O)`, `C_c(M₀) ≤ q_RG^{M₀} Var_{w_k}(O) ⇒ χ^{RG}_k(O) ≤ ((1 + q_RG)/(1 - q_RG)) Var_{w_k}(O)`, and `χ^{RG}_k(O) ≤ Ξ_RG Var_{w_k}(O) ⇒ ∀ 1 ≤ τ ≤ M₀, C_c(τ) ≤ (Ξ_RG / (2 τ)) Var_{w_k}(O)`;
   - Along any sequence with `M0_seq → +∞`, uniform exponential coarse midpoint decay
     (`∃ q_RG ∈ (0, 1), ∀ᶠ n, C_c(M0_n) ≤ q_RG^{M0_n} Var(O)`) holds **if and only if (`↔`)**
     uniform finite mass-tilted coarse RG susceptibility holds
     (`∃ μ_RG > 0, ∃ Ξ_exp > 0, ∀ᶠ n, coarseMassTiltedSusceptibility (wk_n) μ_RG (O_n) ≤ Ξ_exp Var(O_n)`).
3. **Spatial-Direction (`μ ∈ Fin 4`) Coarse OS Positivity, Spatial Log-Convexity, & 4D Hypercubic
   Isotropy**:
   Every `μ`-hyperplane gauge-invariant continuous coarse observable `O` (`M μ = 2 M_μ`, `2 ≤ M_μ`,
   `0 ≤ β`) obeys `0 ≤ weightedAxisConnectedCorrelator wk μ O r`, spatial reflection symmetry,
   3-point spatial log-convexity, spatial half-torus monotonicity, and spatial midpoint-to-all-distance
   exponential clustering; and on symmetric coarse tori `M = fun _ => L₀`,
   `weightedAxisConnectedCorrelator wk μ (axisHyperplanePlaquetteSum μ 0) r = weightedConnectedCorrelator wk (axisHyperplanePlaquetteSum 0 0) r`
   identically for all `k : ℕ`, `μ : Fin 4`, `β : ℝ`, and `r : ℕ`. -/
theorem coarseEffectiveRG_4dSusceptibility_spatialOS_and_decay_equivalence
    {N : ℕ} :
    ((∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) (z : Site4D M),
        let Lk := rgScaleLattice k M
        let w0 := boltzmannWeight (N := N) (L := Lk) β
        let wk := iteratedPushWeight k w0
        let zf : Site4D Lk := embedRGScaleSite k z
        (∀ U : GaugeConfig N Lk,
          pureRGDecimate k (configTranslate zf U) = configTranslate z (pureRGDecimate k U)) ∧
        (∀ V : GaugeConfig N M, wk (configTranslate z V) = wk V) ∧
        (∀ {F : GaugeConfig N Lk → ℝ},
          Continuous F →
          (∀ (Γ : Site4D Lk → SUN N) U, F (gaugeTransform Γ U) = F U) →
          ∀ V : GaugeConfig N M,
            iteratedCondExpectation k w0 (fun U => F (configTranslate zf U)) V =
              iteratedCondExpectation k w0 F (configTranslate z V)) ∧
        (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
          weightedExpectation wk (fun V => O (configTranslate z V)) = weightedExpectation wk O) ∧
        (∀ {O₁ O₂ : GaugeConfig N M → ℝ}, Continuous O₁ → Continuous O₂ →
          weightedCovariance wk (fun V => O₁ (configTranslate z V))
            (fun V => O₂ (configTranslate z V)) = weightedCovariance wk O₁ O₂)) ∧
      (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β : ℝ}, 0 ≤ β →
        ∀ {O : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          Continuous O →
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
          let C_c := weightedConnectedCorrelator wk O
          let χ_k := coarseTemporalSusceptibility wk O
          (χ_k = ∑ τ ∈ Finset.range (M 0), C_c τ ∧
            χ_k = C_c 0 + C_c M₀ + 2 * (∑ τ ∈ Finset.Ico 1 M₀, C_c τ) ∧
            weightedVariance wk O ≤ χ_k ∧
            χ_k ≤ (M 0 : ℝ) * weightedVariance wk O ∧
            (∀ {q_RG : ℝ}, 0 ≤ q_RG → q_RG < 1 →
              C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O →
                χ_k ≤ ((1 + q_RG) / (1 - q_RG)) * weightedVariance wk O) ∧
            (∀ {Ξ_RG : ℝ}, χ_k ≤ Ξ_RG * weightedVariance wk O →
              ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ →
                C_c τ ≤ (Ξ_RG / (2 * (τ : ℝ))) * weightedVariance wk O)) ∧
          ((∀ {q_RG μ_RG : ℝ}, 0 < q_RG → q_RG < 1 → 0 ≤ μ_RG → μ_RG < -Real.log q_RG →
              C_c M₀ ≤ q_RG ^ M₀ * weightedVariance wk O →
                let r := Real.exp μ_RG * q_RG
                0 < r ∧ r < 1 ∧
                coarseMassTiltedSusceptibility wk μ_RG O ≤
                  ((1 + r) / (1 - r)) * weightedVariance wk O) ∧
            (∀ {μ_RG Ξ_exp : ℝ}, 0 ≤ Ξ_exp →
              coarseMassTiltedSusceptibility wk μ_RG O ≤ Ξ_exp * weightedVariance wk O →
                C_c M₀ ≤ Ξ_exp * Real.exp (-μ_RG * (M₀ : ℝ)) * weightedVariance wk O ∧
                ∀ {τ : ℕ}, τ ≤ M₀ →
                  (C_c τ) ^ M₀ ≤
                    Ξ_exp ^ τ * Real.exp (-μ_RG * ((M₀ * τ : ℕ) : ℝ)) *
                      (weightedVariance wk O) ^ M₀))) ∧
      (∀ (kseq : ℕ → ℕ) (Mseq : ℕ → Fin 4 → ℕ) [∀ n α, NeZero (Mseq n α)]
        (M0_seq : ℕ → ℕ), (∀ n, Mseq n 0 = 2 * M0_seq n) →
        Tendsto M0_seq atTop atTop →
        ∀ (βseq : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ βseq n) →
        ∀ (Oseq : ∀ n, GaugeConfig N (Mseq n) → ℝ),
          (∀ n, IsZeroSliceSpatialObservable (Oseq n)) →
          (∀ (n : ℕ) γ V, Oseq n (gaugeTransform γ V) = Oseq n V) →
          (∀ n, Continuous (Oseq n)) →
          let wk_seq : ∀ n, GaugeConfig N (Mseq n) → ℝ := fun n =>
            iteratedPushWeight (kseq n)
              (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) (Mseq n)) (βseq n))
          (∃ q_RG : ℝ, 0 < q_RG ∧ q_RG < 1 ∧ ∀ᶠ n in atTop,
            weightedConnectedCorrelator (wk_seq n) (Oseq n) (M0_seq n) ≤
              q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (Oseq n)) ↔
          (∃ (μ_RG Ξ_exp : ℝ), 0 < μ_RG ∧ 0 < Ξ_exp ∧ ∀ᶠ n in atTop,
            coarseMassTiltedSusceptibility (wk_seq n) μ_RG (Oseq n) ≤
              Ξ_exp * weightedVariance (wk_seq n) (Oseq n)))) ∧
    ((∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (μ : Fin 4) {M_μ : ℕ},
        M μ = 2 * M_μ → 2 ≤ M_μ →
        ∀ {β : ℝ}, 0 ≤ β →
        ∀ {O : GaugeConfig N M → ℝ},
          IsAxisZeroSliceObservable μ O →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          Continuous O →
          let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
          let C_ax := weightedAxisConnectedCorrelator wk μ O
          C_ax 0 = weightedVariance wk O ∧
          (∀ r : ℕ, 0 ≤ C_ax r) ∧
          (∀ {r : ℕ}, r ≤ M μ → C_ax (M μ - r) = C_ax r) ∧
          (∀ {r : ℕ}, 1 ≤ r → r ≤ M_μ → (C_ax r) ^ 2 ≤ C_ax (r - 1) * C_ax (r + 1)) ∧
          (∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → r₂ ≤ M_μ → C_ax r₂ ≤ C_ax r₁) ∧
          (∀ {q_sp : ℝ}, 0 ≤ q_sp → C_ax M_μ ≤ q_sp ^ M_μ * weightedVariance wk O →
            ∀ {r : ℕ}, r ≤ M_μ → C_ax r ≤ q_sp ^ r * weightedVariance wk O)) ∧
      (∀ (k : ℕ) {L₀ : ℕ} [NeZero L₀] (μ : Fin 4) (β : ℝ) (r : ℕ),
        let M : Fin 4 → ℕ := fun _ => L₀
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        weightedAxisConnectedCorrelator wk μ (axisHyperplanePlaquetteSum μ 0) r =
          weightedConnectedCorrelator wk (axisHyperplanePlaquetteSum 0 0) r)) := by
  refine ⟨⟨?_, ?_, ?_⟩, coarseSpatialAxisOS_and_hypercubic_isotropy_m49⟩
  · intro k M _ β z Lk w0 wk zf
    have htr := iteratedPushWeight_and_condExpectation_configTranslate_m49 (N := N) k (M := M) β z
    have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
    have hw0_pos : ∀ U, 0 < w0 U := boltzmannWeight_pos β
    have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U, w0 (gaugeTransform Γ U) = w0 U := by
      intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hwk_cont : Continuous wk :=
      ((multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g).1
    have hwk_all : ∀ (z' : Site4D M) (V : GaugeConfig N M), wk (configTranslate z' V) = wk V :=
      fun z' => (iteratedPushWeight_and_condExpectation_configTranslate_m49 k β z').1
    exact ⟨fun U => pureRGDecimate_configTranslate_m49 k z U,
      htr.1,
      fun hF hFg => htr.2 hF hFg,
      fun hO => weightedExpectation_configTranslate_m49 hwk_cont hwk_all z hO,
      fun hO₁ hO₂ => weightedCovariance_configTranslate_m49 hwk_cont hwk_all z hO₁ hO₂⟩
  · intro k M _ M₀ hev hM₀ β hβ O hzs hg hc
    exact ⟨coarseSusceptibility_bounds_and_markov_decay_m49 k hev hM₀ hβ hzs hg hc,
      coarseMassTiltedSusceptibility_bounds_m49 k hev hM₀ hβ hzs hg hc⟩
  · intro kseq Mseq _ M0_seq hev htop βseq hβ Oseq hzs hg hc
    exact coarseMassTiltedSusceptibility_iff_midpoint_exp_decay_m49
      kseq Mseq M0_seq hev htop βseq hβ Oseq hzs hg hc

/-! ## Section 2: Coarse Zero-Momentum `0⁺⁺` Glueball 3D Spatial & 4D Spacetime Susceptibility
Identities, Universal 3D Periodic Torus Geometric-Sum Ceiling, and 4D-Volume-Uniform (`M`-Independent)
`β`-Independent Multiplicative Contraction Under Equal-Time Spatial Clustering -/

private theorem sum_torusAxisDist_pow_le_m49
    {m : ℕ} [NeZero m] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ (∑ u : ZMod m, q ^ (torusAxisDist u)) ∧
      (∑ u : ZMod m, q ^ (torusAxisDist u)) ≤ (1 + q) / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hnn : 0 ≤ ∑ u : ZMod m, q ^ (torusAxisDist u) :=
    Finset.sum_nonneg fun u _ => pow_nonneg hq0 _
  refine ⟨hnn, ?_⟩
  have hbij :
      (∑ u : ZMod m, q ^ (torusAxisDist u)) =
        ∑ j ∈ Finset.range m, q ^ (min j (m - j)) := by
    refine Finset.sum_bij (fun (u : ZMod m) _ => u.val) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
    · intro u₁ _ u₂ _ h; exact ZMod.val_injective m h
    · intro j hj
      exact ⟨(j : ZMod m), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
    · intro u _; rfl
  rw [hbij]
  have hm_pos : 0 < m := NeZero.pos m
  have hsplit_min :
      (∑ j ∈ Finset.range m, q ^ (min j (m - j))) =
        1 + ∑ j ∈ Finset.Ico 1 m, q ^ (min j (m - j)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm_pos]
    simp
  have hterm_le :
      ∀ j ∈ Finset.Ico 1 m, q ^ (min j (m - j)) ≤ q ^ j + q ^ (m - j) := by
    intro j _
    have hqj : 0 ≤ q ^ j := pow_nonneg hq0 j
    have hqmj : 0 ≤ q ^ (m - j) := pow_nonneg hq0 (m - j)
    rcases min_cases j (m - j) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rw [hmin] <;> linarith
  have hrefl_sum :
      (∑ j ∈ Finset.Ico 1 m, q ^ (m - j)) = ∑ j ∈ Finset.Ico 1 m, q ^ j := by
    refine Finset.sum_bij (fun (j : ℕ) _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; rfl
  have hIco_le :
      (∑ j ∈ Finset.Ico 1 m, q ^ (min j (m - j))) ≤ 2 * ∑ j ∈ Finset.Ico 1 m, q ^ j := by
    calc (∑ j ∈ Finset.Ico 1 m, q ^ (min j (m - j)))
        ≤ ∑ j ∈ Finset.Ico 1 m, (q ^ j + q ^ (m - j)) := Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.Ico 1 m, q ^ j) + ∑ j ∈ Finset.Ico 1 m, q ^ (m - j) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ j ∈ Finset.Ico 1 m, q ^ j := by rw [hrefl_sum]; ring
  have hgeom : (1 - q) * (∑ j ∈ Finset.range m, q ^ j) = 1 - q ^ m := by
    have h := mul_geom_sum q m; linarith
  have hsplit_q : (∑ j ∈ Finset.range m, q ^ j) = 1 + ∑ j ∈ Finset.Ico 1 m, q ^ j := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm_pos, pow_zero]
  have hIco_geom : (1 - q) * (∑ j ∈ Finset.Ico 1 m, q ^ j) = q - q ^ m := by
    rw [hsplit_q] at hgeom; linarith
  have hqm_nn : 0 ≤ q ^ m := pow_nonneg hq0 m
  rw [hsplit_min, le_div_iff₀ h1mq]
  nlinarith

private theorem sum_torusSpatialL1Dist_pow_le_m49
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q ^ (torusSpatialL1Dist z)) ≤
      ((1 + q) / (1 - q)) ^ 3 := by
  have hfactor :
      (∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q ^ (torusSpatialL1Dist z)) =
        (∑ u₁ : ZMod (M 1), q ^ (torusAxisDist u₁)) *
          ((∑ u₂ : ZMod (M 2), q ^ (torusAxisDist u₂)) *
            (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃))) := by
    rw [Fintype.sum_prod_type]
    have hpt1 : ∀ u₁ : ZMod (M 1),
        (∑ y : ZMod (M 2) × ZMod (M 3), q ^ (torusSpatialL1Dist (u₁, y))) =
          q ^ (torusAxisDist u₁) *
            ((∑ u₂ : ZMod (M 2), q ^ (torusAxisDist u₂)) *
              (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃))) := by
      intro u₁
      rw [Fintype.sum_prod_type]
      have hpt2 : ∀ u₂ : ZMod (M 2),
          (∑ u₃ : ZMod (M 3), q ^ (torusSpatialL1Dist (u₁, (u₂, u₃)))) =
            q ^ (torusAxisDist u₁) *
              (q ^ (torusAxisDist u₂) * (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃))) := by
        intro u₂
        have hpt3 : ∀ u₃ : ZMod (M 3),
            q ^ (torusSpatialL1Dist (u₁, (u₂, u₃))) =
              q ^ (torusAxisDist u₁) * (q ^ (torusAxisDist u₂) * q ^ (torusAxisDist u₃)) := by
          intro u₃
          unfold torusSpatialL1Dist
          rw [pow_add, pow_add]
          ring
        simp_rw [hpt3, ← Finset.mul_sum]
      simp_rw [hpt2, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hpt1, ← Finset.sum_mul]
  rw [hfactor]
  rcases sum_torusAxisDist_pow_le_m49 (m := M 1) hq0 hq1 with ⟨h1_nn, h1_le⟩
  rcases sum_torusAxisDist_pow_le_m49 (m := M 2) hq0 hq1 with ⟨h2_nn, h2_le⟩
  rcases sum_torusAxisDist_pow_le_m49 (m := M 3) hq0 hq1 with ⟨h3_nn, h3_le⟩
  let B : ℝ := (1 + q) / (1 - q)
  have hB_nn : 0 ≤ B := le_trans h1_nn h1_le
  have h23 :
      (∑ u₂ : ZMod (M 2), q ^ (torusAxisDist u₂)) *
          (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃)) ≤ B * B :=
    mul_le_mul h2_le h3_le h3_nn hB_nn
  have h123 :
      (∑ u₁ : ZMod (M 1), q ^ (torusAxisDist u₁)) *
          ((∑ u₂ : ZMod (M 2), q ^ (torusAxisDist u₂)) *
            (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃))) ≤ B * (B * B) :=
    mul_le_mul h1_le h23 (mul_nonneg h2_nn h3_nn) hB_nn
  calc (∑ u₁ : ZMod (M 1), q ^ (torusAxisDist u₁)) *
        ((∑ u₂ : ZMod (M 2), q ^ (torusAxisDist u₂)) *
          (∑ u₃ : ZMod (M 3), q ^ (torusAxisDist u₃)))
      ≤ B * (B * B) := h123
    _ = B ^ 3 := by ring

private theorem weightedExpectation_nonneg_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_pos : ∀ V, 0 < w V)
    {f : GaugeConfig N M → ℝ} (hf_nn : ∀ V, 0 ≤ f V) :
    0 ≤ weightedExpectation w f := by
  unfold weightedExpectation
  exact div_nonneg
    (integral_nonneg fun V => mul_nonneg (hf_nn V) (le_of_lt (hw_pos V)))
    (integral_nonneg fun V => le_of_lt (hw_pos V))

private theorem weightedCovariance_sq_le_mul_variance_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    {F G : GaugeConfig N M → ℝ} (hF_cont : Continuous F) (hG_cont : Continuous G) :
    (weightedCovariance w F G) ^ 2 ≤ weightedVariance w F * weightedVariance w G := by
  let dF : GaugeConfig N M → ℝ := fun V => F V - weightedExpectation w F
  let dG : GaugeConfig N M → ℝ := fun V => G V - weightedExpectation w G
  have hdF_cont : Continuous dF := continuous_sub_fn_m49 hF_cont continuous_const
  have hdG_cont : Continuous dG := continuous_sub_fn_m49 hG_cont continuous_const
  have hVF_nn : 0 ≤ weightedVariance w F :=
    weightedExpectation_nonneg_m49 hw_pos fun V => sq_nonneg (dF V)
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * weightedVariance w F +
            2 * t * weightedCovariance w F G +
            weightedVariance w G := by
    intro t
    have hnn : 0 ≤ weightedExpectation w (fun V => (t * dF V + dG V) ^ 2) :=
      weightedExpectation_nonneg_m49 hw_pos fun V => sq_nonneg _
    have hexp :
        (fun V => (t * dF V + dG V) ^ 2) =
          fun V => t ^ 2 * (dF V) ^ 2 + (2 * t) * (dF V * dG V) + (dG V) ^ 2 := by
      funext V; ring
    rw [hexp,
      weightedExpectation_add_m49 hw_cont
        (continuous_add_fn_m49
          (continuous_const_mul_fn_m49 (t ^ 2) (continuous_sq_fn_m49 hdF_cont))
          (continuous_const_mul_fn_m49 (2 * t) (continuous_mul_fn_m49 hdF_cont hdG_cont)))
        (continuous_sq_fn_m49 hdG_cont),
      weightedExpectation_add_m49 hw_cont
        (continuous_const_mul_fn_m49 (t ^ 2) (continuous_sq_fn_m49 hdF_cont))
        (continuous_const_mul_fn_m49 (2 * t) (continuous_mul_fn_m49 hdF_cont hdG_cont)),
      weightedExpectation_const_mul_m49 w (t ^ 2),
      weightedExpectation_const_mul_m49 w (2 * t)] at hnn
    simpa only [weightedVariance, weightedCovariance, dF, dG, mul_assoc] using hnn
  have heps : ∀ ε : ℝ, 0 < ε →
      (weightedCovariance w F G) ^ 2 ≤
        (weightedVariance w F + ε) * weightedVariance w G := by
    intro ε hε
    let D : ℝ := weightedVariance w F + ε
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    let t : ℝ := -weightedCovariance w F G / D
    have hq := hquad t
    have hadd : 0 ≤ t ^ 2 * D + 2 * t * weightedCovariance w F G + weightedVariance w G := by
      have ht2 : 0 ≤ t ^ 2 * ε := mul_nonneg (sq_nonneg t) (le_of_lt hε)
      dsimp only [D]; linarith
    have hmul := mul_le_mul_of_nonneg_left hadd (le_of_lt hD_pos)
    rw [mul_zero] at hmul
    have halg :
        D * (t ^ 2 * D + 2 * t * weightedCovariance w F G + weightedVariance w G) =
          D * weightedVariance w G - (weightedCovariance w F G) ^ 2 := by
      dsimp only [t]
      field_simp [hD_ne]
      ring
    rw [halg] at hmul
    dsimp only [D] at hmul
    linarith
  refine le_of_not_gt fun hlt => ?_
  let δ : ℝ := (weightedCovariance w F G) ^ 2 - weightedVariance w F * weightedVariance w G
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let denom : ℝ := weightedVariance w G + 1
  have hVG_nn : 0 ≤ weightedVariance w G :=
    weightedExpectation_nonneg_m49 hw_pos fun V => sq_nonneg (dG V)
  have hden_pos : 0 < denom := by dsimp only [denom]; linarith
  let ε : ℝ := (δ / 2) / denom
  have hε_pos : 0 < ε := div_pos (half_pos hδ_pos) hden_pos
  have hbd := heps ε hε_pos
  have hεVG : ε * weightedVariance w G ≤ δ / 2 := by
    have hle : weightedVariance w G ≤ denom := by dsimp only [denom]; linarith
    calc ε * weightedVariance w G
        ≤ ε * denom := mul_le_mul_of_nonneg_left hle (le_of_lt hε_pos)
      _ = δ / 2 := div_mul_cancel₀ (δ / 2) (ne_of_gt hden_pos)
  dsimp only [δ] at hεVG
  linarith

private theorem weightedCovariance_self_eq_weightedVariance_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (F : GaugeConfig N M → ℝ) :
    weightedCovariance w F F = weightedVariance w F := by
  unfold weightedCovariance weightedVariance
  simp_rw [← sq]

private theorem weightedCovariance_const_mul_left_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    (c : ℝ) {F G : GaugeConfig N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    weightedCovariance w (fun V => c * F V) G = c * weightedCovariance w F G := by
  rw [weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos
      (continuous_const_mul_fn_m49 c hF) hG,
    weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hF hG]
  have hpt : (fun V => (c * F V) * G V) = fun V => c * (F V * G V) := by
    funext V; ring
  rw [hpt, weightedExpectation_const_mul_m49 w c, weightedExpectation_const_mul_m49 w c]
  ring

private theorem weightedCovariance_const_mul_right_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    (c : ℝ) {F G : GaugeConfig N M → ℝ} (hF : Continuous F) (hG : Continuous G) :
    weightedCovariance w F (fun V => c * G V) = c * weightedCovariance w F G := by
  rw [weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hF
      (continuous_const_mul_fn_m49 c hG),
    weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hF hG]
  have hpt : (fun V => F V * (c * G V)) = fun V => c * (F V * G V) := by
    funext V; ring
  rw [hpt, weightedExpectation_const_mul_m49 w c, weightedExpectation_const_mul_m49 w c]
  ring

private theorem weightedCovariance_finset_sum_left_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    {ι : Type*} (s : Finset ι) (F : ι → GaugeConfig N M → ℝ)
    (hF : ∀ i ∈ s, Continuous (F i))
    {G : GaugeConfig N M → ℝ} (hG : Continuous G) :
    weightedCovariance w (fun V => ∑ i ∈ s, F i V) G =
      ∑ i ∈ s, weightedCovariance w (F i) G := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold weightedCovariance
      simp only [Finset.sum_empty]
      rw [weightedExpectation_const_m49 hw_cont hw_pos 0]
      simp only [sub_self, zero_mul]
      exact weightedExpectation_const_m49 hw_cont hw_pos 0
  | @insert a s ha ih =>
      have hFa : Continuous (F a) := hF a (Finset.mem_insert_self a s)
      have hFs : ∀ i ∈ s, Continuous (F i) :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have hsum_cont : Continuous (fun V => ∑ i ∈ s, F i V) :=
        continuous_finsetSum s hFs
      have hpt : (fun V => ∑ i ∈ insert a s, F i V) =
          fun V => F a V + ∑ i ∈ s, F i V := by
        funext V; exact Finset.sum_insert ha
      rw [hpt, Finset.sum_insert ha, ← ih hFs]
      rw [weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos
          (continuous_add_fn_m49 hFa hsum_cont) hG,
        weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hFa hG,
        weightedCovariance_eq_sub_mul_m49 hw_cont hw_pos hsum_cont hG]
      have hmul_pt : (fun V => (F a V + ∑ i ∈ s, F i V) * G V) =
          fun V => F a V * G V + (∑ i ∈ s, F i V) * G V := by
        funext V; ring
      rw [hmul_pt,
        weightedExpectation_add_m49 hw_cont
          (continuous_mul_fn_m49 hFa hG) (continuous_mul_fn_m49 hsum_cont hG),
        weightedExpectation_add_m49 hw_cont hFa hsum_cont]
      ring

private theorem weightedCovariance_finset_sum_right_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    {ι : Type*} (s : Finset ι)
    {F : GaugeConfig N M → ℝ} (hF : Continuous F)
    (G : ι → GaugeConfig N M → ℝ) (hG : ∀ i ∈ s, Continuous (G i)) :
    weightedCovariance w F (fun V => ∑ i ∈ s, G i V) =
      ∑ i ∈ s, weightedCovariance w F (G i) := by
  have hcomm : ∀ (A B : GaugeConfig N M → ℝ),
      weightedCovariance w A B = weightedCovariance w B A := by
    intro A B
    unfold weightedCovariance
    congr 1; funext V; ring
  rw [hcomm F (fun V => ∑ i ∈ s, G i V),
    weightedCovariance_finset_sum_left_m49 hw_cont hw_pos s G hG hF]
  exact Finset.sum_congr rfl fun i _ => hcomm (G i) F

private theorem zeroSliceOctahedral_embedZeroSlice_translate_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) (V : GaugeConfig N M) :
    zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite (x + z)) V =
      zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
        (configTranslate (embedZeroSliceSite x) V) := by
  unfold zeroSliceOctahedralScalarPlaquette
  apply congrArg (· / (12 * (N : ℝ)))
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg Complex.re
  apply congrArg Matrix.trace
  apply congrArg Subtype.val
  rw [plaquetteHolonomy_configTranslate]
  congr 1
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  have hupd_tr : ∀ (a s : Site4D M) (ν : Fin 4) (b : Bool),
      unshiftSiteIf (siteTranslate a s) ν b = siteTranslate a (unshiftSiteIf s ν b) := by
    intro a s ν b
    cases b
    · rfl
    · funext ρ
      unfold unshiftSiteIf siteTranslate
      by_cases hρ : ρ = ν
      · subst hρ; simp [Function.update_self]; ring
      · simp [Function.update_of_ne hρ]
  have hemb_add : embedZeroSliceSite (L := M) (x + z) =
      siteTranslate (embedZeroSliceSite x) (embedZeroSliceSite z) := by
    funext ρ; fin_cases ρ <;> simp [embedZeroSliceSite, siteTranslate, add_comm]
  have hzero_tr : ∀ s : Site4D M,
      Function.update (siteTranslate (embedZeroSliceSite (L := M) x) s) 0 0 =
        siteTranslate (embedZeroSliceSite x) (Function.update s 0 0) := by
    intro s; funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [Function.update_self, siteTranslate, embedZeroSliceSite]
    · simp [Function.update_of_ne hρ, siteTranslate]
  change unshiftSiteIf (unshiftSiteIf (Function.update (embedZeroSliceSite (x + z)) 0 0)
        c.1.1.1.succ c.2.1) c.1.1.2.succ c.2.2 =
    siteTranslate (embedZeroSliceSite x)
      (unshiftSiteIf (unshiftSiteIf (Function.update (embedZeroSliceSite z) 0 0)
        c.1.1.1.succ c.2.1) c.1.1.2.succ c.2.2)
  rw [hemb_add, hzero_tr, hupd_tr, hupd_tr]

private theorem timeShiftConfig_configTranslate_embedZeroSlice_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (r : ZMod (M 0)) (x : ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) (V : GaugeConfig N M) :
    timeShiftConfig r (configTranslate (embedZeroSliceSite x) V) =
      configTranslate (embedZeroSliceSite x) (timeShiftConfig r V) := by
  funext ⟨y, μ⟩
  rw [timeShiftConfig_apply, configTranslate_apply, configTranslate_apply, timeShiftConfig_apply]
  have hsite :
      siteTranslate (embedZeroSliceSite x) (timeShiftSite r y) =
        timeShiftSite r (siteTranslate (embedZeroSliceSite x) y) := by
    funext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [siteTranslate, timeShiftSite, embedZeroSliceSite]
    · simp [siteTranslate, timeShiftSite, hρ]
  rw [hsite]

private theorem sliceZeroMomentumOctahedralClover_zero_eq_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0)) V =
      (1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) *
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z) V := by
  unfold sliceZeroMomentumOctahedralClover sliceOctahedralScalarPlaquette
  rw [timeShiftConfig_zero]

private theorem coarseZeroMomentum_spatialCovariance_identities_m49
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ V, 0 < w V)
    (hw_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), w (configTranslate z V) = w V) :
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
    let P : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N M → ℝ :=
      fun z => zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
    let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
    (∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
      weightedExpectation w (P z) = weightedExpectation w (P 0) ∧
      weightedVariance w (P z) = weightedVariance w (P 0) ∧
      |weightedCovariance w (P 0) (P z)| ≤ weightedVariance w (P 0)) ∧
    weightedExpectation w O_zm = Real.sqrt V3_c * weightedExpectation w (P 0) ∧
    (∀ τ : ℕ,
      weightedConnectedCorrelator w O_zm τ =
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          weightedCovariance w (P 0)
            (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))) ∧
    weightedVariance w O_zm =
      ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), weightedCovariance w (P 0) (P z) ∧
    coarseTemporalSusceptibility w O_zm =
      ∑ τ ∈ Finset.range (M 0),
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          weightedCovariance w (P 0)
            (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∧
    (∀ {C_sp q_sp : ℝ}, 0 ≤ C_sp → 0 ≤ q_sp → q_sp < 1 →
      (∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
        weightedCovariance w (P 0) (P z) ≤
          C_sp * q_sp ^ (torusSpatialL1Dist z) * weightedVariance w (P 0)) →
      weightedVariance w O_zm ≤
        C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance w (P 0)) := by
  intro O_zm P V3_c
  have hP_cont : ∀ z, Continuous (P z) :=
    fun z => continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
  have hO_eq :
      O_zm = fun V =>
        (1 / Real.sqrt V3_c) * ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), P z V := by
    funext V; exact sliceZeroMomentumOctahedralClover_zero_eq_m49 V
  have hO_cont : Continuous O_zm := by
    rw [hO_eq]
    exact continuous_const_mul_fn_m49 _ (continuous_finsetSum Finset.univ fun z _ => hP_cont z)
  have hV3_pos_nat : 0 < M 1 * M 2 * M 3 :=
    Nat.mul_pos (Nat.mul_pos (NeZero.pos (M 1)) (NeZero.pos (M 2))) (NeZero.pos (M 3))
  have hV3_pos : 0 < V3_c := Nat.cast_pos.mpr hV3_pos_nat
  have hV3_ne : V3_c ≠ 0 := ne_of_gt hV3_pos
  have hsqrt_pos : 0 < Real.sqrt V3_c := Real.sqrt_pos.mpr hV3_pos
  have hsqrt_ne : Real.sqrt V3_c ≠ 0 := ne_of_gt hsqrt_pos
  have hcard_3d :
      (Fintype.card (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) : ℝ) = V3_c := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    dsimp only [V3_c]
    push_cast; ring
  have hP_tr0 : ∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
      P z = fun V => P 0 (configTranslate (embedZeroSliceSite z) V) := by
    intro z; funext V
    simpa [add_zero] using zeroSliceOctahedral_embedZeroSlice_translate_m49 z 0 V
  have hP_site : ∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
      weightedExpectation w (P z) = weightedExpectation w (P 0) ∧
      weightedVariance w (P z) = weightedVariance w (P 0) ∧
      |weightedCovariance w (P 0) (P z)| ≤ weightedVariance w (P 0) := by
    intro z
    have hE : weightedExpectation w (P z) = weightedExpectation w (P 0) := by
      rw [hP_tr0 z]
      exact weightedExpectation_configTranslate_m49 hw_cont hw_tr (embedZeroSliceSite z) (hP_cont 0)
    have hV : weightedVariance w (P z) = weightedVariance w (P 0) := by
      rw [← weightedCovariance_self_eq_weightedVariance_m49,
        ← weightedCovariance_self_eq_weightedVariance_m49]
      have h := weightedCovariance_configTranslate_m49 hw_cont hw_tr (embedZeroSliceSite z)
        (hP_cont 0) (hP_cont 0)
      rwa [← hP_tr0 z] at h
    have hCS := weightedCovariance_sq_le_mul_variance_m49 hw_cont hw_pos (hP_cont 0) (hP_cont z)
    rw [hV, ← sq] at hCS
    have hV0_nn : 0 ≤ weightedVariance w (P 0) :=
      weightedExpectation_nonneg_m49 hw_pos fun V => sq_nonneg _
    have habs : |weightedCovariance w (P 0) (P z)| ≤ weightedVariance w (P 0) := by
      have hsq_abs : |weightedCovariance w (P 0) (P z)| ^ 2 ≤ (weightedVariance w (P 0)) ^ 2 := by
        rwa [sq_abs]
      nlinarith [abs_nonneg (weightedCovariance w (P 0) (P z))]
    exact ⟨hE, hV, habs⟩
  have hE_zm : weightedExpectation w O_zm = Real.sqrt V3_c * weightedExpectation w (P 0) := by
    rw [hO_eq, weightedExpectation_const_mul_m49 w,
      weightedExpectation_finset_sum_m49 hw_cont Finset.univ P (fun z _ => hP_cont z)]
    simp_rw [fun z => (hP_site z).1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_3d]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (le_of_lt hV3_pos)]
  have hcorr_zm : ∀ τ : ℕ,
      weightedConnectedCorrelator w O_zm τ =
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          weightedCovariance w (P 0)
            (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
    intro τ
    let r : ZMod (M 0) := ((τ : ℕ) : ZMod (M 0))
    rw [weightedConnectedCorrelator_eq_weightedCovariance_m49 hw_cont hw_pos hw_tr hO_cont τ]
    change weightedCovariance w O_zm (fun V => O_zm (timeShiftConfig r V)) = _
    have hOr_eq :
        (fun V => O_zm (timeShiftConfig r V)) =
          fun V => (1 / Real.sqrt V3_c) *
            ∑ y : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), P y (timeShiftConfig r V) := by
      funext V; exact sliceZeroMomentumOctahedralClover_zero_eq_m49 (timeShiftConfig r V)
    have hPr_cont : ∀ y, Continuous (fun V => P y (timeShiftConfig r V)) :=
      fun y => (hP_cont y).comp (continuous_timeShiftConfig r)
    rw [hOr_eq, hO_eq,
      weightedCovariance_const_mul_left_m49 hw_cont hw_pos (1 / Real.sqrt V3_c)
        (continuous_finsetSum Finset.univ fun x _ => hP_cont x)
        (continuous_const_mul_fn_m49 (1 / Real.sqrt V3_c)
          (continuous_finsetSum Finset.univ fun y _ => hPr_cont y)),
      weightedCovariance_const_mul_right_m49 hw_cont hw_pos (1 / Real.sqrt V3_c)
        (continuous_finsetSum Finset.univ fun x _ => hP_cont x)
        (continuous_finsetSum Finset.univ fun y _ => hPr_cont y),
      weightedCovariance_finset_sum_left_m49 hw_cont hw_pos Finset.univ P (fun x _ => hP_cont x)
        (continuous_finsetSum Finset.univ fun y _ => hPr_cont y)]
    have hper_x : ∀ x : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
        weightedCovariance w (P x)
            (fun V => ∑ y : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), P y (timeShiftConfig r V)) =
          ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
            weightedCovariance w (P 0) (fun V => P z (timeShiftConfig r V)) := by
      intro x
      rw [weightedCovariance_finset_sum_right_m49 hw_cont hw_pos Finset.univ (hP_cont x)
        (fun y V => P y (timeShiftConfig r V)) (fun y _ => hPr_cont y)]
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Fintype.sum_congr _ _ fun z => ?_
      change weightedCovariance w (P x) (fun V => P (x + z) (timeShiftConfig r V)) =
        weightedCovariance w (P 0) (fun V => P z (timeShiftConfig r V))
      have hxz :
          (fun V => P (x + z) (timeShiftConfig r V)) =
            fun V => (fun W => P z (timeShiftConfig r W))
              (configTranslate (embedZeroSliceSite x) V) := by
        funext V
        dsimp only [P]
        rw [zeroSliceOctahedral_embedZeroSlice_translate_m49 x z (timeShiftConfig r V),
          timeShiftConfig_configTranslate_embedZeroSlice_m49 r x V]
      rw [hP_tr0 x, hxz]
      exact weightedCovariance_configTranslate_m49 hw_cont hw_tr (embedZeroSliceSite x)
        (hP_cont 0) (hPr_cont z)
    simp_rw [hper_x]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_3d]
    field_simp [hsqrt_ne]
    rw [Real.sq_sqrt (le_of_lt hV3_pos)]
  have hvar_zm :
      weightedVariance w O_zm =
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), weightedCovariance w (P 0) (P z) := by
    have h0 := hcorr_zm 0
    have hCc0 : weightedConnectedCorrelator w O_zm 0 = weightedVariance w O_zm := by
      rw [weightedConnectedCorrelator_eq_weightedCovariance_m49 hw_cont hw_pos hw_tr hO_cont 0]
      simp only [Nat.cast_zero, timeShiftConfig_zero]
      exact weightedCovariance_self_eq_weightedVariance_m49 w O_zm
    rw [hCc0] at h0
    simpa only [Nat.cast_zero, timeShiftConfig_zero] using h0
  have hchi_zm :
      coarseTemporalSusceptibility w O_zm =
        ∑ τ ∈ Finset.range (M 0),
          ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
            weightedCovariance w (P 0)
              (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) := by
    rw [(coarseTemporalSusceptibility_eq_sum_m49 hw_cont hw_pos hw_tr hO_cont).1]
    exact Finset.sum_congr rfl fun τ _ => hcorr_zm τ
  refine ⟨hP_site, hE_zm, hcorr_zm, hvar_zm, hchi_zm, ?_⟩
  intro C_sp q_sp hC_nn hq0 hq1 hclust
  have hV0_nn : 0 ≤ weightedVariance w (P 0) :=
    weightedExpectation_nonneg_m49 hw_pos fun V => sq_nonneg _
  rw [hvar_zm]
  calc (∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), weightedCovariance w (P 0) (P z))
      ≤ ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          (C_sp * q_sp ^ (torusSpatialL1Dist z) * weightedVariance w (P 0)) :=
        Finset.sum_le_sum fun z _ => hclust z
    _ = C_sp *
          (∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q_sp ^ (torusSpatialL1Dist z)) *
          weightedVariance w (P 0) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance w (P 0) := by
        refine mul_le_mul_of_nonneg_right ?_ hV0_nn
        exact mul_le_mul_of_nonneg_left
          (sum_torusSpatialL1Dist_pow_le_m49 hq0 hq1) hC_nn

private theorem coarseOctahedralSite_variance_upper_bound_m49
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    (y : Site4D M) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    weightedVariance wk (zeroSliceOctahedralScalarPlaquette y) ≤
      (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
  intro Lk wk
  have hβ_nn : 0 ≤ β := by
    have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
    have h2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hwc
    linarith
  have hm45 :=
    multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)
  have hm45_os := hm45.2.1 k (heven_M 0) (hMh2 0) hβ_nn
    (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette y)
    (zeroSliceOctahedralScalarPlaquette_gaugeTransform y)
    (continuous_zeroSliceOctahedralScalarPlaquette y)
  rw [hm45_os.1.2.1]
  let F_oct : GaugeConfig N Lk → ℝ := zeroSliceOctahedralScalarPlaquette y ∘ pureRGDecimate k
  let W_c : CloverIdx → GaugeConfig N Lk → ℝ := fun c =>
    planarRectWilsonLoopRe
      (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1)
      (zeroSliceCloverPlaquette y c).1.2.1
      (zeroSliceCloverPlaquette y c).1.2.2
      (2 ^ k) (2 ^ k)
  have hF_eq : F_oct = fun U => (1 / 12 : ℝ) * ∑ c : CloverIdx, W_c c U := by
    funext U
    change zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) = _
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
    exact (hm45.1 k).2.2.1 (zeroSliceCloverPlaquette y c) U
  have hF_cont : Continuous F_oct :=
    (continuous_zeroSliceOctahedralScalarPlaquette y).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.1
  -- `wilsonVariance N Lk β F_oct ≤ wilsonExpectation N Lk β (fun U => (F_oct U - 1) ^ 2)`:
  have hvar_le_sq1 :
      wilsonVariance N Lk β F_oct ≤ wilsonExpectation N Lk β (fun U => (F_oct U - 1) ^ 2) := by
    let μF : ℝ := wilsonExpectation N Lk β F_oct
    have hdecomp :
        (fun U : GaugeConfig N Lk => (F_oct U - 1) ^ 2) =
          fun U => (F_oct U - μF) ^ 2 + 2 * (μF - 1) * (F_oct U - μF) + (μF - 1) ^ 2 := by
      funext U; ring
    have hdF_cont : Continuous (fun U => F_oct U - μF) :=
      continuous_sub_fn_m49 hF_cont continuous_const
    have hexp_dF : wilsonExpectation N Lk β (fun U => F_oct U - μF) = 0 := by
      have hpt : (fun U => F_oct U - μF) = fun U => F_oct U + (-1 : ℝ) * (fun _ => μF) U := by
        funext U; ring
      rw [hpt,
        wilsonExpectation_add β hF_cont (continuous_const_mul_fn_m49 (-1) continuous_const),
        wilsonExpectation_const_mul β (-1), wilsonExpectation_const β μF]
      dsimp only [μF]; ring
    have hrhs :
        wilsonExpectation N Lk β (fun U => (F_oct U - 1) ^ 2) =
          wilsonVariance N Lk β F_oct + (μF - 1) ^ 2 := by
      rw [hdecomp,
        wilsonExpectation_add β
          (continuous_add_fn_m49 (continuous_sq_fn_m49 hdF_cont)
            (continuous_const_mul_fn_m49 (2 * (μF - 1)) hdF_cont))
          continuous_const,
        wilsonExpectation_add β (continuous_sq_fn_m49 hdF_cont)
          (continuous_const_mul_fn_m49 (2 * (μF - 1)) hdF_cont),
        wilsonExpectation_const_mul β (2 * (μF - 1)),
        wilsonExpectation_const β ((μF - 1) ^ 2), hexp_dF]
      unfold wilsonVariance
      dsimp only [μF]
      ring
    have hsq_nn : 0 ≤ (μF - 1) ^ 2 := sq_nonneg _
    linarith
  -- Pointwise Cauchy–Schwarz `(F_oct U - 1)^2 ≤ (1 / 12) * ∑ c, (W_c c U - 1)^2`:
  have hpt_cs : ∀ U : GaugeConfig N Lk,
      (F_oct U - 1) ^ 2 ≤ (1 / 12 : ℝ) * ∑ c : CloverIdx, (W_c c U - 1) ^ 2 := by
    intro U
    have hcard : (Fintype.card CloverIdx : ℝ) = 12 := by
      rw [card_cloverIdx]; norm_num
    have hsum1 : (∑ _c : CloverIdx, (1 : ℝ)) = 12 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
    have hdiff : F_oct U - 1 = (1 / 12 : ℝ) * ∑ c : CloverIdx, (W_c c U - 1) := by
      rw [hF_eq]
      dsimp only
      rw [Finset.sum_sub_distrib, hsum1]
      ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset CloverIdx)
      (fun c => W_c c U - 1) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow] at hcs
    rw [hsum1] at hcs
    rw [hdiff, mul_pow]
    linarith
  have hW_cont : ∀ c : CloverIdx, Continuous (fun U => (W_c c U - 1) ^ 2) := by
    intro c
    exact continuous_sq_fn_m49
      (continuous_sub_fn_m49 (continuous_planarRectWilsonLoopRe _ _ _ _ _) continuous_const)
  have hfin_sum_wilson :
      ∀ (s : Finset CloverIdx),
        wilsonExpectation N Lk β (fun U => ∑ c ∈ s, (W_c c U - 1) ^ 2) =
          ∑ c ∈ s, wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using wilsonExpectation_const (N := N) (L := Lk) β 0
    | @insert a s ha ih =>
        have hpt : (fun U => ∑ c ∈ insert a s, (W_c c U - 1) ^ 2) =
            fun U => (W_c a U - 1) ^ 2 + ∑ c ∈ s, (W_c c U - 1) ^ 2 := by
          funext U; exact Finset.sum_insert ha
        rw [hpt,
          wilsonExpectation_add β (hW_cont a)
            (continuous_finsetSum s fun c _ => hW_cont c),
          Finset.sum_insert ha, ih]
  have hmono :
      wilsonExpectation N Lk β (fun U => (F_oct U - 1) ^ 2) ≤
        (1 / 12 : ℝ) * ∑ c : CloverIdx,
          wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2) := by
    have hdiff_nn :
        0 ≤ wilsonExpectation N Lk β
          (fun U => (1 / 12 : ℝ) * (∑ c : CloverIdx, (W_c c U - 1) ^ 2) - (F_oct U - 1) ^ 2) := by
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U =>
          mul_nonneg (by linarith [hpt_cs U]) (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N Lk β))
    have hsub_eq :
        wilsonExpectation N Lk β
          (fun U => (1 / 12 : ℝ) * (∑ c : CloverIdx, (W_c c U - 1) ^ 2) - (F_oct U - 1) ^ 2) =
        (1 / 12 : ℝ) * (∑ c : CloverIdx,
          wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2)) -
          wilsonExpectation N Lk β (fun U => (F_oct U - 1) ^ 2) := by
      have hpt :
          (fun U => (1 / 12 : ℝ) * (∑ c : CloverIdx, (W_c c U - 1) ^ 2) - (F_oct U - 1) ^ 2) =
          fun U => (1 / 12 : ℝ) * (∑ c : CloverIdx, (W_c c U - 1) ^ 2) +
            (-1 : ℝ) * (F_oct U - 1) ^ 2 := by
        funext U; ring
      rw [hpt,
        wilsonExpectation_add β
          (continuous_const_mul_fn_m49 (1 / 12)
            (continuous_finsetSum Finset.univ fun c _ => hW_cont c))
          (continuous_const_mul_fn_m49 (-1)
            (continuous_sq_fn_m49 (continuous_sub_fn_m49 hF_cont continuous_const))),
        wilsonExpectation_const_mul β (1 / 12),
        wilsonExpectation_const_mul β (-1),
        hfin_sum_wilson Finset.univ]
      ring
    linarith
  have hper_c : ∀ c : CloverIdx,
      wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2) ≤
        (2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2 := by
    intro c
    exact ((planarRectWilsonLoopRe_fourEdge_casimirEigen_and_dsCovariance (N := N)).2.2.2
      hN k heven_M hMh2 hβ_thr hlogLs (zeroSliceCloverPlaquette y c).2
      (embedRGScaleSite k (zeroSliceCloverPlaquette y c).1.1)).2
  have hcard : (Fintype.card CloverIdx : ℝ) = 12 := by
    rw [card_cloverIdx]; norm_num
  have hsum_le :
      (∑ c : CloverIdx, wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2)) ≤
        12 * ((2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2) := by
    calc (∑ c : CloverIdx, wilsonExpectation N Lk β (fun U => (W_c c U - 1) ^ 2))
        ≤ ∑ _c : CloverIdx, ((2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2) :=
          Finset.sum_le_sum fun c _ => hper_c c
      _ = 12 * ((2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)) / β ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  linarith

/-- **Section 2 Public Theorem — Coarse Zero-Momentum `0⁺⁺` Glueball 3D Spatial & 4D Spacetime
Two-Point Susceptibility Identities, Universal 3D Periodic Torus Geometric-Sum Ceiling, and
4D-Volume-Uniform (`M`-Independent) `β`-Independent Multiplicative Contraction Under Equal-Time
Spatial Clustering**:
1. Universal (`m`- and `M`-independent) periodic 1D and 3D `L^1` torus geometric-sum inequalities
   `\sum_{u \in \mathbb{Z}/m\mathbb{Z}} q^{\operatorname{dist}_m(u, 0)} \le (1 + q)/(1 - q)` and
   `\sum_{z \in (\mathbb{Z}/M_1\mathbb{Z})\times(\mathbb{Z}/M_2\mathbb{Z})\times(\mathbb{Z}/M_3\mathbb{Z})} q^{\|z\|_{1,\mathrm{torus}}} \le ((1 + q)/(1 - q))^3`
   for all `0 ≤ q < 1`;
2. Exact all-scale (`∀ k : ℕ`), all-coupling (`∀ β : ℝ`), all-lag (`∀ τ : ℕ`) coarse 3D spatial and
   4D spacetime two-point covariance decompositions for
   `O_zm = sliceZeroMomentumOctahedralClover 0` in terms of the local `A_1^{++}` clover
   `P(z) = zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)`, plus the `M`-independent
   (`V3_c`-free) susceptibility ceiling
   `Var_{w_k}(O_zm) ≤ C_sp ((1 + q_sp)/(1 - q_sp))^3 Var_{w_k}(P 0)` under equal-time spatial
   clustering;
3. Unconditional `Ω_N(2^k / β²)` 4D-volume-uniform lower bounds on both the 3D spatial
   zero-momentum susceptibility `Var_{w_k}(O_zm)` and the 4D spacetime coarse susceptibility
   `coarseTemporalSusceptibility wk O_zm`, together with **4D-volume-uniform (`M`-independent) and
   `β`-independent multiplicative positive-time contraction** and positive unit-step logarithmic
   decay floor `-ln(C_c(1) / C_c(0)) ≥ Ω_{N, k, C_sp, q_sp}(1)` whenever equal-time spatial
   clustering holds. -/
theorem coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction
    {N : ℕ} :
    ((∀ {m : ℕ} [NeZero m] {q : ℝ}, 0 ≤ q → q < 1 →
        (∑ u : ZMod m, q ^ (torusAxisDist u)) ≤ (1 + q) / (1 - q)) ∧
      (∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {q : ℝ}, 0 ≤ q → q < 1 →
        (∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), q ^ (torusSpatialL1Dist z)) ≤
          ((1 + q) / (1 - q)) ^ 3)) ∧
    (∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ),
      let Lk := rgScaleLattice k M
      let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
      let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
      let P : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N M → ℝ :=
        fun z => zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
      let V3_c : ℝ := ((M 1 * M 2 * M 3 : ℕ) : ℝ)
      (∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
        weightedExpectation wk (P z) = weightedExpectation wk (P 0) ∧
        weightedVariance wk (P z) = weightedVariance wk (P 0) ∧
        |weightedCovariance wk (P 0) (P z)| ≤ weightedVariance wk (P 0)) ∧
      weightedExpectation wk O_zm = Real.sqrt V3_c * weightedExpectation wk (P 0) ∧
      (∀ τ : ℕ,
        weightedConnectedCorrelator wk O_zm τ =
          ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
            weightedCovariance wk (P 0)
              (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V))) ∧
      weightedVariance wk O_zm =
        ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), weightedCovariance wk (P 0) (P z) ∧
      coarseTemporalSusceptibility wk O_zm =
        ∑ τ ∈ Finset.range (M 0),
          ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
            weightedCovariance wk (P 0)
              (fun V => P z (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) ∧
      (∀ {C_sp q_sp : ℝ}, 0 ≤ C_sp → 0 ≤ q_sp → q_sp < 1 →
        (∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          weightedCovariance wk (P 0) (P z) ≤
            C_sp * q_sp ^ (torusSpatialL1Dist z) * weightedVariance wk (P 0)) →
        weightedVariance wk O_zm ≤
          C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wk (P 0))) ∧
    (2 ≤ N → ∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ α : Fin 4, M α = 2 * M_half α) →
      (∀ α : Fin 4, 2 ≤ M_half α) →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
        let Lk := rgScaleLattice k M
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
        let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
        let P : (ZMod (M 1) × ZMod (M 2) × ZMod (M 3)) → GaugeConfig N M → ℝ :=
          fun z => zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z)
        let C_c := weightedConnectedCorrelator wk O_zm
        let C_var_ub : ℝ := 2 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N)
        weightedVariance wk (P 0) ≤ C_var_ub / β ^ 2 ∧
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedVariance wk O_zm ∧
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseTemporalSusceptibility wk O_zm ∧
        (1 ≤ k →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedVariance wk O_zm ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            coarseTemporalSusceptibility wk O_zm) ∧
        (∀ τ : ℕ, 0 < C_c τ) ∧
        0 < coarseTemporalSusceptibility wk O_zm ∧
        (∀ {C_sp q_sp : ℝ}, 0 < C_sp → 0 ≤ q_sp → q_sp < 1 →
          (∀ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
            weightedCovariance wk (P 0) (P z) ≤
              C_sp * q_sp ^ (torusSpatialL1Dist z) * weightedVariance wk (P 0)) →
          let χ_sp : ℝ := C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * C_var_ub
          let δ_sp : ℝ := (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (5184 * (N : ℝ) ^ 2 * χ_sp)
          0 < χ_sp ∧
          weightedVariance wk O_zm ≤ χ_sp / β ^ 2 ∧
          0 < δ_sp ∧
          0 < 1 - δ_sp ∧
          (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → C_c τ ≤ (1 - δ_sp) * C_c 0) ∧
          C_c 1 / C_c 0 ≤ 1 - δ_sp ∧
          δ_sp ≤ -Real.log (C_c 1 / C_c 0) ∧
          (1 ≤ k →
            let δ_sp1 : ℝ := (((2 : ℝ) ^ k) * ((N : ℝ) ^ 2 - 1)) / (1296 * (N : ℝ) ^ 2 * χ_sp)
            0 < δ_sp1 ∧
            0 < 1 - δ_sp1 ∧
            (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → C_c τ ≤ (1 - δ_sp1) * C_c 0) ∧
            C_c 1 / C_c 0 ≤ 1 - δ_sp1 ∧
            δ_sp1 ≤ -Real.log (C_c 1 / C_c 0)))) := by
  refine ⟨⟨fun hq0 hq1 => (sum_torusAxisDist_pow_le_m49 hq0 hq1).2,
    fun hq0 hq1 => sum_torusSpatialL1Dist_pow_le_m49 hq0 hq1⟩, ?_, ?_⟩
  · intro k M _ β Lk wk
    have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
      continuous_boltzmannWeight β
    have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U := boltzmannWeight_pos β
    have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
        boltzmannWeight (N := N) (L := Lk) β (gaugeTransform Γ U) =
          boltzmannWeight (N := N) (L := Lk) β U := by
      intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hm := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g
    have hwk_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), wk (configTranslate z V) = wk V :=
      fun z => (iteratedPushWeight_and_condExpectation_configTranslate_m49 k β z).1
    exact coarseZeroMomentum_spatialCovariance_identities_m49 hm.1 hm.2.1 hwk_tr
  · intro hN k M M_half _ heven_M hMh2 β hβ_thr hlogLs Lk wk O_zm P C_c C_var_ub
    have hM2 : ∀ α : Fin 4, 2 ≤ M α := fun α => by have := heven_M α; have := hMh2 α; omega
    have hβ2 : (2 : ℝ) ≤ β := by
      have hwc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_thr
      exact le_trans (le_max_left _ _) hwc
    have hβ_pos : 0 < β := by linarith
    have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
    have hP0_ub : weightedVariance wk (P 0) ≤ C_var_ub / β ^ 2 :=
      coarseOctahedralSite_variance_upper_bound_m49 hN k heven_M hMh2 hβ_thr hlogLs
        (embedZeroSliceSite 0)
    have hm47 := (coarseZeroMomentumGlueball_2pow_susceptibility_and_collarCoercivity
      (N := N)).2.1 hN k heven_M hMh2 hβ_thr hlogLs
    dsimp only at hm47
    have hm47_pos := (coarseZeroMomentumGlueball_allScale_weakCoupling_allTime_positivity_and_hierarchy
      (N := N) hN).2.1 k (heven_M 0) (hMh2 0) hM2 hβ2
    dsimp only at hm47_pos
    have hO_zs : IsZeroSliceSpatialObservable O_zm := by
      intro U₁ U₂ heq
      dsimp only [O_zm]
      rw [sliceZeroMomentumOctahedralClover_zero_eq_m49,
        sliceZeroMomentumOctahedralClover_zero_eq_m49]
      apply congrArg ((1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * ·)
      refine Finset.sum_congr rfl fun z _ => ?_
      exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette
        (embedZeroSliceSite z) U₁ U₂ heq
    have hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M),
        O_zm (gaugeTransform γ V) = O_zm V := by
      intro γ V
      dsimp only [O_zm]
      rw [sliceZeroMomentumOctahedralClover_zero_eq_m49,
        sliceZeroMomentumOctahedralClover_zero_eq_m49]
      apply congrArg ((1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) * ·)
      refine Finset.sum_congr rfl fun z _ => ?_
      exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (embedZeroSliceSite z) γ V
    have hO_cont : Continuous O_zm := by
      have hO_eq : O_zm = fun V =>
          (1 / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ)) *
            ∑ z : ZMod (M 1) × ZMod (M 2) × ZMod (M 3), P z V := by
        funext V; exact sliceZeroMomentumOctahedralClover_zero_eq_m49 V
      rw [hO_eq]
      exact continuous_const_mul_fn_m49 _
        (continuous_finsetSum Finset.univ fun z _ =>
          continuous_zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite z))
    have hchi_bds := coarseSusceptibility_bounds_and_markov_decay_m49 k (heven_M 0) (hMh2 0)
      hβ_nn hO_zs hO_gauge hO_cont
    dsimp only at hchi_bds
    have hvar_le_chi : weightedVariance wk O_zm ≤ coarseTemporalSusceptibility wk O_zm :=
      hchi_bds.2.2.1
    have hvar_lb0 :
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          weightedVariance wk O_zm := hm47.2.2.2.2.1
    have hchi_lb0 :
        ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) ≤
          coarseTemporalSusceptibility wk O_zm := hvar_lb0.trans hvar_le_chi
    have hk1_bds :
        1 ≤ k →
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            weightedVariance wk O_zm ∧
          ((2 : ℝ) ^ k) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) ≤
            coarseTemporalSusceptibility wk O_zm := by
      intro hk1
      have h1 := (hm47.2.2.2.2.2.2.2 hk1).2.2.1
      exact ⟨h1, h1.trans hvar_le_chi⟩
    have hC_pos : ∀ τ : ℕ, 0 < C_c τ := hm47_pos.2.2.1
    have hchi_pos : 0 < coarseTemporalSusceptibility wk O_zm :=
      lt_of_lt_of_le hm47_pos.1 hvar_le_chi
    refine ⟨hP0_ub, hvar_lb0, hchi_lb0, hk1_bds, hC_pos, hchi_pos, ?_⟩
    intro C_sp q_sp hC_pos_sp hq0 hq1 hclust χ_sp δ_sp
    have hw0_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
      continuous_boltzmannWeight β
    have hw0_pos : ∀ U, 0 < boltzmannWeight (N := N) (L := Lk) β U := boltzmannWeight_pos β
    have hw0_g : ∀ (Γ : Site4D Lk → SUN N) U,
        boltzmannWeight (N := N) (L := Lk) β (gaugeTransform Γ U) =
          boltzmannWeight (N := N) (L := Lk) β U := by
      intro Γ U; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hm := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)).2.1 hw0_cont hw0_pos hw0_g
    have hwk_tr : ∀ (z : Site4D M) (V : GaugeConfig N M), wk (configTranslate z V) = wk V :=
      fun z => (iteratedPushWeight_and_condExpectation_configTranslate_m49 k β z).1
    have hsp_id := coarseZeroMomentum_spatialCovariance_identities_m49 hm.1 hm.2.1 hwk_tr
    have hvar_zm_sp :
        weightedVariance wk O_zm ≤
          C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wk (P 0) :=
      hsp_id.2.2.2.2.2 (le_of_lt hC_pos_sp) hq0 hq1 hclust
    have h1pq_pos : 0 < (1 + q_sp) / (1 - q_sp) :=
      div_pos (by linarith) (by linarith)
    have hCvar_pos : 0 < C_var_ub := by
      dsimp only [C_var_ub]; positivity
    have hχ_pos : 0 < χ_sp := by
      dsimp only [χ_sp]
      exact mul_pos (mul_pos hC_pos_sp (pow_pos h1pq_pos 3)) hCvar_pos
    have hvar_le_χ : weightedVariance wk O_zm ≤ χ_sp / β ^ 2 := by
      have h1 :
          C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * weightedVariance wk (P 0) ≤
            C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * (C_var_ub / β ^ 2) :=
        mul_le_mul_of_nonneg_left hP0_ub
          (le_of_lt (mul_pos hC_pos_sp (pow_pos h1pq_pos 3)))
      calc weightedVariance wk O_zm
          ≤ C_sp * ((1 + q_sp) / (1 - q_sp)) ^ 3 * (C_var_ub / β ^ 2) :=
            hvar_zm_sp.trans h1
        _ = χ_sp / β ^ 2 := by dsimp only [χ_sp]; ring
    have hβ2_var : β ^ 2 * weightedVariance wk O_zm ≤ χ_sp := by
      have hβ2_pos : 0 < β ^ 2 := sq_pos_of_pos hβ_pos
      have hm_le := mul_le_mul_of_nonneg_left hvar_le_χ (le_of_lt hβ2_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hβ2_pos)] at hm_le
    have hN2m1_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hδ_pos : 0 < δ_sp := by
      dsimp only [δ_sp]
      exact div_pos (mul_pos (pow_pos (by norm_num) k) hN2m1_pos)
        (by positivity)
    have hcontr0 : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → C_c τ ≤ (1 - δ_sp) * C_c 0 :=
      fun hτ1 hτM => hm47.2.2.2.2.2.2.1 hχ_pos hβ2_var hτ1 hτM
    have hM0_ge4 : 4 ≤ M 0 := by have := heven_M 0; have := hMh2 0; omega
    have h1_le_M0m1 : 1 ≤ M 0 - 1 := by omega
    have hC0_pos : 0 < C_c 0 := hC_pos 0
    have hC1_pos : 0 < C_c 1 := hC_pos 1
    have hC1_le : C_c 1 ≤ (1 - δ_sp) * C_c 0 := hcontr0 le_rfl h1_le_M0m1
    have hratio_pos : 0 < C_c 1 / C_c 0 := div_pos hC1_pos hC0_pos
    have hratio_le : C_c 1 / C_c 0 ≤ 1 - δ_sp := (div_le_iff₀ hC0_pos).mpr hC1_le
    have h1mδ_pos : 0 < 1 - δ_sp := lt_of_lt_of_le hratio_pos hratio_le
    have hlog_ge : δ_sp ≤ -Real.log (C_c 1 / C_c 0) := by
      have hexp_ge : C_c 1 / C_c 0 ≤ Real.exp (-δ_sp) := by
        have h1 := Real.add_one_le_exp (-δ_sp)
        linarith
      have hlog_le := Real.log_le_log hratio_pos hexp_ge
      rw [Real.log_exp] at hlog_le
      linarith
    refine ⟨hχ_pos, hvar_le_χ, hδ_pos, h1mδ_pos, fun hτ1 hτM => hcontr0 hτ1 hτM,
      hratio_le, hlog_ge, ?_⟩
    intro hk1 δ_sp1
    have hδ1_pos : 0 < δ_sp1 := by
      dsimp only [δ_sp1]
      exact div_pos (mul_pos (pow_pos (by norm_num) k) hN2m1_pos)
        (by positivity)
    have hcontr1 : ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 → C_c τ ≤ (1 - δ_sp1) * C_c 0 :=
      fun hτ1 hτM => (hm47.2.2.2.2.2.2.2 hk1).2.2.2 hχ_pos hβ2_var hτ1 hτM
    have hC1_le1 : C_c 1 ≤ (1 - δ_sp1) * C_c 0 := hcontr1 le_rfl h1_le_M0m1
    have hratio_le1 : C_c 1 / C_c 0 ≤ 1 - δ_sp1 := (div_le_iff₀ hC0_pos).mpr hC1_le1
    have h1mδ1_pos : 0 < 1 - δ_sp1 := lt_of_lt_of_le hratio_pos hratio_le1
    have hlog_ge1 : δ_sp1 ≤ -Real.log (C_c 1 / C_c 0) := by
      have hexp_ge : C_c 1 / C_c 0 ≤ Real.exp (-δ_sp1) := by
        have h1 := Real.add_one_le_exp (-δ_sp1)
        linarith
      have hlog_le := Real.log_le_log hratio_pos hexp_ge
      rw [Real.log_exp] at hlog_le
      linarith
    exact ⟨hδ1_pos, h1mδ1_pos, fun hτ1 hτM => hcontr1 hτ1 hτM, hratio_le1, hlog_ge1⟩

/-! ## Section 3: Unshifted-`δ_RG` Multi-Channel Hilbert-Space `OSQuotientSpace hΓ` +
Continuous-Time `H_cont` Physical-Scale RG Continuum Mass-Gap Bridge and Lossless `Ξ_exp`-Free
Mass-Tilted Coarse Susceptibility Master Corollary -/

private theorem rgScaleLattice_apply_m49 (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α := by
  induction k with
  | zero => change M α = 1 * M α; omega
  | succ k ih =>
      change 2 * rgScaleLattice k M α = 2 ^ (k + 1) * M α
      rw [ih]; ring

private theorem two_pow_sub_one_lt_two_pow_two_mul_m49
    (k M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    2 ^ (k - 1) + 0 < 2 ^ k * (2 * M₀) := by
  cases k with
  | zero => simp; omega
  | succ k =>
      simp only [Nat.add_sub_cancel, Nat.add_zero]
      have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2]; nlinarith

private theorem two_mul_two_pow_sub_one_m49 {k : ℕ} (hk : 1 ≤ k) :
    2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
  cases k with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem half_window_le_fine_half_m49 {k r M₀ : ℕ} (hk : 1 ≤ k) (hr : r + 1 ≤ M₀) :
    (r * 2 ^ k + 1) / 2 + max (2 ^ (k - 1)) (2 ^ (k - 1)) ≤ 2 ^ k * M₀ := by
  cases k with
  | zero => omega
  | succ k =>
      simp only [Nat.add_sub_cancel, max_self]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [h2]
      let A : ℕ := r * 2 ^ k
      have hmulA : r * (2 * 2 ^ k) = 2 * A := by dsimp only [A]; ring
      have hdiv : (r * (2 * 2 ^ k) + 1) / 2 = A := by rw [hmulA]; omega
      rw [hdiv]
      dsimp only [A]; nlinarith

private theorem wilsonVariance_timeShiftConfig_m49
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (a : ZMod (L 0))
    (F : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => F (timeShiftConfig a U)) = wilsonVariance N L β F := by
  unfold wilsonVariance
  rw [wilsonExpectation_timeShiftConfig β a F]
  exact wilsonExpectation_timeShiftConfig β a
    (fun U => (F U - wilsonExpectation N L β F) ^ 2)

private theorem chargeConjConfig_timeShiftConfig_m49
    {N : ℕ} {L : Fin 4 → ℕ} (a : ZMod (L 0)) (U : GaugeConfig N L) :
    chargeConjConfig (timeShiftConfig a U) = timeShiftConfig a (chargeConjConfig U) := by
  funext ⟨x, μ⟩
  simp [chargeConjConfig, timeShiftConfig_apply]

private theorem inv_sqrt_sq_mul_le_one_m49 {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ ^ 2 * x ≤ 1 := by
  by_cases h0 : x = 0
  · subst h0; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    rw [inv_pow, Real.sq_sqrt hx, inv_mul_cancel₀ (ne_of_gt hpos)]

private theorem inv_sqrt_sq_mul_eq_div_m49 {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (Real.sqrt x)⁻¹ ^ 2 * y = y / x := by
  rw [inv_pow, Real.sq_sqrt (le_of_lt hx), div_eq_inv_mul]

private theorem reindexSite_val_m49 {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) (α : Fin 4) :
    (reindexSite hL x α).val = (x α).val := by
  have : NeZero (L₁ α) := ⟨by rw [hL α]; exact NeZero.ne (L₂ α)⟩
  have hlt : (x α).val < L₂ α := by rw [← hL α]; exact (x α).val_lt
  unfold reindexSite
  exact ZMod.val_natCast_of_lt hlt

private theorem reindexSite_left_inv_m49 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) :
    reindexSite (fun α => (hL α).symm) (reindexSite hL x) = x := by
  ext α
  apply ZMod.val_injective (L₁ α)
  rw [reindexSite_val_m49, reindexSite_val_m49]

private theorem reindexSite_shiftSite_m49 {L₁ L₂ : Fin 4 → ℕ}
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

private theorem reindexSite_timeShiftSite_m49 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (τ : ℕ) (x : Site4D L₁) :
    reindexSite hL (timeShiftSite ((τ : ZMod (L₁ 0))) x) =
      timeShiftSite ((τ : ZMod (L₂ 0))) (reindexSite hL x) := by
  ext α
  by_cases hα : α = 0
  · subst hα
    apply ZMod.val_injective (L₂ 0)
    rw [reindexSite_val_m49]
    simp only [timeShiftSite, Function.update_self]
    have h1 : x 0 + (τ : ZMod (L₁ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₁ 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have h2 : reindexSite hL x 0 + (τ : ZMod (L₂ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₂ 0)) := by
      rw [Nat.cast_add, ← reindexSite_val_m49 hL x 0, ZMod.natCast_zmod_val]
    let m : ℕ := (x 0).val + τ
    rw [h1, h2]
    have hv1 : ((m : ZMod (L₁ 0))).val = m % L₁ 0 := ZMod.val_natCast (n := L₁ 0) m
    have hv2 : ((m : ZMod (L₂ 0))).val = m % L₂ 0 := ZMod.val_natCast (n := L₂ 0) m
    rw [hv1, hv2, hL 0]
  · simp [reindexSite, timeShiftSite, Function.update_of_ne hα]

private theorem continuous_reindexGaugeConfig_m49 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    Continuous (reindexGaugeConfig (N := N) hL) :=
  continuous_pi fun e => continuous_apply (reindexSite (fun α => (hL α).symm) e.1, e.2)

private def reindexLinkEquiv_m49 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Link4D L₁ ≃ Link4D L₂ where
  toFun e := (reindexSite hL e.1, e.2)
  invFun e := (reindexSite (fun α => (hL α).symm) e.1, e.2)
  left_inv e := Prod.ext (reindexSite_left_inv_m49 hL e.1) rfl
  right_inv e := Prod.ext (reindexSite_left_inv_m49 (fun α => (hL α).symm) e.1) rfl

private theorem measurePreserving_reindexGaugeConfig_m49 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    MeasurePreserving (reindexGaugeConfig (N := N) hL)
      (configHaar N L₁) (configHaar N L₂) := by
  have heq : (reindexGaugeConfig (N := N) hL : GaugeConfig N L₁ → GaugeConfig N L₂) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D L₂ => SUN N) (reindexLinkEquiv_m49 hL)) := by
    funext U ⟨x, μ⟩
    simp only [reindexGaugeConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      reindexLinkEquiv_m49, Equiv.coe_fn_symm_mk, eqRec_eq_cast, cast_eq]
  rw [heq]
  exact measurePreserving_piCongrLeft (fun _ : Link4D L₂ => sunHaar N) (reindexLinkEquiv_m49 hL)

private def reindexPlaquetteEquiv_m49 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Plaquette4D L₁ ≃ Plaquette4D L₂ where
  toFun p := ⟨(reindexSite hL p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(reindexSite (fun α => (hL α).symm) p.1.1, p.1.2), p.2⟩
  left_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m49 hL p.1.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m49 (fun α => (hL α).symm) p.1.1) rfl)

private theorem boltzmannWeight_reindexGaugeConfig_m49 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ) (U : GaugeConfig N L₁) :
    boltzmannWeight β (reindexGaugeConfig hL U) = boltzmannWeight β U := by
  unfold boltzmannWeight wilsonAction
  congr 1
  congr 1
  apply congrArg (β * ·)
  have hplaq : ∀ p : Plaquette4D L₂,
      plaquetteHolonomy (reindexGaugeConfig hL U) p =
        plaquetteHolonomy U ((reindexPlaquetteEquiv_m49 hL).symm p) := by
    intro p
    unfold plaquetteHolonomy reindexGaugeConfig reindexPlaquetteEquiv_m49
    dsimp only [Equiv.coe_fn_symm_mk]
    rw [reindexSite_shiftSite_m49 (fun α => (hL α).symm) p.1.1 p.1.2.1,
      reindexSite_shiftSite_m49 (fun α => (hL α).symm) p.1.1 p.1.2.2]
  simp_rw [hplaq]
  exact Fintype.sum_equiv (reindexPlaquetteEquiv_m49 hL).symm _ _ (fun _ => rfl)

private theorem wilsonExpectation_reindexGaugeConfig_m49 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ)
    {F : GaugeConfig N L₂ → ℝ} (hF : Continuous F) :
    wilsonExpectation N L₁ β (fun U => F (reindexGaugeConfig hL U)) =
      wilsonExpectation N L₂ β F := by
  have hcont := continuous_reindexGaugeConfig_m49 (N := N) hL
  have hmp := measurePreserving_reindexGaugeConfig_m49 (N := N) hL
  unfold wilsonExpectation partitionFunction
  have hnum :
      (∫ U : GaugeConfig N L₁, F (reindexGaugeConfig hL U) * boltzmannWeight β U ∂(configHaar N L₁)) =
        ∫ V : GaugeConfig N L₂, F V * boltzmannWeight β V ∂(configHaar N L₂) := by
    calc (∫ U : GaugeConfig N L₁, F (reindexGaugeConfig hL U) * boltzmannWeight β U ∂(configHaar N L₁))
        = ∫ U : GaugeConfig N L₁,
            (fun V => F V * boltzmannWeight β V) (reindexGaugeConfig hL U) ∂(configHaar N L₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only; rw [boltzmannWeight_reindexGaugeConfig_m49]
      _ = ∫ V : GaugeConfig N L₂, F V * boltzmannWeight β V ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m49 hcont hmp
            (continuous_mul_fn_m49 hF (continuous_boltzmannWeight β))
  have hden :
      (∫ U : GaugeConfig N L₁, boltzmannWeight β U ∂(configHaar N L₁)) =
        ∫ V : GaugeConfig N L₂, boltzmannWeight β V ∂(configHaar N L₂) := by
    calc (∫ U : GaugeConfig N L₁, boltzmannWeight β U ∂(configHaar N L₁))
        = ∫ U : GaugeConfig N L₁, boltzmannWeight β (reindexGaugeConfig hL U) ∂(configHaar N L₁) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          exact (boltzmannWeight_reindexGaugeConfig_m49 hL β U).symm
      _ = ∫ V : GaugeConfig N L₂, boltzmannWeight β V ∂(configHaar N L₂) :=
          integral_comp_measurePreserving_cont_m49 hcont hmp (continuous_boltzmannWeight β)
  rw [hnum, hden]

private theorem sliceConnectedCorrelator_reindexGaugeConfig_m49 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ)
    {F : GaugeConfig N L₂ → ℝ} (hF : Continuous F) (t : ℕ) :
    sliceConnectedCorrelator N L₁ β (fun U => F (reindexGaugeConfig hL U)) t =
      sliceConnectedCorrelator N L₂ β F t := by
  unfold sliceConnectedCorrelator
  rw [wilsonExpectation_reindexGaugeConfig_m49 hL β hF]
  let G₂ : GaugeConfig N L₂ → ℝ :=
    fun V => (F V - wilsonExpectation N L₂ β F) *
      (F (timeShiftConfig ((t : ZMod (L₂ 0))) V) - wilsonExpectation N L₂ β F)
  have hG₂_cont : Continuous G₂ :=
    continuous_mul_fn_m49 (continuous_sub_fn_m49 hF continuous_const)
      (continuous_sub_fn_m49 (hF.comp (continuous_timeShiftConfig _)) continuous_const)
  have hts : ∀ U : GaugeConfig N L₁,
      timeShiftConfig ((t : ZMod (L₂ 0))) (reindexGaugeConfig hL U) =
        reindexGaugeConfig hL (timeShiftConfig ((t : ZMod (L₁ 0))) U) := by
    intro U; funext ⟨x, μ⟩
    simp only [timeShiftConfig_apply, reindexGaugeConfig]
    rw [reindexSite_timeShiftSite_m49 (fun α => (hL α).symm) t x]
  have hfn :
      (fun U : GaugeConfig N L₁ =>
        (F (reindexGaugeConfig hL U) - wilsonExpectation N L₂ β F) *
          (F (reindexGaugeConfig hL (timeShiftConfig ((t : ZMod (L₁ 0))) U)) -
            wilsonExpectation N L₂ β F)) =
      fun U => G₂ (reindexGaugeConfig hL U) := by
    funext U; dsimp only [G₂]; rw [hts U]
  rw [hfn, wilsonExpectation_reindexGaugeConfig_m49 hL β hG₂_cont]

private theorem extract_dyadicRG_osQuotient_and_Hcont_m49
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG q₀ c_RG : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG)
    (hq₀_pos : 0 < q₀) (hq₀_lt1 : q₀ < 1)
    (hc_pos : 0 < c_RG) (hc_lt1 : c_RG < 1)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → SUN N) V,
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
              Ls_seq n : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq n))
        atTop atTop)
    (hcoarse_surv :
      ∀ᶠ n in atTop,
        let k := dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k Mc) (βseq n))
        let O_oct := zeroSliceOctahedralScalarPlaquette (0 : Site4D Mc)
        c_RG * weightedVariance wk O_oct ≤ weightedConnectedCorrelator wk O_oct 1)
    (hcoarse_mid₀ :
      ∀ᶠ n in atTop,
        let k := dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (βseq n))
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k Mc) (βseq n))
        let O_oct := zeroSliceOctahedralScalarPlaquette (0 : Site4D Mc)
        weightedConnectedCorrelator wk O_oct (M0_seq n) ≤
          q₀ ^ (M0_seq n) * weightedVariance wk O_oct) :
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
    (Fintype.card OctahedralGroup48 = 48 ∧
      Fintype.card OctahedralChargeGroup96 = 96 ∧
      ∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
        F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
    (Tendsto kseq atTop atTop ∧
      Tendsto M0_seq atTop atTop ∧
      Tendsto Ls_seq atTop atTop ∧
      ∀ᶠ n in atTop,
        0 < weightedVariance (wk_seq n) (O_oct n) ∧
        0 < weightedConnectedCorrelator (wk_seq n) (O_oct n) 1) ∧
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
      (∀ o : Option ι,
        IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
          IsContinuumOSCorrelator (Γ o o) ∧
          Antitone (Γ o o) ∧
          0 ≤ Γ o o 0 ∧
          Γ o o 0 ≤ 1) ∧
      (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
      Γ none none 0 = 1 ∧
      c_RG ≤ Γ none none 1 ∧
      Continuous H_cont ∧
      (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        0 ≤ H_cont s - H_cont t ∧
          H_cont s - H_cont t ≤ ((-Real.log c_RG) / δ_RG) * (t - s)) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
            (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
      (∀ Δt : ℝ, 0 < Δt →
        IsStieltjesHankelPositiveCorrelator (fun r : ℕ => H_cont ((r : ℝ) * Δt))) ∧
      (∀ t : ℝ, 0 ≤ t →
        0 < H_cont t ∧
          Real.exp (-((-Real.log c_RG) / δ_RG) * t) ≤ H_cont t ∧
          H_cont t ≤ Real.exp (-((-Real.log q₀) / δ_RG) * t)) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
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
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) := by
  intro aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys O_ext F_ext Z_ext
  have hN1 : 1 ≤ N := by omega
  have hm48_main := (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).2.1
    hN hΛ hd_RG hq₀_pos hq₀_lt1 hc_pos hc_lt1 βseq hβ_top M0_seq Ls_seq
    hphys_time hphys_space hcoarse_surv hcoarse_mid₀
  dsimp only at hm48_main
  rcases hm48_main with
    ⟨hcard48, hcard96, hFphys_inv, _hFphys_super, hFphys_pos_ev,
      φ₁, δ_RG, H_cont, hφ₁_mono, hδ_lo, hδ_hi, hmesh_φ₁,
      hH_cont, hH_nonpos, hH_lip, hH_unif, hH_ratio, hH_stieltjes, hH_bds, _hmgap₀⟩
  have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
  -- Divergence of `kseq`, `M0_seq`, `Ls_seq`:
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
      fun _ ⟨hp, hle⟩ =>
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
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
  -- Reindexing identity between `F_phys n` on `Lseq n` and `O_oct n ∘ pureRGDecimate (kseq n)` on `Lk_seq n`:
  let hsp : ∀ n α, Lseq n α = Lk_seq n α := fun n =>
    spIsoTorus_eq_rgScaleLattice (kseq n) (2 * M0_seq n) (Ls_seq n)
  have hOext_zs : ∀ n o, IsZeroSliceSpatialObservable (O_ext n o) := by
    intro n o; cases o with
    | none => exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_zs n α
  have hOext_gauge : ∀ n o (γ : Site4D (Mseq_c n) → SUN N) V,
      O_ext n o (gaugeTransform γ V) = O_ext n o V := by
    intro n o; cases o with
    | none => exact zeroSliceOctahedralScalarPlaquette_gaugeTransform _
    | some α => exact hOch_gauge n α
  have hOext_cont : ∀ n o, Continuous (O_ext n o) := by
    intro n o; cases o with
    | none => exact continuous_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_cont n α
  let F0_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
    fun n o => O_ext n o ∘ pureRGDecimate (kseq n)
  have hF0_zs : ∀ n o, IsZeroSliceSpatialObservable (F0_ext n o) := fun n o =>
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := Mseq_c n)).1 (kseq n)).1 (hOext_zs n o)
  have hF0_cont : ∀ n o, Continuous (F0_ext n o) := fun n o =>
    (hOext_cont n o).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.1
  have hF0_gauge : ∀ n o Γ U, F0_ext n o (gaugeTransform Γ U) = F0_ext n o U := by
    intro n o Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F0_ext, Function.comp_apply]
    rw [hγ, hOext_gauge n o]
  have hcorr_reidx : ∀ n t,
      sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) t =
        sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F0_ext n none) t := fun n t =>
    sliceConnectedCorrelator_reindexGaugeConfig_m49 (hsp n) (βseq n) (hF0_cont n none) t
  -- Eventual strict positivity of `Var_{w_{k_n}}(O_oct n)` and `C^{w_{k_n}}_{O_oct n}(1)`:
  have hOoct_pos_ev : ∀ᶠ n in atTop,
      0 < weightedVariance (wk_seq n) (O_oct n) ∧
      0 < weightedConnectedCorrelator (wk_seq n) (O_oct n) 1 := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_ge_atTop 0, hFphys_pos_ev]
      with n hM02 hβ0 hpos
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n none) (hOext_gauge n none) (hOext_cont n none)
    have hvar_eq : weightedVariance (wk_seq n) (O_oct n) =
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) 0 := by
      rw [hcorr_reidx n 0]
      have h0 : sliceConnectedCorrelator N (Lk_seq n) (βseq n) (F0_ext n none) 0 =
          wilsonVariance N (Lk_seq n) (βseq n) (F0_ext n none) := by
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      exact hm45_os.1.2.1.trans h0.symm
    have hC1_eq : weightedConnectedCorrelator (wk_seq n) (O_oct n) 1 =
        sliceConnectedCorrelator N (Lseq n) (βseq n) (F_phys n) (2 ^ (kseq n)) := by
      rw [hcorr_reidx n (2 ^ (kseq n))]
      exact (hm45_os.1.2.2 1).trans (by rw [Nat.mul_one])
    rw [hvar_eq, hC1_eq]
    exact ⟨hpos 0, hpos (2 ^ (kseq n))⟩
  -- `IsMultiTimePosWindowObservable` for `F_ext` across ALL `n : ℕ` and `o : Option ι`:
  let rseq_all : ℕ → Option ι → ℕ := fun n _ => 2 ^ (kseq n - 1)
  have hFext_win : ∀ (n : ℕ) (o : Option ι),
      IsMultiTimePosWindowObservable (rseq_all n o) (F_ext n o) := by
    intro n o
    have h0 : IsMultiTimePosWindowObservable 0 (F0_ext n o) :=
      isMultiTimePosWindowObservable_of_zeroSlice (hF0_zs n o) (hF0_cont n o) (hF0_gauge n o)
    have hLk0 : Lk_seq n 0 = 2 ^ (kseq n) * (2 * M0_seq n) :=
      rgScaleLattice_apply_m49 (kseq n) (Mseq_c n) 0
    have hM0_ge1 : 1 ≤ M0_seq n := NeZero.pos (M0_seq n)
    have haL : 2 ^ (kseq n - 1) + 0 < Lk_seq n 0 := by
      rw [hLk0]; exact two_pow_sub_one_lt_two_pow_two_mul_m49 (kseq n) (M0_seq n) hM0_ge1
    have hts := h0.timeShift (2 ^ (kseq n - 1)) haL
    rw [Nat.add_zero] at hts
    exact hts
  -- Key evaluation of `osCorrelator` and `wilsonVariance` of `F_ext n o` when `1 ≤ kseq n`, `2 ≤ M0_seq n`, `0 ≤ βseq n`:
  have hFext_eval : ∀ {n : ℕ}, 1 ≤ kseq n → 2 ≤ M0_seq n → 0 ≤ βseq n →
      ∀ (o : Option ι),
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) ∧
        ∀ (r : ℕ),
          osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) =
            weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1) := by
    intro n hk1 hM02 hβ0 o
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
    have hvar :
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) := by
      change wilsonVariance N (Lk_seq n) (βseq n)
        (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U)) = _
      rw [wilsonVariance_timeShiftConfig_m49, ← hm45_os.1.2.1]
    refine ⟨hvar, fun r => ?_⟩
    have heven_fine : Lk_seq n 0 = 2 * (2 ^ (kseq n) * M0_seq n) := by
      dsimp only [Lk_seq]
      rw [rgScaleLattice_apply_m49 (kseq n) (Mseq_c n) 0]
      change 2 ^ (kseq n) * (2 * M0_seq n) = 2 * (2 ^ (kseq n) * M0_seq n)
      ring
    unfold osCorrelator
    change osCrossCorrelator N (Lk_seq n) (βseq n)
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (r * 2 ^ (kseq n)) = _
    rw [osCrossCorrelator_timeShift]
    change osCorrelator N (Lk_seq n) (βseq n) (F0_ext n o)
      (2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n)) = _
    have hlag : 2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n) =
        2 ^ (kseq n) * (r + 1) := by
      rw [two_mul_two_pow_sub_one_m49 hk1]; ring
    rw [hlag,
      osCorrelator_eq_sliceConnectedCorrelator heven_fine (βseq n) (hF0_zs n o) (hF0_cont n o),
      ← hm45_os.1.2.2 (r + 1)]
  -- Apply `exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound` along subsequence `φ₁`:
  let L_φ₁ : ℕ → Fin 4 → ℕ := fun j => Lk_seq (φ₁ j)
  let Mfine_φ₁ : ℕ → ℕ := fun j => 2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j)
  have heven_φ₁ : ∀ j, L_φ₁ j 0 = 2 * Mfine_φ₁ j := by
    intro j
    dsimp only [L_φ₁, Lk_seq, Mfine_φ₁]
    rw [rgScaleLattice_apply_m49 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
    change 2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) = 2 * (2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j))
    ring
  have hβ_φ₁ : Tendsto (fun j => βseq (φ₁ j)) atTop atTop :=
    hβ_top.comp hφ₁_mono.tendsto_atTop
  have hphys_vol_φ₁ : ∀ μ : Fin 4,
      Tendsto (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) atTop atTop := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have h0 : (fun j => (L_φ₁ j 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m49 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
      rw [h0]; exact hphys_time.comp hφ₁_mono.tendsto_atTop
    · have hMc : ∀ j, Mseq_c (φ₁ j) μ = Ls_seq (φ₁ j) := by
        intro j; dsimp only [Mseq_c]; fin_cases μ <;> first | contradiction | rfl
      have hs : (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * Ls_seq (φ₁ j) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m49 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) μ, hMc j]
      rw [hs]; exact hphys_space.comp hφ₁_mono.tendsto_atTop
  have hR_phys_φ₁ :
      ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (rseq_all (φ₁ j) o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j)) ≤ R_phys := by
    refine ⟨d_RG, le_of_lt hd_RG, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually (ha_pos_ev.and hwin_ev))]
      with j ⟨ha_pos, _, hle_d⟩ o
    dsimp only [rseq_all]
    have hpow_le :
        ((2 ^ (kseq (φ₁ j) - 1) : ℕ) : ℝ) ≤ ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le (kseq (φ₁ j)) 1)
    exact (mul_le_mul_of_nonneg_right hpow_le (le_of_lt ha_pos)).trans hle_d
  have hZ_bds_ev : ∀ᶠ n in atTop,
      ∀ o : Option ι,
        0 ≤ (Z_ext n o) ^ 2 * osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) 0 ∧
        (Z_ext n o) ^ 2 * osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) 0 ≤ 1 ∧
        (Z_ext n o) ^ 2 * wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) ≤ 1 / c_RG := by
    filter_upwards [hk_top.eventually_ge_atTop 1, hM0_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 0, hOoct_pos_ev, hcoarse_surv]
      with n hk1 hM02 hβ0 ⟨hvar_oct_pos, hC1_oct_pos⟩ hsurv o
    rcases hFext_eval hk1 hM02 hβ0 o with ⟨hvar_eq, hos_eq⟩
    have hos0 : osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) 0 =
        weightedConnectedCorrelator (wk_seq n) (O_ext n o) 1 := by
      simpa using hos_eq 0
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
    have hC1_nn : 0 ≤ weightedConnectedCorrelator (wk_seq n) (O_ext n o) 1 := hm45_os.2.1 1
    have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_ext n o) 0 =
        weightedVariance (wk_seq n) (O_ext n o) := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hC1_le_var : weightedConnectedCorrelator (wk_seq n) (O_ext n o) 1 ≤
        weightedVariance (wk_seq n) (O_ext n o) := by
      rw [← hCc0]; exact hm45_os.2.2.2.2.1 (by decide : 0 ≤ 1) (by omega : 1 ≤ M0_seq n)
    have h1_le_inv_c : (1 : ℝ) ≤ 1 / c_RG :=
      (le_div_iff₀ hc_pos).mpr (by linarith)
    refine ⟨by rw [hos0]; exact mul_nonneg (sq_nonneg _) hC1_nn, ?_, ?_⟩
    · rw [hos0]
      cases o with
      | none =>
          dsimp only [Z_ext, Option.elim, O_ext]
          rw [inv_sqrt_sq_mul_eq_div_m49 hC1_oct_pos, div_self (ne_of_gt hC1_oct_pos)]
      | some α =>
          dsimp only [Z_ext, Option.elim, O_ext] at hC1_le_var hC1_nn ⊢
          have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (O_ch n α) := hC1_nn.trans hC1_le_var
          exact (mul_le_mul_of_nonneg_left hC1_le_var (sq_nonneg _)).trans
            (inv_sqrt_sq_mul_le_one_m49 hvar_nn)
    · rw [hvar_eq]
      cases o with
      | none =>
          dsimp only [Z_ext, Option.elim, O_ext]
          rw [inv_sqrt_sq_mul_eq_div_m49 hC1_oct_pos, div_le_div_iff₀ hC1_oct_pos hc_pos]
          linarith
      | some α =>
          dsimp only [Z_ext, Option.elim, O_ext] at hC1_le_var hC1_nn ⊢
          have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (O_ch n α) := hC1_nn.trans hC1_le_var
          exact (inv_sqrt_sq_mul_le_one_m49 hvar_nn).trans h1_le_inv_c
  have hos_bd_φ₁ :
      ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (Z_ext (φ₁ j) o) ^ 2 *
            osCorrelator N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o) 0 ≤ B_os := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually hZ_bds_ev)] with j hj o
    exact (hj o).2.1
  have huv_os_φ₁ : ∀ o : Option ι,
      Tendsto
        (fun j =>
          (((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) *
            Real.log
              (max 1
                ((Z_ext (φ₁ j) o) ^ 2 *
                  wilsonVariance N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o)))) /
            (Mfine_φ₁ j : ℝ))
        atTop (nhds 0) := by
    intro o
    have hM0_φ₁ : Tendsto (fun j => (M0_seq (φ₁ j) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hM0_top.comp hφ₁_mono.tendsto_atTop)
    have hupper_tendsto :
        Tendsto (fun j => Real.log (1 / c_RG) / (M0_seq (φ₁ j) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hM0_φ₁
    have h1_le_inv_c : (1 : ℝ) ≤ 1 / c_RG :=
      (le_div_iff₀ hc_pos).mpr (by linarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
    · refine Filter.Eventually.of_forall fun j => div_nonneg ?_ (Nat.cast_nonneg _)
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
    · filter_upwards [(hφ₁_mono.tendsto_atTop.eventually hZ_bds_ev)] with j hj
      have hpow_ne : ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) ≠ 0 := by positivity
      have hMf_cast : (Mfine_φ₁ j : ℝ) =
          ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) * (M0_seq (φ₁ j) : ℝ) := by
        dsimp only [Mfine_φ₁]; push_cast; ring
      rw [hMf_cast, mul_div_mul_left _ _ hpow_ne]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_
      exact max_le h1_le_inv_c (hj o).2.2
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN1 hΛ hδ_pos L_φ₁ Mfine_φ₁ heven_φ₁ (fun j => βseq (φ₁ j)) hβ_φ₁ hphys_vol_φ₁
    (fun j => 2 ^ (kseq (φ₁ j))) hmesh_φ₁
    (fun j o => rseq_all (φ₁ j) o) hR_phys_φ₁
    (fun j o => F_ext (φ₁ j) o) (fun j o => hFext_win (φ₁ j) o)
    (fun j o => Z_ext (φ₁ j) o) hos_bd_φ₁ huv_os_φ₁ with
    ⟨ψ, Γ, hΓ, hbd, hψ_mono, hΓ_conv, hΓ_diag, hnorm_pos, hT0, hTcomp, hTsa, hTch, _hTcs⟩
  let φ : ℕ → ℕ := fun j => φ₁ (ψ j)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  -- Exact identity `Γ none none r = H_cont ((r : ℝ) * δ_RG)` across ALL `r : ℕ`:
  have hΓ_H : ∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG) := by
    intro r
    have h1 := hΓ_conv none none r
    have h2 := (hH_ratio r).comp hψ_mono.tendsto_atTop
    have hev_eq :
        (fun j =>
          (Z_ext (φ j) none * Z_ext (φ j) none) *
            osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
              (F_ext (φ j) none) (F_ext (φ j) none) (r * 2 ^ (kseq (φ j))))
        =ᶠ[atTop]
        (fun j =>
          sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
              ((r + 1) * 2 ^ (kseq (φ j))) /
            sliceConnectedCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
              (2 ^ (kseq (φ j)))) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
        (hφ_mono.tendsto_atTop.eventually hOoct_pos_ev)]
        with j hk1 hM02 hβ0 ⟨_, hC1_pos⟩
      have hev := (hFext_eval hk1 hM02 hβ0 none).2 r
      unfold osCorrelator at hev
      change (Z_ext (φ j) none * Z_ext (φ j) none) *
        osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
          (F_ext (φ j) none) (F_ext (φ j) none) (r * 2 ^ (kseq (φ j))) = _
      rw [hev, ← sq]
      dsimp only [Z_ext, Option.elim, O_ext]
      rw [inv_sqrt_sq_mul_eq_div_m49 hC1_pos]
      have hm45_os :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
          (hOext_zs (φ j) none) (hOext_gauge (φ j) none) (hOext_cont (φ j) none)
      have hnum_eq :
          weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1) =
            sliceConnectedCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F0_ext (φ j) none)
              ((r + 1) * 2 ^ (kseq (φ j))) :=
        (hm45_os.1.2.2 (r + 1)).trans
          (congrArg (sliceConnectedCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F0_ext (φ j) none))
            (Nat.mul_comm (2 ^ (kseq (φ j))) (r + 1)))
      have hden_eq :
          weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 =
            sliceConnectedCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F0_ext (φ j) none)
              (2 ^ (kseq (φ j))) :=
        (hm45_os.1.2.2 1).trans (by rw [Nat.mul_one])
      rw [hcorr_reidx (φ j) ((r + 1) * 2 ^ (kseq (φ j))),
        hcorr_reidx (φ j) (2 ^ (kseq (φ j))), hnum_eq, hden_eq]
    exact tendsto_nhds_unique (h1.congr' hev_eq) h2
  have hΓ0_eq1 : Γ none none 0 = 1 := by
    rw [hΓ_H 0, Nat.cast_zero, zero_mul, hH_nonpos 0 le_rfl]
  have hc_le_Γ1 : c_RG ≤ Γ none none 1 := by
    rw [hΓ_H 1, Nat.cast_one, one_mul]
    have hlo := (hH_bds δ_RG (le_of_lt hδ_pos)).2.1
    have hexp_eq : Real.exp (-((-Real.log c_RG) / δ_RG) * δ_RG) = c_RG := by
      have hmul : -((-Real.log c_RG) / δ_RG) * δ_RG = Real.log c_RG := by
        field_simp [ne_of_gt hδ_pos]
      rw [hmul, Real.exp_log hc_pos]
    rwa [hexp_eq] at hlo
  have hΓ_diag_01 : ∀ o : Option ι,
      IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
        IsContinuumOSCorrelator (Γ o o) ∧
        Antitone (Γ o o) ∧
        0 ≤ Γ o o 0 ∧
        Γ o o 0 ≤ 1 := by
    intro o
    refine ⟨(hΓ_diag o).1, (hΓ_diag o).2.1, (hΓ_diag o).2.2, ?_, ?_⟩
    · have hconv0 :
          Tendsto
            (fun j =>
              (Z_ext (φ j) o) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0)
            atTop (nhds (Γ o o 0)) := by
        simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv o o 0
      exact ge_of_tendsto hconv0
        (((hφ_mono.tendsto_atTop.eventually hZ_bds_ev)).mono fun j hj => (hj o).1)
    · have hconv0 :
          Tendsto
            (fun j =>
              (Z_ext (φ j) o) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0)
            atTop (nhds (Γ o o 0)) := by
        simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv o o 0
      exact le_of_tendsto hconv0
        (((hφ_mono.tendsto_atTop.eventually hZ_bds_ev)).mono fun j hj => (hj o).2.1)
  -- `C = +1` vs. `C = -1` Hilbert-space superselection orthogonality:
  have hsuper_orth :
      ∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0 := by
    intro α hodd_ev r
    have hzero_ev :
        (fun j =>
          (Z_ext (φ j) none * Z_ext (φ j) (some α)) *
            osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
              (F_ext (φ j) none) (F_ext (φ j) (some α)) (r * 2 ^ (kseq (φ j))))
        =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually hodd_ev)] with j hodd
      have hpure_cc := (multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).1 (kseq (φ j)) (M := Mseq_c (φ j))
      have heven_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) none (chargeConjConfig U) = F_ext (φ j) none U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim, O_oct]
        rw [← chargeConjConfig_timeShiftConfig_m49, hpure_cc.1,
          zeroSliceOctahedralScalarPlaquette_chargeConjConfig]
      have hodd_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) (some α) (chargeConjConfig U) = -F_ext (φ j) (some α) U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim]
        rw [← chargeConjConfig_timeShiftConfig_m49, hpure_cc.1, hodd]
      have hos0 := (osCrossCorrelator_eq_zero_of_chargeConj_even_odd
        (βseq (φ j)) heven_F hodd_F (r * 2 ^ (kseq (φ j)))).2
      rw [hos0, mul_zero]
    have hΓ0 : Γ none (some α) r = 0 :=
      tendsto_nhds_unique ((hΓ_conv none (some α) r).congr' hzero_ev) tendsto_const_nhds
    refine ⟨hΓ0, ?_⟩
    rw [hTch none (some α) r, hΓ0, Complex.ofReal_zero]
  refine ⟨⟨hcard48, hcard96, hFphys_inv⟩,
    ⟨hk_top, hM0_top, hLs_top, hOoct_pos_ev⟩,
    φ, δ_RG, H_cont, Γ, hΓ, hbd,
    hφ_mono, hδ_lo, hδ_hi,
    hmesh_φ₁.comp hψ_mono.tendsto_atTop,
    hΓ_conv, hΓ_diag_01, hΓ_H, hΓ0_eq1, hc_le_Γ1,
    hH_cont, hH_nonpos, hH_lip,
    fun T hT ε hε => (hψ_mono.tendsto_atTop.eventually (hH_unif T hT ε hε)),
    hH_stieltjes, hH_bds,
    hnorm_pos, hT0, hTcomp, hTsa, hTch, hsuper_orth⟩

private theorem refine_rate_on_extracted_osQuotient_m49
    {N : ℕ} {c_RG q' : ℝ}
    (hc_pos : 0 < c_RG)
    (hq'_pos : 0 < q') (hq'_lt1 : q' < 1)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (kseq M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (hk_top : Tendsto kseq atTop atTop) (hM0_top : Tendsto M0_seq atTop atTop)
    (O_ch : ∀ n, ι → GaugeConfig N (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → ℝ)
    (hOch_zs : ∀ n α, IsZeroSliceSpatialObservable (O_ch n α))
    (hOch_gauge : ∀ n α (γ : Site4D (spIsoTorus (2 * M0_seq n) (Ls_seq n)) → SUN N) V,
      O_ch n α (gaugeTransform γ V) = O_ch n α V)
    (hOch_cont : ∀ n α, Continuous (O_ch n α))
    (hcoarse_surv :
      ∀ᶠ n in atTop,
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight (kseq n)
          (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) Mc) (βseq n))
        let O_oct := zeroSliceOctahedralScalarPlaquette (0 : Site4D Mc)
        c_RG * weightedVariance wk O_oct ≤ weightedConnectedCorrelator wk O_oct 1)
    (hOoct_pos_ev :
      ∀ᶠ n in atTop,
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight (kseq n)
          (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) Mc) (βseq n))
        let O_oct := zeroSliceOctahedralScalarPlaquette (0 : Site4D Mc)
        0 < weightedVariance wk O_oct ∧ 0 < weightedConnectedCorrelator wk O_oct 1)
    (hmid_oct :
      ∀ᶠ n in atTop,
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight (kseq n)
          (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) Mc) (βseq n))
        let O_oct := zeroSliceOctahedralScalarPlaquette (0 : Site4D Mc)
        weightedConnectedCorrelator wk O_oct (M0_seq n) ≤
          (q') ^ (M0_seq n) * weightedVariance wk O_oct)
    (hmid_ch :
      ∀ α : ι, ∀ᶠ n in atTop,
        let Mc := spIsoTorus (2 * M0_seq n) (Ls_seq n)
        let wk := iteratedPushWeight (kseq n)
          (boltzmannWeight (N := N) (L := rgScaleLattice (kseq n) Mc) (βseq n))
        weightedConnectedCorrelator wk (O_ch n α) (M0_seq n) ≤
          (q') ^ (M0_seq n) * weightedVariance wk (O_ch n α))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    {Γ : Option ι → Option ι → ℕ → ℝ}
    (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B)
    (hΓ_diag0 : ∀ o : Option ι, 0 ≤ Γ o o 0 ∧ Γ o o 0 ≤ 1)
    (hΓ_conv :
      let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
      let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
      let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
        iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
      let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
        zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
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
      ∀ (o₁ o₂ : Option ι) (r : ℕ),
        Tendsto
          (fun j =>
            (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o₁ o₂ r))) :
    (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ (q') ^ r) ∧
    (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
        osQuotientNormSq hΓ Ψ * Real.exp (-2 * (-Real.log q') * (r : ℝ))) := by
  let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
  let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
  let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
    iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
  let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
    zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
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
  have hOext_zs : ∀ n o, IsZeroSliceSpatialObservable (O_ext n o) := by
    intro n o; cases o with
    | none => exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_zs n α
  have hOext_gauge : ∀ n o (γ : Site4D (Mseq_c n) → SUN N) V,
      O_ext n o (gaugeTransform γ V) = O_ext n o V := by
    intro n o; cases o with
    | none => exact zeroSliceOctahedralScalarPlaquette_gaugeTransform _
    | some α => exact hOch_gauge n α
  have hOext_cont : ∀ n o, Continuous (O_ext n o) := by
    intro n o; cases o with
    | none => exact continuous_zeroSliceOctahedralScalarPlaquette _
    | some α => exact hOch_cont n α
  let F0_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
    fun n o => O_ext n o ∘ pureRGDecimate (kseq n)
  have hF0_zs : ∀ n o, IsZeroSliceSpatialObservable (F0_ext n o) := fun n o =>
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := Mseq_c n)).1 (kseq n)).1 (hOext_zs n o)
  have hF0_cont : ∀ n o, Continuous (F0_ext n o) := fun n o =>
    (hOext_cont n o).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.1
  have hF0_gauge : ∀ n o Γ_g U, F0_ext n o (gaugeTransform Γ_g U) = F0_ext n o U := by
    intro n o Γ_g U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ_g U with ⟨γ_c, hγ⟩
    dsimp only [F0_ext, Function.comp_apply]
    rw [hγ, hOext_gauge n o]
  have hFext_win : ∀ (n : ℕ) (o : Option ι),
      IsMultiTimePosWindowObservable (2 ^ (kseq n - 1)) (F_ext n o) := by
    intro n o
    have h0 : IsMultiTimePosWindowObservable 0 (F0_ext n o) :=
      isMultiTimePosWindowObservable_of_zeroSlice (hF0_zs n o) (hF0_cont n o) (hF0_gauge n o)
    have hLk0 : Lk_seq n 0 = 2 ^ (kseq n) * (2 * M0_seq n) :=
      rgScaleLattice_apply_m49 (kseq n) (Mseq_c n) 0
    have haL : 2 ^ (kseq n - 1) + 0 < Lk_seq n 0 := by
      rw [hLk0]
      exact two_pow_sub_one_lt_two_pow_two_mul_m49 (kseq n) (M0_seq n)
        (Nat.succ_le_of_lt (NeZero.pos (M0_seq n)))
    have hts := h0.timeShift (2 ^ (kseq n - 1)) haL
    rw [Nat.add_zero] at hts
    exact hts
  have hmid_ext : ∀ o : Option ι, ∀ᶠ n in atTop,
      weightedConnectedCorrelator (wk_seq n) (O_ext n o) (M0_seq n) ≤
        (q') ^ (M0_seq n) * weightedVariance (wk_seq n) (O_ext n o) := by
    intro o; cases o with
    | none => exact hmid_oct
    | some α => exact hmid_ch α
  let C₀ : ℝ := max 1 (q' / c_RG)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Step 1: Diagonal bound `0 ≤ Γ o o r ≤ C₀ * (q') ^ r`:
  have hdiag_bd : ∀ (o : Option ι) (r : ℕ),
      0 ≤ Γ o o r ∧ Γ o o r ≤ C₀ * (q') ^ r := by
    intro o r
    have hconv_diag :
        Tendsto
          (fun j =>
            (Z_ext (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o r)) := by
      simpa only [sq, osCorrelator] using hΓ_conv o o r
    have hev_diag : ∀ᶠ j in atTop,
        0 ≤ (Z_ext (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))) ∧
          (Z_ext (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))) ≤
            C₀ * (q') ^ r := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
        (hφ_mono.tendsto_atTop.eventually hOoct_pos_ev),
        (hφ_mono.tendsto_atTop.eventually hcoarse_surv),
        (hφ_mono.tendsto_atTop.eventually (hmid_ext o))]
        with j hk1 hM0_max hβ0 ⟨_, hC1_oct_pos⟩ hsurv hmidn
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      have hm45_os :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
          (hOext_zs (φ j) o) (hOext_gauge (φ j) o) (hOext_cont (φ j) o)
      have heven_fine : Lk_seq (φ j) 0 = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j)) := by
        dsimp only [Lk_seq]
        rw [rgScaleLattice_apply_m49 (kseq (φ j)) (Mseq_c (φ j)) 0]
        change 2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j))
        ring
      have hos_eq :
          osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) (r * 2 ^ (kseq (φ j))) =
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) (r + 1) := by
        unfold osCorrelator
        change osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
          (fun U => F0_ext (φ j) o
            (timeShiftConfig ((2 ^ (kseq (φ j) - 1) : ℕ) : ZMod (Lk_seq (φ j) 0)) U))
          (fun U => F0_ext (φ j) o
            (timeShiftConfig ((2 ^ (kseq (φ j) - 1) : ℕ) : ZMod (Lk_seq (φ j) 0)) U))
          (r * 2 ^ (kseq (φ j))) = _
        rw [osCrossCorrelator_timeShift]
        change osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F0_ext (φ j) o)
          (2 ^ (kseq (φ j) - 1) + 2 ^ (kseq (φ j) - 1) + r * 2 ^ (kseq (φ j))) = _
        have hlag :
            2 ^ (kseq (φ j) - 1) + 2 ^ (kseq (φ j) - 1) + r * 2 ^ (kseq (φ j)) =
              2 ^ (kseq (φ j)) * (r + 1) := by
          rw [two_mul_two_pow_sub_one_m49 hk1]; ring
        rw [hlag,
          osCorrelator_eq_sliceConnectedCorrelator heven_fine (βseq (φ j))
            (hF0_zs (φ j) o) (hF0_cont (φ j) o),
          ← hm45_os.1.2.2 (r + 1)]
      rw [hos_eq]
      have hCr1_nn : 0 ≤ weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) (r + 1) :=
        hm45_os.2.1 (r + 1)
      have hup := (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.2
        (kseq (φ j)) rfl hM02 hβ0 (hOext_zs (φ j) o) (hOext_gauge (φ j) o) (hOext_cont (φ j) o)
        (le_of_lt hq'_pos) hmidn
      dsimp only at hup
      have hCr1_le :
          weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) (r + 1) ≤
            (q') ^ (r + 1) * weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) :=
        hup.1 hr_le
      refine ⟨mul_nonneg (sq_nonneg _) hCr1_nn, ?_⟩
      cases o with
      | none =>
          dsimp only [Z_ext, Option.elim, O_ext] at hCr1_le ⊢
          rw [inv_sqrt_sq_mul_eq_div_m49 hC1_oct_pos]
          have hdiv_le :
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1) /
                  weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 ≤
                (q' / c_RG) * (q') ^ r := by
            rw [div_le_iff₀ hC1_oct_pos]
            have h1 :
                ((q' / c_RG) * (q') ^ r) *
                  (c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j))) =
                (q') ^ (r + 1) * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) := by
              rw [pow_succ]; field_simp [ne_of_gt hc_pos]
            have h2 :
                ((q' / c_RG) * (q') ^ r) *
                  (c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j))) ≤
                ((q' / c_RG) * (q') ^ r) *
                  weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 :=
              mul_le_mul_of_nonneg_left hsurv (by positivity)
            linarith
          exact hdiv_le.trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (le_of_lt hq'_pos) r))
      | some α =>
          dsimp only [Z_ext, Option.elim, O_ext] at hCr1_le hCr1_nn ⊢
          have hvar_nn : 0 ≤ weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) := by
            have h0 : 0 ≤ (q') ^ (r + 1) * weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) :=
              hCr1_nn.trans hCr1_le
            exact nonneg_of_mul_nonneg_right h0 (pow_pos hq'_pos (r + 1))
          have h1 :
              (Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹ ^ 2 *
                  weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) (r + 1) ≤
                (q') ^ (r + 1) := by
            calc (Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹ ^ 2 *
                    weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) (r + 1)
                ≤ (Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹ ^ 2 *
                    ((q') ^ (r + 1) * weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)) :=
                  mul_le_mul_of_nonneg_left hCr1_le (sq_nonneg _)
              _ = ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹ ^ 2 *
                    weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)) * (q') ^ (r + 1) := by ring
              _ ≤ 1 * (q') ^ (r + 1) :=
                  mul_le_mul_of_nonneg_right (inv_sqrt_sq_mul_le_one_m49 hvar_nn)
                    (pow_nonneg (le_of_lt hq'_pos) _)
              _ = (q') ^ (r + 1) := one_mul _
          have hq_pow_le : (q') ^ (r + 1) ≤ (q') ^ r := by
            rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hq'_pos) r) (le_of_lt hq'_lt1)
          have h1_le_C0 : (1 : ℝ) * (q') ^ r ≤ C₀ * (q') ^ r :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (le_of_lt hq'_pos) r)
          linarith
    exact ⟨ge_of_tendsto hconv_diag (hev_diag.mono fun _ h => h.1),
      le_of_tendsto hconv_diag (hev_diag.mono fun _ h => h.2)⟩
  -- Step 2: Cross-channel bound `|Γ o₁ o₂ r| ≤ C₀ * Real.exp (-(-Real.log q') * (r : ℝ))`:
  let γ_q : ℝ := -Real.log q'
  have hγ_pos : 0 < γ_q := by
    dsimp only [γ_q]
    have hlt0 : Real.log q' < 0 := Real.log_neg hq'_pos hq'_lt1
    linarith
  have hexp_γ : ∀ r : ℕ, Real.exp (-γ_q * (r : ℝ)) = (q') ^ r := by
    intro r
    dsimp only [γ_q]
    have hmul : -(-Real.log q') * (r : ℝ) = (r : ℝ) * Real.log q' := by ring
    rw [hmul, Real.exp_nat_mul, Real.exp_log hq'_pos]
  have hdec_C0 : ∀ o₁ o₂ : Option ι, ∃ C_pair : ℝ, 0 ≤ C_pair ∧ ∀ r : ℕ,
      |Γ o₁ o₂ r| ≤ C_pair * Real.exp (-γ_q * (r : ℝ)) := by
    intro o₁ o₂
    refine ⟨C₀, le_of_lt hC₀_pos, fun r => ?_⟩
    rw [hexp_γ r]
    have hsq_lim : (Γ o₁ o₂ r) ^ 2 ≤ Γ o₁ o₁ r * Γ o₂ o₂ r := by
      have hlhs :
          Tendsto
            (fun j =>
              ((Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2)
            atTop (nhds ((Γ o₁ o₂ r) ^ 2)) :=
        (hΓ_conv o₁ o₂ r).pow 2
      have hrhs :
          Tendsto
            (fun j =>
              ((Z_ext (φ j) o₁) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                  (r * 2 ^ (kseq (φ j)))) *
              ((Z_ext (φ j) o₂) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))))
            atTop (nhds (Γ o₁ o₁ r * Γ o₂ o₂ r)) := by
        have h1 :
            Tendsto
              (fun j =>
                (Z_ext (φ j) o₁) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₁ o₁ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₁ o₁ r
        have h2 :
            Tendsto
              (fun j =>
                (Z_ext (φ j) o₂) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₂ o₂ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₂ o₂ r
        exact h1.mul h2
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
        with j hk1 hM0_max hβ0
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      have hpow1 : 1 ≤ 2 ^ (kseq (φ j)) := Nat.one_le_pow _ 2 (by decide)
      have hMf2 : 2 ≤ 2 ^ (kseq (φ j)) * M0_seq (φ j) := by nlinarith
      have heven_fine : Lk_seq (φ j) 0 = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j)) := by
        dsimp only [Lk_seq]
        rw [rgScaleLattice_apply_m49 (kseq (φ j)) (Mseq_c (φ j)) 0]
        change 2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j))
        ring
      have hcs := osCrossCorrelator_sq_le_mul heven_fine hMf2 hβ0
        (hFext_win (φ j) o₁) (hFext_win (φ j) o₂)
        (half_window_le_fine_half_m49 hk1 hr_le)
      have hZ_nn : 0 ≤ (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left hcs hZ_nn
      calc ((Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2
          = (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) ^ 2 *
              (osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2 := by ring
        _ ≤ (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) ^ 2 *
              (osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁) (r * 2 ^ (kseq (φ j))) *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))) := hm
        _ = ((Z_ext (φ j) o₁) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                (r * 2 ^ (kseq (φ j)))) *
            ((Z_ext (φ j) o₂) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                (r * 2 ^ (kseq (φ j)))) := by ring
    have hprod_le : Γ o₁ o₁ r * Γ o₂ o₂ r ≤ (C₀ * (q') ^ r) ^ 2 := by
      have h1 := hdiag_bd o₁ r
      have h2 := hdiag_bd o₂ r
      have hB_nn : 0 ≤ C₀ * (q') ^ r := by positivity
      calc Γ o₁ o₁ r * Γ o₂ o₂ r
          ≤ (C₀ * (q') ^ r) * (C₀ * (q') ^ r) := mul_le_mul h1.2 h2.2 h2.1 hB_nn
        _ = (C₀ * (q') ^ r) ^ 2 := by ring
    have habs_sq : |Γ o₁ o₂ r| ^ 2 ≤ (C₀ * (q') ^ r) ^ 2 := by
      rw [sq_abs]; exact hsq_lim.trans hprod_le
    have hB_nn : 0 ≤ C₀ * (q') ^ r := by positivity
    nlinarith [abs_nonneg (Γ o₁ o₂ r)]
  -- Step 3: Strip `C₀` across all `OSQuotientSpace hΓ` states and channel matrix elements:
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_of_lt hγ_pos) hdec_C0 with
    ⟨hT0', _hTcomp', _hTsa', hTch', hTinner_bd, hTnorm_bd⟩
  refine ⟨fun o₁ o₂ r => ?_, hTnorm_bd⟩
  have hch_norm : ∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) ≤ 1 := by
    intro o
    have h0 := hTch' o o 0
    rw [hT0'] at h0
    unfold osQuotientNormSq
    rw [h0, Complex.ofReal_re]
    exact (hΓ_diag0 o).2
  have hch_nn : ∀ o : Option ι, 0 ≤ osQuotientNormSq hΓ (osChannelClass hΓ o) := by
    intro o
    have h0 := hTch' o o 0
    rw [hT0'] at h0
    unfold osQuotientNormSq
    rw [h0, Complex.ofReal_re]
    exact (hΓ_diag0 o).1
  have hin := hTinner_bd r (osChannelClass hΓ o₁) (osChannelClass hΓ o₂)
  rw [hTch' o₁ o₂ r, Complex.norm_real, Real.norm_eq_abs, hexp_γ r] at hin
  have hsqrt_le1 :
      Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
        osQuotientNormSq hΓ (osChannelClass hΓ o₂)) ≤ 1 := by
    calc Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
            osQuotientNormSq hΓ (osChannelClass hΓ o₂))
        ≤ Real.sqrt (1 * 1) :=
          Real.sqrt_le_sqrt (mul_le_mul (hch_norm o₁) (hch_norm o₂) (hch_nn o₂) zero_le_one)
      _ = 1 := by simp
  calc |Γ o₁ o₂ r|
      ≤ Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
          osQuotientNormSq hΓ (osChannelClass hΓ o₂)) * (q') ^ r := hin
    _ ≤ 1 * (q') ^ r :=
        mul_le_mul_of_nonneg_right hsqrt_le1 (pow_nonneg (le_of_lt hq'_pos) r)
    _ = (q') ^ r := one_mul _

/-- **Section 3 Public Theorem — Unshifted-`δ_RG` Multi-Channel Hilbert-Space
`OSQuotientSpace hΓ` + Continuous-Time `H_cont` Physical-Scale RG Continuum Mass-Gap Bridge and
Lossless `Ξ_exp`-Free Mass-Tilted Coarse Susceptibility Master Corollary**:
1. **Unshifted-`δ_RG` Multi-Channel `OSQuotientSpace hΓ` + Continuous-Time `H_cont` Bridge**:
   Along any weak-coupling continuum scaling sequence `βseq → +∞` with macroscopic physical 4D
   torus volume `(2^{k_n} · 2 M_{0,n}) a_n → +∞`, `(2^{k_n} · L_{s,n}) a_n → +∞` at
   `k_n = dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L (β_n))`, given coarse unit-step
   survival `c_RG ∈ (0, 1)` on the 96-element `A_1^{++}` (`0^{++}`) octahedral clover anchor
   `O_oct` and uniform coarse midpoint decay `q_RG ∈ (0, 1)` on `O_oct` and any finite family `ι`
   of auxiliary zero-slice gauge-invariant coarse RG channels `O_ch` (**zero `huv_log`, zero
   `htemp_sched`, zero `hsingle_step`, zero `huv_os`**):
   - Extracts a single subsequence `φ`, unshifted physical RG block spacing
     `δ_RG ∈ [d_RG / 2, d_RG]`, continuous-time `A_1^{++}` OS correlator `H_cont : ℝ → ℝ`, and
     multi-channel continuum OS Gram family `Γ : Option ι → Option ι → ℕ → ℝ` (`hΓ`, `hbd`) with
     **exact continuous-time-to-Hilbert-space unification `Γ none none r = H_cont (r · δ_RG)`**
     (`Γ none none 0 = 1`, `c_RG ≤ Γ none none 1`), unit-prefactor multi-channel decay
     `|Γ o₁ o₂ r| ≤ q_RG^r`, exact `C = +1` vs. `C = -1` Hilbert-space superselection
     orthogonality in `OSQuotientSpace hΓ`, two-sided transfer-operator norm sandwich
     `c_RG ≤ ‖T_1‖_op ≤ q_RG < 1`, all-state Hilbert-space contraction, and unified factor-2-free
     physical mass-gap sandwich
     `0 < (-ln q_RG) / d_RG ≤ (-ln q_RG) / δ_RG ≤ Δ_OS(δ_RG) ≤ m_gap ≤ (-ln c_RG) / δ_RG ≤ (2 (-ln c_RG)) / d_RG`.
2. **Lossless `Ξ_exp`-Free Mass-Tilted Coarse Effective-RG Susceptibility Master Corollary**:
   Replacing the `q_RG` midpoint hypotheses by uniform finite mass-tilted coarse RG
   susceptibilities `coarseMassTiltedSusceptibility (wk_seq n) μ_RG O ≤ Ξ_exp · Var(O)` (`μ_RG > 0`,
   `Ξ_exp > 0`) strips `Ξ_exp` completely without any factor-of-`1/2` loss, yielding
   `|Γ o₁ o₂ r| ≤ e^{-μ_RG r}`, `H_cont(t) ≤ e^{-(μ_RG / δ_RG) t}` (`∀ t ≥ 0`),
   `c_RG ≤ ‖T_1‖_op ≤ e^{-μ_RG} < 1`, and
   `0 < μ_RG / d_RG ≤ μ_RG / δ_RG ≤ Δ_OS(δ_RG) ≤ m_gap ≤ (-ln c_RG) / δ_RG ≤ (2 (-ln c_RG)) / d_RG`. -/
theorem dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {Λ_L d_RG q_RG c_RG : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < q_RG → q_RG < 1 → 0 < c_RG → c_RG < 1 →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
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
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            c_RG * weightedVariance (wk_seq n) (O_oct n) ≤
              weightedConnectedCorrelator (wk_seq n) (O_oct n) 1) →
          (∀ᶠ n in atTop,
            weightedConnectedCorrelator (wk_seq n) (O_oct n) (M0_seq n) ≤
              q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (O_oct n)) →
          (∀ α : ι, ∀ᶠ n in atTop,
            weightedConnectedCorrelator (wk_seq n) (O_ch n α) (M0_seq n) ≤
              q_RG ^ (M0_seq n) * weightedVariance (wk_seq n) (O_ch n α)) →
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
            c_RG ≤ Γ none none 1 ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ q_RG ^ r) ∧
            Continuous H_cont ∧
            (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
            (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
              0 ≤ H_cont s - H_cont t ∧
                H_cont s - H_cont t ≤ ((-Real.log c_RG) / δ_RG) * (t - s)) ∧
            (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                  (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
            (∀ t : ℝ, 0 ≤ t →
              0 < H_cont t ∧
                Real.exp (-((-Real.log c_RG) / δ_RG) * t) ≤ H_cont t ∧
                H_cont t ≤ Real.exp (-((-Real.log q_RG) / δ_RG) * t)) ∧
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
            c_RG ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ q_RG ∧
            (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            (∃ m_gap : ℝ,
              0 < (-Real.log q_RG) / d_RG ∧
              (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG ∧
              (-Real.log q_RG) / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
              osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
              m_gap ≤ (-Real.log c_RG) / δ_RG ∧
              (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG ∧
              Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
              (∀ Δt : ℝ, 0 < Δt →
                Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                  atTop (nhds m_gap)) ∧
              Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) ∧
    (∀ {Λ_L d_RG μ_RG Ξ_exp c_RG : ℝ},
      0 < Λ_L → 0 < d_RG → 0 < μ_RG → 0 < Ξ_exp → 0 < c_RG → c_RG < 1 →
      ∀ {ι : Type*} [Fintype ι]
        (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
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
        ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
          (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
          (∀ n α, Continuous (O_ch n α)) →
          Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
          Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
          (∀ᶠ n in atTop,
            c_RG * weightedVariance (wk_seq n) (O_oct n) ≤
              weightedConnectedCorrelator (wk_seq n) (O_oct n) 1) →
          (∀ᶠ n in atTop,
            coarseMassTiltedSusceptibility (wk_seq n) μ_RG (O_oct n) ≤
              Ξ_exp * weightedVariance (wk_seq n) (O_oct n)) →
          (∀ α : ι, ∀ᶠ n in atTop,
            coarseMassTiltedSusceptibility (wk_seq n) μ_RG (O_ch n α) ≤
              Ξ_exp * weightedVariance (wk_seq n) (O_ch n α)) →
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
            c_RG ≤ Γ none none 1 ∧
            (∀ (o₁ o₂ : Option ι) (r : ℕ), |Γ o₁ o₂ r| ≤ Real.exp (-μ_RG * (r : ℝ))) ∧
            Continuous H_cont ∧
            (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
            (∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
              0 ≤ H_cont s - H_cont t ∧
                H_cont s - H_cont t ≤ ((-Real.log c_RG) / δ_RG) * (t - s)) ∧
            (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                  (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
            (∀ t : ℝ, 0 ≤ t →
              0 < H_cont t ∧
                Real.exp (-((-Real.log c_RG) / δ_RG) * t) ≤ H_cont t ∧
                H_cont t ≤ Real.exp (-(μ_RG / δ_RG) * t)) ∧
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
            c_RG ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-μ_RG) ∧
            Real.exp (-μ_RG) < 1 ∧
            (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            (∃ m_gap : ℝ,
              0 < μ_RG / d_RG ∧
              μ_RG / d_RG ≤ μ_RG / δ_RG ∧
              μ_RG / δ_RG ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
              osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
              m_gap ≤ (-Real.log c_RG) / δ_RG ∧
              (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG ∧
              Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
              (∀ Δt : ℝ, 0 < Δt →
                Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                  atTop (nhds m_gap)) ∧
              Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Direct coarse midpoint decay `q_RG ∈ (0, 1)`
    intro Λ_L d_RG q_RG c_RG hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1
      ι _ βseq hβ_top M0_seq Ls_seq _ _
      aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys
      O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcoarse_surv hmid_oct hmid_ch
      O_ext F_ext Z_ext
    have hext := extract_dyadicRG_osQuotient_and_Hcont_m49 hN hΛ hd_RG hq_pos hq_lt1 hc_pos hc_lt1
      βseq hβ_top M0_seq Ls_seq O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcoarse_surv hmid_oct
    dsimp only at hext
    rcases hext with
      ⟨⟨hcard48, hcard96, hFphys_inv⟩,
        ⟨hk_top, hM0_top, _hLs_top, hOoct_pos_ev⟩,
        φ, δ_RG, H_cont, Γ, hΓ, hbd,
        hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv, hΓ_diag, hΓ_H, hΓ0_eq1, hc_le_Γ1,
        hH_cont, hH_nonpos, hH_lip, hH_unif, hH_stieltjes, hH_bds,
        hnorm_pos, hT0, hTcomp, hTsa, hTch, hsuper_orth⟩
    have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
    rcases refine_rate_on_extracted_osQuotient_m49 hc_pos hq_pos hq_lt1 βseq hβ_top
      kseq M0_seq Ls_seq hk_top hM0_top O_ch hOch_zs hOch_gauge hOch_cont
      hcoarse_surv hOoct_pos_ev hmid_oct hmid_ch hφ_mono hΓ hbd
      (fun o => ⟨(hΓ_diag o).2.2.2.1, (hΓ_diag o).2.2.2.2⟩) hΓ_conv with
      ⟨hΓ_qbd, hTnorm_q⟩
    have hlnq_pos : 0 < -Real.log q_RG := by
      have hlt0 : Real.log q_RG < 0 := Real.log_neg hq_pos hq_lt1
      linarith
    have hlnc_pos : 0 < -Real.log c_RG := by
      have hlt0 : Real.log c_RG < 0 := Real.log_neg hc_pos hc_lt1
      linarith
    let m_phys : ℝ := (-Real.log q_RG) / δ_RG
    have hm_pos : 0 < m_phys := div_pos hlnq_pos hδ_pos
    have hTnorm_m : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          osQuotientNormSq hΓ Ψ * Real.exp (-2 * (m_phys * δ_RG) * (r : ℝ)) := by
      intro r Ψ
      have hmul : m_phys * δ_RG = -Real.log q_RG :=
        div_mul_cancel₀ (-Real.log q_RG) (ne_of_gt hδ_pos)
      rw [hmul]
      exact hTnorm_q r Ψ
    rcases osQuotientSpectralGap_sandwich_of_anchorChannel hΓ hbd hδ_pos hm_pos hc_pos
      (none : Option ι) (hΓ_diag none).2.1 hΓ0_eq1 hc_le_Γ1 hTnorm_m with
      ⟨hnone_ne0, hnone_norm1, hc_le_T1, hT1_le_exp, _hexp_lt1, hTn_pow, hT_gap_dec,
        m_gap, hm_le_gap, hgap_le_mgap, hmgap_le_lip, hmgap_eff_Γ⟩
    have hexp_eq_q : Real.exp (-δ_RG * m_phys) = q_RG := by
      have hmul : -δ_RG * m_phys = Real.log q_RG := by
        dsimp only [m_phys]; field_simp [ne_of_gt hδ_pos]
      rw [hmul, Real.exp_log hq_pos]
    rw [hexp_eq_q] at hT1_le_exp
    -- Unify `m_gap` with continuous-time `H_cont` effective mass via `Γ none none r = H_cont (r * δ_RG)`:
    have hH_upper_δ : ∀ r : ℕ,
        H_cont ((r : ℝ) * δ_RG) ≤ Real.exp (-m_phys * ((r : ℝ) * δ_RG)) := by
      intro r
      rw [← hΓ_H r]
      have h1 : Γ none none r ≤ |Γ none none r| := le_abs_self _
      have h2 := hΓ_qbd none none r
      have h3 : q_RG ^ r = Real.exp (-m_phys * ((r : ℝ) * δ_RG)) := by
        have hmul : -m_phys * ((r : ℝ) * δ_RG) = (r : ℝ) * Real.log q_RG := by
          dsimp only [m_phys]; field_simp [ne_of_gt hδ_pos]
        rw [hmul, Real.exp_nat_mul, Real.exp_log hq_pos]
      linarith
    rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
      hδ_pos hm_pos (le_of_lt (div_pos hlnc_pos hδ_pos)) hH_nonpos hH_lip
      hH_stieltjes hH_upper_δ with
      ⟨_, _, m_gap_H, _, _, hH_tendsto_t, hH_tendsto_dt⟩
    have hfun_eq : (fun r : ℕ => H_cont ((r : ℝ) * δ_RG)) = Γ none none :=
      funext fun r => (hΓ_H r).symm
    have hmgap_eq : m_gap_H = m_gap := by
      have h1 := hH_tendsto_dt δ_RG hδ_pos
      rw [hfun_eq] at h1
      exact tendsto_nhds_unique h1 hmgap_eff_Γ
    subst hmgap_eq
    have hlo_d : (-Real.log q_RG) / d_RG ≤ (-Real.log q_RG) / δ_RG :=
      div_le_div_of_nonneg_left (le_of_lt hlnq_pos) hδ_pos hδ_hi
    have hhi_d : (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG := by
      rw [div_le_div_iff₀ hδ_pos hd_RG]
      nlinarith
    refine ⟨hcard48, hcard96, hFphys_inv,
      φ, δ_RG, H_cont, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv, hΓ_H, hΓ0_eq1, hc_le_Γ1, hΓ_qbd,
      hH_cont, hH_nonpos, hH_lip, hH_unif, hH_bds,
      hnorm_pos, hnone_ne0, hnone_norm1, hT0, hTcomp, hTsa, hTch, hsuper_orth,
      hc_le_T1, hT1_le_exp, hTn_pow, hT_gap_dec,
      ⟨m_gap_H, div_pos hlnq_pos hd_RG, hlo_d, hm_le_gap, hgap_le_mgap, hmgap_le_lip, hhi_d,
        hH_tendsto_t, hH_tendsto_dt, hmgap_eff_Γ⟩⟩
  · -- Part 2: Lossless `Ξ_exp`-free mass-tilted coarse RG susceptibility `μ_RG > 0`
    intro Λ_L d_RG μ_RG Ξ_exp c_RG hΛ hd_RG hμ_pos hΞ_pos hc_pos hc_lt1
      ι _ βseq hβ_top M0_seq Ls_seq _ _
      aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys
      O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcoarse_surv hchi_oct hchi_ch
      O_ext F_ext Z_ext
    have hN1 : 1 ≤ N := by omega
    -- Automatic divergence of `M0_seq`:
    have ha0 : Tendsto aseq atTop (nhds 0) :=
      (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
    have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
      (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
    have hwin_ev : ∀ᶠ n in atTop,
        d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
          ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
      (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
        fun _ ⟨hp, hle⟩ =>
          (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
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
    -- Helper converting `coarseMassTiltedSusceptibility ≤ Ξ_exp * Var` into `C_c M₀ ≤ (exp(-μ'))^M₀ * Var`
    -- for EVERY `0 < μ' < μ_RG`:
    have hmid_of_tilt :
        ∀ (O_fam : ∀ n, GaugeConfig N (Mseq_c n) → ℝ),
          (∀ n, IsZeroSliceSpatialObservable (O_fam n)) →
          (∀ n (γ : Site4D (Mseq_c n) → SUN N) V, O_fam n (gaugeTransform γ V) = O_fam n V) →
          (∀ n, Continuous (O_fam n)) →
          (∀ᶠ n in atTop,
            coarseMassTiltedSusceptibility (wk_seq n) μ_RG (O_fam n) ≤
              Ξ_exp * weightedVariance (wk_seq n) (O_fam n)) →
          ∀ {μ' : ℝ}, 0 < μ' → μ' < μ_RG →
            ∀ᶠ n in atTop,
              weightedConnectedCorrelator (wk_seq n) (O_fam n) (M0_seq n) ≤
                (Real.exp (-μ')) ^ (M0_seq n) * weightedVariance (wk_seq n) (O_fam n) := by
      intro O_fam hzs hg hcont hchi_ev μ' _hμ'_pos hμ'_lt
      have hgap_μ : 0 < μ_RG - μ' := by linarith
      let Ξ₁ : ℝ := max Ξ_exp 1
      have hΞ₁_pos : 0 < Ξ₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let M_thr : ℕ := Nat.ceil (Real.log Ξ₁ / (μ_RG - μ')) + 2
      filter_upwards [hM0_top.eventually_ge_atTop M_thr, hβ_top.eventually_ge_atTop 0, hchi_ev]
        with n hM0n hβ0 hchin
      have hM02 : 2 ≤ M0_seq n := le_trans (by dsimp only [M_thr]; omega) hM0n
      have hm45_os :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0 (hzs n) (hg n) (hcont n)
      have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (O_fam n) := by
        have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_fam n) 0 =
            weightedVariance (wk_seq n) (O_fam n) := by
          rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
          unfold sliceConnectedCorrelator wilsonVariance
          simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
        exact hCc0 ▸ hm45_os.2.1 0
      have hmid0 := ((coarseMassTiltedSusceptibility_bounds_m49 (kseq n) (M := Mseq_c n)
        (M₀ := M0_seq n) rfl hM02 hβ0 (hzs n) (hg n) (hcont n)).2 (le_of_lt hΞ_pos) hchin).1
      have hceil_le : Real.log Ξ₁ / (μ_RG - μ') ≤ (M0_seq n : ℝ) := by
        have h1 : Real.log Ξ₁ / (μ_RG - μ') ≤ (Nat.ceil (Real.log Ξ₁ / (μ_RG - μ')) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log Ξ₁ / (μ_RG - μ')) : ℝ) ≤ (M0_seq n : ℝ) := by
          exact_mod_cast le_trans (by dsimp only [M_thr]; omega) hM0n
        exact h1.trans h2
      have hlog_le : Real.log Ξ₁ ≤ (μ_RG - μ') * (M0_seq n : ℝ) := by
        have h := (div_le_iff₀ hgap_μ).mp hceil_le
        linarith
      have hfac : Ξ_exp * Real.exp (-μ_RG * (M0_seq n : ℝ)) ≤ (Real.exp (-μ')) ^ (M0_seq n) := by
        calc Ξ_exp * Real.exp (-μ_RG * (M0_seq n : ℝ))
            ≤ Ξ₁ * Real.exp (-μ_RG * (M0_seq n : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.log Ξ₁ + (-μ_RG * (M0_seq n : ℝ))) := by
              rw [Real.exp_add, Real.exp_log hΞ₁_pos]
          _ ≤ Real.exp (-μ' * (M0_seq n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (-μ')) ^ (M0_seq n) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      exact hmid0.trans (mul_le_mul_of_nonneg_right hfac hvar_nn)
    -- Step A: Extract `(φ, δ_RG, H_cont, Γ, hΓ, hbd)` once at `q₀ := exp(-(μ_RG / 2))`:
    let q₀ : ℝ := Real.exp (-(μ_RG / 2))
    have hq₀_pos : 0 < q₀ := Real.exp_pos _
    have hq₀_lt1 : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hmid₀_oct := hmid_of_tilt O_oct
      (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
      (fun _ => zeroSliceOctahedralScalarPlaquette_gaugeTransform _)
      (fun _ => continuous_zeroSliceOctahedralScalarPlaquette _)
      hchi_oct (by linarith : 0 < μ_RG / 2) (by linarith : μ_RG / 2 < μ_RG)
    have hext := extract_dyadicRG_osQuotient_and_Hcont_m49 hN hΛ hd_RG hq₀_pos hq₀_lt1 hc_pos hc_lt1
      βseq hβ_top M0_seq Ls_seq O_ch hOch_zs hOch_gauge hOch_cont
      hphys_time hphys_space hcoarse_surv hmid₀_oct
    dsimp only at hext
    rcases hext with
      ⟨⟨hcard48, hcard96, hFphys_inv⟩,
        ⟨hk_top, _hM0_top', _hLs_top, hOoct_pos_ev⟩,
        φ, δ_RG, H_cont, Γ, hΓ, hbd,
        hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv, hΓ_diag, hΓ_H, hΓ0_eq1, hc_le_Γ1,
        hH_cont, hH_nonpos, hH_lip, hH_unif, hH_stieltjes, _hH_bds₀,
        hnorm_pos, hT0, hTcomp, hTsa, hTch, hsuper_orth⟩
    have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
    -- Step B: Refine decay rate along `μ'_m := (1 - 1 / (m + 2)) * μ_RG → μ_RG`:
    let μ_seq : ℕ → ℝ := fun m => (1 - 1 / ((m + 2 : ℕ) : ℝ)) * μ_RG
    have hΓ_μ_bd : ∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-μ_RG * (r : ℝ)) := by
      intro o₁ o₂ r
      have hper_m : ∀ m : ℕ, |Γ o₁ o₂ r| ≤ Real.exp (-(μ_seq m) * (r : ℝ)) := by
        intro m
        have hm2_ge : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        have hinv_pos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := div_pos zero_lt_one (by linarith)
        have hinv_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) hm2_ge
        have hμm_pos : 0 < μ_seq m := by
          dsimp only [μ_seq]; exact mul_pos (by linarith) hμ_pos
        have hμm_lt : μ_seq m < μ_RG := by
          have h1_lt : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by linarith
          calc μ_seq m
              = (1 - 1 / ((m + 2 : ℕ) : ℝ)) * μ_RG := rfl
            _ < 1 * μ_RG := mul_lt_mul_of_pos_right h1_lt hμ_pos
            _ = μ_RG := one_mul _
        let q_m : ℝ := Real.exp (-(μ_seq m))
        have hqm_pos : 0 < q_m := Real.exp_pos _
        have hqm_lt1 : q_m < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hm_oct := hmid_of_tilt O_oct
          (fun _ => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette _)
          (fun _ => zeroSliceOctahedralScalarPlaquette_gaugeTransform _)
          (fun _ => continuous_zeroSliceOctahedralScalarPlaquette _)
          hchi_oct hμm_pos hμm_lt
        have hm_ch : ∀ α : ι, ∀ᶠ n in atTop,
            weightedConnectedCorrelator (wk_seq n) (O_ch n α) (M0_seq n) ≤
              q_m ^ (M0_seq n) * weightedVariance (wk_seq n) (O_ch n α) := fun α =>
          hmid_of_tilt (fun n => O_ch n α) (fun n => hOch_zs n α) (fun n => hOch_gauge n α)
            (fun n => hOch_cont n α) (hchi_ch α) hμm_pos hμm_lt
        have href := (refine_rate_on_extracted_osQuotient_m49 hc_pos hqm_pos hqm_lt1 βseq hβ_top
          kseq M0_seq Ls_seq hk_top hM0_top O_ch hOch_zs hOch_gauge hOch_cont
          hcoarse_surv hOoct_pos_ev hm_oct hm_ch hφ_mono hΓ hbd
          (fun o => ⟨(hΓ_diag o).2.2.2.1, (hΓ_diag o).2.2.2.2⟩) hΓ_conv).1 o₁ o₂ r
        have hpow_eq : q_m ^ r = Real.exp (-(μ_seq m) * (r : ℝ)) := by
          dsimp only [q_m]; rw [← Real.exp_nat_mul]; congr 1; ring
        rwa [hpow_eq] at href
      have hμ_tendsto : Tendsto μ_seq atTop (nhds μ_RG) := by
        have h1 : Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
        have h2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop h1
        have h3 : Tendsto (fun m : ℕ => (1 - 1 / ((m + 2 : ℕ) : ℝ)) * μ_RG)
            atTop (nhds ((1 - 0) * μ_RG)) :=
          (tendsto_const_nhds.sub h2).mul tendsto_const_nhds
        simpa only [sub_zero, one_mul] using h3
      have hexp_tendsto :
          Tendsto (fun m : ℕ => Real.exp (-(μ_seq m) * (r : ℝ)))
            atTop (nhds (Real.exp (-μ_RG * (r : ℝ)))) :=
        (Real.continuous_exp.tendsto _).comp ((hμ_tendsto.neg).mul tendsto_const_nhds)
      exact ge_of_tendsto hexp_tendsto (Filter.Eventually.of_forall hper_m)
    -- Step C: Feed lossless `|Γ o₁ o₂ r| ≤ exp(-μ_RG * r)` into `OSQuotientSpace hΓ` and `H_cont`:
    have hdec_μ : ∀ o₁ o₂ : Option ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℕ,
        |Γ o₁ o₂ r| ≤ C₀ * Real.exp (-μ_RG * (r : ℝ)) :=
      fun o₁ o₂ => ⟨1, zero_le_one, fun r => by simpa only [one_mul] using hΓ_μ_bd o₁ o₂ r⟩
    rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_of_lt hμ_pos) hdec_μ with
      ⟨_, _, _, _, _, hTnorm_μ⟩
    let m_phys : ℝ := μ_RG / δ_RG
    have hm_pos : 0 < m_phys := div_pos hμ_pos hδ_pos
    have hlnc_pos : 0 < -Real.log c_RG := by
      have hlt0 : Real.log c_RG < 0 := Real.log_neg hc_pos hc_lt1
      linarith
    have hTnorm_m : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          osQuotientNormSq hΓ Ψ * Real.exp (-2 * (m_phys * δ_RG) * (r : ℝ)) := by
      intro r Ψ
      have hmul : m_phys * δ_RG = μ_RG := div_mul_cancel₀ μ_RG (ne_of_gt hδ_pos)
      rw [hmul]
      exact hTnorm_μ r Ψ
    rcases osQuotientSpectralGap_sandwich_of_anchorChannel hΓ hbd hδ_pos hm_pos hc_pos
      (none : Option ι) (hΓ_diag none).2.1 hΓ0_eq1 hc_le_Γ1 hTnorm_m with
      ⟨hnone_ne0, hnone_norm1, hc_le_T1, hT1_le_exp, hexp_lt1, hTn_pow, hT_gap_dec,
        m_gap, hm_le_gap, hgap_le_mgap, hmgap_le_lip, hmgap_eff_Γ⟩
    have hexp_eq_μ : Real.exp (-δ_RG * m_phys) = Real.exp (-μ_RG) := by
      congr 1; dsimp only [m_phys]; field_simp [ne_of_gt hδ_pos]
    rw [hexp_eq_μ] at hT1_le_exp hexp_lt1
    have hH_upper_δ : ∀ r : ℕ,
        H_cont ((r : ℝ) * δ_RG) ≤ Real.exp (-m_phys * ((r : ℝ) * δ_RG)) := by
      intro r
      rw [← hΓ_H r]
      have h1 : Γ none none r ≤ |Γ none none r| := le_abs_self _
      have h2 := hΓ_μ_bd none none r
      have h3 : -μ_RG * (r : ℝ) = -m_phys * ((r : ℝ) * δ_RG) := by
        dsimp only [m_phys]; field_simp [ne_of_gt hδ_pos]
      rw [h3] at h2
      linarith
    rcases continuousTimeOSCorrelator_twoSided_and_meshIndependent_massGap
      hδ_pos hm_pos (le_of_lt (div_pos hlnc_pos hδ_pos)) hH_nonpos hH_lip
      hH_stieltjes hH_upper_δ with
      ⟨_, hH_bds_μ, m_gap_H, _, _, hH_tendsto_t, hH_tendsto_dt⟩
    have hfun_eq : (fun r : ℕ => H_cont ((r : ℝ) * δ_RG)) = Γ none none :=
      funext fun r => (hΓ_H r).symm
    have hmgap_eq : m_gap_H = m_gap := by
      have h1 := hH_tendsto_dt δ_RG hδ_pos
      rw [hfun_eq] at h1
      exact tendsto_nhds_unique h1 hmgap_eff_Γ
    subst hmgap_eq
    have hlo_d : μ_RG / d_RG ≤ μ_RG / δ_RG :=
      div_le_div_of_nonneg_left (le_of_lt hμ_pos) hδ_pos hδ_hi
    have hhi_d : (-Real.log c_RG) / δ_RG ≤ (2 * (-Real.log c_RG)) / d_RG := by
      rw [div_le_div_iff₀ hδ_pos hd_RG]
      nlinarith
    refine ⟨hcard48, hcard96, hFphys_inv,
      φ, δ_RG, H_cont, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv, hΓ_H, hΓ0_eq1, hc_le_Γ1, hΓ_μ_bd,
      hH_cont, hH_nonpos, hH_lip, hH_unif, hH_bds_μ,
      hnorm_pos, hnone_ne0, hnone_norm1, hT0, hTcomp, hTsa, hTch, hsuper_orth,
      hc_le_T1, hT1_le_exp, hexp_lt1, hTn_pow, hT_gap_dec,
      ⟨m_gap_H, div_pos hμ_pos hd_RG, hlo_d, hm_le_gap, hgap_le_mgap, hmgap_le_lip, hhi_d,
        hH_tendsto_t, hH_tendsto_dt, hmgap_eff_Γ⟩⟩

end TruthMines.YangMills4DMassGap
