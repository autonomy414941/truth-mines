module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.Measures
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement

/-!
# Component-Confined Conditional Five-Mode Extraction Criterion for Spherical Spin-`2` Cauchy Horizons in `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`)

This module specifies `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`, a **component-confined
conditional five-mode extraction criterion** on four-dimensional time-oriented Lorentzian manifolds
`(M, g, T)` carrying a spherical `S²` double-null Cauchy-horizon collar
`SphericalSpin2CauchyHorizon4 g T h_S2` modeled on the Section 4, Section 6, and Section 8 five-mode
complex spin-`2`, `ℓ = 2` spherical-harmonic instability estimates of **Luk & Sbierski**
(`arXiv:2604.04877v1`). It is built strictly on `Mathlib`, `TruthMines.Core.Geometry.Lorentzian`,
and the continuous-extension vocabulary of
`TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement`, advancing the finite-exponent
`C⁰ ∩ W^{1,s}_loc` (`1 < s < ∞`) curvature-driven Cauchy-horizon obstruction problem posed by
**Sbierski** (*Invent. Math.* **243** (2026), 961–991 / `arXiv:2409.18838v2`, pp. 3–4 & Remark 3.38
p. 20; see also `arXiv:1507.00601` and `arXiv:2007.12049`) and **Luk's** ICM 2022 expectation on
`W^{1,p}` (`p > 1`) inextendibility across generic weak null Cauchy horizons (cited in **Y. Li**,
`hexagon:2612.01346v1`, p. 2):

1. **Five-Mode Spin-`2` Spherical-Harmonic Extraction to Fixed-Label Weyl and Full `χ_incoming`
   `L^p(dv)` Blow-Up Across All `p > 1`:**
   From the five-mode `ℓ = 2` complex spin-`2` spherical-harmonic lower bound
   `∫⁻_{s ≥ v1_plus} s^{q_exp} ∑_{m=0}^4 ‖f_mode m s‖² ds = ⊤`, a measure-dominating null
   projection `Π(u̲, ϑ) = (v_+(u̲, ϑ), ϑ_=(u̲, ϑ))` converging at rate `u̲^{-δ_ang}` to a
   null-preserving limiting sphere map `Φ_inf : S2 → S2`, and a Bianchi Grönwall / `loweredRiemann`
   bridge across a finite maximal-atlas chart cover of `(S2, h_S2) ≃ S²`, there exists an
   intermediate polynomial exponent `q_tilde ∈ (0, q_exp]` such that for **every** `u ∈ (u_min, u_f)`
   and **`metricVolumeMeasure h_S2`-almost every angular coordinate label `ϑ ∈ S2`**:
   - the `u̲^{q_tilde}`-weighted renormalized incoming Weyl energy diverges (`= ⊤`) on every chart
     containing `ϑ`; and
   - for **every** real exponent `1 < p < ∞`, the transverse `L^p(dv)` norm of the **full** incoming
     null second fundamental form `χ_incoming = ½ Ω⁻² ℒ_L γ` evaluated at the **fixed angular
     label** `(u, ·, ϑ)` diverges (`= ⊤`), obtained by propagating trace-free tidal curvature into
     moving-generator shear along `L = ∂_v + b_v` (using a fixed limiting screen frame as in
     Luk–Sbierski Lemma 8.55 so no `v`-derivative hits a moving frame) and transferring from moving
     `flow_bv` generators back to fixed coordinate slices `(u, ·, ϑ)` via the angular Lipschitz
     envelope `‖D_y χ‖ ≤ h_env(v)`.
2. **Symmetry-Free `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Exit-Measure Vanishing and Component-Confined
   Boundary Emptiness:**
   For **every** `s : ℝ≥0∞` with `1 < s` (covering `1 < s < 2`, Christodoulou's `s = 2`,
   `2 < s < ∞`, and Lipschitz `s = ∞`) and **every** proper `C⁰ ∩ W^{1,s}_loc` Lorentzian extension
   `ι : (M, g) ↪ (M_ext, g_ext)` (with no symmetry, time-orientability, or field equation imposed
   on `(M_ext, g_ext)`), `volume (sphericalHorizonExitSet4 B H) = 0` in every adapted Lipschitz
   under-graph future boundary chart `B`, and when `(M, g, T)` is globally hyperbolic the
   component-confined Cauchy-horizon future boundary `sphericalComponentFutureBoundary4 g T H g_ext ι`
   below `H_q = {u = u_f}` is empty.
3. **Satisfiability and Sharp `s = 1` (`C⁰ ∩ W^{1,1}_loc`) Threshold Check:**
   There exist an explicit globally hyperbolic 4D smooth Lorentzian spacetime `(M, g, T)`
   over a unit round 2-sphere `(S2, h_S2)` (constructed without imposing the full Einstein
   vacuum equations `Ric(g) = 0`), an explicit inhabitant `H : SphericalSpin2CauchyHorizon4 g T h_S2`
   (with domain `(-1, 1) × (-δ0Wit, 0) × S²`, exponent `q_exp = 2`, trivial shift `b_v ≡ 0`, an
   angularly varying Raychaudhuri-balanced exponential lapse solving the null-trace cancellation
   `R₁₁ + R₂₂ = -Ric(E₄, E₄) ≡ 0`, and active `m = 0, ℓ = 2` logarithmic-tail spin-`2` blow-up),
   and an explicit proper `C⁰ ∩ W^{1,1}_loc` Lorentzian extension `(M_ext, g_ext, ι)` onto
   `(-1, 1) × (-δ0Wit, δ0Wit) × S²` with nonempty
   `sphericalComponentFutureBoundary4 g T H g_ext ι`, certifying satisfiability / non-vacuity of
   every hypothesis field of `SphericalSpin2CauchyHorizon4` and sharpness of `s > 1` for the
   abstract collar criterion (pure-vacuum `S²` developments with exact extension spectrum `{1}` were
   previously constructed by **Y. Li**, `hexagon:2612.01346v1`, Propositions 5.3 & 6.3 and
   Corollary 6.2).

## Scope and Field-to-Equation Mapping to Luk & Sbierski (`arXiv:2604.04877v1`)

`SphericalSpin2CauchyHorizon4` is a **conditional geometric-analytic collar criterion**: it packages
post-Teukolsky / post-Bianchi estimates into geometric hypotheses and does **not** formalize in Lean
that rotating Kerr / Dafermos–Luk vacuum black-hole interiors satisfy `SphericalSpin2CauchyHorizon4`.
Each hypothesis field corresponds to estimates in `arXiv:2604.04877v1` as follows:

- `hmetric`, `e_chart` (**unnumbered display immediately after Theorem 4.35**, `(4.36)`–`(4.37)`,
  & §4.2.5): double-null metric `g = -2 Ω² (du dv + dv du) + γ(dϑ - b_v dv, dϑ - b_v dv)` on a
  finite maximal-atlas cover of `S²` (in Luk–Sbierski, `(4.36)` is the determinant identity and
  `(4.37)` defines `e_4 = Ω⁻² (∂_v + b_v)` on the two stereographic charts `V₁' ∪ V₂' = S²`).
- `hchart_regularity` (Prop. 4.40 `(4.41)`–`(4.42)`, Prop. 6.56, Prop. 6.112 `(6.113)` & `(6.116)`,
  Prop. 6.123 `(6.124)`–`(6.125)`, **Prop. 8.45(5)** & `(8.46)`): uniform `C⁰` nondegeneracy of
  `(Ω², γ)`, bounded first derivatives `(b_v, ∂_u b_v, D_y b_v, ∂_u Ω², D_y Ω², ∂_u γ, D_y γ)`,
  pointwise-in-`(u, ϑ)` transverse envelope `|χ| + ‖D_y χ‖ ≤ h_env(v)` (motivated by the pointwise
  bound Prop. 8.45(5) together with `(6.125)`) with `h_env ∈ C⁰ ∩ L¹(dv)` and
  `∫ |v| h_env(v)² dv < ∞`, and the cross-null transport bound `|∂_u χ| ≤ C_H (1 + |χ|)` (cf.
  Prop. 6.56 and Y. Li `hexagon:2612.01346v1` Prop. 5.2 eq. `(5.1)`).
  *Two analytic remarks on `hchart_regularity`:* (i) In Luk–Sbierski spacetimes, Prop. 8.45(5) and
  `(6.125)` also give `sup |v| |χ| < ∞` on compact `u`-ranges, so omitting `sup |v| h_env(v) < ∞`
  here is extra generality (handled via a fixed limiting test frame as in Lemma 8.55) rather than
  needed for Luk–Sbierski's interior bounds. (ii) Transverse derivatives `∂_v Ω²` and `∂_v b_v` are
  intentionally omitted: the Part 2 observer-momentum bound contracts the ambient chart vector field
  against the dual null pair `(∂_u, Ω⁻² L)` (`L = ∂_v + b_v`), where Koszul cancellation from
  `g(L, L) = 0` and `g(L, ∂_u) = -2 Ω²` eliminates `∂_v Ω²` and `∂_v b_v`, leaving only
  `∂_u Ω²`, `D_y Ω²`, `∂_u b_v`, `D_y b_v`, and `χ_incoming`.
- `f_mode`, `R_gamma`, `v_plus`, `ϑ_eq`, `Φ_inf`, `hproj_bounds` (§8.1 `(8.20)`–`(8.23)`, Lemma
  6.108 `(6.109)`, §8.2 Lemmas 8.31–8.32, Prop. 8.29 & `(8.33)`–`(8.36)`): five-mode `ℓ = 2`
  spin-`2` decomposition on `Γ` with finite unweighted `L²` energy, `s^{q_exp}`-weighted blow-up,
  `L²(Γ)` higher-mode remainder, and a **measure-dominating null projection** `Π = (v_plus, ϑ_eq)`
  converging at rate `u̲^{-δ_ang}` to a null-preserving measurable sphere map `Φ_inf` (note that
  `hproj_bounds` axiomatizes only longitudinal monotonicity/linear growth, pushforward Jacobian
  domination, and null-set preservation—not homeomorphism or bi-Lipschitz invertibility).
- `hf_CH_bianchi`, `hf_CH_regularity_and_riemann` (`(6.96)` with 2-sphere Sobolev embedding `(6.33)`,
  `(8.43)`, `(8.46)`, `(8.52)`–`(8.53)`, Prop. 8.54 p. 126 mixed `L²` estimates, Lemma 8.55, &
  §8.3 `(8.57)`–`(8.61)` pp. 128–129; note that Prop. 8.54 supplies mixed `L²` bounds and Remark
  8.56 states alternative analytic hypotheses for Lemma 8.55 rather than directly proving uniform
  `L^∞_{u̲}` derivative bounds, which in `arXiv:2604.04877v1` combine `(6.96)`/`(6.33)` with
  Section 8 transport): chartwise Gram–Schmidt renormalized incoming Weyl scalars `f_CH i` bounded in
  `L²_{u̲} ∩ L^∞_{u̲}` together with `∂_{u̲} f_CH i`, angular gradient envelope `g_grad ∈ L²_{u̲}`, and
  trace-free tidal curvature bridge to `CurvatureOperator.loweredRiemann` paired with the
  Ricci-trace integrability condition `|R₁₁ + R₂₂| ≤ R_sub(v) ∈ L¹(dv)` (`R₁₁ + R₂₂ = -Ric(E₄, E₄) = 0`
  in 4D vacuum).

## Mathematical Delta and Comparison Against Closest Prior Art

- **Exact delta beyond Y. Li (`hexagon:2612.01346v1`, Corollary 4.4) and
  `TruthMines/StrongCosmicCensorship`:** **Y. Li** (`hexagon:2612.01346v1`, Sections 2 & 4 p. 4,
  Theorems 4.1–4.2 & **Corollary 4.4**) explicitly treats both double-null shift conventions and
  proves local, **one-face**, field-equation-free `C⁰ ∩ W^{1,p}_loc` (`1 < p ≤ 2`) optical
  screen-current transfer and null exit-measure vanishing across **arbitrary compact screens
  including `S²`** whenever a.e.-label `L^p` shear divergence is supplied as an input (only Li's
  Theorem 4.6 and vacuum applications require a two-face product, and Propositions 5.3 & 6.3 and
  Corollary 6.2 construct pure-vacuum `S²` developments with exact spectrum `{1}`), while
  `TruthMines/StrongCosmicCensorship` (`UnpolarizedTidalPropagation.lean:816`, `README.md` ll.
  194–207) proved generatorwise curvature-to-shear `L^p` propagation on planar charts under
  `sup (-V) M_V < ∞` and explicitly flagged the Section 8 five-mode `S²` integral-to-pointwise gap.
  The specific contribution of this package is: (a) extracting a.e.-label `u̲^{q_tilde}`-weighted
  Weyl divergence on `S²` from the five-mode `ℓ = 2` spin-`2` spherical-harmonic lower bound across
  any measure-dominating null projection `Π` (`TidalShearPropagation.lean`), (b) propagating that
  Weyl blow-up to all-`p > 1` `L^p(dv)` divergence of the full fixed-label `χ_incoming` via a fixed
  limiting frame without `sup |v| h_env < ∞`, and (c) coupling to `S²` `A_p`-weighted screen-current
  exit-measure vanishing without `∂_v Ω²` or `∂_v b_v` assumptions via `(∂_u, Ω⁻² L)` Koszul
  cancellation (`HorizonExitNull.lean`).
- **Luk & Sbierski (`arXiv:2604.04877v1`, Theorems 1.2 & 4.38, Prop. 4.40) & Gurriaran
  (`arXiv:2603.17911`)**: establish `C^{0,1}_loc` (Lipschitz) inextendibility via compactly
  integrated square-curvature blow-up `(4.39)` and **Sbierski** (`arXiv:2409.18838v2`, Theorem 3.14).
  In 4D, a smooth nontrivial arc has zero `W^{1,s}` Sobolev capacity for **`1 < s ≤ 3`** and
  positive `W^{1,s}` Sobolev capacity for **`s > 3`** (**Kinnunen**, *Sobolev Spaces*, Theorem 4.18,
  `https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=106`), while even for `3 < s < ∞`
  a `C⁰ ∩ W^{1,s}_loc` extension lacks bounded Christoffel symbols (`Γ ∈ L^∞_loc`) required by
  single-geodesic tidal arguments (cf. Sbierski `arXiv:2409.18838v2` Remark 3.38 p. 20), so
  positive-measure exit-family control is needed throughout `1 < s < ∞`. Conversely, note that
  Luk–Sbierski Theorem 1.2(3) excludes **unconfined** Lipschitz extensions reached by even a single
  timelike curve with `lim u < u_f` (cf. **Galloway–Ling–Sbierski**, `arXiv:1704.00353`, Theorem 3.3,
  and **Sbierski**, `arXiv:2007.12049`, Prop. 2.11), whereas Part 2's global boundary conclusion
  `sphericalComponentFutureBoundary4 = ∅` is **more localized**, requiring the terminal connected
  component `connectedComponentIn (U_ext ∩ range ι) (γ s₀)` to stay in the collar with `u ≤ u₂ < u_f`.
- **OpenAI (`doi:10.83295/42jj-ered`, Sept 2026), Cameron–Sbierski (`arXiv:2609.05167`), &
  Shen–Song–Wan (`arXiv:2611.15318`)**: OpenAI proves local Baire-meagre `C⁰ ∩ W^{1,2}_loc` (`s = 2`)
  extendibility in a tenth-seminorm weighted smooth neighborhood of a fixed two-ended subextremal
  Kerr bridge (`0 < |𝔞| < M`); **Cameron & Sbierski** (`arXiv:2609.05167`, Theorem 1.1) and **Y. Li**
  (`hexagon:2612.01235v1`, `hexagon:2612.02652v1`) prove spherical-symmetry and plane-wave
  `C⁰ ∩ W^{1,s}_loc` (`s > 1`, sharp at `s = 1`) results; and **Shen, Song & Wan** (`arXiv:2611.15318`)
  analyze weak null singularities in spherically symmetric Einstein–Vlasov interiors. By contrast,
  `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility` is a deterministic, symmetry-free
  conditional `S²`-collar criterion covering all `1 < s ≤ ∞`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility

/-- Two-dimensional screen model space `ℝ²`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Continuous `W^{1,p}_loc` Extensions, Under-Graph Boundary Charts, and Global Hyperbolicity -/

/-- Distributional `W^{1,p}_loc` (`1 ≤ p ≤ ∞`) regularity of a continuous nondegenerate Lorentzian
metric `g_ext` across the maximal smooth atlas of `M_ext`. -/
def HasWeakChartDerivativesInLpLoc4 (p : ℝ≥0∞) {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) : Prop :=
  ∀ c : OpenPartialHomeomorph M_ext Vec4,
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M_ext →
    ∃ D : Fin 4 → Fin 4 → Fin 4 → Vec4 → ℝ,
      (∀ K : Set Vec4, IsCompact K → K ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          MemLp (D σ μ ν) p (volume.restrict K)) ∧
      (∀ φ : Vec4 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ c.target →
        ∀ σ μ ν : Fin 4,
          (∫ y : Vec4, cMetricInChart4 g_ext c y μ ν * (fderiv ℝ φ y (basisVec4 σ))) =
            -(∫ y : Vec4, D σ μ ν y * φ y))

/-- Proper `C⁰ ∩ W^{1,p}_loc` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into a connected
Hausdorff smooth four-manifold `M_ext` (imposing no symmetry, time-orientability, or field equation
on `(M_ext, g_ext)`). -/
structure IsProperC0W1pLocExtension4 (p : ℝ≥0∞) {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  toProperC0 : IsProperC0Extension4 g g_ext ι
  weak_w1p : HasWeakChartDerivativesInLpLoc4 p g_ext

/-- Adapted Lipschitz under-graph future boundary chart `U_< = {(t, x) ∈ (-ε₀, ε₀) × B(0, r) : t < f(x)}`
of a continuous Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` (Sbierski, *J. Diff. Geom.*
**108** (2018), Proposition 2.2): `U_< ⊆ c(range ι ∩ c.source)` while `graph f` is disjoint from
`range ι` (imposing no condition above `graph f`, so periodic ambient manifolds are permitted). -/
structure UnderGraphBoundaryChart4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) where
  c : OpenPartialHomeomorph M_ext Vec4
  hc_atlas : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M_ext
  ε₀ : ℝ
  r : ℝ
  L_lip : ℝ≥0
  f : Vec3 → ℝ
  hε₀_pos : 0 < ε₀
  hr_pos : 0 < r
  hf_lip : LipschitzWith L_lip f
  hbox_target : ∀ t ∈ Set.Icc (-ε₀) ε₀, ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    joinTimeSpatial4 t x ∈ c.target
  hf_bounds : ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    -ε₀ / 2 ≤ f x ∧ f x ≤ ε₀ / 2
  hunder_range : ∀ x ∈ Metric.ball (0 : Vec3) r, ∀ t ∈ Set.Ioo (-ε₀) (f x),
    c.symm (joinTimeSpatial4 t x) ∈ Set.range ι
  hgraph_exit : ∀ x ∈ Metric.ball (0 : Vec3) r,
    c.symm (joinTimeSpatial4 (f x) x) ∉ Set.range ι
  hdt_timelike : ∀ t ∈ Set.Icc (-ε₀) ε₀, ∀ x ∈ Metric.closedBall (0 : Vec3) r,
    cMetricInChart4 g_ext c (joinTimeSpatial4 t x) 0 0 < 0
  hdt_future : ∀ p : M, ι p ∈ c.source →
    spatialProj4 (c (ι p)) ∈ Metric.ball (0 : Vec3) r →
    -ε₀ < c (ι p) 0 → c (ι p) 0 < f (spatialProj4 (c (ι p))) →
    g_ext.form (ι p) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι p (T.field p))
      (AtlasChart.field c (basisVec4 0) (ι p)) < 0

/-- Global hyperbolicity of a 4D time-oriented Lorentzian spacetime `(M, g, T)`: strong causality
together with compactness of all causal diamonds `J⁺(p) ∩ J⁻(q)`. -/
structure IsGloballyHyperbolicSpacetime4 {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) : Prop where
  strongly_causal : T.StronglyCausal
  compact_diamonds : ∀ p q : M, IsCompact (T.causalDiamond p q)

/-! ### 2. Spherical Spin-`2` Cauchy-Horizon Collars (Post-Theorem 4.35 Double-Null Gauge & Section 8 Five-Mode Instability) -/

/-- Explicit smooth isometric embedding `ι_S2 : S2 → ℝ³` realizing `(S2, h_S2)` as the unit round
2-sphere `S² = Metric.sphere 0 1 ⊂ ℝ³`. -/
def IsUnitRoundTwoSphereEmbedding2 {S2 : Type*} [TopologicalSpace S2]
    [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) (ι_S2 : S2 → Vec3) : Prop :=
  ContMDiff 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec3) ∞ ι_S2 ∧
  Function.Injective ι_S2 ∧
  Set.range ι_S2 = Metric.sphere (0 : Vec3) 1 ∧
  (∀ y : S2, Function.Injective (mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec3) ι_S2 y)) ∧
  (∀ (y : S2) (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) y),
    let v₁ : Vec3 := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec3) ι_S2 y w₁
    let v₂ : Vec3 := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec3) ι_S2 y w₂
    h_S2.form y w₁ w₂ = inner ℝ v₁ v₂)

/-- The five `L²(S²) ≈ 1` orthonormal complex spin-`2`, `ℓ = 2` spherical harmonics
`Y^{[2]}_{m, 2}` (`m ∈ {-2, -1, 0, +1, +2}`, indexed by `Fin 5`) expressed in ambient Cartesian
coordinates `ξ = (x, y, z) ∈ S² ⊂ ℝ³` away from the poles `z = ±1` (matching Luk & Sbierski
`arXiv:2604.04877v1`, Section 2.7 eq. `(2.83)` and Section 8.2 eq. `(8.36)`). -/
def spin2SphericalHarmonicL2 (m : Fin 5) (ξ : Vec3) : ℂ :=
  let x : ℝ := ξ 0
  let y : ℝ := ξ 1
  let z : ℝ := ξ 2
  let ζ_eq : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  let ζ_bar : ℂ := (x : ℂ) - Complex.I * (y : ℂ)
  let c_pm2 : ℂ := (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)
  let c_pm1 : ℂ := (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)
  let c_0 : ℂ := ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ)
  match m.val with
  | 0 => c_pm2 * (((1 + z) / (1 - z) : ℝ) : ℂ) * ζ_bar ^ 2
  | 1 => c_pm1 * ((1 + z : ℝ) : ℂ) * ζ_bar
  | 2 => c_0 * ((x ^ 2 + y ^ 2 : ℝ) : ℂ)
  | 3 => c_pm1 * ((1 - z : ℝ) : ℂ) * ζ_eq
  | _ => c_pm2 * (((1 - z) / (1 + z) : ℝ) : ℂ) * ζ_eq ^ 2

/-- Regular Cauchy-horizon transverse coordinate `v(u̲) = -(2 κ_-)⁻¹ exp(-2 κ_- u̲) < 0`
(`dv / du̲ = exp(-2 κ_- u̲)`), matching Luk & Sbierski `arXiv:2604.04877v1`, Section 4.2.5. -/
def vOfUBar (κ_minus u_bar : ℝ) : ℝ :=
  -(2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar)

/-- Local Gram–Schmidt `γ`-orthonormal horizontal frame `(E₁, E₂)` on `T_ϑ S2` built from the
coordinate basis of a chart `e : OpenPartialHomeomorph S2 Vec2`, matching Luk & Sbierski
`arXiv:2604.04877v1`, Section 8.3 p. 127. -/
def gramSchmidtScreenBasis2 {S2 : Type*} [TopologicalSpace S2]
    [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    (γ : (ϑ : S2) → TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph S2 Vec2) (ϑ : S2) :
    TangentSpace 𝓘(ℝ, Vec2) ϑ × TangentSpace 𝓘(ℝ, Vec2) ϑ :=
  let b₁ : TangentSpace 𝓘(ℝ, Vec2) ϑ :=
    mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) e.symm (e ϑ) (EuclideanSpace.single 0 (1 : ℝ))
  let b₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ :=
    mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) e.symm (e ϑ) (EuclideanSpace.single 1 (1 : ℝ))
  let E₁ : TangentSpace 𝓘(ℝ, Vec2) ϑ := (Real.sqrt (γ ϑ b₁ b₁))⁻¹ • b₁
  let b₂_orth : TangentSpace 𝓘(ℝ, Vec2) ϑ := b₂ - (γ ϑ b₂ E₁) • E₁
  let E₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ := (Real.sqrt (γ ϑ b₂_orth b₂_orth))⁻¹ • b₂_orth
  (E₁, E₂)

/-- Incoming-shift optical collar. This part of the geometry is independent of
the mode decomposition, redshift coordinates and tidal lower bounds. -/
structure SphericalOpticalCollar4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) where
  ι_S2 : S2 → Vec3
  hS2_round : IsUnitRoundTwoSphereEmbedding2 h_S2 ι_S2
  u_min : ℝ
  u_f : ℝ
  δ₀ : ℝ
  hu_lt : u_min < u_f
  hδ₀_pos : 0 < δ₀
  collarSet : Set M
  hcollar_open : IsOpen collarSet
  Φ : ℝ → ℝ → S2 → M
  u_coord : M → ℝ
  v_coord : M → ℝ
  ϑ_coord : M → S2
  hΦ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec4) ∞
    (fun p : Vec2 × S2 => Φ (p.1 0) (p.1 1) p.2)
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hu_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ u_coord collarSet
  hv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ v_coord collarSet
  hϑ_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec2) ∞ ϑ_coord collarSet
  hΦ_mem : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    Φ u v ϑ ∈ collarSet
  hΦ_left_inv : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    let q := Φ u v ϑ
    u_coord q = u ∧ v_coord q = v ∧ ϑ_coord q = ϑ
  hΦ_right_inv : ∀ q ∈ collarSet,
    u_coord q ∈ Set.Ioo u_min u_f ∧ v_coord q ∈ Set.Ioo (-δ₀) 0 ∧
      Φ (u_coord q) (v_coord q) (ϑ_coord q) = q
  Ω_sq : ℝ → ℝ → S2 → ℝ
  b_v : ℝ → ℝ → (ϑ : S2) → TangentSpace 𝓘(ℝ, Vec2) ϑ
  γ_screen : ℝ → ℝ → (ϑ : S2) →
    TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] ℝ
  hΩ_pos : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2, 0 < Ω_sq u v ϑ
  hΩ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
    (fun p : Vec2 × S2 => Ω_sq (p.1 0) (p.1 1) p.2)
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hb_v_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞
    (fun p : Vec2 × S2 =>
      TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, Vec2)) Vec2 p.2 (b_v (p.1 0) (p.1 1) p.2))
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hγ_symm : ∀ (u v : ℝ) (ϑ : S2) (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ),
    γ_screen u v ϑ w₁ w₂ = γ_screen u v ϑ w₂ w₁
  hγ_pos : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    ∀ w : TangentSpace 𝓘(ℝ, Vec2) ϑ, w ≠ 0 → 0 < γ_screen u v ϑ w w
  hγ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2))
    (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
    (fun p : Vec2 × S2 =>
      TotalSpace.mk'
        (E := fun ϑ : S2 => TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] ℝ)
        (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) p.2 (γ_screen (p.1 0) (p.1 1) p.2))
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  flow_bv : ℝ → ℝ → ℝ → S2 → S2
  hflow_bv_smooth : ∀ v_ref ∈ Set.Ioo (-δ₀) 0,
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec2) ∞
      (fun p : Vec2 × S2 => flow_bv (p.1 0) v_ref (p.1 1) p.2)
      ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hflow_bv_id : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    flow_bv u v v ϑ = ϑ
  hflow_bv_trans : ∀ u ∈ Set.Ioo u_min u_f, ∀ v₁ ∈ Set.Ioo (-δ₀) 0,
    ∀ v₂ ∈ Set.Ioo (-δ₀) 0, ∀ v₃ ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    flow_bv u v₂ v₃ (flow_bv u v₁ v₂ ϑ) = flow_bv u v₁ v₃ ϑ
  hflow_bv_vel : ∀ u ∈ Set.Ioo u_min u_f, ∀ v_ref ∈ Set.Ioo (-δ₀) 0,
    ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    curveVelocity (I := 𝓘(ℝ, Vec2)) (fun s => flow_bv u v_ref s ϑ) v =
      b_v u v (flow_bv u v_ref v ϑ)
  /-- Double-null metric display following Theorem 4.35 (`L = ∂_v + b_v`, `N' = ∂_u`; cf. `(4.37)` for `e_4`). -/
  hmetric : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    let q := Φ u v ϑ
    let du_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ s v ϑ) u
    let dv_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ u s ϑ) v
    let ι_tan := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec4) (fun z => Φ u v z) ϑ
    let L_vec := dv_vec + ι_tan (b_v u v ϑ)
    g.form q L_vec L_vec = 0 ∧
    g.form q du_vec du_vec = 0 ∧
    g.form q L_vec du_vec = -2 * Ω_sq u v ϑ ∧
    (∀ w : TangentSpace 𝓘(ℝ, Vec2) ϑ,
      g.form q L_vec (ι_tan w) = 0 ∧ g.form q du_vec (ι_tan w) = 0) ∧
    (∀ w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ,
      g.form q (ι_tan w₁) (ι_tan w₂) = γ_screen u v ϑ w₁ w₂) ∧
    g.form q (T.field q) L_vec < 0 ∧
    g.form q (T.field q) du_vec < 0
  /-- Finite maximal-atlas chart cover of `S2` (e.g. the two stereographic charts `V₁' ∪ V₂' = S²`
  of Luk–Sbierski Section 4.2.5). -/
  k_charts : ℕ
  e_chart : Fin k_charts → OpenPartialHomeomorph S2 Vec2
  he_chart_atlas : ∀ i : Fin k_charts, e_chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec2) ∞ S2
  he_chart_cover : (⋃ i : Fin k_charts, (e_chart i).source) = Set.univ
  /-- Chartwise connection, first-order shift, pointwise-in-`(u, ϑ)` transverse envelope
  (Prop. 8.45(5) & `(6.125)`, omitting `∂_v Ω²` and `∂_v b_v` via `(∂_u, Ω⁻² L)` Koszul cancellation
  and omitting `sup |v| h_env < ∞` via fixed limiting frames), and cross-null transport bounds
  (Prop. 4.40 `(4.41)`–`(4.42)`, Prop. 6.56, Prop. 6.112 `(6.113)` & `(6.116)`, `(8.46)`, and
  Y. Li `hexagon:2612.01346v1` Prop. 5.2 eq. `(5.1)`). -/
  hchart_regularity : ∀ (i : Fin k_charts) (v₁ u₁' u₂' : ℝ) (K_ang : Set Vec2),
    -δ₀ < v₁ → v₁ < 0 → u_min < u₁' → u₁' ≤ u₂' → u₂' < u_f →
    IsCompact K_ang → K_ang ⊆ (e_chart i).target →
    ∃ (c_0 c_γ C_H : ℝ) (h_env : ℝ → ℝ),
      0 < c_0 ∧ 0 < c_γ ∧ 0 < C_H ∧
      ContinuousOn h_env (Set.Ico v₁ 0) ∧
      IntegrableOn h_env (Set.Ico v₁ 0) ∧
      IntegrableOn (fun v => |v| * (h_env v) ^ 2) (Set.Ico v₁ 0) ∧
      (∀ v ∈ Set.Ico v₁ 0, 1 ≤ h_env v) ∧
      let Ω_c : ℝ → ℝ → Vec2 → ℝ := fun u v y => Ω_sq u v ((e_chart i).symm y)
      let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u v y =>
        mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i) ((e_chart i).symm y)
          (b_v u v ((e_chart i).symm y))
      let γ_c : ℝ → ℝ → Vec2 → Fin 2 → Fin 2 → ℝ := fun u v y A B =>
        let dsymm := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i).symm y
        γ_screen u v ((e_chart i).symm y)
          (dsymm (EuclideanSpace.single A (1 : ℝ)))
          (dsymm (EuclideanSpace.single B (1 : ℝ)))
      let χ_c : ℝ → ℝ → Vec2 → Fin 2 → Fin 2 → ℝ := fun u v y A B =>
        let ϑ := (e_chart i).symm y
        let dsymm := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i).symm y
        let wA := dsymm (EuclideanSpace.single A (1 : ℝ))
        let wB := dsymm (EuclideanSpace.single B (1 : ℝ))
        (1 / 2 : ℝ) * (Ω_sq u v ϑ)⁻¹ * deriv (fun s =>
          let ϑ_s := flow_bv u v s ϑ
          let dφ := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (flow_bv u v s) ϑ
          γ_screen u s ϑ_s (dφ wA) (dφ wB)) v
      ∀ v ∈ Set.Ico v₁ 0, ∀ u ∈ Set.Icc u₁' u₂', ∀ y ∈ K_ang,
        c_0 ≤ Ω_c u v y ∧ Ω_c u v y ≤ C_H ∧
        (∀ w : Vec2,
          c_γ * ‖w‖ ^ 2 ≤ ∑ A : Fin 2, ∑ B : Fin 2, γ_c u v y A B * w A * w B ∧
          (∑ A : Fin 2, ∑ B : Fin 2, γ_c u v y A B * w A * w B) ≤ C_H * ‖w‖ ^ 2) ∧
        ‖bv_c u v y‖ ≤ C_H ∧
        ‖deriv (fun s_u => bv_c s_u v y) u‖ ≤ C_H ∧
        ‖fderiv ℝ (fun y' : Vec2 => bv_c u v y') y‖ ≤ C_H ∧
        |deriv (fun s_u => Ω_c s_u v y) u| ≤ C_H ∧
        ‖fderiv ℝ (fun y' : Vec2 => Ω_c u v y') y‖ ≤ C_H ∧
        ∀ A B : Fin 2,
          |deriv (fun s_u => γ_c s_u v y A B) u| ≤ C_H ∧
          ‖fderiv ℝ (fun y' : Vec2 => γ_c u v y' A B) y‖ ≤ C_H ∧
          |χ_c u v y A B| ≤ h_env v ∧
          ‖fderiv ℝ (fun y' : Vec2 => χ_c u v y' A B) y‖ ≤ h_env v ∧
          |deriv (fun s_u => χ_c s_u v y A B) u| ≤
            C_H * (1 + ∑ C : Fin 2, ∑ D : Fin 2, |χ_c u v y C D|)
  C_LC : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)
  hreg_LC : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ C_LC.toFun U
  htorsion_LC : C_LC.torsion = 0
  hcompat_LC : g.toPseudoRiemannianMetric.Compatible C_LC

/-- Conditional geometric-analytic Cauchy-horizon collar `(u_min, u_f)_u × (-δ₀, 0)_v × S2` in
`(M, g, T)` over a unit round 2-sphere `(S2, h_S2)` satisfying the double-null metric display
following Theorem 4.35, first-order shift and cross-null connection bounds, and five-mode complex
spin-`2`, `ℓ = 2` spherical-harmonic & Bianchi Grönwall estimates modeled on **Luk & Sbierski**
(`arXiv:2604.04877v1`). -/
structure SphericalSpin2CauchyHorizon4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) extends
    SphericalOpticalCollar4 g T h_S2 where
  κ_minus : ℝ
  u_bar0 : ℝ
  v1_plus : ℝ
  q_exp : ℝ
  δ_ang : ℝ
  hκ_pos : 0 < κ_minus
  hu_bar0_ge1 : 1 ≤ u_bar0
  hv1_plus_ge1 : 1 ≤ v1_plus
  hq_pos : 0 < q_exp
  hδ_ang_pos : 0 < δ_ang
  hv_in_collar : (2 * κ_minus)⁻¹ * Real.exp (-2 * κ_minus * u_bar0) < δ₀
  /-- Section 8.2 five-mode complex spin-2, `ℓ = 2` spherical-harmonic data on `Γ`. -/
  f_mode : Fin 5 → ℝ → ℂ
  R_gamma : ℝ → S2 → ℂ
  hf_mode_meas : ∀ m : Fin 5,
    AEStronglyMeasurable (f_mode m) (volume.restrict (Set.Ici v1_plus))
  hR_gamma_meas : AEStronglyMeasurable R_gamma.uncurry
    ((volume.restrict (Set.Ici v1_plus)).prod (ManifoldDivergence.metricVolumeMeasure h_S2))
  hf_mode_l2 : ∀ m : Fin 5,
    ∫⁻ s in Set.Ici v1_plus, (‖f_mode m s‖₊ : ℝ≥0∞) ^ 2 < ⊤
  hf_mode_blowup :
    ∫⁻ s in Set.Ici v1_plus,
      ENNReal.ofReal (Real.rpow s q_exp) * ∑ m : Fin 5, (‖f_mode m s‖₊ : ℝ≥0∞) ^ 2 = ⊤
  hR_gamma_l2 :
    ∫⁻ p, ENNReal.ofReal (Real.rpow p.1 q_exp) * (‖R_gamma p.1 p.2‖₊ : ℝ≥0∞) ^ 2
      ∂((volume.restrict (Set.Ici v1_plus)).prod (ManifoldDivergence.metricVolumeMeasure h_S2)) < ⊤
  /-- Section 8.1 measure-dominating null projection `Π(u̲, ϑ) = (v_plus u̲ ϑ, ϑ_eq u̲ ϑ)` and
  null-preserving limiting sphere map `Φ_inf : S2 → S2` with `u̲^{-δ_ang}` angular convergence
  (`(8.20)`–`(8.23)` & Lemma 6.108 `(6.109)`; homeomorphism or bi-Lipschitz invertibility is not
  required). -/
  v_plus : ℝ → S2 → ℝ
  ϑ_eq : ℝ → S2 → S2
  Φ_inf : S2 → S2
  hproj_meas : Measurable (fun p : ℝ × S2 => (v_plus p.1 p.2, ϑ_eq p.1 p.2))
  hΦ_inf_meas : Measurable Φ_inf
  hv_plus_c1 : ∀ ϑ : S2, ContDiffOn ℝ 1 (fun s => v_plus s ϑ) (Set.Ici u_bar0)
  hv_plus_init : ∀ ϑ : S2, v1_plus ≤ v_plus u_bar0 ϑ
  hproj_bounds : ∃ (c_v C_v c_lin C_lin C_Φ C_jac : ℝ),
    0 < c_v ∧ c_v ≤ C_v ∧ 0 < c_lin ∧ c_lin ≤ C_lin ∧ 0 < C_Φ ∧ 0 < C_jac ∧
    (∀ u_bar ≥ u_bar0, ∀ ϑ : S2,
      c_v ≤ deriv (fun s => v_plus s ϑ) u_bar ∧
      deriv (fun s => v_plus s ϑ) u_bar ≤ C_v ∧
      c_lin * u_bar ≤ v_plus u_bar ϑ ∧
      v_plus u_bar ϑ ≤ C_lin * u_bar ∧
      ‖ι_S2 (ϑ_eq u_bar ϑ) - ι_S2 (Φ_inf ϑ)‖ ≤ C_Φ * Real.rpow u_bar (-δ_ang)) ∧
    (∀ E : Set S2, MeasurableSet E →
      ManifoldDivergence.metricVolumeMeasure h_S2 E = 0 →
      ManifoldDivergence.metricVolumeMeasure h_S2 (Φ_inf ⁻¹' E) = 0) ∧
    (∀ g_aux : ℝ × S2 → ℝ≥0∞, Measurable g_aux →
      (∫⁻ p, g_aux (v_plus p.1 p.2, ϑ_eq p.1 p.2)
        ∂((volume.restrict (Set.Ici u_bar0)).prod
          (ManifoldDivergence.metricVolumeMeasure h_S2))) ≤
      ENNReal.ofReal C_jac *
        (∫⁻ q, g_aux q
          ∂((volume.restrict (Set.Ici v1_plus)).prod
            (ManifoldDivergence.metricVolumeMeasure h_S2))))
  /-- Section 8.2–8.3 chartwise renormalized incoming Weyl scalars `f_CH`, frame comparison &
  Bianchi Grönwall transfer `(8.43)` & `(8.52)`–`(8.53)`, `L² ∩ L^∞` regularity (`(6.96)`/`(6.33)`,
  `(8.46)`, Prop. 8.54 p. 126 mixed `L²` bounds, Lemma 8.55, & `(8.60)`–`(8.61)`), and
  `CurvatureOperator.loweredRiemann` bridge `(8.57)`–`(8.59)` with null Ricci-trace `L¹(dv)`
  integrability `|R₁₁ + R₂₂| ≤ R_sub`. -/
  f_CH : Fin k_charts → ℝ → ℝ → S2 → ℂ
  hf_CH_bianchi : ∀ (i : Fin k_charts), ∀ u ∈ Set.Ioo u_min u_f,
    ∃ (c_tr : ℝ) (E_bianchi : ℝ → S2 → ℝ),
      0 < c_tr ∧
      Measurable E_bianchi.uncurry ∧
      (∫⁻ p, ENNReal.ofReal (Real.rpow p.1 q_exp) * ENNReal.ofReal ((E_bianchi p.1 p.2) ^ 2)
        ∂((volume.restrict (Set.Ici u_bar0)).prod
          (ManifoldDivergence.metricVolumeMeasure h_S2)) < ⊤) ∧
      ∀ u_bar ≥ u_bar0, ∀ ϑ ∈ (e_chart i).source,
        |(ι_S2 (ϑ_eq u_bar ϑ)) 2| < 1 →
        0 ≤ E_bianchi u_bar ϑ ∧
        ‖(∑ m : Fin 5,
            f_mode m (v_plus u_bar ϑ) * spin2SphericalHarmonicL2 m (ι_S2 (ϑ_eq u_bar ϑ))) +
          R_gamma (v_plus u_bar ϑ) (ϑ_eq u_bar ϑ)‖ ≤
          c_tr⁻¹ * ‖f_CH i u u_bar ϑ‖ + E_bianchi u_bar ϑ
  hf_CH_regularity_and_riemann : ∀ (i : Fin k_charts), ∀ u ∈ Set.Ioo u_min u_f,
    (∀ ϑ ∈ (e_chart i).source,
      ContDiffOn ℝ 1 (fun s => f_CH i u s ϑ) (Set.Ici u_bar0) ∧
      (∫⁻ s in Set.Ici u_bar0, (‖f_CH i u s ϑ‖₊ : ℝ≥0∞) ^ 2 < ⊤) ∧
      (∫⁻ s in Set.Ici u_bar0,
        (‖deriv (fun τ => f_CH i u τ ϑ) s‖₊ : ℝ≥0∞) ^ 2 < ⊤)) ∧
    ∀ K_ang : Set Vec2, IsCompact K_ang → K_ang ⊆ (e_chart i).target →
      ∃ (c_ab C_ab : ℝ) (a_pos : ℝ → S2 → ℝ) (g_grad R_sub : ℝ → ℝ),
        0 < c_ab ∧ c_ab ≤ C_ab ∧
        AEStronglyMeasurable g_grad (volume.restrict (Set.Ici u_bar0)) ∧
        AEStronglyMeasurable R_sub (volume.restrict (Set.Ico (vOfUBar κ_minus u_bar0) 0)) ∧
        (∫⁻ s in Set.Ici u_bar0, ENNReal.ofReal ((g_grad s) ^ 2) < ⊤) ∧
        (∫⁻ v in Set.Ico (vOfUBar κ_minus u_bar0) 0, ENNReal.ofReal (R_sub v) < ⊤) ∧
        ContinuousOn (fun q : ℝ × Vec2 => a_pos q.1 ((e_chart i).symm q.2))
          (Set.Ici u_bar0 ×ˢ K_ang) ∧
        ∀ u_bar ≥ u_bar0, ∀ y ∈ K_ang,
          let ϑ := (e_chart i).symm y
          let v := vOfUBar κ_minus u_bar
          let q := Φ u v ϑ
          let dv_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ u s ϑ) v
          let ι_tan := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec4) (fun z => Φ u v z) ϑ
          let L_vec := dv_vec + ι_tan (b_v u v ϑ)
          let E₄ := (Ω_sq u v ϑ)⁻¹ • L_vec
          let gs := gramSchmidtScreenBasis2 (γ_screen u v) (e_chart i) ϑ
          let E₁ := ι_tan gs.1
          let E₂ := ι_tan gs.2
          let R_eval := (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric
            C_LC hreg_LC htorsion_LC q).eval
          let R₁₁ : ℝ := R_eval E₄ E₁ E₄ E₁
          let R₂₂ : ℝ := R_eval E₄ E₂ E₄ E₂
          let R₁₂ : ℝ := R_eval E₄ E₁ E₄ E₂
          let psi_tf : ℂ := ((-(1 / 2 : ℝ) * (R₁₁ - R₂₂) : ℝ) : ℂ) - Complex.I * (R₁₂ : ℂ)
          0 ≤ g_grad u_bar ∧
          0 ≤ R_sub v ∧
          c_ab ≤ a_pos u_bar ϑ ∧ a_pos u_bar ϑ ≤ C_ab ∧
          ‖f_CH i u u_bar ϑ‖ ≤ C_ab ∧
          ‖deriv (fun τ => f_CH i u τ ϑ) u_bar‖ ≤ C_ab ∧
          ContDiffAt ℝ 1 (fun y' : Vec2 => f_CH i u u_bar ((e_chart i).symm y')) y ∧
          ‖fderiv ℝ (fun y' : Vec2 => f_CH i u u_bar ((e_chart i).symm y')) y‖ ≤ g_grad u_bar ∧
          |R₁₁ + R₂₂| ≤ R_sub v ∧
          ‖psi_tf - ((Real.exp (4 * κ_minus * u_bar) * a_pos u_bar ϑ : ℝ) : ℂ) *
            f_CH i u u_bar ϑ‖ ≤ R_sub v

/-- Intrinsic incoming null second fundamental form `χ = ½ Ω⁻² ℒ_L γ` along `L = ∂_v + b_v` on a
`SphericalOpticalCollar4`. -/
def SphericalOpticalCollar4.χ_incoming
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalOpticalCollar4 g T h_S2) (u v : ℝ) (ϑ : S2)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ) : ℝ :=
  (1 / 2 : ℝ) * (H.Ω_sq u v ϑ)⁻¹ * deriv (fun s =>
    let ϑ_s := H.flow_bv u v s ϑ
    let dφ := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (H.flow_bv u v s) ϑ
    H.γ_screen u s ϑ_s (dφ w₁) (dφ w₂)) v

/-- The incoming second fundamental form on the five-mode subclass. -/
abbrev SphericalSpin2CauchyHorizon4.χ_incoming
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (u v : ℝ) (ϑ : S2)
    (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ) : ℝ :=
  H.toSphericalOpticalCollar4.χ_incoming u v ϑ w₁ w₂

/-- Boundary-chart spatial parameters `x ∈ B(0, r)` whose vertical exit curve `(t, x)` (`t ↑ f(x)`)
approaches the spherical Cauchy horizon `CH⁺ = {v = 0, u ∈ (u_min, u_f)}` of `H`. -/
def opticalHorizonExitSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalOpticalCollar4 g T h_S2) : Set Vec3 :=
  {x ∈ Metric.ball (0 : Vec3) B.r |
    ∃ (t₀ u_lim : ℝ) (ϑ_lim : S2) (γ_exit : ℝ → M),
      -B.ε₀ < t₀ ∧ t₀ < B.f x ∧ u_lim ∈ Set.Ioo H.u_min H.u_f ∧
      (∀ t ∈ Set.Ico t₀ (B.f x),
        γ_exit t ∈ H.collarSet ∧ ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t x)) ∧
      Filter.Tendsto (fun t => H.v_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds 0) ∧
      Filter.Tendsto (fun t => H.u_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds u_lim) ∧
      Filter.Tendsto (fun t => H.ϑ_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds ϑ_lim)}

/-- Component-confined Cauchy-horizon future boundary points `p_ext ∈ futureBoundary4 g T g_ext ι`:
points reached by a smooth future-timelike curve `γ` whose terminal connected ambient component
`connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀)` around `p_ext ∈ U_ext` lies inside
`H.collarSet` strictly below the future null boundary `H_q = {u = u_f}` (`u ≤ u₂ < u_f`, imposing
zero condition on disconnected ambient re-entry components above the boundary graph). -/
def opticalComponentFutureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalOpticalCollar4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ (γ : ℝ → M_ext) (U_ext : Set M_ext) (s₀ u₂ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      IsOpen U_ext ∧ p_ext ∈ U_ext ∧
      s₀ ∈ Set.Ico (0 : ℝ) 1 ∧ u₂ < H.u_f ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico s₀ 1, γ s ∈ U_ext) ∧
      connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀) ⊆
        ι '' {q ∈ H.collarSet | H.u_coord q ≤ u₂}}

/-! ### 3. Main Theorem Specification -/

/-- Boundary-chart spatial parameters `x ∈ B(0, r)` whose vertical exit curve `(t, x)` (`t ↑ f(x)`)
approaches the spherical Cauchy horizon `CH⁺ = {v = 0, u ∈ (u_min, u_f)}` of `H`. -/
def sphericalHorizonExitSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) : Set Vec3 :=
  opticalHorizonExitSet4 B H.toSphericalOpticalCollar4

/-- Component-confined Cauchy-horizon future boundary points `p_ext ∈ futureBoundary4 g T g_ext ι`:
points reached by a smooth future-timelike curve `γ` whose terminal connected ambient component
`connectedComponentIn (U_ext ∩ Set.range ι) (γ s₀)` around `p_ext ∈ U_ext` lies inside
`H.collarSet` strictly below the future null boundary `H_q = {u = u_f}` (`u ≤ u₂ < u_f`, imposing
zero condition on disconnected ambient re-entry components above the boundary graph). -/
def sphericalComponentFutureBoundary4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  opticalComponentFutureBoundary4 g T H.toSphericalOpticalCollar4 g_ext ι

/-- **Main Claim — Component-Confined Conditional Five-Mode Extraction Criterion for Spherical
Spin-`2` Cauchy Horizons in `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) and `W^{1,1}_loc`
Satisfiability Witness**:
1. (*Five-Mode Spin-`2` Fixed-Label Extraction & All-`s > 1` Component-Confined Sobolev
   Obstruction*): For any 4D time-oriented Lorentzian manifold `(M, g, T)` and any spherical `S²`
   Cauchy-horizon collar `H : SphericalSpin2CauchyHorizon4 g T h_S2`:
   - there exists `q_tilde ∈ (0, H.q_exp]` such that for **every** `u ∈ (H.u_min, H.u_f)` and
     **`metricVolumeMeasure h_S2`-almost every angular label `ϑ ∈ S2`**, the `u̲^{q_tilde}`-weighted
     renormalized incoming Weyl energy diverges (`= ⊤`) on every chart containing `ϑ`, and for
     **every** real exponent `1 < p` there exist `v₁ ∈ (-H.δ₀, 0)` and `w₁, w₂ ∈ T_ϑ S2` such that
     the full incoming null second fundamental form `H.χ_incoming` at fixed label `ϑ` satisfies
     `∫⁻_{v ∈ [v₁, 0)} |H.χ_incoming u v ϑ w₁ w₂|^p dv = ⊤`;
   - for **every** `s : ℝ≥0∞` with `1 < s` (in particular `s = 2`, Christodoulou's
     `C⁰ ∩ W^{1,2}_loc`) and **every** proper `C⁰ ∩ W^{1,s}_loc` Lorentzian extension
     `ι : (M, g) ↪ (M_ext, g_ext)`, `volume (sphericalHorizonExitSet4 B H) = 0` on every adapted
     Lipschitz under-graph future boundary chart `B`, and when `(M, g, T)` is globally hyperbolic,
     the component-confined future boundary `sphericalComponentFutureBoundary4 g T H g_ext ι` is
     empty (`= ∅`).
2. (*Satisfiability & Sharp `s = 1` (`C⁰ ∩ W^{1,1}_loc`) Threshold Check*): There exist a
   globally hyperbolic 4D smooth Lorentzian spacetime `(M, g, T)` over a unit round 2-sphere
   `(S2, h_S2)` (constructed without imposing the full Einstein vacuum equations `Ric(g) = 0`,
   verifying `R₁₁ + R₂₂ = -Ric(E₄, E₄) ≡ 0`), an explicit collar
   `H : SphericalSpin2CauchyHorizon4 g T h_S2`, and a proper `C⁰ ∩ W^{1,1}_loc` Lorentzian
   extension `(M_ext, g_ext, ι)` (`s = 1`) for which
   `(sphericalComponentFutureBoundary4 g T H g_ext ι).Nonempty`. -/
def Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (S2 : Type) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
    (H : SphericalSpin2CauchyHorizon4 g T h_S2),
    (∃ q_tilde ∈ Set.Ioc (0 : ℝ) H.q_exp,
      ∀ u ∈ Set.Ioo H.u_min H.u_f,
        ∀ᵐ ϑ ∂(ManifoldDivergence.metricVolumeMeasure h_S2),
          (∀ i : Fin H.k_charts, ϑ ∈ (H.e_chart i).source →
            ∫⁻ u_bar in Set.Ici H.u_bar0,
              ENNReal.ofReal (Real.rpow u_bar q_tilde) *
                (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2 = ⊤) ∧
          (∀ p : ℝ, 1 < p →
            ∃ (v₁ : ℝ) (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ),
              -H.δ₀ < v₁ ∧ v₁ < 0 ∧
              ∫⁻ v in Set.Ico v₁ 0,
                ENNReal.ofReal (Real.rpow |H.χ_incoming u v ϑ w₁ w₂| p) = ⊤)) ∧
    (∀ (s : ℝ≥0∞), (1 : ℝ≥0∞) < s →
      ∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
        [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0W1pLocExtension4 s g g_ext ι →
        (∀ B : UnderGraphBoundaryChart4 g T g_ext ι,
          volume (sphericalHorizonExitSet4 B H) = 0) ∧
        (IsGloballyHyperbolicSpacetime4 g T →
          sphericalComponentFutureBoundary4 g T H g_ext ι = ∅))) ∧
  (∃ (M : Type) (tsM : TopologicalSpace M),
    letI : TopologicalSpace M := tsM
    ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
      letI : ChartedSpace Vec4 M := csM
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
        (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
        (S2 : Type) (tsS : TopologicalSpace S2),
        letI : TopologicalSpace S2 := tsS
        ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
          (_ : ConnectedSpace S2) (_ : CompactSpace S2)
          (csS : ChartedSpace Vec2 S2),
          letI : ChartedSpace Vec2 S2 := csS
          ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2)
            (msS : MeasurableSpace S2),
            letI : MeasurableSpace S2 := msS
            ∃ (_ : BorelSpace S2)
              (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
              (H : SphericalSpin2CauchyHorizon4 g T h_S2)
              (M_ext : Type) (tsE : TopologicalSpace M_ext),
              letI : TopologicalSpace M_ext := tsE
              ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                letI : ChartedSpace Vec4 M_ext := csE
                ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
                  (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
                  IsGloballyHyperbolicSpacetime4 g T ∧
                  IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                  (sphericalComponentFutureBoundary4 g T H g_ext ι).Nonempty)

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
