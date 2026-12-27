module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Completeness
public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Type-Closed Meridional-Drift Pre-Compensated Short-Pulse Collapse and Penrose Future Null Geodesic Incompleteness for Twisted 4D Pure-Vacuum `C^{1,s}` Naked-Singularity Collars

This module specifies `Claim.twisted_vacuum_c1s_below_threshold_collapse`, addressing
**Shlapentokh-Rothman** (*C. R. Mécanique* **353** (2025), 379–410, §4.5 Open Question 1, p. 405;
*Ann. of Math.* **201** (2025), `arXiv:2204.09891`, Theorem 1.3, Definition 18.4, Lemmas 18.3–18.7,
Propositions 18.1–18.3, & Theorem 18.1) and **Rodnianski & Shlapentokh-Rothman** (*Ann. of Math.*
**198**(1) (2023), 231–391, `arXiv:1912.08478`, Theorem 1.1, Definition 3.1, Remark 3.2 eq. `(3.2)`,
& Lemmas 4.8–4.10) on the below-threshold gravitational collapse of twisted `κ`-self-similar
four-dimensional pure Einstein vacuum (`Ric(g) = 0`, `Λ = 0`) `C^{1,s}` naked-singularity collars
across the `div_{S²}((-u) b) = +ν_eq`-corrected Hölder regularity regime
`0 ≤ α < (2κ - (m + 1/2) ν_eq) / (1 - 2κ)` (converging to the full threshold `2κ / (1 - 2κ)` as the
polar cutoff scale `γ_SR → 0`, where `c_drift γ_SR² κ ≤ ν_eq ≤ 16 γ_SR² κ` is Shlapentokh-Rothman's
metric-bound equatorial meridional drift rate from `arXiv:2204.09891`, Lemma 18.3 eqs. `(644)–(645)`
and `arXiv:1912.08478`, Lemma 3.2 eqs. `(3.6)` & `(3.9)–(3.10)`).

## Specification Contract, Source-Correspondence Table, and Scope

1. **SR Quantifier Order and Strict Metric Binding of `ν_eq` and Azimuthal Twist (`TwistedSRGluedCollar4`)**:
   Outer background parameters `(N_bg, γ_SR, C_hor, c_twist, c_drift)` (`12 ≤ N_bg`,
   `0 < γ_SR ≤ 1/8`, `1 ≤ C_hor`, `0 < c_twist ≤ C_hor`, `0 < c_drift ≤ 16`) are quantified
   *prior* to choosing the twist smallness threshold `ε₀ > 0` (`C_hor * ε₀ ≤ c_twist / 4`), matching
   the quantifier dependency of `arXiv:2204.09891` Theorem 1.3 (`0 < ε ≪ γ_SR ≪ 1`). Along the
   horizon `H = {v̂ = 0}`, `h_horizon_null` sets `I_u = 0` and `I_ang = 0`, so
   `b_shift(u, 0, X, Y) = -(g_ang(u, 0, X, Y))⁻¹ g_{0, A}(u, 0, X, Y)` is algebraically determined
   by `bg.metric` alone. Both the azimuthal twist lower bound `(c_twist / 2) ε ≤ ‖(-u) b_shift‖₂`
   on `r² ∈ [2/3, 8/9]` and the chart-invariant radial-shift meridional drift law
   `(-u)(X b_0 + Y b_1) = -(ν_eq / 4)(1 - r⁴) + O(ε^{5/2} + (|v̂|/(-u))^{s_bg})` for `4 γ_SR² ≤ r² < 4`
   (where `X(-Y) + Y(X) ≡ 0` cancels `b^φ` identically, converting into `dy/ds = ν_eq y + O(ε^{5/2})`
   in `y = ±(1 - r²)/(1 + r²)` and contributing `div_{S²}((-u) b) = +ν_eq` to the horizon incoming
   expansion `(-u)(-θ_{3,bg}(u, 0)) = 2 - ν_eq + O(ε^{5/2})` on `r² ∈ [1/13, 2]`) are strictly bound
   to `bg.metric`. In particular, for **every** active twisted collar `bg` (`bg.ε ≤ ε₀`), no `bg0`
   with `bg0.ν_eq = 0` can share `bg.metric`.
   - `hκ_bounds`, `hs_bounds` ↔ `arXiv:1912.08478` Lemma 4.8 eq. `(4.28)` & Remark 3.2 eq. `(3.2)`,
     `arXiv:2204.09891` Theorem 1.3 (`0 < s_bg < 2κ/(1 - 2κ)` across `v̂ = 0`);
   - `h_off_horizon_reg`, `h_c1_across_horizon`, `h_c1s_collar` ↔ `arXiv:2204.09891` Lemma 18.6 eq.
     `(679)`, Propositions 18.1–18.3, & Theorem 18.1 (`C¹` across `v̂ = 0`, finite `C^{N_bg}` in
     double-null coordinates on `{v̂ < 0}` and `{v̂ > 0}`);
   - `h_kappa_self_similar_horizon` ↔ `arXiv:2204.09891` Definition 18.4 (`|B_azim| ≤ C_hor` on
     `[γ_SR², 4 - γ_SR²]`), Lemma 18.3 eqs. `(644)–(645)` (equatorial meridional drift `ν_eq`), &
     Lemma 18.6 / Proposition 18.1 (two-sided signed directional lapse `I_u + b·I_ang = (κ/(-u)) v̂ +
     O((-u)⁻¹ |v̂|^{3/2})` required by `C¹` continuity of `∂_{v̂} g_{uu}` across `v̂ = 0`).
2. **Constructive Outgoing-Cone Characteristic Data (`Part 1`), Type-Closed 4D Pure-Vacuum Strip
   Collapse (`Part 2`), and Global Penrose Null Incompleteness (`Part 3`)**:
   - **Part 1** constructs explicit meridional-drift pre-compensated free characteristic outgoing-cone
     data `g_free` on `{u = -1}` for both interior (`v̂ ∈ [-2δ, -δ] ⊂ {v̂ < 0}`, prior to `H = {v̂ = 0}`)
     and exterior (`v̂ ∈ [δ, 2δ] ⊂ {v̂ > 0}`) pulses, perturbing only the unconstrained unimodular
     conformal screen metric `unimodularScreen2` (`det γ_f = det bg.g_ang`) inside
     `[v_in + δ/4, v_out - δ/4]`, agreeing identically with `bg.metric` outside that sub-interval
     and on both polar caps `{r² ≤ 4 γ_SR²}`, bounding `C²_{S²}` screen perturbations by `1/128` even
     at `m = 0`, carrying non-zero gauge-invariant intrinsic outgoing shear perturbation
     `outgoingTraceFreeShear2 g_free - outgoingTraceFreeShear2 bg.metric` (whose `O(ε⁻¹)` background
     cross-term is suppressed via Cauchy–Schwarz without requiring impossible covariant zero mean on
     expanding backgrounds), and achieving `< η` smallness in `C^{1,α}_{v̂} C^m_{S²}` for all
     `0 ≤ α < (2κ - (m + 1/2) ν_eq)/(1 - 2κ)`.
   - **Part 2** closes the exact 10-component 4D pure-vacuum equations (`chartRicci4 (g b) = 0`, at
     finite `C^{N_bg - 4}` double-null regularity) and the causal-past / initial-conformal-cone
     identity (`g = bg.metric` for `v̂ ≤ C_1.V_in` across `u ∈ [-1, u_top)` and
     `unimodularScreen2 (g_ang_s) = unimodularScreen2 (outgoingSphereMetric2 g_free)` on
     `{u = -1, v̂ ∈ [v_in, v_out]}`) on a single characteristic strip spacetime `(U_strip, g, T)`
     (`ShortPulseVacuumStripDevelopment4`, imposing scale-weighted background-proximity and angular
     torsion perturbation upper bounds analogous to `VacuumCharacteristicRigidity`'s `ScreenLayer`
     with **no** assumed lower bound on outgoing shear `|χ̂|` and **no** assumed upper bound on
     outgoing expansion `tr χ` inside `(C_1, C_2]`), proving directly from `chartRicci4 = 0` that `g`
     forms an explicit closed spacelike strictly trapped 2-sphere `S_trap ≅ S²`
     (`IsClosedTrappedSphere4 strip.metric strip.T_s strip.C_2 S_trap`, `θ_out < 0 ∧ θ_in < 0`
     everywhere on `S²`) on `C_2` prior to `{u = 0}`. Unconditional local 4D characteristic wave
     existence and `H^k(S²)` angular source persistence from `(bg, g_free)` onto
     `ShortPulseVacuumStripDevelopment4` (via **Luk**, *IMRN* 2012, Theorem 1), as well as enclosing
     MOTS existence outside `S_trap` (via **Andersson & Metzger**, *Commun. Math. Phys.* **290**
     (2009), Theorems 3.1 & 4.1), are external PDE existence results and are neither assumed as
     axioms nor claimed here.
   - **Part 3** proves unconditionally on `TruthMines.Core.Geometry.Lorentzian` that **every**
     noncompact-Cauchy globally hyperbolic `C^∞` 4D pure-vacuum extension `(M, G, T_M)` (`G.IsVacuum`)
     of any two-chart `S²` collar carrying `IsClosedTrappedSphere4` is **future null geodesically
     incomplete** (`¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T_M`).
   - **Part 4** certifies non-vacuity across all three tiers: (4a) active metric-bound twisted
     collar inhabitants (`bg.IsActivelyTwisted`) for all `0 < ε ≤ ε₀` together with formal
     refutation of `ν_eq := 0`; (4b)(i) joint 10-component 4D pure-vacuum (`chartRicci4 = 0`) flat
     Minkowski inhabitant of both `TwistedSRGluedCollar4` and `ShortPulseVacuumStripDevelopment4`
     alongside (4b)(ii) an active twisted (`κ > 0, ν_eq > 0, c_twist = 1/16`) short-pulse optical
     focusing witness solving `chartRicci4 1 1 = 0` and forming `IsClosedTrappedSphere4`; and (4c)
     an exact non-flat 4D pure-vacuum (`chartRicci4 = 0`, `chartRiemann4 ≠ 0`, & `G.IsVacuum`)
     global collapse witness from an untrapped asymptotically flat outgoing cone `{u = -1}` to
     `IsClosedTrappedSphere4` and `¬ FutureNullGeodesicallyComplete`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology BigOperators

namespace TruthMines.Results.TwistedVacuumC1sCollapse

open TruthMines.Core.Geometry.Lorentzian

/-! ### 1. Global Two-Chart Stereographic `S²` Atlas and 4D Coordinate Curvature -/

/-- Four-dimensional Euclidean model space `ℝ⁴` for `(u, v̂, X, Y)`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional Euclidean model space `ℝ²` for stereographic coordinates `(X, Y)`. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Matrix-valued covariant `(0, 2)` tensor components on `Vec4`. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Two-chart `S²` family of covariant `(0, 2)` tensor components (`false` = North stereographic
chart covering `S² \ {S}`, `true` = South stereographic chart covering `S² \ {N}`). -/
abbrev TwoChartSym2Field4 : Type := Bool → Sym2Field4

/-- Standard unit basis vector `e_μ ∈ ℝ⁴`. -/
def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Construct a coordinate vector `(u, v̂, X, Y) ∈ Vec4`. -/
def coord4 (u vhat X Y : ℝ) : Vec4 :=
  WithLp.toLp 2 (fun i : Fin 4 =>
    match i with
    | 0 => u
    | 1 => vhat
    | 2 => X
    | 3 => Y)

/-- Stereographic chart disk `X² + Y² < 4` (radius `2`, strictly containing the closed unit
hemisphere `X² + Y² ≤ 1`). -/
def inStereoDisk2 (X Y : ℝ) : Prop :=
  X ^ 2 + Y ^ 2 < 4

/-- Open stereographic disk in `Vec2 = ℝ²`. -/
def stereoDiskSet2 : Set Vec2 :=
  {p : Vec2 | inStereoDisk2 (p 0) (p 1)}

/-- Stereographic closed unit hemisphere `X² + Y² ≤ 1` (North and South closed unit disks cover
all of `S²`). -/
def inClosedUnitDisk2 (X Y : ℝ) : Prop :=
  X ^ 2 + Y ^ 2 ≤ 1

/-- Stereographic overlap annulus `1 / 4 < X² + Y² < 4` on which North and South charts glue. -/
def inStereoAnnulus2 (X Y : ℝ) : Prop :=
  1 / 4 < X ^ 2 + Y ^ 2 ∧ X ^ 2 + Y ^ 2 < 4

/-- Orientation-preserving conformal stereographic involution `(X, Y) ↦ (X / r², -Y / r²)` on
`S² \ {N, S}`. -/
def stereoInv2 (X Y : ℝ) : ℝ × ℝ :=
  let r2 := X ^ 2 + Y ^ 2
  (X / r2, -Y / r2)

/-- Four-dimensional North/South chart transition `(u, v̂, X, Y) ↦ (u, v̂, X / r², -Y / r²)`. -/
def stereoTransition4 (x : Vec4) : Vec4 :=
  let p := stereoInv2 (x 2) (x 3)
  coord4 (x 0) (x 1) p.1 p.2

/-- Jacobian matrix `J^α_μ = ∂_μ (stereoTransition4^α)` of the stereographic 4D transition. -/
def stereoJacobian4 (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun α μ => Coordinate.partialAlong basisVec4 μ (fun z => stereoTransition4 z α) x

/-- Standard unit round `S²` metric `4 (dX² + dY²) / (1 + X² + Y²)²` in stereographic coordinates. -/
def roundS2Metric2 (X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let cf := 4 / (1 + X ^ 2 + Y ^ 2) ^ 2
  fun A B => if A = B then cf else 0

/-- Lorentzian index-one signature `(-, +, +, +)` of a symmetric `4 × 4` matrix `A`: existence of a
timelike vector `t` (`tᵀ A t = -1`) whose `A`-orthogonal complement is strictly positive-definite
(matching `TruthMines.Core.Geometry.Lorentzian.LorentzianMetric.index_one`). -/
def IsLorentzianMatrix4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  A.IsSymm ∧
  ∃ t : Fin 4 → ℝ,
    dotProduct t (A.mulVec t) = -1 ∧
    ∀ w : Fin 4 → ℝ, dotProduct t (A.mulVec w) = 0 → w ≠ 0 →
      0 < dotProduct w (A.mulVec w)

/-- Four-dimensional coordinate domain `{(u, v̂, X, Y) : (u, v̂) ∈ U_uv ∧ X² + Y² < 4}` of each
stereographic chart over a `(u, v̂)`-region `U_uv`. -/
def chartDomain4 (U_uv : Set (ℝ × ℝ)) : Set Vec4 :=
  {x : Vec4 | (x 0, x 1) ∈ U_uv ∧ inStereoDisk2 (x 2) (x 3)}

/-- Global two-chart `S²` Lorentzian metric on `U_uv × S²`: symmetric index-one `(-, +, +, +)`
Lorentzian matrices on both stereographic disks satisfying exact covariant `(0, 2)`-tensor pullback
compatibility across the overlap annulus `1 / 4 < X² + Y² < 4`. -/
def IsTwoChartS2MetricOn4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) : Prop :=
  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, IsLorentzianMatrix4 (g b x)) ∧
  (∀ x : Vec4, (x 0, x 1) ∈ U_uv → inStereoAnnulus2 (x 2) (x 3) →
    g false x =
      (stereoJacobian4 x).transpose * g true (stereoTransition4 x) * stereoJacobian4 x)

/-- Exact 4D Levi-Civita Christoffel symbols `Γ^α_{μν}` in a stereographic chart, directly reusing
`TruthMines.Core.Geometry.Lorentzian.Coordinate.christoffel`. -/
def chartChristoffel4 (g : Sym2Field4) (x : Vec4) (a i j : Fin 4) : ℝ :=
  Coordinate.christoffel (Coordinate.partialAlong basisVec4) g x a i j

/-- Exact 4D Riemann curvature components `R^α_{βμν}` in a stereographic chart, directly reusing
`TruthMines.Core.Geometry.Lorentzian.Coordinate.riemann`. -/
def chartRiemann4 (g : Sym2Field4) (x : Vec4) (a b i j : Fin 4) : ℝ :=
  Coordinate.riemann (Coordinate.partialAlong basisVec4) (chartChristoffel4 g) x a b i j

/-- Exact 4D Ricci tensor components `Ric_{μν}` in a stereographic chart, directly reusing
`TruthMines.Core.Geometry.Lorentzian.Coordinate.ricci`. -/
def chartRicci4 (g : Sym2Field4) (x : Vec4) (i j : Fin 4) : ℝ :=
  Coordinate.ricci (chartRiemann4 g) x i j

/-- Finite-regularity `C^k` (`k ≥ 2`) two-chart `S²` 4D pure-vacuum (`Ric(g) = 0`) Lorentzian
metric on an open domain `U_uv × S²` (matching the finite `C^{N_bg}` double-null regularity of
`arXiv:2204.09891`, Theorems 1.1 & 1.3). -/
def IsTwoChartS2CnVacuumOn4 (k : ℕ) (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) : Prop :=
  IsOpen U_uv ∧
  IsTwoChartS2MetricOn4 U_uv g ∧
  (∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ (k : ℕ∞) (fun x => g b x μ ν) (chartDomain4 U_uv)) ∧
  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ i j : Fin 4, chartRicci4 (g b) x i j = 0)

/-- Globally `C^∞`-smooth two-chart `S²` 4D pure-vacuum (`Ric(g) = 0`) Lorentzian metric on
`U_uv × S²`. -/
def IsTwoChartS2SmoothVacuumOn4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) : Prop :=
  IsOpen U_uv ∧
  IsTwoChartS2MetricOn4 U_uv g ∧
  (∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g b x μ ν) (chartDomain4 U_uv)) ∧
  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ i j : Fin 4, chartRicci4 (g b) x i j = 0)

/-! ### 2. Forward Incoming Null Hypersurfaces, Closed Spacelike `S²` Cuts, and Trapped 2-Spheres -/

/-- Induced `2 × 2` angular screen block `g_{AB}` (`A, B ∈ {2, 3}`) of a 4D double-null metric. -/
def outgoingSphereMetric2 (g : TwoChartSym2Field4) (b : Bool) (x : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  fun A B => g b x (if A = 0 then 2 else 3) (if B = 0 then 2 else 3)

/-- Outgoing expansion scalar `θ_4 = (1/2) tr(γ⁻¹ ∂_{v̂} γ)` along the affine outgoing null
generator `∂_{v̂}` (`g_{u v̂} = -2, g_{v̂ v̂} = 0, g_{v̂ A} = 0`). -/
def outgoingExpansionScalar4 (g : TwoChartSym2Field4) (b : Bool) (x : Vec4) : ℝ :=
  let γ_inv := (outgoingSphereMetric2 g b x)⁻¹
  let dγ_v : Matrix (Fin 2) (Fin 2) ℝ := fun A B =>
    Coordinate.partialAlong basisVec4 1 (fun z => outgoingSphereMetric2 g b z A B) x
  ((1 : ℝ) / 2) * ∑ A : Fin 2, ∑ B : Fin 2, γ_inv A B * dγ_v B A

/-- Covariant outgoing trace-free shear `χ̂_{AB} = (1/2) ∂_{v̂} γ_{AB} - (1/2) θ_4 γ_{AB}` along an
outgoing null cone `{u = const}`: depends strictly on the tangential screen metric `γ_{AB}|_{u = u₀}`
and is invariant under every transverse coordinate transformation fixing `{u = u₀}` pointwise. -/
def outgoingTraceFreeShear2 (g : TwoChartSym2Field4) (b : Bool) (x : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let γ := outgoingSphereMetric2 g b x
  let θ4 := outgoingExpansionScalar4 g b x
  fun A B =>
    ((1 : ℝ) / 2) *
        Coordinate.partialAlong basisVec4 1 (fun z => outgoingSphereMetric2 g b z A B) x -
      ((1 : ℝ) / 2) * θ4 * γ A B

/-- Squared Frobenius norm `|χ̂|²_γ = γ^{AC} γ^{BD} χ̂_{AB} χ̂_{CD}` of the outgoing trace-free shear
with respect to the induced screen metric `γ`. -/
def outgoingShearNormSq4 (g : TwoChartSym2Field4) (b : Bool) (x : Vec4) : ℝ :=
  let γ_inv := (outgoingSphereMetric2 g b x)⁻¹
  let χ_hat := outgoingTraceFreeShear2 g b x
  ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, ∑ D : Fin 2,
    γ_inv A C * γ_inv B D * χ_hat A B * χ_hat C D

/-- Squared Frobenius norm `|χ̂(g) - χ̂(g₀)|²_{γ(g)}` of the outgoing trace-free shear perturbation
`outgoingTraceFreeShear2 g - outgoingTraceFreeShear2 g₀` measured in `outgoingSphereMetric2 g`. -/
def outgoingShearDiffNormSq4 (g g₀ : TwoChartSym2Field4) (b : Bool) (x : Vec4) : ℝ :=
  let γ_inv := (outgoingSphereMetric2 g b x)⁻¹
  let δχ : Matrix (Fin 2) (Fin 2) ℝ := fun A B =>
    outgoingTraceFreeShear2 g b x A B - outgoingTraceFreeShear2 g₀ b x A B
  ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, ∑ D : Fin 2,
    γ_inv A C * γ_inv B D * δχ A B * δχ C D

/-- A forward incoming null hypersurface `C_in = {v̂ = V_in(u, X, Y)}` over `[u_min, u_max) × S²`
inside `U_uv × S²`: `V_in` is `C²` up to the initial outgoing cone `{u = u_min}` (requiring no
artificial backward PDE evolution to `u < u_min`), glue-invariant across North/South stereographic
charts, maps into `U_uv`, and satisfies the exact eikonal null equation `g^{μν} ∂_μ Φ_in ∂_ν Φ_in = 0`
for `Φ_in(u, v̂, X, Y) = v̂ - V_in(u, X, Y)`. -/
structure IncomingNullHypersurface4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) where
  u_min : ℝ
  u_max : ℝ
  hu_lt : u_min < u_max
  V_in : Bool → Vec4 → ℝ
  hV_indep_v : ∀ (b : Bool) (u v₁ v₂ X Y : ℝ),
    V_in b (coord4 u v₁ X Y) = V_in b (coord4 u v₂ X Y)
  hV_c2 : ∀ (b : Bool),
    ContDiffOn ℝ 2 (V_in b)
      {x : Vec4 | x 0 ∈ Set.Ico u_min u_max ∧ inStereoDisk2 (x 2) (x 3)}
  hV_glue : ∀ (u X Y : ℝ), u ∈ Set.Ico u_min u_max → inStereoAnnulus2 X Y →
    let p := stereoInv2 X Y
    V_in false (coord4 u 0 X Y) = V_in true (coord4 u 0 p.1 p.2)
  hV_in_domain : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ico u_min u_max → inStereoDisk2 X Y →
    (u, V_in b (coord4 u 0 X Y)) ∈ U_uv
  hV_eikonal_null : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ico u_min u_max → inStereoDisk2 X Y →
    let v0 := V_in b (coord4 u 0 X Y)
    let x0 := coord4 u v0 X Y
    let dPhi : Fin 4 → ℝ := fun μ =>
      (if μ = 1 then (1 : ℝ) else 0) -
        Coordinate.partialAlong basisVec4 μ (V_in b) x0
    dotProduct dPhi (((g b x0)⁻¹).mulVec dPhi) = 0

/-- Defining function `Φ_in(x) = v̂ - V_in(u, X, Y)` of an `IncomingNullHypersurface4`. -/
def IncomingNullHypersurface4.definingFn {U_uv : Set (ℝ × ℝ)} {g : TwoChartSym2Field4}
    (C_in : IncomingNullHypersurface4 U_uv g) (b : Bool) (x : Vec4) : ℝ :=
  x 1 - C_in.V_in b x

/-- Directional differential `dΦ_in(x)(W)` of an `IncomingNullHypersurface4` along `W : Fin 4 → ℝ`. -/
def IncomingNullHypersurface4.dDefiningFn {U_uv : Set (ℝ × ℝ)} {g : TwoChartSym2Field4}
    (C_in : IncomingNullHypersurface4 U_uv g) (b : Bool) (x : Vec4) (W : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4,
    ((if μ = 1 then (1 : ℝ) else 0) -
      Coordinate.partialAlong basisVec4 μ (C_in.V_in b) x) * W μ

/-- A closed `C²` 2-sphere section `S ≅ S²` embedded in `U_uv × S²` over the global two-chart
stereographic atlas. -/
structure ClosedSphereSection4 (U_uv : Set (ℝ × ℝ)) where
  u_fn : Bool → Vec4 → ℝ
  v_fn : Bool → Vec4 → ℝ
  hu_indep : ∀ (b : Bool) (u₁ u₂ v₁ v₂ X Y : ℝ),
    u_fn b (coord4 u₁ v₁ X Y) = u_fn b (coord4 u₂ v₂ X Y)
  hv_indep : ∀ (b : Bool) (u₁ u₂ v₁ v₂ X Y : ℝ),
    v_fn b (coord4 u₁ v₁ X Y) = v_fn b (coord4 u₂ v₂ X Y)
  hu_c2 : ∀ (b : Bool),
    ContDiffOn ℝ 2 (u_fn b) {x : Vec4 | inStereoDisk2 (x 2) (x 3)}
  hv_c2 : ∀ (b : Bool),
    ContDiffOn ℝ 2 (v_fn b) {x : Vec4 | inStereoDisk2 (x 2) (x 3)}
  h_glue : ∀ (X Y : ℝ), inStereoAnnulus2 X Y →
    let p := stereoInv2 X Y
    u_fn false (coord4 0 0 X Y) = u_fn true (coord4 0 0 p.1 p.2) ∧
    v_fn false (coord4 0 0 X Y) = v_fn true (coord4 0 0 p.1 p.2)
  h_in_domain : ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
    (u_fn b (coord4 0 0 X Y), v_fn b (coord4 0 0 X Y)) ∈ U_uv

/-- Embedded 4D chart point `(u_S(X, Y), v_S(X, Y), X, Y)` of `S : ClosedSphereSection4 U_uv`. -/
def ClosedSphereSection4.point {U_uv : Set (ℝ × ℝ)} (S : ClosedSphereSection4 U_uv)
    (b : Bool) (X Y : ℝ) : Vec4 :=
  let z := coord4 0 0 X Y
  coord4 (S.u_fn b z) (S.v_fn b z) X Y

/-- Tangent frame `(E₀, E₁) = (∂_X point, ∂_Y point)` of `S : ClosedSphereSection4 U_uv`. -/
def ClosedSphereSection4.tangentVec {U_uv : Set (ℝ × ℝ)} (S : ClosedSphereSection4 U_uv)
    (b : Bool) (X Y : ℝ) (A : Fin 2) : Fin 4 → ℝ :=
  let z := coord4 0 0 X Y
  let dirIdx : Fin 4 := if A = 0 then 2 else 3
  let du := Coordinate.partialAlong basisVec4 dirIdx (S.u_fn b) z
  let dv := Coordinate.partialAlong basisVec4 dirIdx (S.v_fn b) z
  fun μ =>
    match μ with
    | 0 => du
    | 1 => dv
    | 2 => if A = 0 then 1 else 0
    | 3 => if A = 1 then 1 else 0

/-- Induced `2 × 2` metric matrix `γ_{AB} = g(E_A, E_B)` on `S : ClosedSphereSection4 U_uv`. -/
def ClosedSphereSection4.inducedMetric2 {U_uv : Set (ℝ × ℝ)} (S : ClosedSphereSection4 U_uv)
    (g : TwoChartSym2Field4) (b : Bool) (X Y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let x := S.point b X Y
  fun A B =>
    dotProduct (S.tangentVec b X Y A) ((g b x).mulVec (S.tangentVec b X Y B))

/-- Strict Riemannian positive-definiteness (spacelikeness) of `S ≅ S²` everywhere on `S²`. -/
def ClosedSphereSection4.IsSpacelike {U_uv : Set (ℝ × ℝ)} (S : ClosedSphereSection4 U_uv)
    (g : TwoChartSym2Field4) : Prop :=
  ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
    let γ := S.inducedMetric2 g b X Y
    0 < γ 0 0 ∧ 0 < γ 0 0 * γ 1 1 - (γ 0 1) ^ 2

/-- Containment of a sphere section `S` strictly inside the open interior `(u_min, u_max)` of an
incoming null hypersurface `C_in` (`v̂ = V_in(u_S(X, Y), X, Y)`). -/
def ClosedSphereSection4.LiesOnIncomingCone {U_uv : Set (ℝ × ℝ)} {g : TwoChartSym2Field4}
    (S : ClosedSphereSection4 U_uv) (C_in : IncomingNullHypersurface4 U_uv g) : Prop :=
  ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
    let x := S.point b X Y
    x 0 ∈ Set.Ioo C_in.u_min C_in.u_max ∧
    x 1 = C_in.V_in b x

/-- Future-orientation reference vector field `T_orient` on `U_uv × S²` calibrated so that
`∂_{v̂} = e₁` is future-directed causal (`g(T_orient, ∂_{v̂}) < 0`). -/
def IsCalibratedTimeOrientationOn4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4)
    (T_orient : Bool → Vec4 → Fin 4 → ℝ) : Prop :=
  (∀ (b : Bool) (μ : Fin 4),
    ContinuousOn (fun x => T_orient b x μ) (chartDomain4 U_uv)) ∧
  (∀ x : Vec4, (x 0, x 1) ∈ U_uv → inStereoAnnulus2 (x 2) (x 3) →
    (stereoJacobian4 x).mulVec (T_orient false x) = T_orient true (stereoTransition4 x)) ∧
  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv,
    let T := T_orient b x
    let dvhat : Fin 4 → ℝ := fun μ => if μ = 1 then 1 else 0
    dotProduct T ((g b x).mulVec T) < 0 ∧
    dotProduct T ((g b x).mulVec dvhat) < 0)

/-- Adapted future-directed outgoing and incoming null normal pair `(L_out, L_in)` along a
closed spacelike 2-sphere `S` lying on an incoming null hypersurface `C_in`:
- both `L_out` and `L_in` are `C¹`, contravariantly glued across `S²`, null, future-directed with
  respect to `T_orient`, orthogonal to `TS`, and normalized by `g(L_in, L_out) = -2`;
- `L_in` is tangent to `C_in` with increasing retarded time `0 < L_in^0` (`dΦ_in(L_in) = 0`), while
  `L_out` points strictly outward across `C_in` (`0 < dΦ_in(L_out)`). -/
structure FutureNullNormalFrame4 {U_uv : Set (ℝ × ℝ)} (g : TwoChartSym2Field4)
    (T_orient : Bool → Vec4 → Fin 4 → ℝ) (C_in : IncomingNullHypersurface4 U_uv g)
    (S : ClosedSphereSection4 U_uv) where
  L_out : Bool → Vec4 → Fin 4 → ℝ
  L_in : Bool → Vec4 → Fin 4 → ℝ
  h_indep_out : ∀ (b : Bool) (u₁ u₂ v₁ v₂ X Y : ℝ) (μ : Fin 4),
    L_out b (coord4 u₁ v₁ X Y) μ = L_out b (coord4 u₂ v₂ X Y) μ
  h_indep_in : ∀ (b : Bool) (u₁ u₂ v₁ v₂ X Y : ℝ) (μ : Fin 4),
    L_in b (coord4 u₁ v₁ X Y) μ = L_in b (coord4 u₂ v₂ X Y) μ
  h_c1_out : ∀ (b : Bool) (μ : Fin 4),
    ContDiffOn ℝ 1 (fun z => L_out b z μ) {z : Vec4 | inStereoDisk2 (z 2) (z 3)}
  h_c1_in : ∀ (b : Bool) (μ : Fin 4),
    ContDiffOn ℝ 1 (fun z => L_in b z μ) {z : Vec4 | inStereoDisk2 (z 2) (z 3)}
  h_glue : ∀ (X Y : ℝ), inStereoAnnulus2 X Y →
    let x := S.point false X Y
    let p := stereoInv2 X Y
    let zN := coord4 0 0 X Y
    let zS := coord4 0 0 p.1 p.2
    (stereoJacobian4 x).mulVec (L_out false zN) = L_out true zS ∧
    (stereoJacobian4 x).mulVec (L_in false zN) = L_in true zS
  h_frame : ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
    let z := coord4 0 0 X Y
    let x := S.point b X Y
    let G := g b x
    let l4 := L_out b z
    let l3 := L_in b z
    let T := T_orient b x
    dotProduct l4 (G.mulVec l4) = 0 ∧
    dotProduct l3 (G.mulVec l3) = 0 ∧
    (∀ A : Fin 2, dotProduct l4 (G.mulVec (S.tangentVec b X Y A)) = 0) ∧
    (∀ A : Fin 2, dotProduct l3 (G.mulVec (S.tangentVec b X Y A)) = 0) ∧
    dotProduct T (G.mulVec l4) < 0 ∧
    dotProduct T (G.mulVec l3) < 0 ∧
    dotProduct l3 (G.mulVec l4) = -2 ∧
    C_in.dDefiningFn b x l3 = 0 ∧
    0 < l3 0 ∧
    0 < C_in.dDefiningFn b x l4

/-- Intrinsic null mean curvature (null expansion) `θ_L = γ^{AB} ⟨∇_{E_A} L, E_B⟩_g` of a closed
spacelike 2-sphere `S` along a normal section `L(X, Y)` (computed strictly from tangential
derivatives of `L` along `S` and the ambient 4D Levi-Civita `chartChristoffel4`). -/
def nullExpansionOnSphere4 {U_uv : Set (ℝ × ℝ)} (g : TwoChartSym2Field4)
    (S : ClosedSphereSection4 U_uv) (L : Bool → Vec4 → Fin 4 → ℝ)
    (b : Bool) (X Y : ℝ) : ℝ :=
  let z := coord4 0 0 X Y
  let x := S.point b X Y
  let G := g b x
  let Γ := chartChristoffel4 (g b) x
  let γ_inv := (S.inducedMetric2 g b X Y)⁻¹
  let dL : Fin 2 → Fin 4 → ℝ := fun A μ =>
    let dirIdx : Fin 4 := if A = 0 then 2 else 3
    Coordinate.partialAlong basisVec4 dirIdx (fun w => L b w μ) z
  let covL : Fin 2 → Fin 4 → ℝ := fun A μ =>
    dL A μ + ∑ α : Fin 4, ∑ β : Fin 4, Γ μ α β * S.tangentVec b X Y A α * L b z β
  let II_L : Fin 2 → Fin 2 → ℝ := fun A B =>
    dotProduct (covL A) (G.mulVec (S.tangentVec b X Y B))
  ∑ A : Fin 2, ∑ B : Fin 2, γ_inv A B * II_L A B

/-- Closed spacelike **strictly trapped 2-sphere** `S_trap ≅ S²` on an incoming null hypersurface
`C_in`: both future-directed null expansions satisfy `θ_out < 0` and `θ_in < 0` everywhere on `S²`. -/
def IsClosedTrappedSphere4 {U_uv : Set (ℝ × ℝ)} (g : TwoChartSym2Field4)
    (T_orient : Bool → Vec4 → Fin 4 → ℝ) (C_in : IncomingNullHypersurface4 U_uv g)
    (S : ClosedSphereSection4 U_uv) : Prop :=
  S.IsSpacelike g ∧
  S.LiesOnIncomingCone C_in ∧
  ∃ N_fr : FutureNullNormalFrame4 g T_orient C_in S,
    ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
      nullExpansionOnSphere4 g S N_fr.L_out b X Y < 0 ∧
      nullExpansionOnSphere4 g S N_fr.L_in b X Y < 0

/-! ### 3. Outgoing-Cone `C^{1,α}_{v̂} C^m_{S²}` Norms, Asymptotic Flatness, and Intrinsic `Core` Bridge -/

/-- Iterated angular partial derivative `∂_X^{j_X} ∂_Y^{j_Y} F(x)` in a stereographic chart. -/
def iteratedAngularPartial4 : ℕ → ℕ → (Vec4 → ℝ) → Vec4 → ℝ
  | 0, 0, F, x => F x
  | jX + 1, jY, F, x =>
      Coordinate.partialAlong basisVec4 2 (iteratedAngularPartial4 jX jY F) x
  | 0, jY + 1, F, x =>
      Coordinate.partialAlong basisVec4 3 (iteratedAngularPartial4 0 jY F) x

/-- Unweighted collar `C^{1,α}_{v̂} C^m_{S²}` bound `< η` of a tensor field `δg` along an outgoing
cone `{u = u₀}` over a transverse interval `I_v ⊆ ℝ` (enforcing genuine `C^m` angular
differentiability on the open stereographic disk and `C¹` transverse differentiability along `I_v`
with classical `HasDerivWithinAt` before measuring `C¹` and `C^{0,α}` difference quotients on both
closed unit hemispheres `X² + Y² ≤ 1`). -/
def OutgoingConeCollarC1AlphaCmBound4 (u₀ : ℝ) (I_v : Set ℝ) (α : ℝ) (m : ℕ)
    (δg : TwoChartSym2Field4) (η : ℝ) : Prop :=
  ∀ (b : Bool) (μ ν : Fin 4),
    (∀ v ∈ I_v,
      ContDiffOn ℝ (m : ℕ∞)
        (fun p : Vec2 => δg b (coord4 u₀ v (p 0) (p 1)) μ ν) stereoDiskSet2 ∧
      ContDiffOn ℝ (m : ℕ∞)
        (fun p : Vec2 =>
          Coordinate.partialAlong basisVec4 1 (fun z => δg b z μ ν)
            (coord4 u₀ v (p 0) (p 1))) stereoDiskSet2) ∧
    ∀ (jX jY : ℕ), jX + jY ≤ m →
      let F : Vec4 → ℝ := iteratedAngularPartial4 jX jY (fun z => δg b z μ ν)
      let F_v : Vec4 → ℝ :=
        iteratedAngularPartial4 jX jY
          (Coordinate.partialAlong basisVec4 1 (fun z => δg b z μ ν))
      (∀ (X Y : ℝ), inStereoDisk2 X Y →
        ContDiffOn ℝ 1 (fun v : ℝ => F (coord4 u₀ v X Y)) I_v ∧
        ∀ v ∈ I_v,
          HasDerivWithinAt (fun v' : ℝ => F (coord4 u₀ v' X Y))
            (F_v (coord4 u₀ v X Y)) I_v v) ∧
      (∀ v ∈ I_v, ∀ (X Y : ℝ), inClosedUnitDisk2 X Y →
        |F (coord4 u₀ v X Y)| < η ∧ |F_v (coord4 u₀ v X Y)| < η) ∧
      (∀ v₁ ∈ I_v, ∀ v₂ ∈ I_v, v₁ ≠ v₂ → ∀ (X Y : ℝ), inClosedUnitDisk2 X Y →
        |F_v (coord4 u₀ v₁ X Y) - F_v (coord4 u₀ v₂ X Y)| < η * |v₁ - v₂| ^ α)

/-- Global asymptotically scale-weighted `C^{1,α}_{v̂} C^m_{S²}` bound `< η` of a metric
perturbation `δg` along the unbounded outgoing cone `{u = u₀} × I_v × S²`. -/
def OutgoingConeGlobalWeightedC1AlphaCmBound4 (u₀ : ℝ) (I_v : Set ℝ) (α : ℝ) (m : ℕ)
    (δg : TwoChartSym2Field4) (η : ℝ) : Prop :=
  ∀ (b : Bool) (μ ν : Fin 4),
    (∀ v ∈ I_v,
      ContDiffOn ℝ (m : ℕ∞)
        (fun p : Vec2 => δg b (coord4 u₀ v (p 0) (p 1)) μ ν) stereoDiskSet2 ∧
      ContDiffOn ℝ (m : ℕ∞)
        (fun p : Vec2 =>
          Coordinate.partialAlong basisVec4 1 (fun z => δg b z μ ν)
            (coord4 u₀ v (p 0) (p 1))) stereoDiskSet2) ∧
    ∀ (jX jY : ℕ), jX + jY ≤ m →
      let F : Vec4 → ℝ := iteratedAngularPartial4 jX jY (fun z => δg b z μ ν)
      let F_v : Vec4 → ℝ :=
        iteratedAngularPartial4 jX jY
          (Coordinate.partialAlong basisVec4 1 (fun z => δg b z μ ν))
      (∀ (X Y : ℝ), inStereoDisk2 X Y →
        ContDiffOn ℝ 1 (fun v : ℝ => F (coord4 u₀ v X Y)) I_v ∧
        ∀ v ∈ I_v,
          HasDerivWithinAt (fun v' : ℝ => F (coord4 u₀ v' X Y))
            (F_v (coord4 u₀ v X Y)) I_v v) ∧
      (∀ v ∈ I_v, ∀ (X Y : ℝ), inClosedUnitDisk2 X Y →
        |F (coord4 u₀ v X Y)| < η * (1 + v ^ 2) ∧
        |F_v (coord4 u₀ v X Y)| < η * (1 + |v|)) ∧
      (∀ v₁ ∈ I_v, ∀ v₂ ∈ I_v, v₁ ≠ v₂ → ∀ (X Y : ℝ), inClosedUnitDisk2 X Y →
        |F_v (coord4 u₀ v₁ X Y) - F_v (coord4 u₀ v₂ X Y)| <
          η * (1 + |v₁| + |v₂|) * |v₁ - v₂| ^ α)

/-- Constant-`(u₀, v₀)` coordinate 2-sphere `{u = u₀, v̂ = v₀} ≅ S²` in `U_uv × S²`. -/
def constUVSphereSection4 {U_uv : Set (ℝ × ℝ)} (u₀ v₀ : ℝ)
    (h_mem : (u₀, v₀) ∈ U_uv) : ClosedSphereSection4 U_uv where
  u_fn := fun _ _ => u₀
  v_fn := fun _ _ => v₀
  hu_indep := fun _ _ _ _ _ _ _ => rfl
  hv_indep := fun _ _ _ _ _ _ _ => rfl
  hu_c2 := fun _ => contDiffOn_const
  hv_c2 := fun _ => contDiffOn_const
  h_glue := fun _ _ _ => ⟨rfl, rfl⟩
  h_in_domain := fun _ _ _ _ => h_mem

/-- Asymptotic flatness of an outgoing null cone `{u = u₀}` as `v̂ → +∞`. -/
def IsAsymptoticallyFlatOutgoingCone4 (U_uv : Set (ℝ × ℝ)) (u₀ v_start : ℝ)
    (g : TwoChartSym2Field4) : Prop :=
  ∃ h_cone : ∀ v > v_start, (u₀, v) ∈ U_uv,
    (∀ (b : Bool), ∀ v > v_start, ∀ (X Y : ℝ), inStereoDisk2 X Y →
      let x := coord4 u₀ v X Y
      (g b x)⁻¹ 0 0 = 0 ∧
      g b x 0 1 < 0 ∧
      g b x 1 1 = 0 ∧
      g b x 1 2 = 0 ∧
      g b x 1 3 = 0) ∧
    ∃ (R_AF c₁ c₂ c_exp C_AF : ℝ) (hR : max v_start 1 < R_AF),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < c_exp ∧ 0 < C_AF ∧
      ∀ (b : Bool) (v : ℝ) (hv : v ≥ R_AF) (X Y : ℝ), inClosedUnitDisk2 X Y →
        let x := coord4 u₀ v X Y
        let hS := constUVSphereSection4 (U_uv := U_uv) u₀ v
          (h_cone v (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hR) hv))
        let γ := hS.inducedMetric2 g b X Y
        let cf := 4 / (1 + X ^ 2 + Y ^ 2) ^ 2
        let L_out_af : Bool → Vec4 → Fin 4 → ℝ := fun b' z μ =>
          if μ = 1 then (-2) / (g b' (coord4 u₀ v (z 2) (z 3)) 0 1) else 0
        (∀ w : Fin 2 → ℝ,
          c₁ * v ^ 2 * cf * (w 0 ^ 2 + w 1 ^ 2) ≤ dotProduct w (γ.mulVec w) ∧
          dotProduct w (γ.mulVec w) ≤ c₂ * v ^ 2 * cf * (w 0 ^ 2 + w 1 ^ 2)) ∧
        c_exp / v ≤ nullExpansionOnSphere4 g hS L_out_af b X Y ∧
        nullExpansionOnSphere4 g hS L_out_af b X Y ≤ C_AF / v ∧
        |g b x 0 0| ≤ C_AF ∧
        |g b x 0 2| ≤ C_AF * v ∧
        |g b x 0 3| ≤ C_AF * v ∧
        (∀ α β μ ν : Fin 4, |chartRiemann4 (g b) x α β μ ν| ≤ C_AF / v)

/-- Global hyperbolicity of an intrinsic 4D time-oriented pure-vacuum Lorentzian spacetime
`(M, G, T)` built directly on `TruthMines.Core.Geometry.Lorentzian`: `G.IsVacuum`, strong causality,
compactness of all causal diamonds `J⁺(p) ∩ J⁻(q)`, and existence of a connected, non-compact smooth
Cauchy hypersurface `Σ ⊆ M` (`T.IsCauchyOn Σ Set.univ`). -/
def IsNoncompactCauchyGloballyHyperbolicVacuum4 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G) : Prop :=
  G.IsVacuum ∧
  T.StronglyCausal ∧
  (∀ p q : M, IsCompact (T.causalDiamond p q)) ∧
  ∃ S_cauchy : Set M, IsConnected S_cauchy ∧ ¬ IsCompact S_cauchy ∧ T.IsCauchyOn S_cauchy Set.univ

/-- Exact chart-tied isometric embedding of a two-chart `S²` coordinate spacetime `(U_uv, g)` into
an intrinsic 4D smooth Lorentzian manifold `(M, G, T)`. -/
def EmbedsTwoChartS2CollarInto4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4)
    (T_orient : Bool → Vec4 → Fin 4 → ℝ)
    {M : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G) : Prop :=
  ∃ c_chart : Bool → OpenPartialHomeomorph M Vec4,
    (∀ b : Bool, c_chart b ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M) ∧
    (∀ b : Bool, (c_chart b).target = chartDomain4 U_uv) ∧
    (∀ x : Vec4, (x 0, x 1) ∈ U_uv → inStereoAnnulus2 (x 2) (x 3) →
      (c_chart false).symm x ∈ (c_chart true).source ∧
      c_chart true ((c_chart false).symm x) = stereoTransition4 x) ∧
    (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv,
      let p := (c_chart b).symm x
      (∀ μ ν : Fin 4,
        G.form p (AtlasChart.field (c_chart b) (basisVec4 μ) p)
          (AtlasChart.field (c_chart b) (basisVec4 ν) p) = g b x μ ν) ∧
      G.form p (T.field p)
        (∑ μ : Fin 4, (T_orient b x μ) • AtlasChart.field (c_chart b) (basisVec4 μ) p) < 0)

/-! ### 4. Metric-Bound Shlapentokh-Rothman Twisted `κ`-Self-Similar `C^{1,s}` Collar Geometry -/

/-- Shlapentokh-Rothman's lapse-renormalized glued `4 × 4` metric matrix (`arXiv:2204.09891`,
Lemma 18.6 eq. `(679)`) assembled from the `2 × 2` sphere metric `g_ang`, shift `b_shift`, and
lapse integrals `I_ang`, `I_u`. -/
def srGluedMatrix4 (g_ang : Matrix (Fin 2) (Fin 2) ℝ) (b_shift I_ang : Fin 2 → ℝ)
    (I_u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let b_norm_sq :=
    b_shift 0 * (g_ang 0 0 * b_shift 0 + g_ang 0 1 * b_shift 1) +
    b_shift 1 * (g_ang 1 0 * b_shift 0 + g_ang 1 1 * b_shift 1)
  let gu0 := -4 * I_ang 0 - (g_ang 0 0 * b_shift 0 + g_ang 0 1 * b_shift 1)
  let gu1 := -4 * I_ang 1 - (g_ang 1 0 * b_shift 0 + g_ang 1 1 * b_shift 1)
  fun i j =>
    match i, j with
    | 0, 0 => -8 * I_u + b_norm_sq
    | 0, 1 => -2
    | 0, 2 => gu0
    | 0, 3 => gu1
    | 1, 0 => -2
    | 1, 1 => 0
    | 1, 2 => 0
    | 1, 3 => 0
    | 2, 0 => gu0
    | 2, 1 => 0
    | 2, 2 => g_ang 0 0
    | 2, 3 => g_ang 0 1
    | 3, 0 => gu1
    | 3, 1 => 0
    | 3, 2 => g_ang 1 0
    | 3, 3 => g_ang 1 1

/-- Connected open conical self-similar `(u, v̂)` collar-and-cone domain
`{(u, v̂) : u ∈ (-1 - δ_u, 0) ∧ c_axis · (-u) < v̂ < 2} ∪ {(u, v̂) : u ∈ (-1 - δ_u, -1 + δ_u) ∧ c_axis · (-u) < v̂}`
with `-1 ≤ c_axis ≤ -1/4` and `0 < δ_u ≤ 1/8` (`arXiv:2204.09891` Lemma 18.7). -/
def srGluedConicalDomainUV (c_axis δ_u : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-1 - δ_u) 0 ∧ c_axis * (-p.1) < p.2 ∧ p.2 < 2} ∪
  {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-1 - δ_u) (-1 + δ_u) ∧ c_axis * (-p.1) < p.2}

/-- Azimuthal unit-generator vector `∂_φ` in North (`false`: `(-Y, X)`) and South (`true`: `(Y, -X)`)
stereographic coordinates on `S²`. -/
def stereoAzimuthVec2 (b : Bool) (X Y : ℝ) : Fin 2 → ℝ :=
  if b then
    fun A => if A = 0 then Y else -X
  else
    fun A => if A = 0 then -Y else X

/-- Unimodular conformal `2 × 2` screen metric `(det γ)^{-1/2} γ` (the canonical unconstrained free
characteristic initial data on an outgoing null cone in **Christodoulou** (2009), §1.3 and **Luk**,
*IMRN* (2012), Theorem 1). -/
def unimodularScreen2 (γ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let detγ := γ 0 0 * γ 1 1 - (γ 0 1) ^ 2
  (Real.sqrt detγ)⁻¹ • γ

/-- Effective contravariant incoming shift `b_eff = b_shift + 4 γ⁻¹ I_ang` of `srGluedMatrix4`,
satisfying `(srGluedMatrix4 γ b_shift I_ang I_u)⁻¹ 1 (2 + A) = -(1/2) b_eff A` and
`srGluedMatrix4 γ b_shift I_ang I_u = srGluedMatrix4 γ b_eff 0 I_u_eff`. -/
def srEffectiveShift2 (g_ang : Matrix (Fin 2) (Fin 2) ℝ) (b_shift I_ang : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  fun A => b_shift A + 4 * ∑ B : Fin 2, (g_ang⁻¹) A B * I_ang B

/-- Effective directional incoming lapse
`I_u_eff = I_u + b_shiftᵀ I_ang + 2 I_angᵀ γ⁻¹ I_ang` of `srGluedMatrix4`, satisfying
`(srGluedMatrix4 γ b_shift I_ang I_u)⁻¹ 1 1 = 2 I_u_eff`. -/
def srEffectiveLapse (g_ang : Matrix (Fin 2) (Fin 2) ℝ) (b_shift I_ang : Fin 2 → ℝ)
    (I_u : ℝ) : ℝ :=
  I_u + (b_shift 0 * I_ang 0 + b_shift 1 * I_ang 1) +
    2 * ∑ A : Fin 2, ∑ B : Fin 2, I_ang A * (g_ang⁻¹) A B * I_ang B

/-- Incoming screen second fundamental form `χ̲_{AB} = (1/2) (𝓛_{L_inc} γ)_{AB}` along the null
incoming generator `L_inc = ∂_u + b_eff^0 ∂_X + b_eff^1 ∂_Y - 2 I_u_eff ∂_{v̂}` of `srGluedMatrix4`. -/
def srIncomingSecondFundForm2
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ)
    (b_eff : Vec4 → Fin 2 → ℝ) (I_u_eff : Vec4 → ℝ) (x : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let dirIdx : Fin 2 → Fin 4 := fun A => if A = 0 then 2 else 3
  let L_γ : Fin 2 → Fin 2 → ℝ := fun A B =>
    Coordinate.partialAlong basisVec4 0 (fun z => g_ang z A B) x +
    b_eff x 0 * Coordinate.partialAlong basisVec4 2 (fun z => g_ang z A B) x +
    b_eff x 1 * Coordinate.partialAlong basisVec4 3 (fun z => g_ang z A B) x -
    2 * I_u_eff x * Coordinate.partialAlong basisVec4 1 (fun z => g_ang z A B) x
  let db : Fin 2 → Fin 2 → ℝ := fun C A =>
    Coordinate.partialAlong basisVec4 (dirIdx A) (fun z => b_eff z C) x
  fun A B =>
    ((1 : ℝ) / 2) *
      (L_γ A B + ∑ C : Fin 2, (db C A * g_ang x C B + g_ang x A C * db C B))

/-- Incoming screen expansion scalar `θ_3 = tr_γ χ̲` along `L_inc`. -/
def srIncomingExpansionScalar4
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ)
    (b_eff : Vec4 → Fin 2 → ℝ) (I_u_eff : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let γ_inv := (g_ang x)⁻¹
  let χb := srIncomingSecondFundForm2 g_ang b_eff I_u_eff x
  ∑ A : Fin 2, ∑ B : Fin 2, γ_inv A B * χb B A

/-- Squared Frobenius norm `|χ̲̂|²_γ` of the incoming trace-free shear `χ̲̂ = χ̲ - (1/2) θ_3 γ`. -/
def srIncomingShearNormSq4
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ)
    (b_eff : Vec4 → Fin 2 → ℝ) (I_u_eff : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let γ := g_ang x
  let γ_inv := γ⁻¹
  let χb := srIncomingSecondFundForm2 g_ang b_eff I_u_eff x
  let θ3 := srIncomingExpansionScalar4 g_ang b_eff I_u_eff x
  let χb_hat : Matrix (Fin 2) (Fin 2) ℝ := fun A B => χb A B - ((1 : ℝ) / 2) * θ3 * γ A B
  ∑ A : Fin 2, ∑ B : Fin 2, ∑ C : Fin 2, ∑ D : Fin 2,
    γ_inv A C * γ_inv B D * χb_hat A B * χb_hat C D

/-- Intrinsic `2 × 2` Levi-Civita Christoffel symbols `Γ^{(2) C}_{A B}` of the screen metric `g_ang`
in stereographic coordinates `(X, Y)`. -/
def srScreenChristoffel2
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ) (x : Vec4) (C A B : Fin 2) : ℝ :=
  let dirIdx : Fin 2 → Fin 4 := fun D => if D = 0 then 2 else 3
  let γ_inv := (g_ang x)⁻¹
  ((1 : ℝ) / 2) * ∑ D : Fin 2, γ_inv C D *
    (Coordinate.partialAlong basisVec4 (dirIdx B) (fun z => g_ang z D A) x +
     Coordinate.partialAlong basisVec4 (dirIdx A) (fun z => g_ang z D B) x -
     Coordinate.partialAlong basisVec4 (dirIdx D) (fun z => g_ang z A B) x)

/-- Null torsion 1-form `η_A = (1/4) γ_{AB} ∂_{v̂} b_eff^B` of `srGluedMatrix4`. -/
def srTorsionCovector2
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ)
    (b_eff : Vec4 → Fin 2 → ℝ) (x : Vec4) (A : Fin 2) : ℝ :=
  ((1 : ℝ) / 4) * ∑ B : Fin 2,
    g_ang x A B * Coordinate.partialAlong basisVec4 1 (fun z => b_eff z B) x

/-- Symmetric angular torsion tensor `(∇^{(2)} ⊗_s η - η ⊗ η)_{AB}` appearing in the exact `2 × 2`
spatial Ricci identity
`Ric_{AB}^{\mathrm{tf}} = (𝓛_{L_inc} χ̂)^{\mathrm{tf}} - ((1/2) θ_3 + 2 ∂_{v̂} I_u_eff) χ̂ + 2 (∇^{(2)} ⊗_s η - η ⊗ η)^{\mathrm{tf}}`. -/
def srTorsionSourceTensor2
    (g_ang : Vec4 → Matrix (Fin 2) (Fin 2) ℝ)
    (b_eff : Vec4 → Fin 2 → ℝ) (x : Vec4) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let dirIdx : Fin 2 → Fin 4 := fun A => if A = 0 then 2 else 3
  let η := srTorsionCovector2 g_ang b_eff
  let Γ2 := srScreenChristoffel2 g_ang x
  fun A B =>
    ((1 : ℝ) / 2) *
      (Coordinate.partialAlong basisVec4 (dirIdx B) (fun z => η z A) x +
       Coordinate.partialAlong basisVec4 (dirIdx A) (fun z => η z B) x) -
    (∑ C : Fin 2, Γ2 C A B * η x C) -
    η x A * η x B

/-- **Metric-Bound Shlapentokh-Rothman Glued `C^{1,s}` Twisted `κ`-Self-Similar Collar Geometry**
(`arXiv:2204.09891`, Theorem 1.3, Definition 18.4, Lemmas 18.3–18.7, Propositions 18.1–18.3, &
Theorem 18.1; `arXiv:1912.08478`, Definition 3.1, Remark 3.2 eq. `(3.2)`, & Lemmas 4.8–4.10),
indexed by outer SR parameters `(N_bg, γ_SR, C_hor, c_twist, c_drift)` quantified *prior* to `ε₀`:
- Along `H = {v̂ = 0}`, `I_u = 0` and `I_ang = 0`, so `b_shift(u, 0, X, Y)` is algebraically fixed
  by `bg.metric(u, 0, X, Y)` alone;
- Both the mid-latitude azimuthal twist lower bound `(c_twist / 2) ε ≤ ‖(-u) b_shift‖₂` on
  `r² ∈ [2/3, 8/9]` and the chart-invariant radial-shift meridional drift law
  `(-u)(X b_0 + Y b_1) = -(ν_eq / 4)(1 - r⁴) + O(ε^{5/2} + (|v̂|/(-u))^{s_bg})` for `4 γ_SR² ≤ r² < 4`
  (together with cosine-colatitude horizon drift `η_merid(y) = ν_eq y + O(ε^{5/2})` on
  `[-6/7, 6/7]` satisfying `deriv η_merid ≤ ν_eq` and `div_{S²}((-u) b) = +ν_eq`-consistent horizon
  incoming expansion `(-u)(-θ_{3,0}) = 2 - ν_eq + O(ε^{5/2})` on `r² ∈ [1/13, 2]`) bind `ν_eq` and
  `c_twist` directly to `bg.metric`;
- Scale-invariant self-similar horizon-shear bounds
  `|θ_4(u, v̂) - θ_4(u, 0)| ≤ C_hor (1 + ε⁻¹) (-u)⁻¹ (|v̂|/(-u))^{s_bg}` and
  `|χ̂_bg(u, v̂)|_γ ≤ C_hor (1 + ε⁻¹) (-u)⁻¹` reflect SR's `O(ε⁻¹)` singular horizon shear across
  `v̂ = 0` while allowing the `ε = 0, κ = 0` homogeneous flat Minkowski limit to inhabit the same
  base collar type (`TwistedSRGluedCollar4 N_bg γ_SR C_hor 0 0`), with active twisted curvature
  enforced by `TwistedSRGluedCollar4.IsActivelyTwisted`. -/
structure TwistedSRGluedCollar4
    (N_bg : ℕ) (γ_SR C_hor c_twist c_drift : ℝ) where
  ε : ℝ
  κ : ℝ
  s_bg : ℝ
  ν_eq : ℝ
  c_axis : ℝ
  δ_u : ℝ
  hN_bg : 12 ≤ N_bg
  hγ_bounds : 0 < γ_SR ∧ γ_SR ≤ 1 / 8
  hC_hor : 1 ≤ C_hor
  hc_twist : 0 ≤ c_twist ∧ c_twist ≤ C_hor
  hc_drift : 0 ≤ c_drift ∧ c_drift ≤ 16
  hε_nn : 0 ≤ ε
  hκ_bounds : 0 ≤ κ ∧ κ < 1 / 6 ∧ (1 / 32) * ε ^ 2 ≤ κ ∧ κ ≤ ε ^ 2
  hs_bounds : 0 < s_bg ∧ s_bg < 1 ∧ (0 < κ → s_bg < 2 * κ / (1 - 2 * κ))
  hν_bounds : c_drift * γ_SR ^ 2 * κ ≤ ν_eq ∧ ν_eq ≤ 16 * γ_SR ^ 2 * κ ∧ 2 * κ + 2 * ν_eq < 1
  hc_axis : -1 ≤ c_axis ∧ c_axis ≤ -1 / 4
  hδ_u : 0 < δ_u ∧ δ_u ≤ 1 / 8
  g_ang : Bool → Vec4 → Matrix (Fin 2) (Fin 2) ℝ
  b_shift : Bool → Vec4 → Fin 2 → ℝ
  I_ang : Bool → Vec4 → Fin 2 → ℝ
  I_u : Bool → Vec4 → ℝ
  T_orient : Bool → Vec4 → Fin 4 → ℝ
  h_ang_symm_pos : ∀ (b : Bool), ∀ x ∈ chartDomain4 (srGluedConicalDomainUV c_axis δ_u),
    (g_ang b x).IsSymm ∧
    0 < g_ang b x 0 0 ∧
    0 < g_ang b x 0 0 * g_ang b x 1 1 - (g_ang b x 0 1) ^ 2
  h_two_chart : IsTwoChartS2MetricOn4 (srGluedConicalDomainUV c_axis δ_u)
    (fun b x => srGluedMatrix4 (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x))
  h_time_orient : IsCalibratedTimeOrientationOn4 (srGluedConicalDomainUV c_axis δ_u)
    (fun b x => srGluedMatrix4 (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x))
    T_orient
  h_c1_across_horizon : ∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ 1
      (fun x => srGluedMatrix4 (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x) μ ν)
      (chartDomain4 (srGluedConicalDomainUV c_axis δ_u))
  h_off_horizon_reg : ∀ (b : Bool),
    let U_off := {x ∈ chartDomain4 (srGluedConicalDomainUV c_axis δ_u) | x 1 ≠ 0}
    (∀ A B : Fin 2, ContDiffOn ℝ N_bg (fun x => g_ang b x A B) U_off) ∧
    (∀ A : Fin 2, ContDiffOn ℝ N_bg (fun x => b_shift b x A) U_off) ∧
    (∀ A : Fin 2, ContDiffOn ℝ N_bg (fun x => I_ang b x A) U_off) ∧
    ContDiffOn ℝ N_bg (I_u b) U_off
  h_horizon_null : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ioo (-1 - δ_u) 0 → inStereoDisk2 X Y →
    I_u b (coord4 u 0 X Y) = 0 ∧
    (∀ A : Fin 2, I_ang b (coord4 u 0 X Y) A = 0)
  h_c1s_initial_cone : ∃ C_init > (0 : ℝ),
    OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (c_axis / 2) 1) s_bg (N_bg - 2)
      (fun b x => srGluedMatrix4 (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x))
      C_init
  h_c1s_collar : ∀ (u_lo u_hi : ℝ), -1 ≤ u_lo → u_lo ≤ u_hi → u_hi < 0 →
    ∃ C_reg > (0 : ℝ),
      ∀ u ∈ Set.Icc u_lo u_hi,
        OutgoingConeCollarC1AlphaCmBound4 u
          (Set.Icc (c_axis * (-u) / 2) ((-u) / 2)) s_bg (N_bg - 2)
          (fun b x => srGluedMatrix4 (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x))
          C_reg
  h_untrapped_bg : ∀ (b : Bool) (u v : ℝ)
      (huv : (u, v) ∈ srGluedConicalDomainUV c_axis δ_u),
    ∀ (X Y : ℝ), inClosedUnitDisk2 X Y →
      let g_bg : TwoChartSym2Field4 :=
        fun b' z => srGluedMatrix4 (g_ang b' z) (b_shift b' z) (I_ang b' z) (I_u b' z)
      let S_uv := constUVSphereSection4 (U_uv := srGluedConicalDomainUV c_axis δ_u) u v huv
      let L_out_bg : Bool → Vec4 → Fin 4 → ℝ := fun _ _ μ => if μ = 1 then 1 else 0
      0 < nullExpansionOnSphere4 g_bg S_uv L_out_bg b X Y
  h_af_initial_cone : IsAsymptoticallyFlatOutgoingCone4
    (srGluedConicalDomainUV c_axis δ_u) (-1) c_axis
    (fun b z => srGluedMatrix4 (g_ang b z) (b_shift b z) (I_ang b z) (I_u b z))
  h_kappa_self_similar_horizon :
    ∃ (B_azim : Bool → ℝ → ℝ) (η_merid : ℝ → ℝ),
      (∀ b : Bool,
        ContDiffOn ℝ (⊤ : ℕ∞) (B_azim b) (Set.Icc (γ_SR ^ 2) (4 - γ_SR ^ 2))) ∧
      (∀ (b : Bool) (r2 : ℝ), γ_SR ^ 2 ≤ r2 → r2 ≤ 4 - γ_SR ^ 2 →
        |B_azim b r2| ≤ C_hor) ∧
      (∀ r2 : ℝ, 1 / 4 < r2 → r2 < 4 →
        B_azim true (1 / r2) = B_azim false r2) ∧
      (∀ r2 ∈ Set.Icc (2 / 3 : ℝ) (8 / 9 : ℝ),
        c_twist ≤ |B_azim false r2|) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) η_merid (Set.Icc (-6 / 7 : ℝ) (6 / 7)) ∧
      (∀ y ∈ Set.Icc (-6 / 7 : ℝ) (6 / 7),
        |η_merid y - ν_eq * y| ≤ C_hor * ε ^ ((5 : ℝ) / 2) ∧
        deriv η_merid y ≤ ν_eq) ∧
      (∀ (j : ℕ), j ≤ N_bg → ∀ y ∈ Set.Icc (-6 / 7 : ℝ) (6 / 7),
        |iteratedDeriv j η_merid y| ≤ C_hor) ∧
      ∀ (b : Bool) (u v X Y : ℝ),
        u ∈ Set.Ico (-1 : ℝ) 0 →
        |v| ≤ (|c_axis| / 2) * (-u) →
        inStereoDisk2 X Y →
        let g_bg : TwoChartSym2Field4 :=
          fun b' z => srGluedMatrix4 (g_ang b' z) (b_shift b' z) (I_ang b' z) (I_u b' z)
        let x := coord4 u v X Y
        let x0 := coord4 u 0 X Y
        let r2 := X ^ 2 + Y ^ 2
        let y_colat := (if b then (-1 : ℝ) else 1) * (1 - r2) / (1 + r2)
        let θ4_x := outgoingExpansionScalar4 g_bg b x
        let θ4_0 := outgoingExpansionScalar4 g_bg b x0
        let b_eff_bg : Vec4 → Fin 2 → ℝ :=
          fun z => srEffectiveShift2 (g_ang b z) (b_shift b z) (I_ang b z)
        let I_u_eff_bg : Vec4 → ℝ :=
          fun z => srEffectiveLapse (g_ang b z) (b_shift b z) (I_ang b z) (I_u b z)
        let θ3_0 := srIncomingExpansionScalar4 (g_ang b) b_eff_bg I_u_eff_bg x0
        let dir_lapse := srEffectiveLapse (g_ang b x) (b_shift b x) (I_ang b x) (I_u b x)
        (inClosedUnitDisk2 X Y →
          (∀ A B : Fin 2,
            |((-u) ^ 2)⁻¹ * g_ang b x A B - roundS2Metric2 X Y A B| ≤
              C_hor * (ε + (|v| / (-u)) ^ s_bg)) ∧
          |θ4_0 - 2 / (-u)| ≤ C_hor * ε / (-u) ∧
          |(-u) * (-θ3_0) - 2| ≤ C_hor * ε ^ 2 ∧
          |θ4_x - θ4_0| ≤ (C_hor * (1 + ε⁻¹) / (-u)) * (|v| / (-u)) ^ s_bg ∧
          Real.sqrt (outgoingShearNormSq4 g_bg b x) ≤ C_hor * (1 + ε⁻¹) / (-u) ∧
          |dir_lapse - (κ / (-u)) * v| ≤
            C_hor * (-u)⁻¹ * |v| * (|v| / (-u)) ^ ((1 : ℝ) / 2) ∧
          (∀ A : Fin 2,
            |I_ang b x A| ≤ C_hor * (|v| / (-u)) ^ ((3 : ℝ) / 4)) ∧
          (γ_SR ^ 2 ≤ r2 →
            ∀ A : Fin 2,
              |(-u) * b_shift b x A -
                  ε * B_azim b r2 * stereoAzimuthVec2 b X Y A| ≤
                C_hor * (ε ^ 2 + (|v| / (-u)) ^ s_bg))) ∧
        (r2 ∈ Set.Icc (2 / 3 : ℝ) (8 / 9 : ℝ) →
          (c_twist / 2) * ε ≤
            Real.sqrt (((-u) * b_shift false x0 0) ^ 2 + ((-u) * b_shift false x0 1) ^ 2)) ∧
        (4 * γ_SR ^ 2 ≤ r2 →
          |(-u) * (X * b_shift b x 0 + Y * b_shift b x 1) +
              (ν_eq / 4) * (1 - r2 ^ 2)| ≤
            C_hor * (ε ^ ((5 : ℝ) / 2) + (|v| / (-u)) ^ s_bg)) ∧
        (r2 ∈ Set.Icc (1 / 13 : ℝ) 2 →
          |(-u) * (-θ3_0) - (2 - ν_eq)| ≤ C_hor * ε ^ ((5 : ℝ) / 2) ∧
          (-u) * ((if b then (4 : ℝ) else -4) / (1 + r2) ^ 2) *
              (X * b_shift b x0 0 + Y * b_shift b x0 1) =
            η_merid y_colat)

/-- Conical `(u, v̂)` domain `srGluedConicalDomainUV bg.c_axis bg.δ_u` of `bg`. -/
def TwistedSRGluedCollar4.domainUV {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) : Set (ℝ × ℝ) :=
  srGluedConicalDomainUV bg.c_axis bg.δ_u

/-- Full two-chart `S²` glued `4 × 4` metric `g_bg` of a `TwistedSRGluedCollar4`. -/
def TwistedSRGluedCollar4.metric {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) : TwoChartSym2Field4 :=
  fun b x => srGluedMatrix4 (bg.g_ang b x) (bg.b_shift b x) (bg.I_ang b x) (bg.I_u b x)

/-- Effective contravariant incoming shift field of `bg : TwistedSRGluedCollar4`. -/
def TwistedSRGluedCollar4.bEff {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) (b : Bool) (x : Vec4) :
    Fin 2 → ℝ :=
  srEffectiveShift2 (bg.g_ang b x) (bg.b_shift b x) (bg.I_ang b x)

/-- Effective directional incoming lapse field of `bg : TwistedSRGluedCollar4`. -/
def TwistedSRGluedCollar4.lapseEff {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) (b : Bool) (x : Vec4) : ℝ :=
  srEffectiveLapse (bg.g_ang b x) (bg.b_shift b x) (bg.I_ang b x) (bg.I_u b x)

/-- Active non-flat twisted Shlapentokh-Rothman collar regime (`0 < c_twist`, `0 < c_drift`,
`0 < bg.ε`, `0 < bg.κ`, hence `0 < bg.ν_eq`, with non-vanishing 4D Riemann curvature on both
interior `{v̂ < 0}` and exterior `{v̂ > 0}` sides of `H = {v̂ = 0}`). -/
def TwistedSRGluedCollar4.IsActivelyTwisted {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) : Prop :=
  0 < c_twist ∧
  0 < c_drift ∧
  0 < bg.ε ∧
  0 < bg.κ ∧
  (∃ x ∈ chartDomain4 bg.domainUV, x 1 < 0 ∧
    ∃ a b_i i j : Fin 4, chartRiemann4 (bg.metric false) x a b_i i j ≠ 0) ∧
  (∃ x ∈ chartDomain4 bg.domainUV, 0 < x 1 ∧
    ∃ a b_i i j : Fin 4, chartRiemann4 (bg.metric false) x a b_i i j ≠ 0)

/-- Sharp `C^0_{S²}` / `γ_SR → 0` threshold Hölder exponent `γ_thr(κ) = 2κ / (1 - 2κ)` of
**Rodnianski & Shlapentokh-Rothman** (`arXiv:1912.08478`, Remark 3.2 eq. `(3.2)`). -/
def TwistedSRGluedCollar4.thresholdExponent {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) : ℝ :=
  2 * bg.κ / (1 - 2 * bg.κ)

/-- Angular-order-`m` `div_{S²}((-u) b) = +ν_eq`-corrected meridional-drift pre-compensated
threshold exponent `γ_m(κ, ν_eq) = (2κ - (m + 1/2) ν_eq) / (1 - 2κ)` (converging to
`bg.thresholdExponent = 2κ / (1 - 2κ)` as `γ_SR → 0`). -/
def TwistedSRGluedCollar4.meridionalThresholdExponent {N_bg : ℕ}
    {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift) (m : ℕ) : ℝ :=
  (2 * bg.κ - ((m : ℝ) + 1 / 2) * bg.ν_eq) / (1 - 2 * bg.κ)

/-! ### 5. Constructive Pre-Compensated Cone Data, Type-Closed 4D Pure-Vacuum Strip Collapse, and Global Penrose Incompleteness -/

/-- Replace only the `2 × 2` angular screen block `{2, 3} × {2, 3}` of a `4 × 4` double-null matrix
`G` by `γ_f`, keeping all non-angular components `(0, 0), (0, 1), (0, A), (1, 1), (1, A)` unchanged. -/
def replaceScreenBlock4 (G : Matrix (Fin 4) (Fin 4) ℝ) (γ_f : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    match i, j with
    | 2, 2 => γ_f 0 0
    | 2, 3 => γ_f 0 1
    | 3, 2 => γ_f 1 0
    | 3, 3 => γ_f 1 1
    | _, _ => G i j

/-- Meridional-drift pre-compensated free characteristic outgoing-cone data `g_free` on `{u = -1}`
over a `TwistedSRGluedCollar4`, parameterized uniformly for interior (`isInterior = true`,
`v̂ ∈ [-2δ, -δ] ⊂ {v̂ < 0}` strictly prior to `H = {v̂ = 0}`) and exterior (`isInterior = false`,
`v̂ ∈ [δ, 2δ] ⊂ {v̂ > 0}`) pulses:
- agrees identically with `bg.metric` outside the middle sub-interval
  `[v_in + δ/4, v_out - δ/4] ⊂ (v_in, v_out)` along `{u = -1}` (in particular on the entire
  pre-pulse inner segment `v̂ ≤ v_in`) and on both polar caps `{X² + Y² ≤ 4 γ_SR²}`;
- perturbs only the unimodular conformal `2 × 2` screen block (`det g_free_ang = det bg.g_ang`),
  with smooth `C^∞` perturbation `g_free - bg.metric` along `{u = -1}`, angular `C²_{S²}` screen
  bound `≤ 1/128` (even at `m = 0`), and non-zero gauge-invariant intrinsic outgoing shear
  perturbation `outgoingTraceFreeShear2 g_free - outgoingTraceFreeShear2 bg.metric`;
- satisfies `< η` smallness in `C^{1,α}_{v̂} C^m_{S²}` (and corner-product `C^{1, min α bg.s_bg}_{v̂} C^m_{S²}`
  globally when `isInterior = true`);
- along backward orbits of the horizon cosine-colatitude flow `dy/ds = η_merid(y)` from
  `s_* = -log(-u_star)` to `0` covering `|y_end| ≤ 4/5` (`sin²θ = 1 - y_end² ≥ 9/25`, with a
  `± 1/64` lateral buffer around `γ_y(0)` absorbing off-horizon 3D ray drift), delivers
  `div_{S²}((-u) b) = +ν_eq`-compensated blueshift-scaled shear perturbation energy
  `(-u_star)^{-(1 + 2κ - ν_eq)} E_diff_pulse ≥ 20 (1 - y_end²)² = 20 sin⁴θ`. -/
def IsPrecompensatedShortPulseConeData4
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift)
    (isInterior : Bool) (m : ℕ) (α η δ u_star : ℝ)
    (g_free : TwoChartSym2Field4) : Prop :=
  let v_in : ℝ := if isInterior then -2 * δ else δ
  let v_out : ℝ := if isInterior then -δ else 2 * δ
  let s_star : ℝ := -Real.log (-u_star)
  let R_trap : ℝ := δ / (-u_star) ^ (1 - 2 * bg.κ)
  0 < δ ∧
  δ < min (|bg.c_axis| / 8) (1 / 8) ∧
  -1 < 2 * u_star ∧
  u_star < 0 ∧
  C_hor ^ 2 * (1 + bg.ε⁻¹) ^ 2 * R_trap ≤ 1 / 4096 ∧
  (C_hor / (bg.s_bg * (1 - 2 * bg.κ))) * (4 * R_trap) ^ bg.s_bg ≤ 1 / 256 ∧
  IsTwoChartS2MetricOn4 bg.domainUV g_free ∧
  IsAsymptoticallyFlatOutgoingCone4 bg.domainUV (-1) bg.c_axis g_free ∧
  (∀ (b : Bool), ∀ v > bg.c_axis, ∀ (X Y : ℝ), inStereoDisk2 X Y →
    let x := coord4 (-1) v X Y
    let γ_f := outgoingSphereMetric2 g_free b x
    let γ_0 := bg.g_ang b x
    g_free b x = replaceScreenBlock4 (bg.metric b x) γ_f ∧
    γ_f 0 0 * γ_f 1 1 - (γ_f 0 1) ^ 2 = γ_0 0 0 * γ_0 1 1 - (γ_0 0 1) ^ 2) ∧
  (∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ ((N_bg - 2 : ℕ) : ℕ∞)
      (fun x => g_free b x μ ν - bg.metric b x μ ν)
      {x : Vec4 | x ∈ chartDomain4 bg.domainUV ∧ x 1 ≠ 0}) ∧
  (∀ (b : Bool), ∀ v > bg.c_axis, (v ≤ v_in + δ / 4 ∨ v_out - δ / 4 ≤ v) →
    ∀ (X Y : ℝ), inStereoDisk2 X Y →
      g_free b (coord4 (-1) v X Y) = bg.metric b (coord4 (-1) v X Y)) ∧
  (∀ (b : Bool), ∀ v > bg.c_axis, ∀ (X Y : ℝ),
    X ^ 2 + Y ^ 2 ≤ 4 * γ_SR ^ 2 →
      g_free b (coord4 (-1) v X Y) = bg.metric b (coord4 (-1) v X Y)) ∧
  (∀ (b : Bool), ∀ v ∈ Set.Icc v_in v_out, ∀ (X Y : ℝ), inStereoDisk2 X Y →
    ∀ (jX jY : ℕ), jX + jY ≤ 2 → ∀ A B : Fin 2,
      |iteratedAngularPartial4 jX jY
          (fun z => outgoingSphereMetric2 g_free b z A B - bg.g_ang b z A B)
          (coord4 (-1) v X Y)| ≤ 1 / 128) ∧
  (∀ (b : Bool) (v X Y : ℝ), v ∈ Set.Icc v_in v_out → inStereoDisk2 X Y →
    outgoingShearDiffNormSq4 g_free bg.metric b (coord4 (-1) v X Y) ≤
      (256 / δ) * (-u_star) ^ (1 + 2 * bg.κ - bg.ν_eq)) ∧
  (∃ (b : Bool), ∃ v ∈ Set.Ioo v_in v_out, ∃ (X Y : ℝ),
    inClosedUnitDisk2 X Y ∧
    outgoingTraceFreeShear2 g_free b (coord4 (-1) v X Y) ≠
      outgoingTraceFreeShear2 bg.metric b (coord4 (-1) v X Y)) ∧
  (if isInterior then
    OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) (-δ / 2)) α m
      (fun b x => g_free b x - bg.metric b x) η ∧
    OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (δ / 2)) α m
      (fun b x => g_free b x - bg.metric b x) η ∧
    OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) 1) (min α bg.s_bg) m
      (fun b x => g_free b x - bg.metric b x) η ∧
    OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (bg.c_axis / 2)) (min α bg.s_bg) m
      (fun b x => g_free b x - bg.metric b x) η
  else
    OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) 1) α m
      (fun b x => g_free b x - bg.metric b x) η ∧
    OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (bg.c_axis / 2)) α m
      (fun b x => g_free b x - bg.metric b x) η) ∧
  (∀ η_merid : ℝ → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) η_merid (Set.Icc (-6 / 7 : ℝ) (6 / 7)) →
    (∀ y ∈ Set.Icc (-6 / 7 : ℝ) (6 / 7),
      |η_merid y - bg.ν_eq * y| ≤ C_hor * bg.ε ^ ((5 : ℝ) / 2) ∧
      deriv η_merid y ≤ bg.ν_eq) →
    ∀ y_end ∈ Set.Icc (-4 / 5 : ℝ) (4 / 5),
      ∃ γ_y : ℝ → ℝ,
        γ_y s_star = y_end ∧
        (∀ s ∈ Set.Icc 0 s_star,
          γ_y s ∈ Set.Icc (-6 / 7 : ℝ) (6 / 7) ∧
          HasDerivWithinAt γ_y (η_merid (γ_y s)) (Set.Icc 0 s_star) s) ∧
        ∀ (b : Bool) (X₀ Y₀ : ℝ),
          X₀ ^ 2 + Y₀ ^ 2 ∈ Set.Icc (1 / 13 : ℝ) 2 →
          |((if b then (-1 : ℝ) else 1) * (1 - (X₀ ^ 2 + Y₀ ^ 2)) / (1 + (X₀ ^ 2 + Y₀ ^ 2))) -
              γ_y 0| ≤ 1 / 64 →
          let E_diff_pulse :=
            ∫ v in v_in..v_out,
              outgoingShearDiffNormSq4 g_free bg.metric b (coord4 (-1) v X₀ Y₀)
          20 * (1 - y_end ^ 2) ^ 2 ≤ (-u_star) ^ (-(1 + 2 * bg.κ - bg.ν_eq)) * E_diff_pulse)

/-- **Type-Closed 4D Pure-Vacuum Short-Pulse Characteristic-Strip Development**
connecting a metric-bound background `bg : TwistedSRGluedCollar4` and initial outgoing-cone
conformal data `g_free` (or homogeneous zero-pulse data `g_free = bg.metric`) to a **single**
`C^{N_bg - 4}` 4D pure-vacuum (`chartRicci4 = 0` for all 10 components!) two-chart `S²` spacetime
`g` across the pulse strip bounded between forward incoming null hypersurfaces `C_1` (launched from
`v_in`) and `C_2` (launched from `v_out`):
- **Strict causal determinism**: `g` equals `bg.metric` everywhere on and to the causal past
  `v̂ ≤ C_1.V_in` of the inner incoming cone `C_1`, `bg.metric` is pure vacuum (`chartRicci4 = 0`)
  on `U_strip` (`{v̂ ≠ 0}`), and `g`'s unimodular conformal screen metric on
  `{u = -1, v̂ ∈ [v_in, v_out]}` equals that of `g_free`;
- **Zero assumed trapping or outgoing-shear lower bound**: no lower bound on
  `outgoingShearNormSq4 g` or `outgoingShearDiffNormSq4 g bg.metric` for `u > -1` and no upper
  bound on `outgoingExpansionScalar4 g` inside `(C_1, C_2]` is assumed; only `ScreenLayer`-style
  scale-weighted background-proximity and angular-torsion perturbation upper bounds across the thin
  strip width `C_2.V_in - C_1.V_in ~ δ (-u)^{2κ}` are imposed (every difference bound reduces to
  `0 ≤ ...` when `g_s = bg.metric`, so flat 4D Minkowski space `bg_mink` inhabits this exact
  structure in Part 4(b)(i)). -/
structure ShortPulseVacuumStripDevelopment4
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift)
    (isInterior : Bool) (δ u_star : ℝ)
    (g_free : TwoChartSym2Field4) where
  U_strip : Set (ℝ × ℝ)
  u_top : ℝ
  g_ang_s : Bool → Vec4 → Matrix (Fin 2) (Fin 2) ℝ
  b_shift_s : Bool → Vec4 → Fin 2 → ℝ
  I_ang_s : Bool → Vec4 → Fin 2 → ℝ
  I_u_s : Bool → Vec4 → ℝ
  T_s : Bool → Vec4 → Fin 4 → ℝ
  h_utop : (1 / 4 : ℝ) * u_star < u_top ∧ u_top < 0
  h_conn : IsConnected U_strip
  h_side : U_strip ⊆ bg.domainUV ∧
    ∀ p ∈ U_strip, if isInterior then p.2 < 0 else 0 < p.2
  h_ang_pos : ∀ (b : Bool), ∀ x ∈ chartDomain4 U_strip,
    (g_ang_s b x).IsSymm ∧
    0 < g_ang_s b x 0 0 ∧
    0 < g_ang_s b x 0 0 * g_ang_s b x 1 1 - (g_ang_s b x 0 1) ^ 2
  h_vacuum : IsTwoChartS2CnVacuumOn4 (N_bg - 4) U_strip
    (fun b x => srGluedMatrix4 (g_ang_s b x) (b_shift_s b x) (I_ang_s b x) (I_u_s b x))
  h_bg_vacuum_on_strip : ∀ (b : Bool), ∀ x ∈ chartDomain4 U_strip, ∀ i j : Fin 4,
    chartRicci4 (bg.metric b) x i j = 0
  h_time_orient : IsCalibratedTimeOrientationOn4 U_strip
    (fun b x => srGluedMatrix4 (g_ang_s b x) (b_shift_s b x) (I_ang_s b x) (I_u_s b x))
    T_s
  C_1 : IncomingNullHypersurface4 U_strip
    (fun b x => srGluedMatrix4 (g_ang_s b x) (b_shift_s b x) (I_ang_s b x) (I_u_s b x))
  C_2 : IncomingNullHypersurface4 U_strip
    (fun b x => srGluedMatrix4 (g_ang_s b x) (b_shift_s b x) (I_ang_s b x) (I_u_s b x))
  h_cones_range :
    C_1.u_min = -1 ∧ C_1.u_max = u_top ∧
    C_2.u_min = -1 ∧ C_2.u_max = u_top
  h_cones_init : ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
    C_1.V_in b (coord4 (-1) 0 X Y) = (if isInterior then -2 * δ else δ) ∧
    C_2.V_in b (coord4 (-1) 0 X Y) = (if isInterior then -δ else 2 * δ)
  h_strip_cov : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ico (-1 : ℝ) u_top → inStereoDisk2 X Y →
    let v1 := C_1.V_in b (coord4 u 0 X Y)
    let v2 := C_2.V_in b (coord4 u 0 X Y)
    v1 < v2 ∧
    (1 / 2 : ℝ) * δ * (-u) ^ (2 * bg.κ) ≤ |v1| ∧
    (1 / 2 : ℝ) * δ * (-u) ^ (2 * bg.κ) ≤ |v2| ∧
    |v2| ≤ 4 * δ * (-u) ^ (2 * bg.κ) ∧
    |v1| ≤ 4 * δ * (-u) ^ (2 * bg.κ) ∧
    ∀ v ∈ Set.Icc v1 v2, (u, v) ∈ U_strip
  h_causal_past_eq : ∀ (b : Bool) (u v X Y : ℝ),
    (u, v) ∈ U_strip → u ∈ Set.Ico (-1 : ℝ) u_top → inStereoDisk2 X Y →
    v ≤ C_1.V_in b (coord4 u 0 X Y) →
    g_ang_s b (coord4 u v X Y) = bg.g_ang b (coord4 u v X Y) ∧
    b_shift_s b (coord4 u v X Y) = bg.b_shift b (coord4 u v X Y) ∧
    I_ang_s b (coord4 u v X Y) = bg.I_ang b (coord4 u v X Y) ∧
    I_u_s b (coord4 u v X Y) = bg.I_u b (coord4 u v X Y)
  h_initial_conformal_eq : ∀ (b : Bool) (v X Y : ℝ),
    v ∈ Set.Icc (if isInterior then -2 * δ else δ) (if isInterior then -δ else 2 * δ) →
    inStereoDisk2 X Y →
    unimodularScreen2 (g_ang_s b (coord4 (-1) v X Y)) =
      unimodularScreen2 (outgoingSphereMetric2 g_free b (coord4 (-1) v X Y))
  h_strip_screen_reg : ∀ (b : Bool) (u v X Y : ℝ),
    u ∈ Set.Ico (-1 : ℝ) u_top →
    inStereoDisk2 X Y →
    v ∈ Set.Icc (C_1.V_in b (coord4 u 0 X Y)) (C_2.V_in b (coord4 u 0 X Y)) →
    let x := coord4 u v X Y
    let x0 := coord4 u 0 X Y
    let b_eff_s : Vec4 → Fin 2 → ℝ :=
      fun z => srEffectiveShift2 (g_ang_s b z) (b_shift_s b z) (I_ang_s b z)
    let I_u_eff_s : Vec4 → ℝ :=
      fun z => srEffectiveLapse (g_ang_s b z) (b_shift_s b z) (I_ang_s b z) (I_u_s b z)
    let b_eff_bg : Vec4 → Fin 2 → ℝ := bg.bEff b
    let I_u_eff_bg : Vec4 → ℝ := bg.lapseEff b
    let θ3_s := srIncomingExpansionScalar4 (g_ang_s b) b_eff_s I_u_eff_s x
    let θ3_bg := srIncomingExpansionScalar4 (bg.g_ang b) b_eff_bg I_u_eff_bg x
    let θ3_bg_0 := srIncomingExpansionScalar4 (bg.g_ang b) b_eff_bg I_u_eff_bg x0
    let T_tors_s := srTorsionSourceTensor2 (g_ang_s b) b_eff_s x
    let T_tors_bg := srTorsionSourceTensor2 (bg.g_ang b) b_eff_bg x
    let A_init : ℝ := Real.sqrt ((256 / δ) * (-u_star) ^ (1 + 2 * bg.κ - bg.ν_eq))
    -- (i) Screen metric ellipticity, angular C² proximity to round S², and deformed-cut C² cone bounds:
    (∀ (jX jY : ℕ), jX + jY ≤ 2 → ∀ A B : Fin 2,
      |iteratedAngularPartial4 jX jY
          (fun z => ((-u) ^ 2)⁻¹ * g_ang_s b z A B - roundS2Metric2 (z 2) (z 3) A B) x| ≤
        1 / 32) ∧
    (∀ A B : Fin 2,
      |(-u)⁻¹ * Coordinate.partialAlong basisVec4 0 (fun z => g_ang_s b z A B) x -
          (-2) * roundS2Metric2 X Y A B| ≤
        1 / 16) ∧
    (∀ A : Fin 2,
      |(-u) * b_eff_s x A - (-u) * bg.b_shift b x0 A| ≤
        C_hor * (1 + bg.ε⁻¹) * (|v| / (-u)) ∧
      |(-u) * b_shift_s b x A| ≤ 2 * C_hor * bg.ε ∧
      |(-u) * Coordinate.partialAlong basisVec4 0 (fun z => b_shift_s b z A) x| ≤ 1 / 16 ∧
      |(-u) * Coordinate.partialAlong basisVec4 2 (fun z => b_shift_s b z A) x| +
        |(-u) * Coordinate.partialAlong basisVec4 3 (fun z => b_shift_s b z A) x| ≤ 1 / 16 ∧
      |I_ang_s b x A| ≤ 1 / 64 ∧
      |Coordinate.partialAlong basisVec4 (if A = 0 then 2 else 3) (C_2.V_in b) x0| ≤
        C_hor * δ * (-u) ^ (2 * bg.κ - bg.ν_eq) * (-u_star) ^ (-bg.ν_eq) ∧
      (-u)⁻¹ * |Coordinate.partialAlong basisVec4 (if A = 0 then 2 else 3) (C_2.V_in b) x0| ≤
        1 / 64 ∧
      (-u)⁻¹ *
        |iteratedAngularPartial4 (if A = 0 then 2 else 0) (if A = 0 then 0 else 2)
          (C_2.V_in b) x0| ≤ 1 / 64 ∧
      (-u)⁻¹ *
        |iteratedAngularPartial4 1 1 (C_2.V_in b) x0| ≤ 1 / 64) ∧
    -- (ii) Incoming optical expansion (relative to div-b-consistent horizon θ3_bg_0), incoming shear, and lapse rate:
    |(-u) * (-θ3_s) - (-u) * (-θ3_bg_0)| ≤ C_hor * (|v| / (-u)) ^ bg.s_bg ∧
    (-u) * Real.sqrt (srIncomingShearNormSq4 (g_ang_s b) b_eff_s I_u_eff_s x) ≤ 1 / 16 ∧
    |I_u_eff_s x - (bg.κ / (-u)) * v| ≤
      C_hor * (-u)⁻¹ * |v| * (|v| / (-u)) ^ ((1 : ℝ) / 2) ∧
    |(-u) * Coordinate.partialAlong basisVec4 1 I_u_eff_s x - bg.κ| ≤
      C_hor * (|v| / (-u)) ^ bg.s_bg ∧
    (∀ A : Fin 2,
      |(-u) * Coordinate.partialAlong basisVec4 (if A = 0 then 2 else 3) I_u_eff_s x| ≤
        C_hor * (|v| / (-u))) ∧
    (∀ A : Fin 2,
      |(-u) ^ 2 * Coordinate.partialAlong basisVec4 1 (fun z => b_eff_s z A) x| ≤
        C_hor * (1 + bg.ε⁻¹) + C_hor * A_init * (-u) ^ (-2 * bg.κ - bg.ν_eq) * (-u_star) ^ (-bg.ν_eq)) ∧
    -- (iii) Background-to-strip perturbation difference upper bounds across `[C_1, C_2]`
    -- (every LHS vanishes identically when `g_s = bg.metric`, with zero assumed lower bound on shear):
    (∀ A B : Fin 2,
      ((-u) ^ 2)⁻¹ * |g_ang_s b x A B - bg.g_ang b x A B| ≤
        C_hor * A_init * δ * (-u)⁻¹ ∧
      (-u)⁻¹ *
        |Coordinate.partialAlong basisVec4 1
          (fun z => outgoingTraceFreeShear2 bg.metric b z A B) x| ≤
        C_hor * (1 + bg.ε⁻¹) * (-u)⁻¹ * (|v| / (-u)) ^ (bg.s_bg - 1) ∧
      (-u) ^ 2 * |T_tors_s A B - T_tors_bg A B| ≤
        C_hor * A_init * δ * (-u) ^ (-(1 - 2 * bg.ν_eq)) * (-u_star) ^ (-2 * bg.ν_eq)) ∧
    (∀ A : Fin 2,
      (-u) * |b_eff_s x A - b_eff_bg x A| ≤
        C_hor * A_init * δ * (-u) ^ (-1 - bg.ν_eq) * (-u_star) ^ (-bg.ν_eq) ∧
      (∀ B : Fin 2,
        (-u) *
          |Coordinate.partialAlong basisVec4 (if B = 0 then 2 else 3)
            (fun z => b_eff_s z A - b_eff_bg z A) x| ≤
          C_hor * A_init * δ * (-u) ^ (-1 - 2 * bg.ν_eq) * (-u_star) ^ (-2 * bg.ν_eq))) ∧
    |I_u_eff_s x - I_u_eff_bg x| ≤
      C_hor * A_init * δ ^ 2 * (-u) ^ (-2 + 2 * bg.κ) ∧
    (-u) * |θ3_s - θ3_bg| +
      (-u) * |Coordinate.partialAlong basisVec4 1 (fun z => I_u_eff_s z - I_u_eff_bg z) x| ≤
      C_hor * A_init * δ * (-u)⁻¹

/-- Full `4 × 4` two-chart `S²` pure-vacuum metric of a `ShortPulseVacuumStripDevelopment4`. -/
def ShortPulseVacuumStripDevelopment4.metric
    {N_bg : ℕ} {γ_SR C_hor c_twist c_drift : ℝ}
    {bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift}
    {isInterior : Bool} {δ u_star : ℝ} {g_free : TwoChartSym2Field4}
    (strip : ShortPulseVacuumStripDevelopment4 bg isInterior δ u_star g_free) :
    TwoChartSym2Field4 :=
  fun b x =>
    srGluedMatrix4 (strip.g_ang_s b x) (strip.b_shift_s b x) (strip.I_ang_s b x) (strip.I_u_s b x)

/-- **Main Claim — Metric-Bound Meridional-Drift Pre-Compensated Below-Threshold Short-Pulse
Collapse, Global Penrose Future Null Geodesic Incompleteness, and Three-Tier Non-Vacuity**:
1. (*Universal `ν_eq := 0` Regression Refutation & Constructive Pre-Compensated Outgoing-Cone
   Characteristic Data Across `0 ≤ α < (2κ - (m + 1/2) ν_eq) / (1 - 2κ)`*):
   For every differentiability order `N_bg ≥ 12` and outer SR geometry parameters
   `0 < γ_SR ≤ 1/8`, `1 ≤ C_hor`, `0 < c_twist ≤ C_hor`, and `0 < c_drift ≤ 16`, there exists a
   twist threshold `ε₀ > 0` (`C_hor * ε₀ ≤ c_twist / 4`) such that for **every** active metric-bound
   twisted collar `bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift` (`bg.IsActivelyTwisted`,
   `bg.ε ≤ ε₀`), no `bg0` with `bg0.ν_eq = 0` can share `bg.metric`, and for every side
   `isInterior : Bool` (`true` = interior `{v̂ < 0}` prior to `H = {v̂ = 0}`, `false` = exterior
   `{v̂ > 0}`), every angular order `m : ℕ` with `m + 6 ≤ N_bg` and `(m + 1/2) * bg.ν_eq < 2 * bg.κ`,
   every below-threshold Hölder exponent `α ∈ [0, bg.meridionalThresholdExponent m)`, and every
   `η > 0`, there exist `δ > 0`, `u_star ∈ (-1/2, 0)`, and explicit `< η`-small free characteristic
   cone data `g_free` satisfying `IsPrecompensatedShortPulseConeData4 bg isInterior m α η δ u_star g_free`.
2. (*Type-Closed 4D Pure-Vacuum Strip Collapse to a Closed Trapped 2-Sphere `S_trap ≅ S²`*):
   For **every** `C^{N_bg - 4}` 4D pure-vacuum (`chartRicci4 = 0`) characteristic-strip development
   `strip : ShortPulseVacuumStripDevelopment4 bg isInterior δ u_star g_free` of that pre-compensated
   initial data `g_free` (agreeing identically with `bg.metric` on and prior to `C_1`), `strip`
   necessarily contains a closed spacelike strictly trapped 2-sphere
   `S_trap : ClosedSphereSection4 strip.U_strip` (`IsClosedTrappedSphere4 strip.metric strip.T_s strip.C_2 S_trap`,
   with `θ_out < 0` and `θ_in < 0` everywhere on `S²`) strictly prior to `{u = 0}`
   (`-1 < S_trap.u_fn < 0`).
3. (*Unconditional Global Penrose Future Null Geodesic Incompleteness on `TruthMines.Core.Geometry.Lorentzian`*):
   For **every** smooth two-chart `S²` 4D pure-vacuum collar `(U_uv, g, T)`
   (`IsTwoChartS2SmoothVacuumOn4 U_uv g`) carrying an incoming null hypersurface `C_in` and a closed
   spacelike strictly trapped 2-sphere `S_trap` (`IsClosedTrappedSphere4 g T C_in S_trap`), and
   **every** connected Hausdorff smooth noncompact-Cauchy globally hyperbolic 4D pure-vacuum
   extension `(M, G, T_M)` (`IsNoncompactCauchyGloballyHyperbolicVacuum4 G T_M`) into which
   `(U_uv, g, T)` embeds (`EmbedsTwoChartS2CollarInto4 U_uv g T G T_M`), `(M, G, D, T_M)` is
   **future null geodesically incomplete** (`¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T_M`).
4. (*Three-Tier Non-Vacuity and `ν_eq := 0` Regression Certification*):
   - **(4a) Active Metric-Bound Twisted Collar Inhabitants & `ν_eq := 0` Refutation:** for every
     `N_bg ≥ 12` and `γ_SR ∈ (0, 1/8]`, there exist `C_hor ≥ 1`, `c_twist ∈ [1/16, C_hor]`, and
     `c_drift ∈ (0, 16]` such that for **every** `ε ∈ (0, ε₀]`, there exists an explicit inhabitant
     `bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift` with `bg.ε = ε` and `0 < bg.ν_eq`,
     **and no `bg0 : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist 0` with `bg0.ν_eq = 0` can share
     the metric `bg0.metric = bg.metric`**;
   - **(4b) Joint 10-Component 4D Pure-Vacuum Strip Inhabitant & Active Twisted Focusing Witness:**
     (i) flat 4D Minkowski space in two-chart `S²` double-null coordinates jointly inhabits both
     `bg_mink : TwistedSRGluedCollar4 12 (1 / 8) 16 0 0` and
     `strip_mink : ShortPulseVacuumStripDevelopment4 bg_mink isInterior δ_m u_m bg_mink.metric`
     (with `IsTwoChartS2SmoothVacuumOn4 strip_mink.U_strip strip_mink.metric`, all 10 components
     `chartRicci4 = 0`, and no trapped 2-sphere) on both interior and exterior sides, certifying
     at the Lean type level that every hypothesis field of `TwistedSRGluedCollar4` and
     `ShortPulseVacuumStripDevelopment4` is jointly consistent, and (ii) in the active twisted
     regime (`bg.IsActivelyTwisted`, `0 < bg.ε ≤ ε₀`, `0 < bg.ν_eq`) with `g_free` from Part 1,
     there exists an explicit smooth two-chart `S²` strip metric `g_act` agreeing with `bg.metric`
     on `{v̂ ≤ C_1.V_in}` and matching `unimodularScreen2` of `g_free` on `{u = -1}`, solving the
     exact outgoing 4D Raychaudhuri equation `chartRicci4 (g_act b) x 1 1 = 0` across the entire
     strip, and forming `IsClosedTrappedSphere4`;
   - **(4c) Exact Non-Flat 4D Pure-Vacuum Global Collapse & Penrose Incompleteness Witness:** there
     exists an explicit connected Hausdorff smooth non-flat (`chartRiemann4 ≠ 0`) 4D pure-vacuum
     collar and globally hyperbolic extension `(M_wit, G_wit, T_M)` (`IsTwoChartS2SmoothVacuumOn4`,
     `IsAsymptoticallyFlatOutgoingCone4` on `{u = -1}`, `IsClosedTrappedSphere4` at `-1 < u < 0`,
     and `IsNoncompactCauchyGloballyHyperbolicVacuum4 G_wit T_M`) that is future null geodesically
     incomplete. -/
def Claim.twisted_vacuum_c1s_below_threshold_collapse : Prop :=
  -- (1) & (2): SR quantifier order: fix (N_bg, γ_SR, C_hor, c_twist, c_drift) prior to ε₀
  (∀ (N_bg : ℕ), 12 ≤ N_bg →
    ∀ (γ_SR C_hor c_twist c_drift : ℝ),
      0 < γ_SR → γ_SR ≤ 1 / 8 →
      1 ≤ C_hor →
      0 < c_twist → c_twist ≤ C_hor →
      0 < c_drift → c_drift ≤ 16 →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ C_hor * ε₀ ≤ c_twist / 4 ∧
        -- Part 1 + Part 2 + Universal ν_eq := 0 Regression Refutation across ALL active collars:
        (∀ (bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift),
          bg.IsActivelyTwisted →
          bg.ε ≤ ε₀ →
          (¬ ∃ bg0 : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist 0,
              bg0.ν_eq = 0 ∧ bg0.metric = bg.metric) ∧
          ∀ (isInterior : Bool) (m : ℕ),
            m + 6 ≤ N_bg → ((m : ℝ) + 1 / 2) * bg.ν_eq < 2 * bg.κ →
            ∀ (α : ℝ), 0 ≤ α → α < bg.meridionalThresholdExponent m →
            ∀ (η : ℝ), 0 < η →
              ∃ (δ u_star : ℝ) (g_free : TwoChartSym2Field4),
                IsPrecompensatedShortPulseConeData4 bg isInterior m α η δ u_star g_free ∧
                ∀ (strip : ShortPulseVacuumStripDevelopment4 bg isInterior δ u_star g_free),
                  ∃ S_trap : ClosedSphereSection4 strip.U_strip,
                    IsClosedTrappedSphere4 strip.metric strip.T_s strip.C_2 S_trap ∧
                    ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
                      let z := coord4 0 0 X Y
                      (-1 : ℝ) < S_trap.u_fn b z ∧ S_trap.u_fn b z < 0) ∧
        -- Part 4(a): Active metric-bound twisted collar inhabitants + ν_eq := 0 regression refutation
        (c_twist = 1 / 16 → c_drift = 1 → 64 ≤ C_hor →
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ∃ bg : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist c_drift,
              bg.IsActivelyTwisted ∧
              bg.ε = ε ∧
              0 < bg.ν_eq ∧
              (¬ ∃ bg0 : TwistedSRGluedCollar4 N_bg γ_SR C_hor c_twist 0,
                  bg0.ν_eq = 0 ∧ bg0.metric = bg.metric) ∧
              -- Part 4(b)(ii): Smooth active twisted short-pulse Raychaudhuri focusing strip witness
              ∀ (isInterior : Bool),
                ∃ (δ u_star : ℝ) (g_free g_act : TwoChartSym2Field4)
                  (U_act : Set (ℝ × ℝ)) (T_act : Bool → Vec4 → Fin 4 → ℝ)
                  (C1_act C2_act : IncomingNullHypersurface4 U_act g_act)
                  (S_act : ClosedSphereSection4 U_act),
                  IsPrecompensatedShortPulseConeData4 bg isInterior 2 0 1 δ u_star g_free ∧
                  IsOpen U_act ∧ IsConnected U_act ∧
                  IsTwoChartS2MetricOn4 U_act g_act ∧
                  (∀ (b : Bool) (μ ν : Fin 4),
                    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g_act b x μ ν) (chartDomain4 U_act)) ∧
                  IsCalibratedTimeOrientationOn4 U_act g_act T_act ∧
                  C1_act.u_min = -1 ∧ C2_act.u_min = -1 ∧ C1_act.u_max = C2_act.u_max ∧
                  (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
                    C1_act.V_in b (coord4 (-1) 0 X Y) = (if isInterior then -2 * δ else δ) ∧
                    C2_act.V_in b (coord4 (-1) 0 X Y) = (if isInterior then -δ else 2 * δ)) ∧
                  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_act,
                    x 0 ∈ Set.Ico (-1 : ℝ) C1_act.u_max →
                    x 1 ≤ C1_act.V_in b (coord4 (x 0) 0 (x 2) (x 3)) →
                    g_act b x = bg.metric b x) ∧
                  (∀ (b : Bool) (v X Y : ℝ),
                    v ∈ Set.Icc (if isInterior then -2 * δ else δ)
                      (if isInterior then -δ else 2 * δ) →
                    inStereoDisk2 X Y →
                    unimodularScreen2 (outgoingSphereMetric2 g_act b (coord4 (-1) v X Y)) =
                      unimodularScreen2 (outgoingSphereMetric2 g_free b (coord4 (-1) v X Y))) ∧
                  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_act,
                    chartRicci4 (g_act b) x 1 1 = 0) ∧
                  IsClosedTrappedSphere4 g_act T_act C2_act S_act ∧
                  (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
                    let z := coord4 0 0 X Y
                    (-1 : ℝ) < S_act.u_fn b z ∧ S_act.u_fn b z < 0))) ∧
  -- (3) Unconditional Global Penrose Singularity Theorem on TruthMines.Core.Geometry.Lorentzian
  (∀ (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) (T_orient : Bool → Vec4 → Fin 4 → ℝ)
      (C_in : IncomingNullHypersurface4 U_uv g) (S_trap : ClosedSphereSection4 U_uv),
    IsTwoChartS2SmoothVacuumOn4 U_uv g →
    IsCalibratedTimeOrientationOn4 U_uv g T_orient →
    IsClosedTrappedSphere4 g T_orient C_in S_trap →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
        [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
        (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T_M : TimeOrientation G),
      IsNoncompactCauchyGloballyHyperbolicVacuum4 G T_M →
      EmbedsTwoChartS2CollarInto4 U_uv g T_orient G T_M →
      ∀ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
        (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
        G.toPseudoRiemannianMetric.Compatible D →
        D.torsion = 0 →
        ¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T_M) ∧
  -- (4b)(i) & (4c): Joint 10-component 4D pure-vacuum inhabitant of TwistedSRGluedCollar4 +
  -- ShortPulseVacuumStripDevelopment4 & non-flat 4D pure-vacuum global Penrose witness
  ((∀ (isInterior : Bool),
      ∃ (bg_mink : TwistedSRGluedCollar4 12 (1 / 8) 16 0 0) (δ_m u_m : ℝ)
        (strip_mink : ShortPulseVacuumStripDevelopment4 bg_mink isInterior δ_m u_m bg_mink.metric),
        0 < δ_m ∧ -1 < 2 * u_m ∧ u_m < 0 ∧
        IsTwoChartS2SmoothVacuumOn4 strip_mink.U_strip strip_mink.metric ∧
        ¬ ∃ S_m : ClosedSphereSection4 strip_mink.U_strip,
            IsClosedTrappedSphere4 strip_mink.metric strip_mink.T_s strip_mink.C_2 S_m) ∧
   (∃ (U_wit : Set (ℝ × ℝ)) (v_start_wit : ℝ) (g_wit : TwoChartSym2Field4)
      (T_wit : Bool → Vec4 → Fin 4 → ℝ)
      (C_wit : IncomingNullHypersurface4 U_wit g_wit)
      (S_wit : ClosedSphereSection4 U_wit)
      (M_wit : Type) (tsW : TopologicalSpace M_wit),
      letI : TopologicalSpace M_wit := tsW
      ∃ (_ : T2Space M_wit) (_ : ConnectedSpace M_wit) (csW : ChartedSpace Vec4 M_wit),
        letI : ChartedSpace Vec4 M_wit := csW
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_wit)
          (G_wit : LorentzianMetric 𝓘(ℝ, Vec4) M_wit) (T_M : TimeOrientation G_wit),
          IsConnected U_wit ∧
          IsTwoChartS2SmoothVacuumOn4 U_wit g_wit ∧
          (∃ x ∈ chartDomain4 U_wit, ∃ a b_i i j : Fin 4,
            chartRiemann4 (g_wit false) x a b_i i j ≠ 0) ∧
          IsCalibratedTimeOrientationOn4 U_wit g_wit T_wit ∧
          IsAsymptoticallyFlatOutgoingCone4 U_wit (-1) v_start_wit g_wit ∧
          C_wit.u_min = -1 ∧
          IsClosedTrappedSphere4 g_wit T_wit C_wit S_wit ∧
          (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
            let z := coord4 0 0 X Y
            (-1 : ℝ) < S_wit.u_fn b z ∧ S_wit.u_fn b z < 0) ∧
          IsNoncompactCauchyGloballyHyperbolicVacuum4 G_wit T_M ∧
          EmbedsTwoChartS2CollarInto4 U_wit g_wit T_wit G_wit T_M ∧
          (∀ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4
                (TangentSpace 𝓘(ℝ, Vec4) : M_wit → Type _))
             (hreg : ∀ U : Set M_wit, IsOpen U →
                ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
            G_wit.toPseudoRiemannianMetric.Compatible D →
            D.torsion = 0 →
            ¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T_M)))

end TruthMines.Results.TwistedVacuumC1sCollapse
