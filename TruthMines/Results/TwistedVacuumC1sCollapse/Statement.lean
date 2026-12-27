module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
# Below-Threshold Interior and Exterior Trapped-Surface and Enclosing MOTS Formation for Twisted 4D Pure-Vacuum `C^{1,s}` Naked Singularities, and Corner-Smoothed `C^∞` Future Null Geodesic Incompleteness

This module specifies `Claim.twisted_vacuum_c1s_below_threshold_collapse`, addressing
**Shlapentokh-Rothman** (*C. R. Mécanique* **353** (2025), 379–410, §4.5 Open Question 1, p. 405;
*Ann. of Math.* **201** (2025), `arXiv:2204.09891`, Theorem 1.3, Definition 18.4, Lemmas 18.3–18.7,
Propositions 18.1–18.3, & Theorem 18.1) and **Rodnianski & Shlapentokh-Rothman** (*Ann. of Math.*
**198**(1) (2023), 231–391, `arXiv:1912.08478`, Theorem 1.1, Definition 3.1, Remark 3.2 eq. `(3.2)`,
& Lemmas 4.8–4.10) on the gravitational collapse (closed trapped-surface and enclosing marginally
outer trapped surface (MOTS) formation) of twisted `κ`-self-similar four-dimensional pure Einstein
vacuum (`Ric(g) = 0`, `Λ = 0`) `C^{1,s}` naked-singularity initial data on the outgoing
asymptotically flat lightcone `{u = -1}` across the below-threshold Hölder regularity regime
`0 ≤ α < (2κ - m ν_eq) / (1 - 2κ)` (recovering the full sharp threshold `2κ / (1 - 2κ)` at angular
order `m = 0` and as the polar cutoff scale `γ_SR → 0`, where `ν_eq ≤ 16 γ_SR² κ ≪ 2κ` is
Shlapentokh-Rothman's equatorial meridional drift expansion rate from `arXiv:2204.09891`, Lemma 18.3
eq. `(645)`).

All geometric objects are formulated on the global two-chart North/South stereographic `S²` atlas
glued by the orientation-preserving conformal involution `(X, Y) ↦ (X / (X² + Y²), -Y / (X² + Y²))`
over the conical self-similar domain `srGluedConicalDomainUV c_axis δ_u` (`v̂ > c_axis · (-u)`,
`-1 ≤ c_axis ≤ -1/4`, scaling invariant under `K = u ∂_u + v̂ ∂_{v̂}` and strictly prior to backwards
affine Raychaudhuri axis focusing as `u → 0⁻`), and bridged directly to
`TruthMines.Core.Geometry.Lorentzian` (`LorentzianMetric`, `LorentzianMetric.IsVacuum`,
`TimeOrientation.IsCauchyOn`, `Coordinate.christoffel`, `Coordinate.riemann`, `Coordinate.ricci`,
and `GeodesicFlow.FutureNullGeodesicallyComplete`), with zero plane-wave or `ℝ²`-screen proxies and
zero unproven bootstrap hypotheses:

1. **Interior (`v̂ < 0`) and Exterior (`v̂ > 0`) Trapped-Surface and Enclosing MOTS Formation Across
   `0 ≤ α < (2κ - m ν_eq) / (1 - 2κ)`:**
   There exists a universal smallness threshold `ε₀ > 0` such that for every twisted
   Shlapentokh-Rothman glued `C^{1,s}` 4D pure-vacuum spacetime `bg : TwistedSRGluedCollar4`
   (`bg.ε ≤ ε₀`, `IsTwistedSRGluedVacuumSpacetime4 bg`, with `0 < bg.s_bg < 2 bg.κ / (1 - 2 bg.κ)`
   and finite `C^{bg.N_bg}` off-horizon regularity matching `arXiv:2204.09891` Theorem 1.3),
   every angular regularity order `m : ℕ` with `m + 6 ≤ bg.N_bg` and `m · bg.ν_eq < 2 bg.κ`, every
   below-threshold Hölder exponent `α ∈ [0, (2 bg.κ - m bg.ν_eq) / (1 - 2 bg.κ))`, and every
   tolerance `η > 0`:
   - (*Interior collapse prior to `H = {v̂ = 0}`*): there exist `δ ∈ (0, |bg.c_axis| / 8)` and a
     connected 4D pure-vacuum evolution `(U_int, g_int)` whose outgoing-cone perturbation
     `δg = g_int - bg.metric` on `{u = -1}` vanishes identically on the inner axis side `v̂ ≤ -2δ`,
     is non-zero on `(-2δ, -δ)`, satisfies `< η` in `C^{1,α}_{v̂} C^m_{S²}` on the interior collar
     `[bg.c_axis / 2, -δ / 2]` and in global weighted `C^{1,α}_{v̂} C^m_{S²}` on `[δ / 2, +∞)` (and
     `< η` in `C^{1, min α bg.s_bg}_{v̂} C^m_{S²}` across `v̂ = 0` on `[bg.c_axis / 2, +∞)`), and
     forms **strictly inside `{v̂ < 0}`** along a single incoming null hypersurface `C_in` extending
     continuously from `{u = -1}` (`C_in.u_min < -1`) both a closed spacelike strictly trapped
     2-sphere `S_trap ≅ S²` (`θ_out < 0, θ_in < 0`) and an enclosing closed spacelike **MOTS**
     `S_mots ≅ S²` (`θ_out = 0, θ_in < 0`, `-1 < S_mots.u_fn < S_trap.u_fn < 0`);
   - (*Exterior collapse in `{v̂ > 0}`*): symmetrically, there exists a connected exterior-perturbed
     4D pure-vacuum spacetime `(U_ext, g_ext)` agreeing identically with `bg.metric` on
     `{u = -1, v̂ ≤ δ}`, non-zero on `(δ, 2δ)`, `< η`-close to `bg.metric` on `{u = -1}` in both
     collar and global weighted `C^{1,α}_{v̂} C^m_{S²}` across all `[bg.c_axis / 2, +∞)`, forming a
     closed spacelike strictly trapped 2-sphere and an enclosing closed spacelike MOTS inside
     `{v̂ > 0}` along an incoming null hypersurface `C_ext` extending from `{u = -1}`.
2. **Globally `C^∞`-Smooth Corner-Smoothed Complete Asymptotically Flat 4D Pure-Vacuum
   Trapped-Surface & MOTS Formation and Universal Globally Hyperbolic Future Null Geodesic
   Incompleteness:**
   When `bg` also carries a smooth regular interior symmetry-axis cap (`HasSmoothInteriorAxisCap4 bg`,
   matching `arXiv:2204.09891` Theorem 1.3), mollifying the `v̂ = 0` corner together with the
   pre-compensated interior short pulse yields a connected **globally `C^∞`-smooth**
   (`IsTwoChartS2SmoothVacuumOn4`) asymptotically flat 4D pure-vacuum outgoing-cone development
   `(U_sm, g_sm)` agreeing with `bg.metric` on the inner axis seam, `< η`-close to `bg.metric` in
   `C^{1, α₀}_{v̂} C^m_{S²}` (`0 ≤ α₀ < bg.s_bg`) across `[bg.c_axis / 2, +∞)` and in
   `C^{1, α}_{v̂} C^m_{S²}` (`0 ≤ α < (2 bg.κ - m bg.ν_eq) / (1 - 2 bg.κ)`) on
   `[bg.c_axis / 2, -δ₀]`, containing both a closed `C^∞` strictly trapped 2-sphere and an enclosing
   closed `C^∞` MOTS in `{v̂ < -δ₀}`, admitting at least one globally hyperbolic 4D pure-vacuum
   extension `(M, G, T)` (`G.IsVacuum`) with a connected non-compact smooth Cauchy hypersurface, and
   forcing **every** such globally hyperbolic 4D pure-vacuum extension to be **future null
   geodesically incomplete** (`¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T`).
   *(Note: Penrose's theorem establishes future null geodesic incompleteness of every globally
   hyperbolic extension; global completeness of future null infinity `I⁺` is not claimed here.)*
3. **Two-Part Non-Proxy Satisfiability Specification:**
   - (*Active-Regime Input Collar Non-Vacuity*): for **every** `ε ∈ (0, ε₀]`, there exists an
     explicit curved (`chartRiemann4 ≠ 0` on both `{v̂ < 0}` and `{v̂ > 0}`), genuinely azimuthally
     twisted (`c_twist ≥ 1/32`), untrapped, asymptotically flat two-chart `S²` inhabitant
     `bg : TwistedSRGluedCollar4` with `bg.ε = ε` (while exact vacuum
     `IsTwistedSRGluedVacuumSpacetime4 bg` and `HasSmoothInteriorAxisCap4 bg` are inhabited in the
     mathematical literature by **Shlapentokh-Rothman**, *Ann. of Math.* **201** (2025), Theorem 1.3
     & Theorem 18.1);
   - (*Exact-Vacuum Output Predicates Non-Vacuity*): there exists an explicit connected **globally
     `C^∞` exact 4D pure-vacuum** (`chartRicci4 = 0` and intrinsic `G.IsVacuum`), non-flat
     (`chartRiemann4 ≠ 0`) two-chart `S²` spacetime and globally hyperbolic extension `(M, G, T)`
     with a connected non-compact smooth Cauchy hypersurface simultaneously inhabiting every output
     predicate of Parts 1 and 2.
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

/-- Globally `C^∞`-smooth two-chart `S²` 4D pure-vacuum (`Ric(g) = 0`) Lorentzian metric on
`U_uv × S²`. -/
def IsTwoChartS2SmoothVacuumOn4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) : Prop :=
  IsOpen U_uv ∧
  IsTwoChartS2MetricOn4 U_uv g ∧
  (∀ (b : Bool) (μ ν : Fin 4),
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g b x μ ν) (chartDomain4 U_uv)) ∧
  (∀ (b : Bool), ∀ x ∈ chartDomain4 U_uv, ∀ i j : Fin 4, chartRicci4 (g b) x i j = 0)

/-! ### 2. Incoming Null Hypersurfaces, Closed Spacelike `S²` Cuts, Trapped 2-Spheres, and MOTSs -/

/-- A smooth incoming null hypersurface `C_in = {v̂ = V_in(u, X, Y)}` over `(u_min, u_max) × S²`
inside `U_uv × S²`: `V_in` is `C²`, glue-invariant across North/South stereographic charts, maps
into `U_uv`, and its defining function `Φ_in(u, v̂, X, Y) = v̂ - V_in(u, X, Y)` has null spacetime
gradient `g^{μν} ∂_μ Φ_in ∂_ν Φ_in = 0` along `C_in`. -/
structure IncomingNullHypersurface4 (U_uv : Set (ℝ × ℝ)) (g : TwoChartSym2Field4) where
  u_min : ℝ
  u_max : ℝ
  hu_lt : u_min < u_max
  V_in : Bool → Vec4 → ℝ
  hV_indep_v : ∀ (b : Bool) (u v₁ v₂ X Y : ℝ),
    V_in b (coord4 u v₁ X Y) = V_in b (coord4 u v₂ X Y)
  hV_c2 : ∀ (b : Bool),
    ContDiffOn ℝ 2 (V_in b)
      {x : Vec4 | x 0 ∈ Set.Ioo u_min u_max ∧ inStereoDisk2 (x 2) (x 3)}
  hV_glue : ∀ (u X Y : ℝ), u ∈ Set.Ioo u_min u_max → inStereoAnnulus2 X Y →
    let p := stereoInv2 X Y
    V_in false (coord4 u 0 X Y) = V_in true (coord4 u 0 p.1 p.2)
  hV_in_domain : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ioo u_min u_max → inStereoDisk2 X Y →
    (u, V_in b (coord4 u 0 X Y)) ∈ U_uv
  hV_eikonal_null : ∀ (b : Bool) (u X Y : ℝ),
    u ∈ Set.Ioo u_min u_max → inStereoDisk2 X Y →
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

/-- Containment of a sphere section `S` as a graph cut `v̂ = V_in(u_S(X, Y), X, Y)` inside an
incoming null hypersurface `C_in`. -/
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
  `L_out` points strictly outward across `C_in` (`0 < dΦ_in(L_out)`), making the outgoing vs.
  incoming assignment geometrically unique and non-interchangeable. -/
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

/-- Closed spacelike **marginally outer trapped surface (MOTS)** `S_mots ≅ S²` on an incoming null
hypersurface `C_in`: the future-directed outgoing null expansion vanishes identically (`θ_out = 0`)
while the future-directed incoming null expansion is strictly negative (`θ_in < 0`) everywhere on
`S²`. -/
def IsClosedMOTSSphere4 {U_uv : Set (ℝ × ℝ)} (g : TwoChartSym2Field4)
    (T_orient : Bool → Vec4 → Fin 4 → ℝ) (C_in : IncomingNullHypersurface4 U_uv g)
    (S_mots : ClosedSphereSection4 U_uv) : Prop :=
  S_mots.IsSpacelike g ∧
  S_mots.LiesOnIncomingCone C_in ∧
  ∃ N_fr : FutureNullNormalFrame4 g T_orient C_in S_mots,
    ∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
      nullExpansionOnSphere4 g S_mots N_fr.L_out b X Y = 0 ∧
      nullExpansionOnSphere4 g S_mots N_fr.L_in b X Y < 0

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
perturbation `δg` along the unbounded outgoing cone `{u = u₀} × I_v × S²` (enforcing genuine `C^m`
angular and `C¹` transverse differentiability on `I_v` and normalizing by `(1 + v̂²)` for metric
components and `(1 + |v̂|)` for `∂_{v̂}` derivatives as `v̂ → +∞`). -/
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

/-- Asymptotic flatness of an outgoing null cone `{u = u₀}` as `v̂ → +∞`:
- `{u = u₀}` is an exact outgoing null hypersurface (`(g⁻¹)^{uu} = 0` and `g_{u v̂} < 0`);
- for all `v̂ ≥ R_AF`, the induced sphere metric scales quadratically with `v̂`
  (`c₁ v̂² γ̊_{S²} ≤ g_{AB}(u₀, v̂) ≤ c₂ v̂² γ̊_{S²}`), so sphere area grows to `+∞` as `O(v̂²)`;
- constant-`(u₀, v̂)` coordinate spheres for `v̂ ≥ R_AF` are strictly outer-untrapped with positive
  outgoing expansion decaying as `1 / v̂` along `L_out = (-2 / g_{u v̂}) ∂_{v̂}` (`g_{v̂ v̂} = 0,
  g_{v̂ A} = 0`), bounded lapse/shift entries `|g_{uu}| + v̂⁻¹ |g_{uA}| ≤ C_AF`, and decaying ambient
  4D Riemann curvature `|R^α_{βμν}(u₀, v̂)| ≤ C_AF / v̂`. -/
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

/-- Global hyperbolicity of an intrinsic 4D time-oriented Lorentzian spacetime `(M, G, T)`
built directly on `TruthMines.Core.Geometry.Lorentzian`: strong causality together with compactness
of all causal diamonds `J⁺(p) ∩ J⁻(q)`, plus existence of a connected, non-compact smooth Cauchy
hypersurface `Σ ⊆ M` (`T.IsCauchyOn Σ Set.univ`). -/
def IsNoncompactCauchyGloballyHyperbolicVacuum4 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G) : Prop :=
  G.IsVacuum ∧
  T.StronglyCausal ∧
  (∀ p q : M, IsCompact (T.causalDiamond p q)) ∧
  ∃ S_cauchy : Set M, IsConnected S_cauchy ∧ ¬ IsCompact S_cauchy ∧ T.IsCauchyOn S_cauchy Set.univ

/-- Exact chart-tied isometric embedding of a two-chart `S²` coordinate spacetime `(U_uv, g)` into
an intrinsic 4D smooth Lorentzian manifold `(M, G, T)`:
two maximal-atlas charts `c_chart false` (North) and `c_chart true` (South) with target
`chartDomain4 U_uv`, glued on `inStereoAnnulus2` inside `M` by `stereoTransition4` (realizing
`U_uv × S²` topologically and smoothly as an open submanifold of `M`), pulling `G` back
entry-for-entry to `g b`, and aligning `T` with `T_orient`. -/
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

/-! ### 4. Shlapentokh-Rothman Glued `C^{1,s}` Twisted `κ`-Self-Similar 4D Vacuum Spacetimes -/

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
with `-1 ≤ c_axis ≤ -1/4` and `0 < δ_u ≤ 1/8`:
- invariant in the interior under the self-similar scaling generator `K = u ∂_u + v̂ ∂_{v̂}`
  (`arXiv:2204.09891` Lemma 18.7), staying strictly outside the regular symmetry axis `A`
  (`v̂_A ≈ -(-u)`) so backwards affine Raychaudhuri focusing never degenerates inside the collar as
  `u → 0⁻`;
- contains both the singular horizon `H = {v̂ = 0}` for all `u ∈ (-1 - δ_u, 0)` and a two-sided
  `u`-neighborhood of the entire outgoing asymptotically flat initial cone `{u = -1} × (c_axis, +∞)`. -/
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

/-- **Shlapentokh-Rothman Glued `C^{1,s}` Twisted `κ`-Self-Similar Collar Geometry**
(`arXiv:2204.09891`, Theorem 1.3, Definition 18.4, Lemmas 18.3–18.7, Propositions 18.1–18.3, &
Theorem 18.1; `arXiv:1912.08478`, Definition 3.1, Remark 3.2 eq. `(3.2)`, & Lemmas 4.8–4.10):
- Source-shaped parameters: twist amplitude `ε > 0`, polar cutoff scale `γ_SR ∈ (0, 1/8]`,
  blueshift exponent `κ ∈ (0, 1/6)` with `(1/32) ε² ≤ κ ≤ ε²`, transverse Hölder regularity
  `0 < s_bg < 2κ / (1 - 2κ)` across `H = {v̂ = 0}`, equatorial meridional drift expansion rate
  `0 ≤ ν_eq ≤ 16 γ_SR² κ` (`2κ + 2ν_eq < 1`, matching `arXiv:2204.09891` Lemma 18.3 eq. `(645)`),
  conical inner collar slope `c_axis ∈ [-1, -1/4]`, initial-cone collar half-width `δ_u ∈ (0, 1/8]`,
  horizon profile constant `C_hor ≥ 1`, mid-latitude twist lower bound `c_twist > 0`, and finite
  off-horizon differentiability order `N_bg ≥ 12` (`arXiv:2204.09891` Theorem 1.3(1));
- Exact `srGluedMatrix4` gauge (`Lemma 18.6 eq. (679)`) on the global two-chart stereographic `S²`
  atlas over `srGluedConicalDomainUV c_axis δ_u`, with `I_u = 0` and `I_ang = 0` along `H = {v̂ = 0}`,
  global `C¹` regularity across `H = {v̂ = 0}`, `C^{N_bg}` regularity off `{v̂ = 0}`, and uniform
  `C^{1, s_bg}_{v̂} C^{N_bg - 2}_{S²}` regularity across `{v̂ = 0}` on every compact sub-interval
  `[u_lo, u_hi] ⊆ [-1, 0)` as well as `{u = -1} × [c_axis / 2, 1]`;
- Non-flat curvature (`chartRiemann4 ≠ 0`) on both interior `{v̂ < 0}` and exterior `{v̂ > 0}`,
  untrapped constant-`(u, v̂)` background spheres (`0 < θ_out`), and asymptotic flatness along
  `{u = -1}` as `v̂ → +∞`;
- Quantitative asymptotic `κ`-self-similarity on the conical collar `u ∈ [-1, 0), |v̂| ≤ (|c_axis|/2)(-u)`
  with pole-free `|B_azim| ≤ C_hor` on `[γ_SR², 4 - γ_SR²]` (allowing SR's polar `log(1/γ_SR)`
  profile near `r² = 0` in `arXiv:2204.09891` Definition 18.4), chart-transition symmetry
  `B_azim true (1 / r²) = B_azim false r²`, and pointwise mid-latitude lower bound
  `c_twist ≤ |B_azim false r²|` across `r² ∈ [9/8, 3/2]`. -/
structure TwistedSRGluedCollar4 where
  ε : ℝ
  γ_SR : ℝ
  κ : ℝ
  s_bg : ℝ
  ν_eq : ℝ
  c_axis : ℝ
  δ_u : ℝ
  C_hor : ℝ
  c_twist : ℝ
  N_bg : ℕ
  hε_pos : 0 < ε
  hγ_bounds : 0 < γ_SR ∧ γ_SR ≤ 1 / 8
  hκ_bounds : 0 < κ ∧ κ < 1 / 6 ∧ (1 / 32) * ε ^ 2 ≤ κ ∧ κ ≤ ε ^ 2
  hs_bounds : 0 < s_bg ∧ s_bg < 2 * κ / (1 - 2 * κ)
  hν_bounds : 0 ≤ ν_eq ∧ ν_eq ≤ 16 * γ_SR ^ 2 * κ ∧ 2 * κ + 2 * ν_eq < 1
  hc_axis : -1 ≤ c_axis ∧ c_axis ≤ -1 / 4
  hδ_u : 0 < δ_u ∧ δ_u ≤ 1 / 8
  hC_hor : 1 ≤ C_hor
  hc_twist : 0 < c_twist
  hN_bg : 12 ≤ N_bg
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
  h_nonflat_both_sides :
    (∃ x ∈ chartDomain4 (srGluedConicalDomainUV c_axis δ_u), x 1 < 0 ∧
      ∃ a b_i i j : Fin 4,
        chartRiemann4
          (fun z => srGluedMatrix4 (g_ang false z) (b_shift false z) (I_ang false z) (I_u false z))
          x a b_i i j ≠ 0) ∧
    (∃ x ∈ chartDomain4 (srGluedConicalDomainUV c_axis δ_u), 0 < x 1 ∧
      ∃ a b_i i j : Fin 4,
        chartRiemann4
          (fun z => srGluedMatrix4 (g_ang false z) (b_shift false z) (I_ang false z) (I_u false z))
          x a b_i i j ≠ 0)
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
    ∃ B_azim : Bool → ℝ → ℝ,
      (∀ b : Bool,
        ContDiffOn ℝ (⊤ : ℕ∞) (B_azim b) (Set.Icc (γ_SR ^ 2) (4 - γ_SR ^ 2))) ∧
      (∀ (b : Bool) (r2 : ℝ), γ_SR ^ 2 ≤ r2 → r2 ≤ 4 - γ_SR ^ 2 →
        |B_azim b r2| ≤ C_hor) ∧
      (∀ r2 : ℝ, 1 / 4 < r2 → r2 < 4 →
        B_azim true (1 / r2) = B_azim false r2) ∧
      (∀ r2 ∈ Set.Icc (9 / 8 : ℝ) (3 / 2 : ℝ),
        c_twist ≤ |B_azim false r2|) ∧
      ∀ (b : Bool) (u v X Y : ℝ),
        u ∈ Set.Ico (-1 : ℝ) 0 →
        |v| ≤ (|c_axis| / 2) * (-u) →
        inClosedUnitDisk2 X Y →
        let x := coord4 u v X Y
        let x0 := coord4 u 0 X Y
        let r2 := X ^ 2 + Y ^ 2
        let g_inv0 := (g_ang b x0)⁻¹
        let dg_v0 : Matrix (Fin 2) (Fin 2) ℝ := fun A B =>
          Coordinate.partialAlong basisVec4 1 (fun z => g_ang b z A B) x0
        let tr_chi_hat0 :=
          ((1 : ℝ) / 2) * ∑ A : Fin 2, ∑ B : Fin 2, g_inv0 A B * dg_v0 B A
        let dir_lapse :=
          I_u b x + b_shift b x 0 * I_ang b x 0 + b_shift b x 1 * I_ang b x 1
        (∀ A B : Fin 2,
          |((-u) ^ 2)⁻¹ * g_ang b x A B - roundS2Metric2 X Y A B| ≤
            C_hor * (ε + (|v| / (-u)) ^ s_bg)) ∧
        |tr_chi_hat0 - 2 / (-u)| ≤ C_hor * ε / (-u) ∧
        |dir_lapse - (κ / (-u)) * v| ≤
          C_hor * (-u)⁻¹ * |v| * (|v| / (-u)) ^ ((1 : ℝ) / 2) ∧
        (∀ A : Fin 2,
          |I_ang b x A| ≤ C_hor * (|v| / (-u)) ^ ((3 : ℝ) / 4)) ∧
        (γ_SR ^ 2 ≤ r2 →
          ∀ A : Fin 2,
            |(-u) * b_shift b x A -
                ε * B_azim b r2 * stereoAzimuthVec2 b X Y A| ≤
              C_hor * (ε ^ 2 + (|v| / (-u)) ^ s_bg))

/-- Conical `(u, v̂)` domain `srGluedConicalDomainUV bg.c_axis bg.δ_u` of `bg`. -/
def TwistedSRGluedCollar4.domainUV (bg : TwistedSRGluedCollar4) : Set (ℝ × ℝ) :=
  srGluedConicalDomainUV bg.c_axis bg.δ_u

/-- Inner interior seam sub-collar `{p ∈ bg.domainUV | p.2 < (bg.c_axis / 2) · (-p.1)} ⊂ {v̂ < 0}`
strictly prior to any interior pulse on `[-2δ, -δ]` (`0 < δ < |bg.c_axis| / 8`). -/
def TwistedSRGluedCollar4.innerAxisSeamUV (bg : TwistedSRGluedCollar4) : Set (ℝ × ℝ) :=
  {p ∈ bg.domainUV | p.2 < (bg.c_axis / 2) * (-p.1)}

/-- Full two-chart `S²` glued `4 × 4` metric `g_bg` of a `TwistedSRGluedCollar4`. -/
def TwistedSRGluedCollar4.metric (bg : TwistedSRGluedCollar4) : TwoChartSym2Field4 :=
  fun b x => srGluedMatrix4 (bg.g_ang b x) (bg.b_shift b x) (bg.I_ang b x) (bg.I_u b x)

/-- Sharp `C^0_{S²}` / `γ_SR → 0` threshold Hölder exponent `γ_thr(κ) = 2κ / (1 - 2κ)` of
**Rodnianski & Shlapentokh-Rothman** (`arXiv:1912.08478`, Remark 3.2 eq. `(3.2)`). -/
def TwistedSRGluedCollar4.thresholdExponent (bg : TwistedSRGluedCollar4) : ℝ :=
  2 * bg.κ / (1 - 2 * bg.κ)

/-- Angular-order-`m` meridional-drift pre-compensated threshold exponent
`γ_m(κ, ν_eq) = (2κ - m ν_eq) / (1 - 2κ)` (equal to `bg.thresholdExponent` at `m = 0` and
converging to `bg.thresholdExponent` as `bg.γ_SR → 0`). -/
def TwistedSRGluedCollar4.meridionalThresholdExponent (bg : TwistedSRGluedCollar4) (m : ℕ) : ℝ :=
  (2 * bg.κ - (m : ℝ) * bg.ν_eq) / (1 - 2 * bg.κ)

/-- Exact 4D pure-vacuum Einstein field equation `Ric(g_bg) = 0` everywhere on the smooth interior
`{v̂ < 0}` and smooth exterior `{v̂ > 0}` of a `TwistedSRGluedCollar4` (and hence in `L¹_loc` across
`H = {v̂ = 0}` as proved in **Shlapentokh-Rothman**, *Ann. of Math.* **201** (2025), Theorem 18.1). -/
def IsTwistedSRGluedVacuumSpacetime4 (bg : TwistedSRGluedCollar4) : Prop :=
  ∀ (b : Bool), ∀ x ∈ chartDomain4 bg.domainUV, x 1 ≠ 0 →
    ∀ i j : Fin 4, chartRicci4 (bg.metric b) x i j = 0

/-- Explicit regular interior symmetry-axis closure of `bg` inside `{v̂ < (bg.c_axis / 2)(-u)}`
(`arXiv:2204.09891`, Theorem 1.3): on `bg.innerAxisSeamUV`, `bg.metric` is `C^∞` pure vacuum and
embeds chart-compatibly (`EmbedsTwoChartS2CollarInto4`) into a connected Hausdorff smooth 4D
pure-vacuum interior axis-cap spacetime `(M_cap, G_cap, T_cap)` (`G_cap.IsVacuum`,
`T_cap.StronglyCausal`, compact causal diamonds) containing a compact connected interior 3-ball
slice `K_axis` whose boundary sphere matches `{u = -1, v̂ = (3 / 4) · bg.c_axis} × S²`. -/
def HasSmoothInteriorAxisCap4 (bg : TwistedSRGluedCollar4) : Prop :=
  IsTwoChartS2SmoothVacuumOn4 bg.innerAxisSeamUV bg.metric ∧
  ∃ (M_cap : Type) (tsC : TopologicalSpace M_cap),
    letI : TopologicalSpace M_cap := tsC
    ∃ (_ : T2Space M_cap) (_ : ConnectedSpace M_cap) (csC : ChartedSpace Vec4 M_cap),
      letI : ChartedSpace Vec4 M_cap := csC
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_cap)
        (G_cap : LorentzianMetric 𝓘(ℝ, Vec4) M_cap) (T_cap : TimeOrientation G_cap)
        (K_axis : Set M_cap),
        G_cap.IsVacuum ∧
        T_cap.StronglyCausal ∧
        (∀ p q : M_cap, IsCompact (T_cap.causalDiamond p q)) ∧
        IsCompact K_axis ∧ IsConnected K_axis ∧
        EmbedsTwoChartS2CollarInto4 bg.innerAxisSeamUV bg.metric bg.T_orient G_cap T_cap

/-! ### 5. Main Formal Specification -/

/-- **Main Claim — Below-Threshold Interior and Exterior Trapped-Surface and Enclosing MOTS
Formation for Twisted 4D Pure-Vacuum `C^{1,s}` Naked Singularities, Corner-Smoothed `C^∞`
Asymptotically Flat Vacuum Future Null Geodesic Incompleteness, and Explicit Two-Part
Satisfiability**:
1. (*Below-Threshold Interior & Exterior Trapped-Surface and Enclosing MOTS Formation Across
   `0 ≤ α < (2κ - m ν_eq) / (1 - 2κ)`*):
   There exists a universal smallness threshold `ε₀ > 0` such that for every twisted
   Shlapentokh-Rothman glued `C^{1,s}` 4D pure-vacuum spacetime `bg : TwistedSRGluedCollar4` with
   `bg.ε ≤ ε₀` and `IsTwistedSRGluedVacuumSpacetime4 bg`, every angular regularity order `m : ℕ`
   with `m + 6 ≤ bg.N_bg` and `(m : ℝ) * bg.ν_eq < 2 * bg.κ`, every below-threshold Hölder exponent
   `α ∈ [0, bg.meridionalThresholdExponent m)`, and every `η > 0`:
   - **(1a) Interior collapse prior to `H = {v̂ = 0}`:** there exist `δ ∈ (0, |bg.c_axis| / 8)`,
     a connected open `(u, v̂)` evolution domain `U_int ⊆ bg.domainUV` containing the entire initial
     outgoing cone `{(-1, v̂) : v̂ > bg.c_axis}`, a two-chart `S²` metric `g_int` (`C¹` across
     `{v̂ = 0}` and `C^{bg.N_bg - 4}` pure vacuum `chartRicci4 = 0` off `{v̂ = 0}`) with calibrated
     time orientation `T_int`, an incoming null hypersurface `C_in` inside `{v̂ < 0}` extending
     continuously from `{u = -1}` (`C_in.u_min < -1`), a closed spacelike strictly trapped 2-sphere
     `S_trap ≅ S²`, and an enclosing closed spacelike MOTS `S_mots ≅ S²` on `C_in`
     (`-1 < S_mots.u_fn < S_trap.u_fn < 0`) such that `g_int` is asymptotically flat along
     `{u = -1}`, `δg := g_int - bg.metric` vanishes on `{u = -1, v̂ ≤ -2δ}`, is non-zero on
     `{u = -1, v̂ ∈ (-2δ, -δ)}`, is `< η` in `C^{1,α}_{v̂} C^m_{S²}` on `[bg.c_axis / 2, -δ / 2]` and
     in global weighted `C^{1,α}_{v̂} C^m_{S²}` on `[δ / 2, +∞)`, and is `< η` in both collar and
     global weighted `C^{1, min α bg.s_bg}_{v̂} C^m_{S²}` across `v̂ = 0` on `[bg.c_axis / 2, +∞)`;
   - **(1b) Exterior collapse in `{v̂ > 0}`:** symmetrically, there exist `δ ∈ (0, 1 / 8)`, a
     connected open domain `U_ext ⊆ bg.domainUV` containing `{(-1, v̂) : v̂ > bg.c_axis}`, an
     exterior-perturbed 4D pure-vacuum two-chart `S²` metric `g_ext` agreeing identically with
     `bg.metric` on `{u = -1, v̂ ≤ δ}`, non-zero on `{u = -1, v̂ ∈ (δ, 2δ)}`, `< η`-close on
     `{u = -1}` in both collar and global weighted `C^{1,α}_{v̂} C^m_{S²}` across all
     `[bg.c_axis / 2, +∞)`, an incoming null hypersurface `C_ext` inside `{v̂ > 0}` extending from
     `{u = -1}` (`C_ext.u_min < -1`), a closed spacelike strictly trapped 2-sphere `S_trap_ext`,
     and an enclosing closed spacelike MOTS `S_mots_ext` (`-1 < S_mots_ext.u_fn < S_trap_ext.u_fn < 0`).
2. (*Globally `C^∞`-Smooth Corner-Smoothed Complete Asymptotically Flat Vacuum Trapped-Surface &
   MOTS Formation and Universal Globally Hyperbolic Future Null Geodesic Incompleteness*):
   For every such `bg` additionally satisfying `HasSmoothInteriorAxisCap4 bg`, every `m + 6 ≤ bg.N_bg`
   with `(m : ℝ) * bg.ν_eq < 2 * bg.κ`, `α₀ ∈ [0, bg.s_bg)`, `α ∈ [0, bg.meridionalThresholdExponent m)`,
   and `η > 0`, there exist `δ₀ ∈ (0, |bg.c_axis| / 8)`, a connected open domain
   `U_sm ⊆ bg.domainUV` containing `{(-1, v̂) : v̂ > bg.c_axis}`, and a **globally `C^∞`-smooth** 4D
   pure-vacuum two-chart `S²` spacetime `IsTwoChartS2SmoothVacuumOn4 U_sm g_sm` agreeing with
   `bg.metric` on `U_sm ∩ bg.innerAxisSeamUV`, `< η`-close to `bg.metric` on `{u = -1}` in collar
   and global weighted `C^{1, α₀}_{v̂} C^m_{S²}` across `[bg.c_axis / 2, +∞)` and in collar
   `C^{1, α}_{v̂} C^m_{S²}` on `[bg.c_axis / 2, -δ₀]`, containing an incoming null hypersurface
   `C_sm` (`C_sm.u_min < -1`, `C_sm.V_in < -δ₀`), a closed `C^∞` strictly trapped 2-sphere
   `S_trap_sm`, and an enclosing closed `C^∞` MOTS `S_mots_sm`
   (`-1 < S_mots_sm.u_fn < S_trap_sm.u_fn < 0`), admitting at least one globally hyperbolic 4D
   pure-vacuum extension `(M, G, T)` (`IsNoncompactCauchyGloballyHyperbolicVacuum4 G T`), and
   forcing **every** such globally hyperbolic 4D pure-vacuum extension to be **future null
   geodesically incomplete**.
3. (*Explicit Two-Part Non-Proxy Satisfiability Specification*):
   - **(3a) Active-Regime Input Collar Non-Vacuity:** for **every** `ε ∈ (0, ε₀]`, there exists an
     explicit inhabitant `bg : TwistedSRGluedCollar4` with `bg.ε = ε` and `(1 / 32 : ℝ) ≤ bg.c_twist`;
   - **(3b) Exact-Vacuum Output Predicates Non-Vacuity:** there exist a connected open domain
     `U_wit`, a globally `C^∞`-smooth non-flat two-chart `S²` 4D pure-vacuum metric `g_wit` and
     globally hyperbolic 4D pure-vacuum extension `(M_wit, G_wit, T_M)` simultaneously inhabiting
     every output predicate of Parts 1 and 2. -/
def Claim.twisted_vacuum_c1s_below_threshold_collapse : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
    -- (1) Below-threshold interior and exterior collapse across 0 ≤ α < (2κ - m ν_eq) / (1 - 2κ)
    (∀ (bg : TwistedSRGluedCollar4),
      bg.ε ≤ ε₀ →
      IsTwistedSRGluedVacuumSpacetime4 bg →
      ∀ (m : ℕ), m + 6 ≤ bg.N_bg → (m : ℝ) * bg.ν_eq < 2 * bg.κ →
      ∀ (α : ℝ), 0 ≤ α → α < bg.meridionalThresholdExponent m →
      ∀ (η : ℝ), 0 < η →
        -- (1a) Interior collapse strictly inside {v̂ < 0} prior to H = {v̂ = 0}
        (∃ (δ : ℝ) (U_int : Set (ℝ × ℝ)) (g_int : TwoChartSym2Field4)
            (T_int : Bool → Vec4 → Fin 4 → ℝ)
            (C_in : IncomingNullHypersurface4 U_int g_int)
            (S_trap S_mots : ClosedSphereSection4 U_int),
          0 < δ ∧ δ < |bg.c_axis| / 8 ∧
          IsOpen U_int ∧ IsConnected U_int ∧ U_int ⊆ bg.domainUV ∧
          (∀ v > bg.c_axis, ((-1 : ℝ), v) ∈ U_int) ∧
          IsTwoChartS2MetricOn4 U_int g_int ∧
          IsCalibratedTimeOrientationOn4 U_int g_int T_int ∧
          IsAsymptoticallyFlatOutgoingCone4 U_int (-1) bg.c_axis g_int ∧
          (∀ (b : Bool) (μ ν : Fin 4),
            ContDiffOn ℝ 1 (fun x => g_int b x μ ν) (chartDomain4 U_int) ∧
            ContDiffOn ℝ (bg.N_bg - 4 : ℕ) (fun x => g_int b x μ ν)
              {x ∈ chartDomain4 U_int | x 1 ≠ 0}) ∧
          (∀ (b : Bool), ∀ x ∈ chartDomain4 U_int, x 1 ≠ 0 →
            ∀ i j : Fin 4, chartRicci4 (g_int b) x i j = 0) ∧
          (∀ (b : Bool) (v X Y : ℝ), bg.c_axis < v → v ≤ -2 * δ → inStereoDisk2 X Y →
            g_int b (coord4 (-1) v X Y) = bg.metric b (coord4 (-1) v X Y)) ∧
          (∃ (b : Bool) (v X Y : ℝ),
            v ∈ Set.Ioo (-2 * δ) (-δ) ∧ inClosedUnitDisk2 X Y ∧
            g_int b (coord4 (-1) v X Y) ≠ bg.metric b (coord4 (-1) v X Y)) ∧
          OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) (-δ / 2)) α m
            (fun b x => g_int b x - bg.metric b x) η ∧
          OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (δ / 2)) α m
            (fun b x => g_int b x - bg.metric b x) η ∧
          OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) 1) (min α bg.s_bg) m
            (fun b x => g_int b x - bg.metric b x) η ∧
          OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (bg.c_axis / 2)) (min α bg.s_bg) m
            (fun b x => g_int b x - bg.metric b x) η ∧
          C_in.u_min < -1 ∧
          (∀ (b : Bool) (u X Y : ℝ),
            u ∈ Set.Ioo C_in.u_min C_in.u_max → inStereoDisk2 X Y →
            C_in.V_in b (coord4 u 0 X Y) < 0) ∧
          IsClosedTrappedSphere4 g_int T_int C_in S_trap ∧
          IsClosedMOTSSphere4 g_int T_int C_in S_mots ∧
          (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
            let z := coord4 0 0 X Y
            (-1 : ℝ) < S_mots.u_fn b z ∧
            S_mots.u_fn b z < S_trap.u_fn b z ∧
            S_trap.u_fn b z < 0)) ∧
        -- (1b) Exterior collapse inside {v̂ > 0}
        (∃ (δ : ℝ) (U_ext : Set (ℝ × ℝ)) (g_ext : TwoChartSym2Field4)
            (T_ext : Bool → Vec4 → Fin 4 → ℝ)
            (C_ext : IncomingNullHypersurface4 U_ext g_ext)
            (S_trap_ext S_mots_ext : ClosedSphereSection4 U_ext),
          0 < δ ∧ δ < 1 / 8 ∧
          IsOpen U_ext ∧ IsConnected U_ext ∧ U_ext ⊆ bg.domainUV ∧
          (∀ v > bg.c_axis, ((-1 : ℝ), v) ∈ U_ext) ∧
          IsTwoChartS2MetricOn4 U_ext g_ext ∧
          IsCalibratedTimeOrientationOn4 U_ext g_ext T_ext ∧
          IsAsymptoticallyFlatOutgoingCone4 U_ext (-1) bg.c_axis g_ext ∧
          (∀ (b : Bool) (μ ν : Fin 4),
            ContDiffOn ℝ 1 (fun x => g_ext b x μ ν) (chartDomain4 U_ext) ∧
            ContDiffOn ℝ (bg.N_bg - 4 : ℕ) (fun x => g_ext b x μ ν)
              {x ∈ chartDomain4 U_ext | x 1 ≠ 0}) ∧
          (∀ (b : Bool), ∀ x ∈ chartDomain4 U_ext, x 1 ≠ 0 →
            ∀ i j : Fin 4, chartRicci4 (g_ext b) x i j = 0) ∧
          (∀ (b : Bool) (v X Y : ℝ), bg.c_axis < v → v ≤ δ → inStereoDisk2 X Y →
            g_ext b (coord4 (-1) v X Y) = bg.metric b (coord4 (-1) v X Y)) ∧
          (∃ (b : Bool) (v X Y : ℝ),
            v ∈ Set.Ioo δ (2 * δ) ∧ inClosedUnitDisk2 X Y ∧
            g_ext b (coord4 (-1) v X Y) ≠ bg.metric b (coord4 (-1) v X Y)) ∧
          OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) 1) α m
            (fun b x => g_ext b x - bg.metric b x) η ∧
          OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (bg.c_axis / 2)) α m
            (fun b x => g_ext b x - bg.metric b x) η ∧
          C_ext.u_min < -1 ∧
          (∀ (b : Bool) (u X Y : ℝ),
            u ∈ Set.Ioo C_ext.u_min C_ext.u_max → inStereoDisk2 X Y →
            0 < C_ext.V_in b (coord4 u 0 X Y)) ∧
          IsClosedTrappedSphere4 g_ext T_ext C_ext S_trap_ext ∧
          IsClosedMOTSSphere4 g_ext T_ext C_ext S_mots_ext ∧
          (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
            let z := coord4 0 0 X Y
            (-1 : ℝ) < S_mots_ext.u_fn b z ∧
            S_mots_ext.u_fn b z < S_trap_ext.u_fn b z ∧
            S_trap_ext.u_fn b z < 0))) ∧
    -- (2) Globally C^∞ corner-smoothed asymptotically flat 4D pure-vacuum trapped-surface & MOTS formation & Penrose incompleteness
    (∀ (bg : TwistedSRGluedCollar4),
      bg.ε ≤ ε₀ →
      IsTwistedSRGluedVacuumSpacetime4 bg →
      HasSmoothInteriorAxisCap4 bg →
      ∀ (m : ℕ), m + 6 ≤ bg.N_bg → (m : ℝ) * bg.ν_eq < 2 * bg.κ →
      ∀ (α₀ : ℝ), 0 ≤ α₀ → α₀ < bg.s_bg →
      ∀ (α : ℝ), 0 ≤ α → α < bg.meridionalThresholdExponent m →
      ∀ (η : ℝ), 0 < η →
        ∃ (δ₀ : ℝ) (U_sm : Set (ℝ × ℝ)) (g_sm : TwoChartSym2Field4)
            (T_sm : Bool → Vec4 → Fin 4 → ℝ)
            (C_sm : IncomingNullHypersurface4 U_sm g_sm)
            (S_trap_sm S_mots_sm : ClosedSphereSection4 U_sm),
          0 < δ₀ ∧ δ₀ < |bg.c_axis| / 8 ∧
          IsConnected U_sm ∧ U_sm ⊆ bg.domainUV ∧
          (∀ v > bg.c_axis, ((-1 : ℝ), v) ∈ U_sm) ∧
          IsTwoChartS2SmoothVacuumOn4 U_sm g_sm ∧
          IsCalibratedTimeOrientationOn4 U_sm g_sm T_sm ∧
          IsAsymptoticallyFlatOutgoingCone4 U_sm (-1) bg.c_axis g_sm ∧
          (∀ (b : Bool), ∀ x ∈ chartDomain4 (U_sm ∩ bg.innerAxisSeamUV),
            g_sm b x = bg.metric b x) ∧
          OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) 1) α₀ m
            (fun b x => g_sm b x - bg.metric b x) η ∧
          OutgoingConeGlobalWeightedC1AlphaCmBound4 (-1) (Set.Ici (bg.c_axis / 2)) α₀ m
            (fun b x => g_sm b x - bg.metric b x) η ∧
          OutgoingConeCollarC1AlphaCmBound4 (-1) (Set.Icc (bg.c_axis / 2) (-δ₀)) α m
            (fun b x => g_sm b x - bg.metric b x) η ∧
          C_sm.u_min < -1 ∧
          (∀ (b : Bool) (u X Y : ℝ),
            u ∈ Set.Ioo C_sm.u_min C_sm.u_max → inStereoDisk2 X Y →
            C_sm.V_in b (coord4 u 0 X Y) < -δ₀) ∧
          IsClosedTrappedSphere4 g_sm T_sm C_sm S_trap_sm ∧
          IsClosedMOTSSphere4 g_sm T_sm C_sm S_mots_sm ∧
          (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
            let z := coord4 0 0 X Y
            (-1 : ℝ) < S_mots_sm.u_fn b z ∧
            S_mots_sm.u_fn b z < S_trap_sm.u_fn b z ∧
            S_trap_sm.u_fn b z < 0) ∧
          -- Non-vacuous existence of a globally hyperbolic 4D vacuum extension
          (∃ (M : Type) (tsM : TopologicalSpace M),
            letI : TopologicalSpace M := tsM
            ∃ (_ : T2Space M) (_ : ConnectedSpace M) (csM : ChartedSpace Vec4 M),
              letI : ChartedSpace Vec4 M := csM
              ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
                (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G),
                IsNoncompactCauchyGloballyHyperbolicVacuum4 G T ∧
                EmbedsTwoChartS2CollarInto4 U_sm g_sm T_sm G T) ∧
          -- Universal future null geodesic incompleteness of EVERY globally hyperbolic 4D vacuum extension
          (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
              [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
              (G : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation G),
            IsNoncompactCauchyGloballyHyperbolicVacuum4 G T →
            EmbedsTwoChartS2CollarInto4 U_sm g_sm T_sm G T →
            ∀ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
              (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
              G.toPseudoRiemannianMetric.Compatible D →
              D.torsion = 0 →
              ¬ GeodesicFlow.FutureNullGeodesicallyComplete D hreg T)) ∧
    -- (3) Two-part non-proxy satisfiability specification
    ((∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ bg : TwistedSRGluedCollar4, bg.ε = ε ∧ (1 / 32 : ℝ) ≤ bg.c_twist) ∧
     (∃ (U_wit : Set (ℝ × ℝ)) (v_start_wit : ℝ) (g_wit : TwoChartSym2Field4)
        (T_wit : Bool → Vec4 → Fin 4 → ℝ)
        (C_wit : IncomingNullHypersurface4 U_wit g_wit)
        (S_wit S_mots_wit : ClosedSphereSection4 U_wit)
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
            C_wit.u_min < -1 ∧
            IsClosedTrappedSphere4 g_wit T_wit C_wit S_wit ∧
            IsClosedMOTSSphere4 g_wit T_wit C_wit S_mots_wit ∧
            (∀ (b : Bool) (X Y : ℝ), inStereoDisk2 X Y →
              let z := coord4 0 0 X Y
              (-1 : ℝ) < S_mots_wit.u_fn b z ∧
              S_mots_wit.u_fn b z < S_wit.u_fn b z ∧
              S_wit.u_fn b z < 0) ∧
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
