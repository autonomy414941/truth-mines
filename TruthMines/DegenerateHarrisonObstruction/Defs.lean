module

public import Mathlib.Analysis.Complex.Basic
public import TruthMines.BlackHoleUniqueness.HorizonJetAgreement
public import TruthMines.BlackHoleUniqueness.IntrinsicPolarVacuum
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Four-Dimensional Harrison Einstein–Maxwell Geometry and Degenerate-Horizon Obstructions

Core 4D differential-geometric definitions on `ℝ⁴` (`Vec4 := EuclideanSpace ℝ (Fin 4)`) and across
two-chart stereographic `S²` polar collars for analyzing the Harrison-transformation,
maximal-hypersurface area-charge comparison, and Ionescu–Klainerman / Mars–Simon global uniqueness
architecture (Y. Huang, J. Li, J. Li, and X.-P. Zhu, `arXiv:2611.16853v1`, Nov 2026; A. F. Radu,
`arXiv:2610.09729v1`, Oct 2026; A. D. Ionescu and S. Klainerman, *Invent. Math.* **175** (2009),
35–102, `arXiv:0711.0040v2`) at smooth rotating degenerate (`κ = 0`) 4D vacuum horizons:

* **4D Einstein–Maxwell equations and Hodge duality (`SatisfiesEinsteinMaxwell4`)**:
  Genuine covariant differential 2-forms (`TwoFormField4`, `pullbackTwoForm4`, `extDerivTwoForm4`,
  `IsClosedTwoForm4`), 4D Lorentzian Hodge dual (`leviCivitaSign4`, `hodgeStarTwoForm4`), and full
  4D Ricci–Maxwell stress-energy balance `ricci4 g = einsteinMaxwellStress4 g F`.
* **Mars–Harrison spacetime transformation and horizon-penetrating `κ = 0` Harrison family**:
  General tensorial Mars–Harrison metric formula (`marsHarrisonMetric4`), horizon-penetrating
  Harrison primitive `W₀` (`harrisonPrimitiveCyl4`), explicit rational two-chart `S²` polar
  Einstein–Maxwell family (`harrisonExtremalKerrPolarMetric4`, `harrisonExtremalKerrPolarMaxwell4`)
  interpolating from pure-vacuum extremal Kerr (`λ = 1`, intrinsically `LorentzianMetric.IsVacuum`)
  to global `AdS₂ × S²` Bertotti–Robinson geometry (`λ = 0`, `bertottiRobinsonCylMetric4`), and
  horizon/sphere area and Maxwell flux functionals (`axisymSphereArea4`, `electricChargeSphere4`,
  `magneticChargeSphere4`).
* **Covariant horizon-section mean curvature & corotating maximal-graph density**:
  Full 4D Levi-Civita covariant derivative (`covDerivVec4`), general `C²` spacelike hypersurfaces
  meeting `H⁺ = {z₁ = 0}` along `S₀ = {z₀ = 0, z₁ = 0}` (`IsHorizonCrossingSpacelikeSlice4`,
  `IsOutwardSliceUnitNormal4`), intrinsic trace mean curvature (`sectionMeanCurvature4`), and
  corotating maximal-graph Lagrangian (`corotatingGraphDensity`).
* **Self-dual Killing 2-form invariant & complex Ernst potential (`selfDualKillingSq4`,
  `ernstSigmaPolar4`)**:
  Genuine 4D covariant contraction `ℱ_{αβ} ℱ^{αβ}` of `ℱ = F_T + i ⋆_g F_T` (`killingTwoForm4`,
  `twoFormInner4`, `selfDualKillingSq4`) and two-chart `S²` Ernst potential `σ = f + i ψ` certified
  by the differential Ernst equation `dσ = 2 i_T ℱ`.
-/

@[expose] public section

noncomputable section

open Finset intervalIntegral Matrix Set
open scoped ContDiff Manifold Topology
open TruthMines.BlackHoleUniqueness
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.DegenerateHarrisonObstruction

/-! ### 1. Four-dimensional differential 2-forms, Hodge star, and Einstein–Maxwell system -/

/-- Covariant 2-form field on `ℝ⁴` represented by its `4 × 4` skew-symmetric matrix components. -/
abbrev TwoFormField4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Covariant 2-form pullback `(Φ^* F)(x) = J(x)ᵀ F(Φ(x)) J(x)`. -/
def pullbackTwoForm4 (Φ : Vec4 → Vec4) (F : TwoFormField4) : TwoFormField4 :=
  fun x => (jacobianMat4 Φ x).transpose * F (Φ x) * jacobianMat4 Φ x

/-- Exterior derivative components `(dF)_{αβγ}(x) = ∂_α F_{βγ} + ∂_β F_{γα} + ∂_γ F_{αβ}`. -/
def extDerivTwoForm4 (F : TwoFormField4) (x : Vec4) (α β γ : Fin 4) : ℝ :=
  pderiv4 α (fun z => F z β γ) x +
  pderiv4 β (fun z => F z γ α) x +
  pderiv4 γ (fun z => F z α β) x

/-- Closedness `dF = 0` of a 2-form field on `Ω ⊆ ℝ⁴`. -/
def IsClosedTwoForm4 (F : TwoFormField4) (Ω : Set Vec4) : Prop :=
  ∀ x ∈ Ω, ∀ α β γ : Fin 4, extDerivTwoForm4 F x α β γ = 0

/-- 4D alternating Levi-Civita permutation sign `ε_{αβρσ} ∈ {-1, 0, 1}` normalized by
`ε_{0123} = +1`. -/
def leviCivitaSign4 (α β ρ σ : Fin 4) : ℝ :=
  if α = β ∨ α = ρ ∨ α = σ ∨ β = ρ ∨ β = σ ∨ ρ = σ then 0
  else
    (if α < β then (1 : ℝ) else -1) *
    (if α < ρ then (1 : ℝ) else -1) *
    (if α < σ then (1 : ℝ) else -1) *
    (if β < ρ then (1 : ℝ) else -1) *
    (if β < σ then (1 : ℝ) else -1) *
    (if ρ < σ then (1 : ℝ) else -1)

/-- 4D Lorentzian Hodge dual `(⋆_g F)_{αβ}(x) = (s_orient / 2) √(-det g(x)) ε_{αβρσ} g^{ρμ} g^{σν} F_{μν}`,
where `s_orient = ±1` records the chart orientation (`-1` in `(v, r, y = cos θ, φ)` cylindrical
coordinates and `poleSign isNorth` in North/South stereographic polar charts on `ℝ × ℝ × S²`). -/
def hodgeStarTwoForm4 (s_orient : ℝ) (g : Sym2Field4) (F : TwoFormField4) : TwoFormField4 :=
  fun x α β =>
    s_orient * (1 / 2 : ℝ) * Real.sqrt (-(g x).det) *
      ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        leviCivitaSign4 α β ρ σ * (g x)⁻¹ ρ μ * (g x)⁻¹ σ ν * F x μ ν

/-- Contravariant inner product `A_{αβ} B^{αβ} = g^{αμ} g^{βν} A_{αβ} B_{μν}` of 4D 2-forms. -/
def twoFormInner4 (g : Sym2Field4) (A B : TwoFormField4) (x : Vec4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    (g x)⁻¹ α μ * (g x)⁻¹ β ν * A x α β * B x μ ν

/-- 4D electromagnetic Ricci source tensor
`T^{\mathrm{EM}}_{αβ}(g, F) = 2 (F_{αμ} g^{μν} F_{βν} - (1/4) g_{αβ} F_{μν} F^{μν})`
matching the Einstein–Maxwell normalization `Ric_{αβ}(g) = T^{\mathrm{EM}}_{αβ}(g, F)`
(Radu `arXiv:2610.09729v1`, eq. `(3.1)`; HLLZ `arXiv:2611.16853v1`, §2.1). -/
def einsteinMaxwellStress4 (g : Sym2Field4) (F : TwoFormField4) (x : Vec4) (α β : Fin 4) : ℝ :=
  2 * ((∑ μ : Fin 4, ∑ ν : Fin 4, F x α μ * (g x)⁻¹ μ ν * F x β ν) -
    (1 / 4 : ℝ) * g x α β * twoFormInner4 g F F x)

/-- Exact `C^∞` 4D source-free Einstein–Maxwell equations on an open domain `Ω ⊆ ℝ⁴`:
Lorentzian signature `(-, +, +, +)`, skew-symmetric Maxwell 2-form `F`,
`Ric(g) = T^{\mathrm{EM}}(g, F)`, `dF = 0`, and `d(⋆_g F) = 0`. -/
structure SatisfiesEinsteinMaxwell4
    (s_orient : ℝ) (g : Sym2Field4) (F : TwoFormField4) (Ω : Set Vec4) : Prop where
  isOpen_domain : IsOpen Ω
  smooth_metric : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  smooth_maxwell : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => F x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  skewSymm_maxwell : ∀ x ∈ Ω, ∀ μ ν : Fin 4, F x μ ν = -F x ν μ
  einstein_maxwell : ∀ x ∈ Ω, ∀ α β : Fin 4,
    ricci4 g x α β = einsteinMaxwellStress4 g F x α β
  closed_F : IsClosedTwoForm4 F Ω
  closed_starF : IsClosedTwoForm4 (hodgeStarTwoForm4 s_orient g F) Ω

/-! ### 2. Mars–Harrison spacetime transformation and horizon-penetrating `κ = 0` family -/

/-- Metric-lowered 1-form `(X^♭)_μ(x) = g_{μν}(x) X^ν(x)` of a vector field `X`. -/
def loweredVec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (μ : Fin 4) : ℝ :=
  ∑ ν : Fin 4, g x μ ν * X x ν

/-- General division-by-`f`-free Mars–Harrison spacetime metric transformation
`g_λ = (1/4)(D_λ g + T^♭ ⊗ W_λ + W_λ ⊗ T^♭ - (f / D_λ) W_λ ⊗ W_λ)` with `f = -g(T, T)`
(Mars, *Phys. Rev. D* **63**:064022, 2001; Radu `arXiv:2610.09729v1`, eq. `(3.11)`;
HLLZ `arXiv:2611.16853v1`, §2.1), extending smoothly across the ergosurface `{f = 0}` whenever
`D_λ > 0` and `W_λ` is smooth. -/
def marsHarrisonMetric4
    (g : Sym2Field4) (T : VecField4) (D_lam : Vec4 → ℝ) (W_lam : Vec4 → Vec4) : Sym2Field4 :=
  fun x => Matrix.of fun μ ν =>
    let Tb := loweredVec4 g T x
    let f := -killingNorm4 T g x
    (1 / 4 : ℝ) * (D_lam x * g x μ ν + Tb μ * W_lam x ν + W_lam x μ * Tb ν -
      (f / D_lam x) * W_lam x μ * W_lam x ν)

/-- Asymptotically unit-timelike stationary Killing vector field
`T = (1 / (2 a₀²)) ∂_v - (1 / (2 a₀)) ∂_φ` in corotating horizon coordinates `(v, r, y, φ)`,
satisfying `K = ∂_v = 2 a₀² (T + (1 / (2 a₀)) Z)` (`Ω_H = 1 / (2 a₀)`, ADM mass `M = a₀`). -/
def stationaryCylVec4 (a₀ : ℝ) : VecField4 :=
  fun _ => mkVec4 (1 / (2 * a₀ ^ 2)) 0 0 (-1 / (2 * a₀))

/-- Chart-independent axial `U(1)` Killing vector field `Z = -Y ∂_X + X ∂_Y` across both North and
South stereographic polar charts `(v, r, X, Y)` on `ℝ × ℝ × S²` (vanishing at the poles
`(v, r, 0, 0)`). -/
def axialPolarVec4 : VecField4 :=
  fun z => mkVec4 0 0 (-z 3) (z 2)

/-- Chart-independent stationary Killing vector field `T = (1 / (2 a₀²)) ∂_v - (1 / (2 a₀)) Z`
across both North and South stereographic polar charts on `ℝ × ℝ × S²`. -/
def stationaryPolarVec4 (a₀ : ℝ) : VecField4 :=
  fun z => mkVec4 (1 / (2 * a₀ ^ 2)) 0 (z 3 / (2 * a₀)) (-z 2 / (2 * a₀))

/-- Strictly positive quadratic denominator `B_λ(r, y) = (a₀ + λ r)² + a₀² λ² y²` of the
horizon-penetrating extremal Kerr Harrison family (`B_λ > 0` for all `|r| < a₀` and `λ ∈ [0, 1]`). -/
def harrisonDenomB (a₀ lam r y : ℝ) : ℝ :=
  (a₀ + lam * r) ^ 2 + a₀ ^ 2 * lam ^ 2 * y ^ 2

/-- Harrison scalar denominator `D_λ(x) = |(1 + λ) - (1 - λ) σ(x)|² = 4 B_λ(r, y) / B_1(r, y)`
on extremal Kerr (`a₀ > 0`, `λ ∈ [0, 1]`). -/
def harrisonDenomCyl4 (a₀ lam : ℝ) (x : Vec4) : ℝ :=
  4 * harrisonDenomB a₀ lam (x 1) (x 2) / harrisonDenomB a₀ 1 (x 1) (x 2)

/-- Smooth horizon-penetrating `λ = 0` Harrison 1-form primitive `W₀` on extremal Kerr in
corotating ingoing coordinates `(v, r, y, φ)` (radial gauge `W_{0, r} = 0`, removing the
Boyer–Lindquist `-(2(r + 2 a₀) / r) dr` horizon pole while preserving `dW₀ = 4((f - 1) F + ψ ⋆F)`
and `W₀(T) = 2 - D₀`). -/
def harrisonPrimitiveCyl4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  let r := x 1
  let y := x 2
  let B := harrisonDenomB a₀ 1 r y
  mkVec4 (4 * a₀ ^ 2 * r * (2 * a₀ + r) / B) 0 0 (4 * a₀ ^ 3 * (1 - y ^ 2) / B)

/-- Smooth horizon-penetrating Harrison 1-form family `W_λ = (1 - λ)² W₀ - 4 λ (1 - λ) T^♭`
across `H⁺ = {r = 0}` for all `λ ∈ [0, 1]`. -/
def harrisonOneFormCyl4 (a₀ lam : ℝ) (x : Vec4) : Vec4 :=
  let W0 := harrisonPrimitiveCyl4 a₀ x
  let Tb := loweredVec4 (extremalKerrMetric4 a₀) (stationaryCylVec4 a₀) x
  mkVec4 ((1 - lam) ^ 2 * W0 0 - 4 * lam * (1 - lam) * Tb 0)
         ((1 - lam) ^ 2 * W0 1 - 4 * lam * (1 - lam) * Tb 1)
         ((1 - lam) ^ 2 * W0 2 - 4 * lam * (1 - lam) * Tb 2)
         ((1 - lam) ^ 2 * W0 3 - 4 * lam * (1 - lam) * Tb 3)

/-- Division-free axisymmetric polar data (`AxisymPolarData4`) for the horizon-penetrating
extremal Kerr Harrison metric `g_λ` (`λ ∈ [0, 1]`), with conical-free polynomial quotients `Qpos`
and `Qneg` across both poles `y = ±1` of `S²`. -/
def harrisonExtremalKerrPolarData4 (a₀ lam : ℝ) : AxisymPolarData4 where
  F00 r y :=
    -a₀ ^ 2 * r ^ 2 *
      (a₀ ^ 2 * lam ^ 4 * y ^ 4 + 6 * a₀ ^ 2 * lam ^ 2 * y ^ 2 - 4 * a₀ ^ 2 * lam ^ 2 + a₀ ^ 2 +
        4 * a₀ * lam ^ 3 * r * y ^ 2 - 4 * a₀ * lam ^ 3 * r +
        lam ^ 4 * r ^ 2 * y ^ 2 - lam ^ 4 * r ^ 2) / harrisonDenomB a₀ lam r y
  F01 r y :=
    a₀ ^ 2 *
      (a₀ ^ 2 * lam ^ 4 * y ^ 4 + 2 * a₀ ^ 2 * lam ^ 2 * y ^ 2 + a₀ ^ 2 +
        4 * a₀ * lam ^ 3 * r * y ^ 2 - 2 * a₀ * lam ^ 3 * r -
        2 * a₀ * lam ^ 2 * r * y ^ 2 + 2 * a₀ * lam ^ 2 * r + 2 * a₀ * lam * r +
        lam ^ 4 * r ^ 2 * y ^ 2 - lam ^ 4 * r ^ 2 + lam ^ 3 * r ^ 2 + lam * r ^ 2) /
      harrisonDenomB a₀ lam r y
  F11 r y :=
    lam * (lam - 1) *
      (a₀ ^ 2 * lam ^ 2 * y ^ 2 + a₀ ^ 2 * lam ^ 2 + a₀ ^ 2 * lam * y ^ 2 - a₀ ^ 2 * lam +
        2 * a₀ ^ 2 + 4 * a₀ * lam * r + lam ^ 2 * r ^ 2 + lam * r ^ 2) /
      harrisonDenomB a₀ lam r y
  F02 _ _ := 0
  H03 r y :=
    a₀ * lam * r *
      (2 * a₀ ^ 3 * lam ^ 2 + 2 * a₀ ^ 3 + a₀ ^ 2 * lam ^ 3 * r * y ^ 2 +
        a₀ ^ 2 * lam ^ 3 * r + 6 * a₀ ^ 2 * lam * r +
        4 * a₀ * lam ^ 2 * r ^ 2 + lam ^ 3 * r ^ 3) / harrisonDenomB a₀ lam r y
  H13 r y :=
    -a₀ * lam *
      (a₀ ^ 2 * lam ^ 3 * y ^ 2 + a₀ ^ 2 * lam ^ 3 - a₀ ^ 2 * lam ^ 2 +
        2 * a₀ ^ 2 * lam - a₀ ^ 2 + 4 * a₀ * lam ^ 2 * r -
        2 * a₀ * lam * r + lam ^ 3 * r ^ 2) / harrisonDenomB a₀ lam r y
  H22 r y := harrisonDenomB a₀ lam r y
  H23 _ _ := 0
  H33 r y :=
    (a₀ ^ 4 * lam ^ 4 + 2 * a₀ ^ 4 * lam ^ 2 + a₀ ^ 4 +
      4 * a₀ ^ 3 * lam ^ 3 * r + 4 * a₀ ^ 3 * lam * r +
      a₀ ^ 2 * lam ^ 4 * r ^ 2 * y ^ 2 + a₀ ^ 2 * lam ^ 4 * r ^ 2 +
      6 * a₀ ^ 2 * lam ^ 2 * r ^ 2 + 4 * a₀ * lam ^ 3 * r ^ 3 + lam ^ 4 * r ^ 4) /
      harrisonDenomB a₀ lam r y
  Qpos r y :=
    -(1 + y) * a₀ ^ 2 * lam ^ 2 *
      (a₀ ^ 2 * lam ^ 2 * y ^ 2 + a₀ ^ 2 * lam ^ 2 + 2 * a₀ ^ 2 +
        4 * a₀ * lam * r + lam ^ 2 * r ^ 2) / harrisonDenomB a₀ lam r y
  Qneg r y :=
    -(1 - y) * a₀ ^ 2 * lam ^ 2 *
      (a₀ ^ 2 * lam ^ 2 * y ^ 2 + a₀ ^ 2 * lam ^ 2 + 2 * a₀ ^ 2 +
        4 * a₀ * lam * r + lam ^ 2 * r ^ 2) / harrisonDenomB a₀ lam r y
  hQpos r y := by
    by_cases hB : harrisonDenomB a₀ lam r y = 0
    · simp [hB]
    · unfold harrisonDenomB at hB ⊢
      field_simp [hB]; ring
  hQneg r y := by
    by_cases hB : harrisonDenomB a₀ lam r y = 0
    · simp [hB]
    · unfold harrisonDenomB at hB ⊢
      field_simp [hB]; ring

/-- Cylindrical `(v, r, y, φ)` horizon-penetrating Harrison metric `g_λ` (`λ ∈ [0, 1]`). -/
def harrisonExtremalKerrMetric4 (a₀ lam : ℝ) : Sym2Field4 :=
  cylSym2OfPolarData4 (harrisonExtremalKerrPolarData4 a₀ lam)

/-- Global North (`isNorth = true`) and South (`isNorth = false`) stereographic polar Harrison
metric `g_λ` (`λ ∈ [0, 1]`) across `(X, Y) = (0, 0)` on `ℝ × ℝ × S²`. -/
def harrisonExtremalKerrPolarMetric4 (isNorth : Bool) (a₀ lam : ℝ) : Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (harrisonExtremalKerrPolarData4 a₀ lam)

/-- Exact global `AdS₂ × S²` (Bertotti–Robinson) horizon-penetrating metric
`-r² dv² + 2 a₀² dv dr + a₀² (dy² / (1 - y²) + (1 - y²) dφ²)` of radius `a₀` in cylindrical
coordinates `(v, r, y, φ)`. -/
def bertottiRobinsonCylMetric4 (a₀ : ℝ) : Sym2Field4 :=
  fun x =>
    let r := x 1
    let y := x 2
    !![-r ^ 2, a₀ ^ 2, 0,                    0;
       a₀ ^ 2, 0,      0,                    0;
       0,      0,      a₀ ^ 2 / (1 - y ^ 2), 0;
       0,      0,      0,                    a₀ ^ 2 * (1 - y ^ 2)]

/-- Cylindrical `(v, r, y, φ)` horizon-penetrating Harrison Maxwell 2-form `F_λ` (`λ ∈ [0, 1]`). -/
def harrisonExtremalKerrMaxwell4 (a₀ lam : ℝ) : TwoFormField4 :=
  fun x =>
    let r := x 1
    let y := x 2
    let B2 := (harrisonDenomB a₀ lam r y) ^ 2
    let s := Real.sqrt (1 - lam ^ 2)
    let f01 := s * a₀ ^ 3 * (lam ^ 2 * y ^ 2 + 1) *
      ((a₀ * lam * y) ^ 2 - (a₀ + lam * r) ^ 2) / B2
    let f02 := s * 2 * a₀ ^ 3 * lam ^ 2 * r * y * (a₀ + lam * r) * (2 * a₀ + lam * r) / B2
    let f12 := -s * 2 * a₀ ^ 3 * lam ^ 2 * y * (a₀ + lam * r) * (lam - 1) / B2
    let h13 := s * a₀ ^ 2 * lam ^ 2 * ((a₀ * lam * y) ^ 2 - (a₀ + lam * r) ^ 2) / B2
    let f23 := -s * 2 * a₀ ^ 2 * lam * y * (a₀ + lam * r) *
      (a₀ ^ 2 * lam ^ 2 + (a₀ + lam * r) ^ 2) / B2
    let f13 := (1 - y ^ 2) * h13
    !![0,    f01,  f02,  0;
       -f01, 0,    f12,  f13;
       -f02, -f12, 0,    f23;
       0,    -f13, -f23, 0]

/-- Global North (`isNorth = true`) and South (`isNorth = false`) stereographic polar Harrison
Maxwell 2-form `F_λ` (`λ ∈ [0, 1]`) across `(X, Y) = (0, 0)` on `ℝ × ℝ × S²`. -/
def harrisonExtremalKerrPolarMaxwell4 (isNorth : Bool) (a₀ lam : ℝ) : TwoFormField4 :=
  fun z =>
    let r := z 1
    let X := z 2
    let Y := z 3
    let p2 := (1 + (X ^ 2 + Y ^ 2)) ^ 2
    let ε := poleSign isNorth
    let y := stereoY isNorth X Y
    let B2 := (harrisonDenomB a₀ lam r y) ^ 2
    let s := Real.sqrt (1 - lam ^ 2)
    let f01 := s * a₀ ^ 3 * (lam ^ 2 * y ^ 2 + 1) *
      ((a₀ * lam * y) ^ 2 - (a₀ + lam * r) ^ 2) / B2
    let f02_c := s * 2 * a₀ ^ 3 * lam ^ 2 * r * y * (a₀ + lam * r) * (2 * a₀ + lam * r) / B2
    let f12_c := -s * 2 * a₀ ^ 3 * lam ^ 2 * y * (a₀ + lam * r) * (lam - 1) / B2
    let h13_c := s * a₀ ^ 2 * lam ^ 2 * ((a₀ * lam * y) ^ 2 - (a₀ + lam * r) ^ 2) / B2
    let f23_c := -s * 2 * a₀ ^ 2 * lam * y * (a₀ + lam * r) *
      (a₀ ^ 2 * lam ^ 2 + (a₀ + lam * r) ^ 2) / B2
    let p02 := -4 * ε * X * f02_c / p2
    let p03 := -4 * ε * Y * f02_c / p2
    let p12 := -4 * (X * ε * f12_c + Y * h13_c) / p2
    let p13 := -4 * (-X * h13_c + Y * ε * f12_c) / p2
    let p23 := -4 * ε * f23_c / p2
    !![0,    f01,  p02,  p03;
       -f01, 0,    p12,  p13;
       -p02, -p12, 0,    p23;
       -p03, -p13, -p23, 0]

/-- Area `2π ∫_{-1}^1 √(H₂₂(r, y) H₃₃(r, y)) dy` of the constant-`(v, r)` axisymmetric 2-sphere
`S_r` in `(ℝ × ℝ × S², stereoSym2OfPolarData4 · D)`. -/
def axisymSphereArea4 (D : AxisymPolarData4) (r : ℝ) : ℝ :=
  2 * Real.pi * ∫ y in (-1 : ℝ)..1, Real.sqrt (D.H22 r y * D.H33 r y)

/-- Conserved Maxwell electric charge
`Q_λ(r) = (1 / (4π)) ∫_{S_r} ⋆_{g_λ} F_λ = -(1/2) ∫_{-1}^1 (⋆_{g_λ} F_λ)_{23}(0, r, y, 0) dy`
across the constant-`(v, r)` 2-sphere `S_r` (taking into account `dy ∧ dφ = -sin θ dθ ∧ dφ`). -/
def electricChargeSphere4 (a₀ lam r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1,
    hodgeStarTwoForm4 (-1) (harrisonExtremalKerrMetric4 a₀ lam)
      (harrisonExtremalKerrMaxwell4 a₀ lam) (mkVec4 0 r y 0) 2 3

/-- Conserved Maxwell magnetic charge
`P_λ(r) = (1 / (4π)) ∫_{S_r} F_λ = -(1/2) ∫_{-1}^1 (F_λ)_{23}(0, r, y, 0) dy` across `S_r`. -/
def magneticChargeSphere4 (a₀ lam r : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ y in (-1 : ℝ)..1,
    harrisonExtremalKerrMaxwell4 a₀ lam (mkVec4 0 r y 0) 2 3

/-! ### 3. Covariant horizon-section mean curvature & corotating maximal-graph functional -/

/-- 4D Levi-Civita covariant derivative `(∇_u V)^σ(z) = ∑_μ u^μ (∂_μ V^σ(z) + ∑_ν Γ^σ_{μν}(z) V^ν(z))`
of a vector field `V` along a tangent vector `u` at `z`. -/
def covDerivVec4 (g : Sym2Field4) (u : Vec4) (V : VecField4) (z : Vec4) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun σ =>
    ∑ μ : Fin 4, u μ *
      (pderiv4 μ (fun w => V w σ) z + ∑ ν : Fin 4, christoffel4 g z σ μ ν * V z ν)

/-- Smooth (`C²`) embedded spacelike hypersurface `Σ = {z ∈ U | z 0 = φ z}` in a polar horizon
chart `U ⊆ ℝ⁴` meeting `H⁺ = {z 1 = 0}` along the horizon cross-section `S₀ ∩ U = {z 0 = 0, z 1 = 0}`:
`φ` is `v`-independent (`∂₀ φ = 0`), vanishes on `{z 1 = 0}`, and induces a strictly positive-definite
Riemannian 3-metric on `T_z Σ` at every point `z ∈ Σ`. -/
structure IsHorizonCrossingSpacelikeSlice4
    (g : Sym2Field4) (U : Set Vec4) (φ : Vec4 → ℝ) : Prop where
  isOpen_domain : IsOpen U
  contDiff_phi : ContDiffOn ℝ 2 φ U
  indep_v : ∀ z ∈ U, pderiv4 0 φ z = 0
  vanish_on_horizon : ∀ z ∈ U, z 1 = 0 → φ z = 0
  spacelike : ∀ z ∈ U, z 0 = φ z →
    ∀ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) →
      0 < quadForm4 (g z)
        (c₁ • (pderiv4 1 φ z • basisVec4 0 + basisVec4 1) +
         c₂ • (pderiv4 2 φ z • basisVec4 0 + basisVec4 2) +
         c₃ • (pderiv4 3 φ z • basisVec4 0 + basisVec4 3))

/-- Exterior-outward unit spacelike normal `ν ∈ T_z Σ ∩ (T_z S₀)^⊥` to the horizon cross-section
`S₀ = {z 0 = 0, z 1 = 0}` inside `Σ = {w 0 = φ w}` (pointing out of the exterior region `{z 1 > 0}`
into `{z 1 < 0}`, so `ν 1 < 0`). -/
structure IsOutwardSliceUnitNormal4
    (g : Sym2Field4) (φ : Vec4 → ℝ) (z : Vec4) (ν : Vec4) : Prop where
  tangent_slice : ν 0 = pderiv4 1 φ z * ν 1 + pderiv4 2 φ z * ν 2 + pderiv4 3 φ z * ν 3
  orth_X : bilinForm4 (g z) ν (basisVec4 2) = 0
  orth_Y : bilinForm4 (g z) ν (basisVec4 3) = 0
  unit_spacelike : quadForm4 (g z) ν = 1
  outward_from_exterior : ν 1 < 0

/-- Induced `2 × 2` Riemannian metric `γ_{AB}(z) = g_{A+2, B+2}(z)` on `T_z S₀ = span(e₂, e₃)`. -/
def sectionInducedMetric2 (g : Sym2Field4) (z : Vec4) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![g z 2 2, g z 2 3;
     g z 3 2, g z 3 3]

/-- Basis-independent 4D covariant mean curvature
`H_ν(S₀)(z) = γ^{AB}(z) g_z(∇_{e_{A+2}} ν, e_{B+2})` of a 2-section `{z 0 = const, z 1 = const}`
along a normal vector field `ν`. -/
def sectionMeanCurvature4 (g : Sym2Field4) (ν : VecField4) (z : Vec4) : ℝ :=
  let γinv := (sectionInducedMetric2 g z)⁻¹
  let eA : Fin 2 → Vec4 := fun A => if A = 0 then basisVec4 2 else basisVec4 3
  ∑ A : Fin 2, ∑ B : Fin 2,
    γinv A B * bilinForm4 (g z) (covDerivVec4 g (eA A) ν z) (eA B)

/-- Corotating maximal-hypersurface graph volume density
`L(ξ) = √((1 + ⟨β, ξ⟩_{h₃})² - a² |ξ|_{h₃}²)` on a Riemannian 3-collar `h₃` with corotating lapse
`a` and corotating shift `β` (Radu `arXiv:2610.09729v1`, eq. `(5.17)`). -/
def corotatingGraphDensity
    (h3 : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (β ξ : Fin 3 → ℝ) : ℝ :=
  Real.sqrt
    ((1 + ∑ i : Fin 3, ∑ j : Fin 3, h3 i j * β i * ξ j) ^ 2 -
      a ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3, h3 i j * ξ i * ξ j))

/-! ### 4. Self-dual Killing 2-form invariant and complex Ernst potential -/

/-- Exact 4D Killing 2-form `(F_T)_{αβ}(x) = (1/2)(∂_α T^♭_β - ∂_β T^♭_α) = (1/2)(d T^♭)_{αβ}`. -/
def killingTwoForm4 (g : Sym2Field4) (T : VecField4) : TwoFormField4 :=
  fun x => Matrix.of fun α β =>
    (1 / 2 : ℝ) *
      (pderiv4 α (fun z => loweredVec4 g T z β) x -
       pderiv4 β (fun z => loweredVec4 g T z α) x)

/-- Genuine 4D complex self-dual Killing 2-form contraction `ℱ_{αβ} ℱ^{αβ}(x) ∈ ℂ` where
`ℱ = F_T + i ⋆_g F_T` (Ionescu–Klainerman, *Invent. Math.* **175** (2009), eq. `(1.6)`;
HLLZ `arXiv:2611.16853v1`, Proposition 5.1, eq. `(5.1)`). -/
def selfDualKillingSq4 (s_orient : ℝ) (g : Sym2Field4) (T : VecField4) (x : Vec4) : ℂ :=
  let FT := killingTwoForm4 g T
  let sFT := hodgeStarTwoForm4 s_orient g FT
  ((twoFormInner4 g FT FT x - twoFormInner4 g sFT sFT x : ℝ) : ℂ) +
    ((2 * twoFormInner4 g FT sFT x : ℝ) : ℂ) * Complex.I

/-- Complex Ernst potential `σ(x) = f(x) + i ψ(x)` of `distortedExtremalKerrMetric4 a₀ N q`
with respect to `stationaryCylVec4 a₀`, normalized by `σ → 1` in the `q = 0` asymptotically flat
extremal Kerr end (`f = e^{2U} Â / B̂`, `ψ = -e^{2U} Ĵ / B̂`). -/
def ernstSigmaCyl4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) : ℂ :=
  let r := x 1
  let y := x 2
  let fac := Real.exp (2 * weylPotentialU N q r y) / distortedExtremalKerrB a₀ N q r y
  ((fac * weylErnstA a₀ N q r y : ℝ) : ℂ) +
    ((-fac * weylErnstJ a₀ N q r y : ℝ) : ℂ) * Complex.I

/-- Two-chart `S²` polar complex Ernst potential `σ_±(z) = f_±(z) + i ψ_±(z)` of
`distortedExtremalKerrPolarMetric4 isNorth a₀ N q` across both poles `(v, r, 0, 0)`. -/
def ernstSigmaPolar4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (z : Vec4) : ℂ :=
  ernstSigmaCyl4 a₀ N q (mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) 0)

/-- Differential Ernst potential equation `dσ = 2 i_T (F_T + i ⋆_g F_T)` together with
`Re(σ) = -g(T, T)` on an open 4D domain `Ω ⊆ ℝ⁴`. -/
def IsErnstPotentialOf4
    (s_orient : ℝ) (g : Sym2Field4) (T : VecField4) (σ : Vec4 → ℂ) (Ω : Set Vec4) : Prop :=
  (∀ z ∈ Ω, (σ z).re = -killingNorm4 T g z) ∧
  (∀ z ∈ Ω, ∀ μ : Fin 4,
    let FT := killingTwoForm4 g T
    let sFT := hodgeStarTwoForm4 s_orient g FT
    ((pderiv4 μ (fun w => (σ w).re) z : ℝ) : ℂ) +
      ((pderiv4 μ (fun w => (σ w).im) z : ℝ) : ℂ) * Complex.I =
      2 * ∑ α : Fin 4, ((T z α : ℝ) : ℂ) *
        (((FT z α μ : ℝ) : ℂ) + ((sFT z α μ : ℝ) : ℂ) * Complex.I))

end TruthMines.DegenerateHarrisonObstruction
