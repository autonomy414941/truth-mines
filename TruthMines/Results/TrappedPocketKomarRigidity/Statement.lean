/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-!
# Unrestricted Smooth Komar-Period Rigidity Across Trapped 5D Black-Ring Pockets

Formal specification on `ℝ⁵` (`E := Fin 5 → ℝ`) of unrestricted smooth (`C^∞`, requiring neither
real-analyticity, Denjoy–Carleman / log-factorial `p ≤ 3/2` curvature-growth bounds, nor any
Hausdorff-dimension-zero parameter exclusion) perturbative pure-vacuum (`Ric(g) = 0`) metric and
Killing-symmetry rigidity across zero-energy-trapped toroidal pockets `P ≅ D² × 𝕋²` of
doubly-spinning Pomeransky–Sen'kov black rings across the entire regular parameter triangle
`0 < v < u < 1` (`ν = u v`, `λ = u + v`), including near-extremal **Regime C** pockets where **no**
constant rotational Killing combination `a Φ + b Ψ` spans a Lorentzian 2-plane with `T` across the
pocket:

1. **`Claim.unrestrictedExactCollarPocketRigidity`**: For every doubly-spinning Pomeransky–Sen'kov
   black ring `0 < v < u < 1` and every smooth nested toroidal pocket `R : KomarPocketDomain` inside
   `(-1, 1) × (-1/u, -1)` on which `dψ` is stationary-timelike (`g₀⁻¹(dψ, dψ) < 0` on
   `R.outerClosure`), there exists `ε₀ > 0` such that every smooth (`C^∞`, unrestricted) stationary
   pure-vacuum metric `g` within `C^{64}`-distance `ε₀` of `pomeranskySenkovToroidal u v` on
   `R.outerDomain` agreeing with `pomeranskySenkovToroidal u v` on the outer pocket collar
   `R.collarDomain` is isometric to `pomeranskySenkovToroidal u v` across `R.outerDomain` via a
   smooth stationary diffeomorphism `Φ` fixing `R.outerSubcollar` (`Φ* g = g₀`).
2. **`Claim.singleCircleKomarPeriodRigidity`**: Across the entire triangle `0 < v < u < 1` and every
   `R` satisfying `IsValidKomarPocket u v R`, for every coprime winding vector `(a, b) ∈ ℤ²` and
   sign `ε_sgn ∈ {1, -1}` strictly separated from the universal trapped-ray slope interval
   `[√ν (1 + (1 - ν)/λ), (1 + ν)/(2 √ν)]` (`0 < ε_sgn (a - b σ)`—in particular `(1, 0)` for `Φ`
   alone with `ε_sgn = 1` and `(0, 1)` for `Ψ` alone with `ε_sgn = -1`), every `C^{64}`-nearby
   smooth stationary pure-vacuum metric `g` carrying a `C^{64}`-nearby `2π`-periodic `T`-commuting
   collar Killing circle `F` satisfies `0 ≤ ε_sgn · komarPeriod R g X_ext dpsiCov` and extends `F`
   smoothly across `R.pocketDomain` if and only if `ε_sgn · komarPeriod R g X_ext dpsiCov ≤ 0`
   (equivalently `komarPeriod R g X_ext dpsiCov = 0`).
3. **`Claim.regimeCExceptionalCircleSharpness`**: On the near-extremal Regime C rational witness
   `regimeCPocket` (`u = 9/10, v = 89999/100000`), no nonzero constant rotational vector `a Φ + b Ψ`
   has Lorentzian `span{T, a Φ + b Ψ}` across `regimeCPocket.pocketCore`, `pocketCore` permanently
   traps zero-energy null geodesics, every coprime `(a, b)` with `|b| ≤ 179` satisfies the
   trapped-slope Komar extension criterion, whereas for the exceptional circle
   `Z_bad = 182 Φ + 181 Ψ` all three quadratic Komar bulk forms `(dt, dφ, dψ)` simultaneously fail
   `H¹` coercivity on compactly supported physical linearized-Einstein Gaussian beams.
-/

@[expose] public section
noncomputable section

open Set Matrix MeasureTheory TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Real

namespace TruthMines.Results.TrappedPocketKomarRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev E4 := Fin 4 → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

/-- Iterated coordinate partial derivative of order `m`. -/
def iterD : (m : ℕ) → (Fin m → I) → (E → ℝ) → E → ℝ
  | 0, _, f, x => f x
  | m + 1, ks, f, x => D (ks 0) (iterD m (fun r => ks r.succ) f) x

/-- Stationary time translation `(t, x_sp) ↦ (t + s, x_sp)`. -/
def shift (s : ℝ) (x : E) : E := x + s • e 0

/-- Stationary `t = 0` embedding `ℝ⁴ → ℝ⁵`. -/
def liftSpatial (q : E4) : E :=
  fun i => if h : i = 0 then 0 else q (i.pred h)

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- Squared Euclidean radius `x₁² + x₂²` in the `S²`-azimuthal `Φ`-rotation plane. -/
def u1 (x : E) : ℝ := x 1 ^ 2 + x 2 ^ 2

/-- Squared Euclidean radius `x₃² + x₄²` in the `S¹`-ring `Ψ`-rotation plane. -/
def u2 (x : E) : ℝ := x 3 ^ 2 + x 4 ^ 2

def sigma0 (x : E) : ℝ := Real.sqrt ((u1 x + u2 x - 1) ^ 2 + 4 * u1 x)

/-- Ring C-metric `S²`-polar coordinate `ξ ∈ (-1, 1)` on `toroidalSector`. -/
def xi (x : E) : ℝ := -(u1 x + u2 x - 1) / sigma0 x

/-- Ring C-metric radial coordinate `η ∈ (-∞, -1)` on `toroidalSector`. -/
def eta (x : E) : ℝ := -(u1 x + u2 x + 1) / sigma0 x

/-- Open toroidal sector `ℝ_t × (ℝ² \ {0}) × (ℝ² \ {0}) ⊂ ℝ⁵` away from both rotation axes. -/
def toroidalSector : Set E := {x : E | 0 < u1 x ∧ 0 < u2 x}

/-- Smooth `L⁴`-super-elliptical level function `((ξ - c₁)/a₁)⁴ + ((η - c₂)/a₂)⁴` in `(ξ, η)`. -/
def superEllipse4 (c₁ c₂ a₁ a₂ : ℝ) (x : E) : ℝ :=
  ((xi x - c₁) / a₁) ^ 4 + ((eta x - c₂) / a₂) ^ 4

/-- Standard `2π`-periodic `𝕋²` biaxial action rotating the `Φ`-plane `(x₁, x₂)` by `θ₁` and the
`Ψ`-plane `(x₃, x₄)` by `θ₂`. -/
def torusFlow (θ₁ θ₂ : ℝ) (x : E) : E :=
  ![x 0,
    Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2,
    Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2,
    Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4,
    Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4]

/-- Periodic fiber circle flow `(θ, x) ↦ torusFlow (a θ) (b θ) x` with winding `(a, b) ∈ ℤ²`. -/
def biaxialCircleFlow (a b : ℤ) (θ : ℝ) (x : E) : E :=
  torusFlow ((a : ℝ) * θ) ((b : ℝ) * θ) x

/-- Generator `Φ = ∂_φ = -x₂ ∂₁ + x₁ ∂₂` of `S²`-azimuthal `(x₁, x₂)`-plane rotation. -/
def phiGen (x : E) : E := ![0, -x 2, x 1, 0, 0]

/-- Generator `Ψ = ∂_ψ = -x₄ ∂₃ + x₃ ∂₄` of `S¹`-ring `(x₃, x₄)`-plane rotation. -/
def psiGen (x : E) : E := ![0, 0, 0, -x 4, x 3]

/-- Closed stationary time 1-form `dt`. -/
def dtCov (_ : E) : E := ![1, 0, 0, 0, 0]

/-- Closed `S²`-azimuthal 1-form `dφ = (-x₂ dx₁ + x₁ dx₂) / (x₁² + x₂²)` on `toroidalSector`. -/
def dphiCov (x : E) : E := ![0, -x 2 / u1 x, x 1 / u1 x, 0, 0]

/-- Closed `S¹`-ring 1-form `dψ = (-x₄ dx₃ + x₃ dx₄) / (x₃² + x₄²)` on `toroidalSector`. -/
def dpsiCov (x : E) : E := ![0, 0, 0, -x 4 / u2 x, x 3 / u2 x]

/-- Infinitesimal generator `Z(x) = ∂_θ|_{θ = 0} F(θ, x)` of a 1-parameter flow `F`. -/
def flowGen (F : ℝ → E → E) (x : E) : E :=
  fun i => deriv (fun θ => F θ x i) 0

/-- Effective smooth `2π`-periodic `T`-commuting isometric `U(1)` flow action of `g` on a
stationary (`shift`-invariant) domain `W`. -/
def IsCircleKillingFlowOn (g : MetricField) (W : Set E) (F : ℝ → E → E) : Prop :=
  (∀ s : ℝ, MapsTo (shift s) W W) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.1 p.2) (univ ×ˢ W) ∧
  (∀ θ : ℝ, MapsTo (F θ) W W) ∧
  (∀ x ∈ W, F 0 x = x) ∧
  (∀ θ₁ θ₂ : ℝ, ∀ x ∈ W, F (θ₁ + θ₂) x = F θ₁ (F θ₂ x)) ∧
  (∀ x ∈ W, F (2 * Real.pi) x = x) ∧
  (∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ x ∈ W, F θ x ≠ x) ∧
  (∀ θ s : ℝ, ∀ x ∈ W, F θ (shift s x) = shift s (F θ x)) ∧
  (∀ θ : ℝ, ∀ x ∈ W, ∀ u v : E,
    form (g (F θ x)) (fderiv ℝ (F θ) x u) (fderiv ℝ (F θ) x v) = form (g x) u v)

/-- Uniform `C^k` metric component closeness on `W` (no derivatives of order `> k` constrained). -/
def CloseMetricCk (k : ℕ) (W : Set E) (g h : MetricField) (ε : ℝ) : Prop :=
  ∀ m ≤ k, ∀ (ks : Fin m → I), ∀ x ∈ W, ∀ i j : I,
    |iterD m ks (fun y => g y i j - h y i j) x| < ε

/-- Uniform `C^k` closeness of both the circle flow `F(θ, ·)` (`θ ∈ [0, 2π]`) and its infinitesimal
generator `flowGen F` to `F₀` on `V`. -/
def CloseFlowCk (k : ℕ) (V : Set E) (F F₀ : ℝ → E → E) (ε : ℝ) : Prop :=
  (∀ m ≤ k, ∀ (ks : Fin m → I), ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ x ∈ V, ∀ i : I,
    |iterD m ks (fun y => F θ y i - F₀ θ y i) x| < ε) ∧
  (∀ m ≤ k, ∀ (ks : Fin m → I), ∀ x ∈ V, ∀ i : I,
    |iterD m ks (fun y => flowGen F y i - flowGen F₀ y i) x| < ε)

/-- Canonical doubly-spinning Pomeransky–Sen'kov / Durkee pure-vacuum black-ring metric on
`toroidalSector` across `0 < v < u < 1` (`ν = u v`, `λ = u + v`, outer event horizon `η_+ = -1/u`),
with `Φ = ∂_φ` on `(x₁, x₂)` (`1 - ξ² = 4 u₁ / σ₀²`) and `Ψ = ∂_ψ` on `(x₃, x₄)`
(`η² - 1 = 4 u₂ / σ₀²`). -/
def pomeranskySenkovToroidal (u v : ℝ) : MetricField := fun x i j =>
  let n_q : ℝ := u * v
  let s_q : ℝ := Real.sqrt n_q
  let l_q : ℝ := u + v
  let d_q : ℝ := 1 - n_q
  let e_q : ℝ := 1 + n_q - l_q
  let r_q : ℝ := 2 * e_q * (1 + n_q + l_q)
  let u₁ : ℝ := u1 x
  let u₂ : ℝ := u2 x
  let s₀ : ℝ := sigma0 x
  let invS₀ : ℝ := 1 / s₀
  let invS₀3 : ℝ := invS₀ ^ 3
  let ξ : ℝ := -(u₁ + u₂ - 1) * invS₀
  let η : ℝ := -(u₁ + u₂ + 1) * invS₀
  let um : ℝ := u₁ - u₂ + 1
  let dt : I → ℝ := dtCov x
  let du₁ : I → ℝ := fun k => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ : I → ℝ := fun k => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let dφ : I → ℝ := dphiCov x
  let dψ : I → ℝ := dpsiCov x
  let dξ : I → ℝ := fun k => -2 * (um * du₁ k + 2 * u₁ * du₂ k) * invS₀3
  let dη : I → ℝ := fun k => -2 * (-2 * u₂ * du₁ k + um * du₂ k) * invS₀3
  let gPoly : ℝ → ℝ := fun z => (1 - z ^ 2) * (1 + l_q * z + n_q * z ^ 2)
  let hPoly : ℝ → ℝ → ℝ := fun a b =>
    1 + l_q ^ 2 - n_q ^ 2 + 2 * l_q * n_q * (1 - a ^ 2) * b +
      2 * a * l_q * (1 - b ^ 2 * n_q ^ 2) + a ^ 2 * b ^ 2 * n_q * (1 - l_q ^ 2 - n_q ^ 2)
  let alPoly : ℝ → ℝ := fun z =>
    n_q * (1 - z ^ 2) *
      (-1 - l_q ^ 2 - n_q * (1 - n_q) + l_q * z * (2 - 3 * n_q) - (1 - l_q ^ 2) * z ^ 2)
  let bePoly : ℝ → ℝ := fun z =>
    1 + l_q ^ 2 + l_q * z * (1 + (1 - n_q) ^ 2) -
      n_q * z ^ 2 * (2 * l_q ^ 2 + n_q * (1 - n_q)) -
      l_q * n_q ^ 2 * z ^ 3 * (3 - 2 * n_q) -
      n_q ^ 2 * z ^ 4 * (1 - l_q ^ 2 + n_q * (1 - n_q))
  let gaPoly : ℝ → ℝ := fun z =>
    l_q * s_q * (1 - z ^ 2) * (l_q - (1 - n_q ^ 2) * z - l_q * n_q * z ^ 2)
  let dp2 : ℝ := (ξ - η) ^ 2
  let fp : ℝ := hPoly ξ η
  let hp : ℝ := hPoly η ξ
  let up : ℝ := gPoly ξ
  let vp : ℝ := -gPoly η
  let ap : ℝ := up * alPoly η - vp * bePoly ξ
  let bp : ℝ := up * bePoly η - vp * alPoly ξ
  let jpMix : ℝ := up * gaPoly η + vp * gaPoly ξ
  let mp : ℝ := -l_q * s_q * (1 - ξ ^ 2) * η
  let jp : ℝ := -l_q * (1 + η) *
    (1 + l_q - n_q + ξ ^ 2 * η * n_q * (1 - l_q - n_q) + 2 * n_q * ξ * (1 - η)) / e_q
  let c00 : ℝ := -hp / fp
  let c01 : ℝ := -r_q * mp / fp
  let c02 : ℝ := -r_q * jp / fp
  let den : ℝ := d_q ^ 2 * dp2 * fp * hp
  let c11 : ℝ := (r_q * fp * bp - r_q ^ 2 * d_q ^ 2 * dp2 * mp ^ 2) / den
  let c12 : ℝ := (r_q * fp * (-jpMix) - r_q ^ 2 * d_q ^ 2 * dp2 * mp * jp) / den
  let c22 : ℝ := (r_q * fp * (-ap) - r_q ^ 2 * d_q ^ 2 * dp2 * jp ^ 2) / den
  let c33 : ℝ := r_q * fp / (d_q ^ 2 * dp2 * up)
  let c44 : ℝ := r_q * fp / (d_q ^ 2 * dp2 * vp)
  c00 * dt i * dt j +
    c01 * (dt i * dφ j + dφ i * dt j) +
    c02 * (dt i * dψ j + dψ i * dt j) +
    c11 * dφ i * dφ j +
    c12 * (dφ i * dψ j + dψ i * dφ j) +
    c22 * dψ i * dψ j +
    c33 * dξ i * dξ j +
    c44 * dη i * dη j

/-- Nested smooth `L⁴`-super-elliptical toroidal pocket domains `D₀ ⋐ B ⋐ D_δ ⊂ (-1, 1) × (-1/u, -1)`
centered at `(c₁, c₂)` with semi-axes `a₁, a₂ > 0` and level radii `0 < r₁ < r₂ < r₃`. -/
structure KomarPocketDomain where
  c₁ : ℝ
  c₂ : ℝ
  a₁ : ℝ
  a₂ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ

namespace KomarPocketDomain

def level (R : KomarPocketDomain) (x : E) : ℝ :=
  superEllipse4 R.c₁ R.c₂ R.a₁ R.a₂ x

/-- Inner trapped pocket `D₀ × 𝕋² × ℝ_t` (`level < r₁⁴`). -/
def pocketCore (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector | R.level x < R.r₁ ^ 4}

/-- Intermediate Komar integration cylinder `B × 𝕋² × ℝ_t` (`level < r₂⁴`, `∂B ⊂ collarCore`). -/
def pocketDomain (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector | R.level x < R.r₂ ^ 4}

/-- Four-dimensional `t = 0` spatial slice `B × 𝕋² ⊂ ℝ⁴` used for divergence-form Komar periods
and `L²` / `H¹` spatial tensor norms. -/
def discSpatial (R : KomarPocketDomain) : Set E4 :=
  {q : E4 | liftSpatial q ∈ R.pocketDomain}

/-- Outer pocket chart `D_δ × 𝕋² × ℝ_t` (`level < r₃⁴`). -/
def outerDomain (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector | R.level x < R.r₃ ^ 4}

/-- Closed-level outer cylinder (`level ≤ r₃⁴`) inside `toroidalSector`. -/
def outerClosure (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector | R.level x ≤ R.r₃ ^ 4}

/-- Open annular collar `W = (D_δ \ D̄₀) × 𝕋² × ℝ_t` (`r₁⁴ < level < r₃⁴`). -/
def collarDomain (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector | R.r₁ ^ 4 < R.level x ∧ R.level x < R.r₃ ^ 4}

/-- Closed interior sub-annulus covering `∂B` (`((2 r₁ + r₂)/3)⁴ ≤ level ≤ ((r₂ + 2 r₃)/3)⁴`). -/
def collarCore (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector |
    ((2 * R.r₁ + R.r₂) / 3) ^ 4 ≤ R.level x ∧
    R.level x ≤ ((R.r₂ + 2 * R.r₃) / 3) ^ 4}

/-- Connected open annular overlap (`((2 r₁ + r₂)/3)⁴ < level < r₂⁴`) inside `collarCore ∩ pocketDomain`. -/
def collarOverlap (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector |
    ((2 * R.r₁ + R.r₂) / 3) ^ 4 < R.level x ∧
    R.level x < R.r₂ ^ 4}

/-- Outer sub-collar (`((r₂ + 2 r₃)/3)⁴ < level < r₃⁴`) fixed pointwise by exact-collar isometries. -/
def outerSubcollar (R : KomarPocketDomain) : Set E :=
  {x ∈ toroidalSector |
    ((R.r₂ + 2 * R.r₃) / 3) ^ 4 < R.level x ∧
    R.level x < R.r₃ ^ 4}

end KomarPocketDomain

/-- Geometric validity of a toroidal pocket `R` on `pomeranskySenkovToroidal u v` (`0 < v < u < 1`):
`R.outerClosure` lies strictly inside `(-1, 1) × (-1/u, -1)` where `pomeranskySenkovToroidal u v`
is smooth, Lorentzian, bi-axisymmetric, exact pure-vacuum, and `dψ` is strictly stationary-timelike
(`g₀⁻¹(dψ, dψ) < 0`). -/
structure IsValidKomarPocket (u v : ℝ) (R : KomarPocketDomain) : Prop where
  params_valid : 0 < v ∧ v < u ∧ u < 1
  axes_pos : 0 < R.a₁ ∧ 0 < R.a₂
  radii_ord : 0 < R.r₁ ∧ R.r₁ < R.r₂ ∧ R.r₂ < R.r₃
  in_xi : |R.c₁| + R.a₁ * R.r₃ < 1
  in_eta_lo : -1 / u < R.c₂ - R.a₂ * R.r₃
  in_eta_hi : R.c₂ + R.a₂ * R.r₃ < -1
  open_neighborhood : ∃ U₀ : Set E, IsOpen U₀ ∧ R.outerClosure ⊆ U₀ ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x => pomeranskySenkovToroidal u v x i j) U₀) ∧
    (∀ x ∈ U₀, (pomeranskySenkovToroidal u v x).IsSymm) ∧
    (∀ x ∈ U₀, (pomeranskySenkovToroidal u v x).det < 0) ∧
    (∀ x ∈ U₀, ∀ w : E, w 0 = 0 → w ≠ 0 → 0 < form (pomeranskySenkovToroidal u v x) w w) ∧
    (∀ x ∈ U₀, ∀ i j,
      Coordinate.ricci
        (Coordinate.riemann D (Coordinate.christoffel D (pomeranskySenkovToroidal u v))) x i j = 0)
  dpsi_timelike : ∀ x ∈ R.outerClosure,
    form (pomeranskySenkovToroidal u v x)⁻¹ (dpsiCov x) (dpsiCov x) < 0

/-- Smooth 5D stationary Lorentzian pure-vacuum (`Ric(g) = 0`) metric on an open neighborhood `U`
of `R.outerClosure` (assuming neither real analyticity, curvature-growth bounds, nor axisymmetry). -/
structure StationaryPocketVacuum (R : KomarPocketDomain) (g : MetricField) (U : Set E) : Prop where
  domain : IsOpen U
  covers : R.outerClosure ⊆ U
  invariant : ∀ s, MapsTo (shift s) U U
  stationary : ∀ s, ∀ x ∈ U, g (shift s x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symmetric : ∀ x ∈ U, (g x).IsSymm
  determinant : ∀ x ∈ U, (g x).det < 0
  spatial : ∀ x ∈ U, ∀ w : E, w 0 = 0 → w ≠ 0 → 0 < form (g x) w w
  vacuum : ∀ x ∈ U, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0

/-- Smooth `T`-commuting diffeomorphism `Φ` of `R.outerDomain` onto itself fixing `R.outerSubcollar`
pointwise and pulling `g` back identically to `h` (`Φ* g = h`). -/
def IsPocketCollarIsometry (R : KomarPocketDomain) (g h : MetricField) (Φ : E → E) : Prop :=
  ∃ Ψ : E → E,
    (∀ i : I, ContDiffOn ℝ ∞ (fun x => Φ x i) R.outerDomain) ∧
    (∀ i : I, ContDiffOn ℝ ∞ (fun x => Ψ x i) R.outerDomain) ∧
    MapsTo Φ R.outerDomain R.outerDomain ∧
    MapsTo Ψ R.outerDomain R.outerDomain ∧
    (∀ x ∈ R.outerDomain, Ψ (Φ x) = x ∧ Φ (Ψ x) = x) ∧
    (∀ s : ℝ, ∀ x ∈ R.outerDomain, Φ (shift s x) = shift s (Φ x)) ∧
    (∀ x ∈ R.outerSubcollar, Φ x = x) ∧
    (∀ x ∈ R.outerDomain, ∀ w₁ w₂ : E,
      form (g (Φ x)) (fderiv ℝ Φ x w₁) (fderiv ℝ Φ x w₂) = form (h x) w₁ w₂)

/-- Contravariant Komar flux vector density `J^α(g, X, η) = -(1/2) √|det g| (dX^♭)^{α b} η_b`
along spatial direction `α ∈ {1, 2, 3, 4}`. -/
def komarFluxVectorDensity (g : MetricField) (X η : E → E) (α : Fin 4) (x : E) : ℝ :=
  let gi := (g x)⁻¹
  let Xflat : E → I → ℝ := fun y c => ∑ d : I, g y c d * X y d
  let F_low : I → I → ℝ := fun c d => D c (fun y => Xflat y d) x - D d (fun y => Xflat y c) x
  let F_up_α : I → ℝ := fun b =>
    ∑ c : I, ∑ d : I, gi α.succ c * gi b d * F_low c d
  (-(1 / 2 : ℝ)) * Real.sqrt |(g x).det| * ∑ b : I, F_up_α b * η x b

/-- Stationary Komar period `𝒥_η(X)` across `∂B × 𝕋²`, expressed cleanly in coordinate-invariant
4D spatial divergence form over `R.discSpatial = B × 𝕋² ⊂ ℝ⁴` for any smooth stationary extension
`X_ext` agreeing with the collar Killing generator on `R.collarCore`: by Gauss–Green, this equals
`-(1/2) ∫_{∂B × 𝕋²} √|det g| (dX^♭)^{i b} η_b N_i dℓ dφ dψ`, depends only on the collar germ of
`X_ext` near `∂B × 𝕋²`, and vanishes identically whenever `X_ext` extends as a Killing field of the
pure-vacuum metric `g` across `R.pocketDomain`. -/
def komarPeriod (R : KomarPocketDomain) (g : MetricField) (X_ext η : E → E) : ℝ :=
  ∫ q in R.discSpatial,
    ∑ α : Fin 4, D α.succ (komarFluxVectorDensity g X_ext η α) (liftSpatial q)

/-- Smooth stationary extension `X_ext` on `R.outerDomain` of the collar Killing generator `flowGen F`. -/
def IsSmoothGeneratorExtension (R : KomarPocketDomain) (F : ℝ → E → E) (X_ext : E → E) : Prop :=
  (∀ i : I, ContDiffOn ℝ ∞ (fun x => X_ext x i) R.outerDomain) ∧
  (∀ s : ℝ, ∀ x ∈ R.outerDomain, X_ext (shift s x) = X_ext x) ∧
  (∀ x ∈ R.collarCore, X_ext x = flowGen F x)

/-- Universal trapped-ray slope bounds `[σ_lo(u, v), σ_hi(u, v)]` (`√ν (1 + (1 - ν)/λ)` to
`(1 + ν)/(2 √ν)`) containing every complete trapped stationary null slope on `pomeranskySenkovToroidal u v`. -/
def trappedSlopeInterval (u v : ℝ) : Set ℝ :=
  let ν : ℝ := u * v
  let lam : ℝ := u + v
  Icc (Real.sqrt ν * (1 + (1 - ν) / lam)) ((1 + ν) / (2 * Real.sqrt ν))

/-- **Headline Theorem 1 (Unrestricted-`C^∞` Zero-Exceptional-Set Exact Outer-Collar Rigidity)**:
For **every** doubly-spinning Pomeransky–Sen'kov black ring `0 < v < u < 1` (with zero excluded
resonant parameter set and including all near-extremal Regime C rings) and **every** valid pocket
`R` (`IsValidKomarPocket u v R`), there exists `ε₀ > 0` such that every smooth (`C^∞`, unrestricted,
with no non-quasianalytic `p ≤ 3/2` curvature bound) stationary pure-vacuum metric `g` within
`C^{64}`-distance `ε₀` of `pomeranskySenkovToroidal u v` on `R.outerDomain` agreeing with
`pomeranskySenkovToroidal u v` on `R.collarDomain` is isometric to `pomeranskySenkovToroidal u v`
across `R.outerDomain` via a smooth stationary diffeomorphism `Φ` fixing `R.outerSubcollar`. -/
def Claim.unrestrictedExactCollarPocketRigidity : Prop :=
  ∀ (u v : ℝ) (R : KomarPocketDomain),
    IsValidKomarPocket u v R →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (g : MetricField) (U : Set E),
          StationaryPocketVacuum R g U →
          CloseMetricCk 64 R.outerDomain g (pomeranskySenkovToroidal u v) ε₀ →
          (∀ x ∈ R.collarDomain, g x = pomeranskySenkovToroidal u v x) →
            ∃ Φ : E → E,
              IsPocketCollarIsometry R g (pomeranskySenkovToroidal u v) Φ

/-- **Headline Theorem 2 (Unrestricted-`C^∞` Single-Circle & Full-Torus Komar-Period Rigidity)**:
Across the entire triangle `0 < v < u < 1` and every `R` with `IsValidKomarPocket u v R`, for every
coprime winding vector `(a, b) ∈ ℤ²` and sign `ε_sgn ∈ {1, -1}` satisfying
`∀ σ ∈ trappedSlopeInterval u v, 0 < ε_sgn * (a - b * σ)` (including `(1, 0)` with `ε_sgn = 1` for
`Φ` alone and `(0, 1)` with `ε_sgn = -1` for `Ψ` alone), there exist `ε_g > 0` and `ε_F > 0` such
that for every `C^{64}`-nearby smooth stationary pure-vacuum metric `g`, every `C^{64}`-nearby
`2π`-periodic `T`-commuting collar Killing circle `F` on `V_collar`
(`R.collarCore ⊆ V_collar ⊆ R.collarDomain`), and every smooth stationary extension `X_ext` of
`flowGen F`, the signed `dψ`-Komar period `ε_sgn * komarPeriod R g X_ext dpsiCov` is non-negative,
and `F` extends smoothly to a `2π`-periodic `T`-commuting Killing circle `F_ext` across
`R.pocketDomain` (agreeing with `F` on `R.collarOverlap`) **if and only if**
`ε_sgn * komarPeriod R g X_ext dpsiCov ≤ 0` (equivalently `komarPeriod R g X_ext dpsiCov = 0`). -/
def Claim.singleCircleKomarPeriodRigidity : Prop :=
  ∀ (u v : ℝ) (R : KomarPocketDomain) (a b : ℤ) (ε_sgn : ℝ),
    IsValidKomarPocket u v R →
    Nat.Coprime a.natAbs b.natAbs →
    (ε_sgn = 1 ∨ ε_sgn = -1) →
    (∀ σ ∈ trappedSlopeInterval u v, 0 < ε_sgn * ((a : ℝ) - (b : ℝ) * σ)) →
      ∃ ε_g ε_F : ℝ, 0 < ε_g ∧ 0 < ε_F ∧
        ∀ (g : MetricField) (U V_collar : Set E) (F : ℝ → E → E) (X_ext : E → E),
          StationaryPocketVacuum R g U →
          CloseMetricCk 64 R.outerDomain g (pomeranskySenkovToroidal u v) ε_g →
          IsOpen V_collar →
          R.collarCore ⊆ V_collar →
          V_collar ⊆ R.collarDomain →
          IsCircleKillingFlowOn g V_collar F →
          CloseFlowCk 64 V_collar F (biaxialCircleFlow a b) ε_F →
          IsSmoothGeneratorExtension R F X_ext →
            0 ≤ ε_sgn * komarPeriod R g X_ext dpsiCov ∧
            ((∃ (W_pocket : Set E) (F_ext : ℝ → E → E),
                IsOpen W_pocket ∧
                R.pocketDomain ⊆ W_pocket ∧
                W_pocket ⊆ R.outerDomain ∧
                IsCircleKillingFlowOn g W_pocket F_ext ∧
                ∀ θ : ℝ, ∀ x ∈ R.collarOverlap, F_ext θ x = F θ x) ↔
              ε_sgn * komarPeriod R g X_ext dpsiCov ≤ 0)

/-!
## Near-Extremal Regime C Rational Witness & Exceptional-Circle `182 Φ + 181 Ψ` Sharpness
-/

/-- Near-extremal Regime C rational Pomeransky–Sen'kov pocket `(u, v) = (9/10, 89999/100000)`
(`η_+ = -10/9`), centered at `(c₁, c₂) = (-866/1000, -107615/100000)` with semi-axes
`a₁ = 128/1000, a₂ = 3494/100000` and radii `r₁ = 985/1000 < r₂ = 992/1000 < r₃ = 1`. -/
def regimeCPocket : KomarPocketDomain where
  c₁ := -866 / 1000
  c₂ := -107615 / 100000
  a₁ := 128 / 1000
  a₂ := 3494 / 100000
  r₁ := 985 / 1000
  r₂ := 992 / 1000
  r₃ := 1

/-- Smooth non-constant `T`-orthogonal (`E = -g₀(T, γ') = 0`) null geodesic permanently trapped
inside `R.pocketCore` for all affine time `s ∈ ℝ`. -/
def IsTrappedZeroEnergyNullGeodesic (u v : ℝ) (R : KomarPocketDomain) (γ : ℝ → E) : Prop :=
  let g₀ := pomeranskySenkovToroidal u v
  (∀ i : I, ContDiff ℝ ∞ (fun s => γ s i)) ∧
  (∀ s : ℝ, γ s ∈ R.pocketCore) ∧
  (∃ i : Fin 4, deriv (fun s => γ s i.succ) 0 ≠ 0) ∧
  (∀ s : ℝ, form (g₀ (γ s)) (e 0) (fun i => deriv (fun τ => γ τ i) s) = 0) ∧
  (∀ s : ℝ, form (g₀ (γ s))
    (fun i => deriv (fun τ => γ τ i) s) (fun i => deriv (fun τ => γ τ i) s) = 0) ∧
  (∀ s : ℝ, ∀ a : I,
    deriv (deriv (fun τ => γ τ a)) s +
      ∑ i : I, ∑ j : I,
        Coordinate.christoffel D g₀ (γ s) a i j *
          deriv (fun τ => γ τ i) s * deriv (fun τ => γ τ j) s = 0)

/-- Genuine Regime C obstruction: no nonzero constant rotational Killing field `Z = c₁ Φ + c₂ Ψ`
spans a Lorentzian 2-plane with `T` everywhere on `R.pocketCore`. -/
def HasNoCommonTimelikeRotation (u v : ℝ) (R : KomarPocketDomain) : Prop :=
  let g₀ := pomeranskySenkovToroidal u v
  ∀ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) →
    ∃ x ∈ R.pocketCore,
      let Z := c₁ • phiGen x + c₂ • psiGen x
      0 ≤ form (g₀ x) (e 0) (e 0) * form (g₀ x) Z Z - (form (g₀ x) (e 0) Z) ^ 2

/-- Spatial Euclidean `L²` norm squared of a symmetric 2-tensor `h` over `S ⊆ ℝ⁴`. -/
def spatialL2NormSq (S : Set E4) (h : MetricField) : ℝ :=
  ∫ q in S, ∑ i : I, ∑ j : I, (h (liftSpatial q) i j) ^ 2

/-- Spatial Euclidean `H¹` norm squared (`‖h‖_{L²}² + ‖∇_{x_sp} h‖_{L²}²`) over `S ⊆ ℝ⁴`. -/
def spatialH1NormSq (S : Set E4) (h : MetricField) : ℝ :=
  ∫ q in S,
    (∑ i : I, ∑ j : I, (h (liftSpatial q) i j) ^ 2) +
    (∑ α : Fin 4, ∑ i : I, ∑ j : I,
      (D α.succ (fun y => h y i j) (liftSpatial q)) ^ 2)

/-- First variation `D Ric_{g₀}(h)_{ac} = d/ds|_{s = 0} Ric(g₀ + s h)_{ac}`. -/
def linRicci (g₀ h : MetricField) (x : E) (a c : I) : ℝ :=
  deriv (fun s : ℝ =>
    Coordinate.ricci
      (Coordinate.riemann D (Coordinate.christoffel D (fun y => g₀ y + s • h y))) x a c) 0

/-- Second variation `D² Ric_{g₀}(h, h)_{ac} = d²/ds²|_{s = 0} Ric(g₀ + s h)_{ac}`. -/
def quadRicci (g₀ h : MetricField) (x : E) (a c : I) : ℝ :=
  deriv (deriv (fun s : ℝ =>
    Coordinate.ricci
      (Coordinate.riemann D (Coordinate.christoffel D (fun y => g₀ y + s • h y))) x a c)) 0

/-- Formal Euclidean adjoint `(K₀^* h)_k` on stationary fields of `K₀ Y = ℒ_Y g₀`. -/
def killingAdjoint (g₀ h : MetricField) (x : E) (k : I) : ℝ :=
  (∑ i : I, ∑ j : I, h x i j * D k (fun y => g₀ y i j) x) -
    2 * ∑ α : Fin 4, D α.succ (fun y => ∑ j : I, g₀ y k j * h y α.succ j) x

/-- Coordinate Lie derivative `(ℒ_Z h)_{ij}` of a 2-tensor `h` along a vector field `Z`. -/
def lieTensor (Z : E → E) (h : MetricField) : MetricField := fun x i j =>
  (∑ k : I, Z x k * D k (fun y => h y i j) x) +
    (∑ k : I, h x k j * D i (fun y => Z y k) x) +
    (∑ k : I, h x i k * D j (fun y => Z y k) x)

/-- Zero circle-average condition `∫_0^{2π} ((F_θ)^* h)_x dθ = 0` under `F = biaxialCircleFlow a b`. -/
def HasZeroCircleAverage (a b : ℤ) (W : Set E) (h : MetricField) : Prop :=
  let F := biaxialCircleFlow a b
  ∀ x ∈ W, ∀ w₁ w₂ : E,
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      form (h (F θ x)) (fderiv ℝ (F θ) x w₁) (fderiv ℝ (F θ) x w₂)) = 0

/-- Quadratic Komar bulk form `ℬ_η(h) = -(1/4) ∫_{B × 𝕋²} √|det g₀| g₀^{ab} η_b Z^c D² Ric_{g₀}(h, h)_{ac}`
(note `d²/ds²|_{s=0} Ric(g₀ + s h) = 2 · (quadratic Ricci remainder)`). -/
def komarQuadraticForm (R : KomarPocketDomain) (g₀ : MetricField) (Z η : E → E)
    (h : MetricField) : ℝ :=
  -(1 / 4 : ℝ) * ∫ q in R.discSpatial,
    let x := liftSpatial q
    let gi := (g₀ x)⁻¹
    Real.sqrt |(g₀ x).det| *
      ∑ a : I, ∑ b : I, ∑ c : I,
        gi a b * η x b * Z x c * quadRicci g₀ h x a c

/-- **Headline Theorem 3 (Regime C Arithmetic Coverage `|b| ≤ 179` & Exceptional-Circle
`Z_bad = 182 Φ + 181 Ψ` Non-Coercivity Sharpness)**:
On the near-extremal Regime C rational pocket `regimeCPocket` (`u = 9/10, v = 89999/100000`):
1. `regimeCPocket` is valid (`IsValidKomarPocket`), admits **no** common timelike rotational
   combination (`HasNoCommonTimelikeRotation`), and permanently traps a zero-energy null geodesic;
2. Every coprime winding vector `(a, b) ∈ ℤ²` with `|b| ≤ 179` admits a sign `ε_sgn ∈ {1, -1}`
   for which the single-circle Komar-period rigidity criterion holds on `regimeCPocket`;
3. For the exceptional circle `Z_bad = 182 Φ + 181 Ψ` (`182/181` inside the trapped stationary null
   slope interval), there exists `c₀ > 0` such that for every `δ > 0`, there is a smooth stationary
   symmetric tensor `h` compactly supported in `regimeCPocket.pocketCore` with zero `Z_bad`-circle
   average, unit spatial `H¹` norm, spatial `L²` norm `< δ`, linearized Ricci and `K₀^*`-gauge `L²`
   residuals `< δ`, uniformly positive `Z_bad`-asymmetry `c₀ ≤ ‖ℒ_{Z_bad} h‖_{L²}²`, and **all three**
   quadratic Komar bulk forms `|ℬ_{dt}(h)|, |ℬ_{dφ}(h)|, |ℬ_{dψ}(h)| < δ`. -/
def Claim.regimeCExceptionalCircleSharpness : Prop :=
  let u₀ : ℝ := 9 / 10
  let v₀ : ℝ := 89999 / 100000
  let g₀ : MetricField := pomeranskySenkovToroidal u₀ v₀
  let Z_bad : E → E := fun x => (182 : ℝ) • phiGen x + (181 : ℝ) • psiGen x
  IsValidKomarPocket u₀ v₀ regimeCPocket ∧
  HasNoCommonTimelikeRotation u₀ v₀ regimeCPocket ∧
  (∃ γ : ℝ → E, IsTrappedZeroEnergyNullGeodesic u₀ v₀ regimeCPocket γ) ∧
  (∀ a b : ℤ, Nat.Coprime a.natAbs b.natAbs → b.natAbs ≤ 179 →
    ∃ ε_sgn : ℝ, (ε_sgn = 1 ∨ ε_sgn = -1) ∧
      ∃ ε_g ε_F : ℝ, 0 < ε_g ∧ 0 < ε_F ∧
        ∀ (g : MetricField) (U V_collar : Set E) (F : ℝ → E → E) (X_ext : E → E),
          StationaryPocketVacuum regimeCPocket g U →
          CloseMetricCk 64 regimeCPocket.outerDomain g g₀ ε_g →
          IsOpen V_collar →
          regimeCPocket.collarCore ⊆ V_collar →
          V_collar ⊆ regimeCPocket.collarDomain →
          IsCircleKillingFlowOn g V_collar F →
          CloseFlowCk 64 V_collar F (biaxialCircleFlow a b) ε_F →
          IsSmoothGeneratorExtension regimeCPocket F X_ext →
            0 ≤ ε_sgn * komarPeriod regimeCPocket g X_ext dpsiCov ∧
            ((∃ (W_pocket : Set E) (F_ext : ℝ → E → E),
                IsOpen W_pocket ∧
                regimeCPocket.pocketDomain ⊆ W_pocket ∧
                W_pocket ⊆ regimeCPocket.outerDomain ∧
                IsCircleKillingFlowOn g W_pocket F_ext ∧
                ∀ θ : ℝ, ∀ x ∈ regimeCPocket.collarOverlap, F_ext θ x = F θ x) ↔
              ε_sgn * komarPeriod regimeCPocket g X_ext dpsiCov ≤ 0)) ∧
  (∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ h : MetricField,
        (∀ i j : I, ContDiff ℝ ∞ (fun x => h x i j)) ∧
        (∀ s : ℝ, ∀ x : E, h (shift s x) = h x) ∧
        (∀ x : E, (h x).IsSymm) ∧
        (∀ x ∉ regimeCPocket.pocketCore, h x = 0) ∧
        HasZeroCircleAverage 182 181 regimeCPocket.outerDomain h ∧
        spatialH1NormSq regimeCPocket.discSpatial h = 1 ∧
        spatialL2NormSq regimeCPocket.discSpatial h < δ ∧
        (∫ q in regimeCPocket.discSpatial,
          ∑ a : I, ∑ c : I, (linRicci g₀ h (liftSpatial q) a c) ^ 2) < δ ∧
        (∫ q in regimeCPocket.discSpatial,
          ∑ k : I, (killingAdjoint g₀ h (liftSpatial q) k) ^ 2) < δ ∧
        c₀ ≤ spatialL2NormSq regimeCPocket.discSpatial (lieTensor Z_bad h) ∧
        |komarQuadraticForm regimeCPocket g₀ Z_bad dtCov h| < δ ∧
        |komarQuadraticForm regimeCPocket g₀ Z_bad dphiCov h| < δ ∧
        |komarQuadraticForm regimeCPocket g₀ Z_bad dpsiCov h| < δ)

end TruthMines.Results.TrappedPocketKomarRigidity
