module

public import TruthMines.Results.BlackHoleUniqueness.Statement.Geometry
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# Extremal Kerr and multipole-deformed polar-chart vocabulary

Verbatim definitions extracted from `LegendrePoly`, `WeylErnstPotentials`, `WeylErnstVacuum`,
`PolarCharts4`, `DistortedExtremalKerrPolarCharts`, `BoyerLindquistCurvature`,
`HorizonCurvatureAndReflection`, `UnmarkedNonIsometry`, and `HorizonJetAgreement`.
-/

@[expose] public noncomputable section

open Filter Finset Function intervalIntegral Matrix MeasureTheory Polynomial Set Topology
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

-- From TruthMines.BlackHoleUniqueness.LegendrePoly
/-- Standard Legendre polynomial `P_n(X) ∈ ℝ[X]` defined by Bonnet's three-term recurrence:
`P₀ = 1`, `P₁ = X`, `(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n`. -/
def legendrePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | n + 2 =>
      C ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) * X * legendrePoly (n + 1) -
      C (((n : ℝ) + 1) / ((n : ℝ) + 2)) * legendrePoly n


/-- Real function evaluation `P_n(y)` of the `n`-th Legendre polynomial. -/
def legendreP (n : ℕ) (y : ℝ) : ℝ :=
  (legendrePoly n).eval y


-- From TruthMines.BlackHoleUniqueness.WeylErnstPotentials
/-- Smooth entire slope function `expSlope z = (e^z - 1) / z` (equal to `1` at `z = 0`). -/
def expSlope (z : ℝ) : ℝ :=
  dslope Real.exp 0 z


/-- Ernst auxiliary potential `Φ(r, y) = ∑_{n=2}^N q_n r^n P_{n-1}(y)`. -/
def weylPotentialPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * legendreP (n - 1) y


/-- Ernst dipole-free shift potential `Σ(r, y) = ∑_{n=2}^N q_n r^n (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylPotentialSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ n * (y * legendreP (n - 1) y - legendreP (n - 2) y)


/-- Reduced polynomial `U / r² = ∑_{n=2}^N q_n r^{n-2} P_n(y)`. -/
def weylReducedU (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP n y


/-- Reduced polynomial `Φ / r² = ∑_{n=2}^N q_n r^{n-2} P_{n-1}(y)`. -/
def weylReducedPhi (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * legendreP (n - 1) y


/-- Reduced polynomial `Σ / r² = ∑_{n=2}^N q_n r^{n-2} (y P_{n-1}(y) - P_{n-2}(y))`. -/
def weylReducedSigma (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * (y * legendreP (n - 1) y - legendreP (n - 2) y)


/-- Reduced polynomial `V / r⁴`. -/
def weylReducedV (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 N, ∑ k ∈ Finset.Icc 2 N,
    ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k - 4) *
      (legendreP n y * legendreP k y - legendreP (n - 1) y * legendreP (k - 1) y)


/-- Strictly positive Weyl–Ernst horizon denominator
`B̂(r, y) = (1/4) a₀² ((1 + y) e^{2Φ} - (1 - y) e^{-2Φ})² + (a₀ + r + 2 a₀ Σ)²`. -/
def distortedExtremalKerrB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  let Phi := weylPotentialPhi N q r y
  let Sig := weylPotentialSigma N q r y
  (1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) * Real.exp (2 * Phi) - (1 - y) * Real.exp (-2 * Phi)) ^ 2 +
    (a₀ + r + 2 * a₀ * Sig) ^ 2


-- From TruthMines.BlackHoleUniqueness.WeylErnstVacuum
/-- Maximal open two-sided horizon domain `Ω_DEK = {x = (v, r, y, φ) ∈ ℝ⁴ | |y| < 1 ∧ B̂(r, y) > 0}`
on which `distortedExtremalKerrMetric4 a₀ N q` is smooth, Lorentzian, and vacuum. -/
def distortedExtremalKerrDomain4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : Set Vec4 :=
  {x : Vec4 | |x 2| < 1 ∧ 0 < distortedExtremalKerrB a₀ N q (x 1) (x 2)}


/-- Division-free auxiliary slope blocks of `distortedExtremalKerrMetric4`. -/
def dekSh (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  weylReducedPhi N q r y *
    (expSlope (r ^ 2 * weylReducedPhi N q r y) + expSlope (-(r ^ 2 * weylReducedPhi N q r y)))


def dekCh (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  Real.exp (r ^ 2 * weylReducedPhi N q r y) + Real.exp (-(r ^ 2 * weylReducedPhi N q r y))


def dekUp (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  2 * weylReducedU N q r y * expSlope (2 * (r ^ 2 * weylReducedU N q r y))


def dekVp (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  2 * weylReducedV N q r y * expSlope (2 * (r ^ 4 * weylReducedV N q r y))


def dekDA3 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * (dekSh N q r y) ^ 2 *
      (4 + r ^ 4 * (dekSh N q r y) ^ 2) +
    4 * a₀ * weylReducedSigma N q r y * (1 + a₀ * r * weylReducedSigma N q r y)


def dekDB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (1 / 4 : ℝ) * a₀ ^ 2 *
      (y * r ^ 2 * (dekSh N q r y) ^ 2 + dekSh N q r y * dekCh N q r y) *
      (4 * y + y * r ^ 4 * (dekSh N q r y) ^ 2 + r ^ 2 * dekSh N q r y * dekCh N q r y) +
    4 * a₀ * weylReducedSigma N q r y * (a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)


def dekDCt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * (dekSh N q r y) ^ 2 +
      r * (r ^ 2 * (dekSh N q r y) ^ 2 + y * dekSh N q r y * dekCh N q r y) +
      2 * a₀ * weylReducedSigma N q r y *
        ((2 + r ^ 4 * (dekSh N q r y) ^ 2) + y * (r ^ 2 * dekSh N q r y * dekCh N q r y)))


def dekDDt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
      r ^ 2 * (dekSh N q r y) ^ 2 * (4 + r ^ 4 * (dekSh N q r y) ^ 2) +
      4 * y * (1 + y ^ 2) * (2 + r ^ 4 * (dekSh N q r y) ^ 2) *
        dekSh N q r y * dekCh N q r y) +
    (1 - y ^ 2) * 4 * a₀ * weylReducedSigma N q r y *
      (2 * a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)


def dekEUs (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  1 + r ^ 2 * dekUp N q r y


def dekEVs (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  1 + r ^ 4 * dekVp N q r y


def dekBs (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) + r ^ 2 * dekDB a₀ N q r y


def dekDen (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  dekEUs N q r y * dekBs a₀ N q r y


def dekCombCt (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  dekEUs N q r y * dekDCt a₀ N q r y + dekUp N q r y * (a₀ * (a₀ * (1 - y ^ 2) + r))


def dekF00 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  -a₀ ^ 2 * r ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) +
      (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) + a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 4


def dekF01 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  a₀ ^ 2 * (y ^ 2 + 1) * (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) -
    a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 2 +
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * dekCombCt a₀ N q r y


def dekF03 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  -a₀ * r * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) +
      4 * a₀ * r ^ 2 + r ^ 3) + a₀ * dekDDt a₀ N q r y * r ^ 4 +
    4 * a₀ ^ 2 * r ^ 3 * dekCombCt a₀ N q r y


def dekF11 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  a₀ ^ 2 * dekDDt a₀ N q r y -
    dekDA3 a₀ N q r y * r * (2 * a₀ + r) ^ 2 * (dekEUs N q r y) ^ 2 +
    (2 * (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) * dekDB a₀ N q r y +
      r ^ 2 * (dekDB a₀ N q r y) ^ 2) * dekEVs N q r y +
    (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) ^ 2 * r ^ 2 * dekVp N q r y -
    4 * a₀ * (2 * a₀ + r) * dekCombCt a₀ N q r y -
    dekUp N q r y * (2 + r ^ 2 * dekUp N q r y) *
      (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2) * (2 * a₀ + r) ^ 2


def dekF13 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  a₀ * (y ^ 2 - 1) * (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) -
    a₀ * dekDDt a₀ N q r y * r ^ 2 -
    2 * a₀ * r ^ 2 * (2 * a₀ + r) * (dekEUs N q r y) ^ 2 * dekDA3 a₀ N q r y -
    2 * a₀ * dekUp N q r y * (2 + r ^ 2 * dekUp N q r y) * r * (2 * a₀ + r) *
      (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2) +
    2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * dekCombCt a₀ N q r y


def dekF33 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
      4 * a₀ * r ^ 3 + r ^ 4) + dekDDt a₀ N q r y * r ^ 4 -
    4 * a₀ ^ 2 * r ^ 3 * (dekEUs N q r y) ^ 2 * dekDA3 a₀ N q r y -
    4 * a₀ ^ 2 * r ^ 2 * dekUp N q r y * (2 + r ^ 2 * dekUp N q r y) *
      (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2) +
    8 * a₀ * r ^ 3 * dekCombCt a₀ N q r y


/-- Exact closed-form, division-free two-sided `C^∞` 4D distorted extremal Kerr metric in
horizon-adapted coordinates `x = (v, r, y, φ)` (`r = 0` is the degenerate Killing horizon,
`r > 0` exterior, `r < 0` interior, `y = cos θ`, `φ` `2π`-periodic axis-regular angle):
written without `1/r` or ergosurface `1/Â` divisions via `expSlope`. -/
def distortedExtremalKerrMetric4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let den := dekDen a₀ N q r y
  !![dekF00 a₀ N q r y / den, dekF01 a₀ N q r y / den, 0,
       dekF03 a₀ N q r y / den;
     dekF01 a₀ N q r y / den, dekF11 a₀ N q r y / den, 0,
       dekF13 a₀ N q r y / den;
     0,                       0,
       dekBs a₀ N q r y * dekEVs N q r y / (dekEUs N q r y * (1 - y ^ 2)), 0;
     dekF03 a₀ N q r y / den, dekF13 a₀ N q r y / den, 0,
       dekF33 a₀ N q r y / den]


/-- Exact extremal Kerr spacetime (`q = 0`) in horizon-adapted two-sided coordinates `(v, r, y, φ)`. -/
def extremalKerrMetric4 (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0)


-- From TruthMines.BlackHoleUniqueness.PolarCharts4
/-- Smooth 2D Hadamard quotient `(f(r, y) - f(r, y₀)) / (y - y₀)` with respect to the second
variable `y`, defined globally on `ℝ²` by `∫₀¹ ∂_y f(r, y₀ + t (y - y₀)) dt`. -/
def hadamardQuotY (f : ℝ → ℝ → ℝ) (y₀ r y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv (f r) (y₀ + t * (y - y₀))


/-- Double-pole smooth Hadamard quotient `f(r, y) / (1 - y²)` for `f` vanishing at `y = ±1`. -/
def hadamardQuotY2 (f : ℝ → ℝ → ℝ) (r y : ℝ) : ℝ :=
  -hadamardQuotY (hadamardQuotY f 1) (-1) r y


/-- Sign `ε = ±1` associated to North (`true ↦ +1`, pole `y = +1` at `(X, Y) = (0, 0)`) and South
(`false ↦ -1`, pole `y = -1` at `(X, Y) = (0, 0)`) stereographic charts on `S²`. -/
def poleSign (isNorth : Bool) : ℝ :=
  if isNorth then 1 else -1


/-- Stereographic cosine-colatitude `y_±(X, Y) = ±(1 - (X² + Y²)) / (1 + X² + Y²)`. -/
def stereoY (isNorth : Bool) (X Y : ℝ) : ℝ :=
  poleSign isNorth * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))


/-- 4D stereographic transition diffeomorphism
`Θ(v, r, X, Y) = (v, r, X / (X² + Y²), Y / (X² + Y²))` between North and South charts on
`{z ∈ ℝ⁴ | (z 2)² + (z 3)² ≠ 0}`. -/
def stereoTransition4 (z : Vec4) : Vec4 :=
  let ρ2 := (z 2) ^ 2 + (z 3) ^ 2
  mkVec4 (z 0) (z 1) (z 2 / ρ2) (z 3 / ρ2)


/-- Local angular stereographic-to-cylindrical coordinate map
`(v, r, X, Y) ↦ (v, r, y_±(X, Y), arctan(Y / X))` on `{X ≠ 0}` (inverting `cylToStereo4` directly
on `{X > 0}` with `φ ∈ (-π/2, π/2)`, and up to the `π`-shift `+ π e₃` on `{X < 0}`, hence giving
exact local pullbacks for `φ`-translation-invariant axisymmetric metrics across `{X ≠ 0}`). -/
def stereoToCylX4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (Real.arctan (z 3 / z 2))


/-- Complementary local angular stereographic-to-cylindrical coordinate map
`(v, r, X, Y) ↦ (v, r, y_±(X, Y), -arctan(X / Y))` on `{Y ≠ 0}` (inverting `cylToStereo4` up to
the constant angle shifts `+ (π/2) e₃` on `{Y > 0}` and `- (π/2) e₃` on `{Y < 0}`, hence giving
exact local pullbacks for `φ`-translation-invariant axisymmetric metrics across `{Y ≠ 0}`). -/
def stereoToCylY4 (isNorth : Bool) (z : Vec4) : Vec4 :=
  mkVec4 (z 0) (z 1) (stereoY isNorth (z 2) (z 3)) (-Real.arctan (z 2 / z 3))


-- From TruthMines.BlackHoleUniqueness.DistortedExtremalKerrPolarCharts
/-- Smooth North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic polar metrics
extending `distortedExtremalKerrMetric4 a₀ N q` across both poles `(X, Y) = (0, 0)` (`y = ±1`). -/
def distortedExtremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Sym2Field4 := fun z =>
  let r := z 1
  let X := z 2
  let Y := z 3
  let ρ2 := X ^ 2 + Y ^ 2
  let p := 1 + ρ2
  let ε := poleSign isNorth
  let y := stereoY isNorth X Y
  let den := dekDen a₀ N q r y
  let f00 := dekF00 a₀ N q r y / den
  let f01 := dekF01 a₀ N q r y / den
  let f11 := dekF11 a₀ N q r y / den
  let h03 := hadamardQuotY2 (dekF03 a₀ N q) r y / den
  let h13 := hadamardQuotY2 (dekF13 a₀ N q) r y / den
  let h33 := hadamardQuotY2 (dekF33 a₀ N q) r y / den
  let coneDelta := fun r y =>
    (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y
  let Q :=
    if isNorth then ((1 + y) * hadamardQuotY2 coneDelta r y) / den
    else ((1 - y) * hadamardQuotY2 coneDelta r y) / den
  let g02 := (-4 * ε * X * (0 : ℝ) - 4 * Y * h03) / p ^ 2
  let g03 := (-4 * ε * Y * (0 : ℝ) + 4 * X * h03) / p ^ 2
  let g12 := -4 * Y * h13 / p ^ 2
  let g13 := 4 * X * h13 / p ^ 2
  let g22 := (4 / p ^ 2) * (h33 + (2 * X ^ 2 / p) * Q) +
    (32 * ε * X * Y / p ^ 4) * (0 : ℝ)
  let g23 := (8 * X * Y / p ^ 3) * Q -
    (16 * ε * (X ^ 2 - Y ^ 2) / p ^ 4) * (0 : ℝ)
  let g33 := (4 / p ^ 2) * (h33 + (2 * Y ^ 2 / p) * Q) -
    (32 * ε * X * Y / p ^ 4) * (0 : ℝ)
  !![f00, f01, g02, g03;
     f01, f11, g12, g13;
     g02, g12, g22, g23;
     g03, g13, g23, g33]

-- From TruthMines.BlackHoleUniqueness.BoyerLindquistCurvature
/-- Textbook ingoing Eddington–Finkelstein extremal Kerr metric (`M = a = a₀`) in standard
coordinates `z = (v_EF, R, y, φ_EF)` (`R = r_BL`, `y = cos θ`, `Σ = R² + a₀² y²`,
`Δ = (R - a₀)²`):
`ds² = -(1 - 2 a₀ R / Σ) dv_EF² + 2 dv_EF dR - (4 a₀² R (1 - y²) / Σ) dv_EF dφ_EF`
`      - 2 a₀ (1 - y²) dR dφ_EF + (Σ / (1 - y²)) dy²`
`      + ((1 - y²) ((R² + a₀²)² - Δ a₀² (1 - y²)) / Σ) dφ_EF²`. -/
def standardIngoingEFExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g13 := -a₀ * (1 - y ^ 2)
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 1,   0,   g03;
     1,   0,   0,   g13;
     0,   0,   g22, 0;
     g03, g13, 0,   g33]


/-- Global affine `C^∞` diffeomorphism `(v, r, y, φ) ↦ (2 a₀² v, a₀ + r, y, φ + a₀ v)` mapping
horizon-adapted two-sided coordinates (`{r = 0}` horizon, corotating generator `∂_v`) onto standard
ingoing Eddington–Finkelstein extremal Kerr coordinates (`{R = a₀}` horizon). -/
def efExtremalKerrCoordMap4 (a₀ : ℝ) (x : Vec4) : Vec4 :=
  mkVec4 (2 * a₀ ^ 2 * x 0) (a₀ + x 1) (x 2) (x 3 + a₀ * x 0)


/-- Exterior Boyer–Lindquist domain `Ω_BL = {z = (t, R, y, φ_BL) ∈ ℝ⁴ | a₀ < R ∧ |y| < 1}`. -/
def blExtremalKerrDomain4 (a₀ : ℝ) : Set Vec4 :=
  {z : Vec4 | a₀ < z 1 ∧ |z 2| < 1}


/-- Textbook Boyer–Lindquist extremal Kerr metric (`M = a = a₀`) in coordinates
`z = (t, R, y, φ_BL)` on `blExtremalKerrDomain4 a₀`. -/
def boyerLindquistExtremalKerrMetric4 (a₀ : ℝ) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let R := z 1
  let y := z 2
  let Sig := R ^ 2 + a₀ ^ 2 * y ^ 2
  let Del := (R - a₀) ^ 2
  let g00 := -(1 - 2 * a₀ * R / Sig)
  let g03 := -2 * a₀ ^ 2 * R * (1 - y ^ 2) / Sig
  let g11 := Sig / Del
  let g22 := Sig / (1 - y ^ 2)
  let g33 := (1 - y ^ 2) * ((R ^ 2 + a₀ ^ 2) ^ 2 - Del * a₀ ^ 2 * (1 - y ^ 2)) / Sig
  !![g00, 0,   0,   g03;
     0,   g11, 0,   0;
     0,   0,   g22, 0;
     g03, 0,   0,   g33]


/-- Exterior tortoise coordinate diffeomorphism `(t, R, y, φ_BL) ↦ (v_EF, R, y, φ_EF)` on `R > a₀`:
`v_EF = t + R + 2 a₀ log(R - a₀) - 2 a₀² / (R - a₀)`, `φ_EF = φ_BL - a₀ / (R - a₀)`. -/
def blToIngoingEF4 (a₀ : ℝ) (z : Vec4) : Vec4 :=
  mkVec4
    (z 0 + z 1 + 2 * a₀ * Real.log (z 1 - a₀) - 2 * a₀ ^ 2 / (z 1 - a₀))
    (z 1)
    (z 2)
    (z 3 - a₀ / (z 1 - a₀))


-- From TruthMines.BlackHoleUniqueness.HorizonCurvatureAndReflection
/-- Parity-reflected multipole sequence `q_neg n = (-1)^n q_n`. -/
def parityFlipMultipoles (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * q n


/-- Equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)` on `ℝ⁴`. -/
def equatorialReflect4 (x : Vec4) : Vec4 :=
  mkVec4 (x 0) (x 1) (-x 2) (x 3)


-- From TruthMines.BlackHoleUniqueness.UnmarkedNonIsometry
/-- Maximal open two-sided stereographic polar domain
`Ω_polar(b) = {z = (v, r, X, Y) ∈ ℝ⁴ | dekBs a₀ N q r (y_b(X, Y)) > 0}` on which
`distortedExtremalKerrPolarMetric4 b a₀ N q` is smooth and contains the entire polar horizon
`{z ∈ ℝ⁴ | z 1 = 0}` (including the pole `(v, 0, 0, 0)`). -/
def distortedExtremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Set Vec4 :=
  {z : Vec4 | 0 < dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))}


-- From TruthMines.BlackHoleUniqueness.HorizonJetAgreement
/-- Exact undistorted extremal Kerr metric (`q = 0`) on the North (`isNorth = true`) and South
(`isNorth = false`) stereographic `S²` polar charts `(v, r, X, Y)`. -/
def extremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrPolarMetric4 isNorth a₀ 2 (fun _ => 0)


/-- Maximal open two-sided stereographic polar domain for undistorted extremal Kerr (`q = 0`). -/
def extremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) : Set Vec4 :=
  distortedExtremalKerrPolarDomain4 isNorth a₀ 2 (fun _ => 0)


end TruthMines.BlackHoleUniqueness
