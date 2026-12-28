module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Statement
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Statement.Bessel

/-!
# Exact Rational 73-Region Witness and Certificate Specification (`ThreeDimPPWBartaCoverHolds`)

Extracted verbatim from `SphericalBesselQuotient3D.lean` (`abNum3`, `abDen3`, `abLimitGamma3`),
`PiecewiseBarta3D.lean` (`ppwDelta3`), and `CertificateData3D.lean`
(`ThreeDimPPWBartaCoverHolds` and its exact dyadic rational data).
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-- Numerator `(j_{3/2,1} / 2) S₁((j_{3/2,1} / 2)² t)` of the 3D interior profile. -/
def abNum3 (t : ℝ) : ℝ :=
  (firstZeroBesselJ3Over2 / 2) *
    besselHalfReducedSeries 1 ((firstZeroBesselJ3Over2 / 2) ^ 2 * t)

/-- Denominator `S₀((π / 2)² t)` of the 3D interior profile (`= 2 sin(π √t) / (π √t)` on `t > 0`). -/
def abDen3 (t : ℝ) : ℝ :=
  besselHalfReducedSeries 0 ((Real.pi / 2) ^ 2 * t)

/-- Boundary limit `-sin(j_{3/2, 1}) > 0` of `abNum3 t / abDen3 t` as `t → 1⁻`. -/
def abLimitGamma3 : ℝ :=
  -Real.sin firstZeroBesselJ3Over2

/-- 3D Bessel gap `Δ₃ = j_{3/2, 1}² - π²`. -/
def ppwDelta3 : ℝ :=
  firstZeroBesselJ3Over2 ^ 2 - Real.pi ^ 2

end

/-! ## 1. Dyadic Rational Coefficient Lookup and 1D / 3D Monomial Bases -/

/-- Common dyadic denominator `2 ^ 20 = 1048576` of `certificate_data.json`. -/
def certDenom3D : ℝ := 1048576

/-- Rational coefficient `cs[idx] / denom` (defaulting to `0` out of bounds). -/
noncomputable def certCoeff3D (cs : Array ℤ) (denom : ℝ) (idx : ℕ) : ℝ :=
  ((cs.getD idx 0 : ℤ) : ℝ) / denom

/-- Univariate polynomial evaluation `∑_{0 ≤ k < cs.size} (cs[k] / denom) * t ^ k`. -/
noncomputable def poly1DP3 (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size, certCoeff3D cs denom k * t ^ k

/-- First derivative of `poly1DP3`. -/
noncomputable def poly1DD1_3 (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size,
    if k = 0 then 0 else (k : ℝ) * certCoeff3D cs denom k * t ^ (k - 1)

/-- Second derivative of `poly1DP3`. -/
noncomputable def poly1DD2_3 (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size,
    if k ≤ 1 then 0 else (k : ℝ) * ((k - 1 : ℕ) : ℝ) * certCoeff3D cs denom k * t ^ (k - 2)

/-- The 20 degree-`≤ 3` 3D monomials `(a, b, c)` ordered identically to `enum_mons_3d(3)` in
`verify.cpp` and `verify_dyadic.py`. -/
def mons3D : Array (ℕ × ℕ × ℕ) :=
  #[(0, 0, 0),
    (1, 0, 0), (0, 1, 0), (0, 0, 1),
    (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2),
    (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2),
    (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]

/-- Degree-`≤ 3` trivariate polynomial `∑_{0 ≤ m < 20} (cs[off + m] / denom) e₁^{a_m} e₂^{b_m} e₃^{c_m}`. -/
noncomputable def poly3DP (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    certCoeff3D cs denom (off + m) * e.1 ^ ex.1 * e.2.1 ^ ex.2.1 * e.2.2 ^ ex.2.2

/-- First partial derivative `∂_{e₁}` of `poly3DP`. -/
noncomputable def poly3DD1 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.1 = 0 then 0
    else (ex.1 : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ (ex.1 - 1) * e.2.1 ^ ex.2.1 * e.2.2 ^ ex.2.2

/-- First partial derivative `∂_{e₂}` of `poly3DP`. -/
noncomputable def poly3DD2 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.2.1 = 0 then 0
    else (ex.2.1 : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ ex.1 * e.2.1 ^ (ex.2.1 - 1) * e.2.2 ^ ex.2.2

/-- First partial derivative `∂_{e₃}` of `poly3DP`. -/
noncomputable def poly3DD3 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.2.2 = 0 then 0
    else (ex.2.2 : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ ex.1 * e.2.1 ^ ex.2.1 * e.2.2 ^ (ex.2.2 - 1)

/-- Second partial derivative `∂²_{e₁ e₁}` of `poly3DP`. -/
noncomputable def poly3DD11 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.1 ≤ 1 then 0
    else (ex.1 : ℝ) * ((ex.1 - 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ (ex.1 - 2) * e.2.1 ^ ex.2.1 * e.2.2 ^ ex.2.2

/-- Second partial derivative `∂²_{e₂ e₂}` of `poly3DP`. -/
noncomputable def poly3DD22 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.2.1 ≤ 1 then 0
    else (ex.2.1 : ℝ) * ((ex.2.1 - 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ ex.1 * e.2.1 ^ (ex.2.1 - 2) * e.2.2 ^ ex.2.2

/-- Second partial derivative `∂²_{e₃ e₃}` of `poly3DP`. -/
noncomputable def poly3DD33 (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  ∑ m ∈ Finset.range 20,
    let ex := mons3D.getD m (0, 0, 0)
    if ex.2.2 ≤ 1 then 0
    else (ex.2.2 : ℝ) * ((ex.2.2 - 1 : ℕ) : ℝ) * certCoeff3D cs denom (off + m) *
      e.1 ^ ex.1 * e.2.1 ^ ex.2.1 * e.2.2 ^ (ex.2.2 - 2)

/-- Axis-indexed first partial derivative `∂_{e_k}` of `poly3DP`. -/
noncomputable def poly3DDk (k : Fin 3) (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  match k.val with
  | 0 => poly3DD1 off cs denom e
  | 1 => poly3DD2 off cs denom e
  | _ => poly3DD3 off cs denom e

/-- Axis-indexed second partial derivative `∂²_{e_k e_k}` of `poly3DP`. -/
noncomputable def poly3DDkk (k : Fin 3) (off : ℕ) (cs : Array ℤ) (denom : ℝ) (e : Space3) : ℝ :=
  match k.val with
  | 0 => poly3DD11 off cs denom e
  | 1 => poly3DD22 off cs denom e
  | _ => poly3DD33 off cs denom e

/-- Standard 2-simplex membership `Δ₂ = {(u₁, u₂, u₃) : u_k ≥ 0, u₁ + u₂ + u₃ = 1}`. -/
def IsSimplex3 (u : Space3) : Prop :=
  0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ u.1 + u.2.1 + u.2.2 = 1

/-! ## 2. Exact 3D Spherical-Bessel Radial Functions on `t ∈ [0, 1)` -/

/-- Normalized 3D radial profile `p(t) = abNum3 t / (abLimitGamma3 * abDen3 t)` (`p(1⁻) = 1`). -/
noncomputable def besselP3 (t : ℝ) : ℝ :=
  abNum3 t / (abLimitGamma3 * abDen3 t)

/-- First derivative `p'(t)` on `t < 1`. -/
noncomputable def besselPD1_3 (t : ℝ) : ℝ :=
  (deriv abNum3 t * abDen3 t - abNum3 t * deriv abDen3 t) /
    (abLimitGamma3 * (abDen3 t) ^ 2)

/-- Second derivative `p''(t)` on `t < 1`. -/
noncomputable def besselPD2_3 (t : ℝ) : ℝ :=
  ((deriv (deriv abNum3) t * abDen3 t - abNum3 t * deriv (deriv abDen3) t) * abDen3 t -
    2 * (deriv abNum3 t * abDen3 t - abNum3 t * deriv abDen3 t) * deriv abDen3 t) /
    (abLimitGamma3 * (abDen3 t) ^ 3)

/-- Isotropic 3D weight quotient `H_{w₀}(t) = (1 - t p(t)²) / (1 - t)²` on `t < 1`. -/
noncomputable def besselHw0_3 (t : ℝ) : ℝ :=
  (1 - t * (besselP3 t) ^ 2) / (1 - t) ^ 2

/-- Logarithmic 3D Bessel derivative factor `F(t) = (1 - t) abDen3'(t) / abDen3(t)` on `t < 1`. -/
noncomputable def besselF3 (t : ℝ) : ℝ :=
  (1 - t) * deriv abDen3 t / abDen3 t

/-- Isotropic 3D vector-field quotient `K₀(t) = H_{w₀}(t) F(t)` on `t < 1`. -/
noncomputable def besselK0_3 (t : ℝ) : ℝ :=
  besselHw0_3 t * besselF3 t

/-- Isotropic 3D radial drift factor `u_{0,rad}(t) = (1 - t) K₀(t)` on `t < 1`. -/
noncomputable def besselU0_3 (t : ℝ) : ℝ :=
  (1 - t) * besselK0_3 t

/-- First derivative `u'_{0,rad}(t)` of `(1 - t p(t)²) abDen3'(t) / abDen3(t)` on `t < 1`. -/
noncomputable def besselU0D1_3 (t : ℝ) : ℝ :=
  (-(besselP3 t) ^ 2 - 2 * t * besselP3 t * besselPD1_3 t) * (deriv abDen3 t / abDen3 t) +
    (1 - t * (besselP3 t) ^ 2) *
      ((deriv (deriv abDen3) t * abDen3 t - (deriv abDen3 t) ^ 2) / (abDen3 t) ^ 2)

/-- First derivative `w₀'(t)` of `1 - t p(t)²` on `t < 1`. -/
noncomputable def besselGp3 (t : ℝ) : ℝ :=
  -(besselP3 t) ^ 2 - 2 * t * besselP3 t * besselPD1_3 t

/-- Second derivative `w₀''(t)` of `1 - t p(t)²` on `t < 1`. -/
noncomputable def besselGpp3 (t : ℝ) : ℝ :=
  -4 * besselP3 t * besselPD1_3 t -
    2 * t * ((besselPD1_3 t) ^ 2 + besselP3 t * besselPD2_3 t)

/-- Anisotropic 3D Bessel second-derivative quotient `(1 - t) abDen3''(t) / abDen3(t)` on `t < 1`. -/
noncomputable def besselV0AnisoU3 (t : ℝ) : ℝ :=
  (1 - t) * (deriv (deriv abDen3) t / abDen3 t)

/-- Isotropic 3D potential `W_{iso}(t) = Δ₃ t p(t)² - (2 p(t)² + (p(t) + 2 t p'(t))²)` on `t < 1`. -/
noncomputable def besselW0_3 (t : ℝ) : ℝ :=
  ppwDelta3 * (t * (besselP3 t) ^ 2) -
    (2 * (besselP3 t) ^ 2 + (besselP3 t + 2 * t * besselPD1_3 t) ^ 2)

/-- Anisotropic 3D radial source `S₀(t)` in `eval_radial_raw` of `verify.cpp` / `verify_dyadic.py`. -/
noncomputable def besselS0_3 (t : ℝ) : ℝ :=
  2 * besselGpp3 t + 4 * besselU0D1_3 t + 4 * besselHw0_3 t * (besselF3 t) ^ 2 +
    4 * besselPD1_3 t * (besselP3 t + t * besselPD1_3 t) - ppwDelta3 * (besselP3 t) ^ 2

/-- Base angular balancing profile `B₀(t)` in `eval_radial_raw` (`B₀(1⁻) = 0`). -/
noncomputable def besselB0_3 (t : ℝ) : ℝ :=
  (besselS0_3 t - (5 / 2 : ℝ) * (1 - t) + t - 2 * t * besselF3 t) / 3

/-- Linear-shift angular balancing profile `B_{d₁}(t)` in `check_regime1_It` (`B_{d₁}(1⁻) = 0`). -/
noncomputable def besselBd1_3 (t : ℝ) : ℝ :=
  (-(besselP3 t) ^ 2 - (1 / 6 : ℝ) * (5 * (1 - t) - 2 * t + 4 * t * besselF3 t)) / 3

/-! ## 3. Regime I (`0 ≤ p + q ≤ 1 / 8`) Data Structure and Verifier-Identical Formulas -/

/-- Exact rational parameters for the Regime I corner triangle (`0 ≤ p + q ≤ 1 / 8`). -/
structure Regime1Data3D where
  h1Num : ℤ
  h1Den : ℤ
  denom : ℤ
  cP1 : Array ℤ
  cPAs : Array ℤ
  cP2 : Array (Array ℤ)
  cQ2 : Array (Array ℤ)
  delta1 : ℤ
  cQuad1 : ℤ
  cQuad2 : ℤ

/-- Polynomial `P_A(t) = -1 / 2 - δ₁ / 6 + (1 - t) P_{As}(t)` in Regime I. -/
noncomputable def regime1PA3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  let den := (R1.denom : ℝ)
  let d1 := (R1.delta1 : ℝ) / den
  (-(1 / 2 : ℝ)) - d1 / 6 + (1 - t) * poly1DP3 R1.cPAs den t

/-- First derivative `P_A'(t)` in Regime I. -/
noncomputable def regime1PAD1_3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  let den := (R1.denom : ℝ)
  (-poly1DP3 R1.cPAs den t) + (1 - t) * poly1DD1_3 R1.cPAs den t

/-- Auxiliary profile `A(t) = (1 - t) P_A(t)` in Regime I. -/
noncomputable def regime1A3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  (1 - t) * regime1PA3 R1 t

/-- First derivative `A'(t)` in Regime I. -/
noncomputable def regime1AD1_3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  -regime1PA3 R1 t + (1 - t) * regime1PAD1_3 R1 t

/-- Perturbation-dependent angular balancing profile `B_{add}(t)` in Regime I (`B_{add}(1⁻) = 0`). -/
noncomputable def regime1BAdd3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  let den := (R1.denom : ℝ)
  let um := 1 - t
  let u2 := um ^ 2
  let P1 := poly1DP3 R1.cP1 den t
  let P1d := poly1DD1_3 R1.cP1 den t
  let P1dd := poly1DD2_3 R1.cP1 den t
  let g1 := u2 * P1
  let g1p := -2 * um * P1 + u2 * P1d
  let g1pp := 2 * P1 - 4 * um * P1d + u2 * P1dd
  let dPA := um * poly1DP3 R1.cPAs den t
  let dPAp := (-poly1DP3 R1.cPAs den t) + um * poly1DD1_3 R1.cPAs den t
  let dA := um * dPA
  let dAp := (-dPA) + um * dPAp
  let F := besselF3 t
  (Real.pi ^ 2 * g1 + 7 * g1p + 2 * t * g1pp - 4 * t * F ^ 2 * P1 +
    5 * dA + 2 * t * dAp + 4 * t * F * dPA) / 3

/-- Full first-order angular balancing profile `B(t) = B₀(t) + δ₁ B_{d₁}(t) + B_{add}(t)`. -/
noncomputable def regime1B3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  let d1 := (R1.delta1 : ℝ) / (R1.denom : ℝ)
  besselB0_3 t + d1 * besselBd1_3 t + regime1BAdd3 R1 t

/-- Quotient `K_B(t) = B(t) / (1 - t)` on `t ∈ [0, 1)`. -/
noncomputable def regime1KB3 (R1 : Regime1Data3D) (t : ℝ) : ℝ :=
  regime1B3 R1 t / (1 - t)

/-- Direction vector `e_k(τ)` in Regime I: `(-1, 1/2 - (3/2)τ, 1/2 + (3/2)τ)`. -/
noncomputable def regime1DirE (τ : ℝ) (k : Fin 3) : ℝ :=
  match k.val with
  | 0 => -1
  | 1 => (1 / 2 : ℝ) - (3 / 2 : ℝ) * τ
  | _ => (1 / 2 : ℝ) + (3 / 2 : ℝ) * τ

/-- Pointwise reduced weight `H_w(h, τ, t, u)` checked positive in `check_regime1_It`. -/
noncomputable def regime1EvalHw (R1 : Regime1Data3D) (h τ t : ℝ) (u : Space3) : ℝ :=
  let den := (R1.denom : ℝ)
  let Y : Fin 3 → ℝ := ![t * u.1, t * u.2.1, t * u.2.2]
  let e : Fin 3 → ℝ := regime1DirE τ
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let I_p : Fin 5 → ℝ := ![Sigma2, Sigma2 * H_poly, Q_poly, H_poly ^ 2, H_poly * Q_poly]
  let Hw1 : ℝ := poly1DP3 R1.cP1 den t * H_poly
  let Hw2 : ℝ := ∑ m : Fin 5, poly1DP3 (R1.cP2.getD m.val #[]) den t * I_p m
  besselHw0_3 t + h * Hw1 + h ^ 2 * Hw2

/-- Pointwise `O(h²)`-divided Barta numerator `Num(h, τ, t, u) = H_w * Lin - P_{quot,sq}`
checked positive in `check_regime1_It` of `verify.cpp` and `verify_dyadic.py`. -/
noncomputable def regime1EvalNum (R1 : Regime1Data3D) (h τ t : ℝ) (u : Space3) : ℝ :=
  let den := (R1.denom : ℝ)
  let um := 1 - t
  let u2 := um ^ 2
  let Y : Fin 3 → ℝ := ![t * u.1, t * u.2.1, t * u.2.2]
  let e : Fin 3 → ℝ := regime1DirE τ
  let a : Fin 3 → ℝ := fun k => 1 + h * e k
  let Sigma2 : ℝ := (3 / 2 : ℝ) + (9 / 2 : ℝ) * τ ^ 2
  let H_poly : ℝ := e 0 * Y 0 + e 1 * Y 1 + e 2 * Y 2
  let Q_poly : ℝ := (e 0) ^ 2 * Y 0 + (e 1) ^ 2 * Y 1 + (e 2) ^ 2 * Y 2
  let I_p : Fin 5 → ℝ := ![Sigma2, Sigma2 * H_poly, Q_poly, H_poly ^ 2, H_poly * Q_poly]
  let P1 := poly1DP3 R1.cP1 den t
  let P1d := poly1DD1_3 R1.cP1 den t
  let P1dd := poly1DD2_3 R1.cP1 den t
  let Hw1 : ℝ := P1 * H_poly
  let Hw2 : ℝ := ∑ m : Fin 5, poly1DP3 (R1.cP2.getD m.val #[]) den t * I_p m
  let Hw : ℝ := besselHw0_3 t + h * Hw1 + h ^ 2 * Hw2
  let cq1 : ℝ := (R1.cQuad1 : ℝ) / den
  let cq2 : ℝ := (R1.cQuad2 : ℝ) / den
  let W2 : ℝ := (besselP3 t) ^ 2 *
    (cq1 * (Q_poly - (1 / 3 : ℝ) * t * Sigma2) + cq2 * (Sigma2 * H_poly))
  let P_pi2 : ℝ := Real.pi ^ 2 * u2 * Hw2
  let g1 := u2 * P1
  let g1p := -2 * um * P1 + u2 * P1d
  let g1pp := 2 * P1 - 4 * um * P1d + u2 * P1dd
  let P_w1_aniso : ℝ := ∑ k : Fin 3,
    (1 / 2 : ℝ) * e k *
      (2 * g1p * H_poly + 4 * g1pp * Y k * H_poly + 8 * g1p * e k * Y k + 2 * g1 * e k)
  let f2 : Fin 5 → ℝ := fun m => u2 * poly1DP3 (R1.cP2.getD m.val #[]) den t
  let f2p : Fin 5 → ℝ := fun m =>
    (-2) * um * poly1DP3 (R1.cP2.getD m.val #[]) den t +
      u2 * poly1DD1_3 (R1.cP2.getD m.val #[]) den t
  let f2pp : Fin 5 → ℝ := fun m =>
    2 * poly1DP3 (R1.cP2.getD m.val #[]) den t -
      4 * um * poly1DD1_3 (R1.cP2.getD m.val #[]) den t +
      u2 * poly1DD2_3 (R1.cP2.getD m.val #[]) den t
  let P_w2 : ℝ := ∑ k : Fin 3,
    let ek := e k
    let ek2 := ek ^ 2
    let y_dkI : Fin 5 → ℝ :=
      ![0, 2 * Sigma2 * ek * Y k, 2 * ek2 * Y k,
        4 * ek * H_poly * Y k, 2 * Y k * (ek * Q_poly + ek2 * H_poly)]
    let dkkI : Fin 5 → ℝ :=
      ![0, 2 * Sigma2 * ek, 2 * ek2,
        4 * ek * H_poly + 8 * ek2 * Y k,
        2 * (ek * Q_poly + ek2 * H_poly) + 8 * ek ^ 3 * Y k]
    (1 / 2 : ℝ) * a k *
      (∑ m : Fin 5, ((2 * f2p m + 4 * f2pp m * Y k) * I_p m + 4 * f2p m * y_dkI m + f2 m * dkkI m))
  let PA := regime1PA3 R1 t
  let A := regime1A3 R1 t
  let Ap := regime1AD1_3 R1 t
  let B := regime1B3 R1 t
  let Bp := deriv (regime1B3 R1) t
  let KB := regime1KB3 R1 t
  let P_dG1_aniso : ℝ := ∑ k : Fin 3,
    e k * ((A - B) * H_poly + t * B * e k +
      2 * Y k * ((Ap - Bp) * H_poly + (A + t * Bp) * e k))
  let Q2_0 : Fin 10 → ℝ := fun m => poly1DP3 (R1.cQ2.getD m.val #[]) den t
  let q2 : Fin 10 → ℝ := fun m => um * Q2_0 m
  let q2p : Fin 10 → ℝ := fun m =>
    (-Q2_0 m) + um * poly1DD1_3 (R1.cQ2.getD m.val #[]) den t
  let F := besselF3 t
  let Jmk : Fin 3 → Fin 10 → ℝ := fun k =>
    let ek := e k
    let ek2 := ek ^ 2
    ![Sigma2, Sigma2 * ek, ek2, Q_poly, ek * H_poly,
      H_poly ^ 2, ek2 * Y k, ek * Y k * H_poly, ek * Q_poly, H_poly * Q_poly]
  let y_dkJ : Fin 3 → Fin 10 → ℝ := fun k =>
    let ek := e k
    let ek2 := ek ^ 2
    ![0, 0, 0,
      2 * ek2 * Y k, 2 * ek2 * Y k,
      4 * ek * H_poly * Y k, 2 * ek2 * Y k,
      2 * ek * Y k * H_poly + 2 * ek2 * (Y k) ^ 2,
      2 * ek ^ 3 * Y k,
      2 * Y k * (ek * Q_poly + ek2 * H_poly)]
  let accG : Fin 3 → ℝ := fun k =>
    ∑ m : Fin 10, ((q2 m + 2 * q2p m * Y k) * Jmk k m + q2 m * y_dkJ k m)
  let KG2_yk : Fin 3 → ℝ := fun k => ∑ m : Fin 10, Q2_0 m * Jmk k m
  let KG1_yk : Fin 3 → ℝ := fun k => (PA - KB) * H_poly + t * KB * e k
  let Nk_yk : Fin 3 → ℝ := fun k => (KG1_yk k - 2 * F * Hw1) + h * (KG2_yk k - 2 * F * Hw2)
  let P_dG2 : ℝ := ∑ k : Fin 3, a k * accG k
  let P_quot_lin : ℝ := ∑ k : Fin 3,
    (4 * F * e k * Y k * (KG1_yk k - F * Hw1) + 4 * F * a k * Y k * (KG2_yk k - F * Hw2))
  let P_quot_sq : ℝ := ∑ k : Fin 3, a k * Y k * (Nk_yk k) ^ 2
  let Lin : ℝ := W2 - (P_pi2 + P_w1_aniso + P_w2 + P_dG1_aniso + P_dG2 + P_quot_lin)
  Hw * Lin - P_quot_sq

/-- Continuum positivity condition certified for `certRegime1` by `verify.cpp` and
`verify_dyadic.py`. -/
def Regime1CornerCert3D (R1 : Regime1Data3D) : Prop :=
  let h1 : ℝ := (R1.h1Num : ℝ) / (R1.h1Den : ℝ)
  R1.h1Num = 1 ∧ R1.h1Den = 8 ∧ 0 < R1.denom ∧
  (∀ h ∈ Icc (0 : ℝ) h1, ∀ τ ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Space3, IsSimplex3 u →
      0 < regime1EvalHw R1 h τ t u ∧
      0 < regime1EvalNum R1 h τ t u)

/-! ## 4. Trapezoid Mesh Triangle (`1 / 8 ≤ p + q ≤ 1`) Data Structure and Formulas -/

/-- Exact rational parameters for one of the 72 trapezoid triangles (`"ball"` or `"outer"`). -/
structure TriCertData3D where
  isOuter : Bool
  pqDenom : ℤ
  rDen : ℤ
  denom : ℤ
  v0 : ℤ × ℤ
  v1 : ℤ × ℤ
  v2 : ℤ × ℤ
  rNum0 : ℤ
  rNum1 : ℤ
  rNum2 : ℤ
  bwInt : Array ℤ
  cwInt : Array ℤ
  g0 : ℤ × ℤ
  g1 : ℤ × ℤ
  g2 : ℤ × ℤ
  f00 : Array ℤ
  f01 : Array ℤ
  f02 : Array ℤ
  f10 : Array ℤ
  f11 : Array ℤ
  f12 : Array ℤ
  f20 : Array ℤ
  f21 : Array ℤ
  f22 : Array ℤ

/-- Vertex `(p_num, q_num)` of triangle `T` at `vi ∈ Fin 3`. -/
def triVert (T : TriCertData3D) (vi : Fin 3) : ℤ × ℤ :=
  match vi.val with
  | 0 => T.v0
  | 1 => T.v1
  | _ => T.v2

/-- Multiplier integer pair `(g₁, g₂)` of triangle `T` at `vi ∈ Fin 3`. -/
def triG (T : TriCertData3D) (vi : Fin 3) : ℤ × ℤ :=
  match vi.val with
  | 0 => T.g0
  | 1 => T.g1
  | _ => T.g2

/-- Ellipsoid semi-axis numerator `R_num[k]` of triangle `T` at `k ∈ Fin 3`. -/
def triRNum (T : TriCertData3D) (k : Fin 3) : ℤ :=
  match k.val with
  | 0 => T.rNum0
  | 1 => T.rNum1
  | _ => T.rNum2

/-- Ellipsoid semi-axis `R_k = R_num[k] / R_den` of triangle `T`. -/
noncomputable def triR (T : TriCertData3D) (k : Fin 3) : ℝ :=
  (triRNum T k : ℝ) / (T.rDen : ℝ)

/-- Flux coefficient array `flux_int[vi][k]` (empty `#[]` when `a_k^{(vi)} = 0`). -/
def triFluxArr (T : TriCertData3D) (vi k : Fin 3) : Array ℤ :=
  match vi.val, k.val with
  | 0, 0 => T.f00
  | 0, 1 => T.f01
  | 0, _ => T.f02
  | 1, 0 => T.f10
  | 1, 1 => T.f11
  | 1, _ => T.f12
  | _, 0 => T.f20
  | _, 1 => T.f21
  | _, _ => T.f22

/-- Whether flux block `(vi, k)` is active (`size ≠ 0`). -/
def triFluxActive (T : TriCertData3D) (vi k : Fin 3) : Bool :=
  (triFluxArr T vi k).size != 0

/-- Anisotropy coordinate `a_k^{(vi)}` corresponding to `(p_num, q_num) / pq_denom` (`pq_to_a_iv`). -/
noncomputable def triA (T : TriCertData3D) (vi k : Fin 3) : ℝ :=
  let pq := triVert T vi
  let d := (T.pqDenom : ℝ)
  match k.val with
  | 0 => ((T.pqDenom - pq.1 - pq.2 : ℤ) : ℝ) / d
  | 1 => ((2 * T.pqDenom + pq.1 - 2 * pq.2 : ℤ) : ℝ) / (2 * d)
  | _ => ((2 * T.pqDenom + pq.1 + 4 * pq.2 : ℤ) : ℝ) / (2 * d)

/-- Trace-zero covariance multiplier `c_k^{(vi)}` at vertex `vi`. -/
noncomputable def triC (T : TriCertData3D) (vi k : Fin 3) : ℝ :=
  let g := triG T vi
  let den := (T.denom : ℝ)
  let g1 := (g.1 : ℝ) / den
  let g2 := (g.2 : ℝ) / den
  match k.val with
  | 0 => g1
  | 1 => g2
  | _ => -(g1 + g2)

/-- Symmetric 6-entry algebraic exterior matrix `M_{ext}(j, k)` on `{E(y) ≥ 1}`. -/
noncomputable def triEvalMExt (T : TriCertData3D) (vi j k : Fin 3) : ℝ :=
  let Rj2 := (triR T j) ^ 2
  let Rk2 := (triR T k) ^ 2
  ((ppwDelta3 + triC T vi k) * Rj2 + (triA T vi k - 3)) * Rk2 +
    ((ppwDelta3 + triC T vi j) * Rk2 + (triA T vi j - 3)) * Rj2

/-- Reduced unit-ball weight `W_{red}(t, u) = c_{w,0} H_{w₀}(t) + P_w(t u₁, t u₂, t u₃)`. -/
noncomputable def ballTriEvalWRed (T : TriCertData3D) (t : ℝ) (u : Space3) : ℝ :=
  let den := (T.denom : ℝ)
  let Y : Space3 := (t * u.1, t * u.2.1, t * u.2.2)
  certCoeff3D T.cwInt den 0 * besselHw0_3 t + poly3DP 1 T.cwInt den Y

/-- Unit-ball interior Barta numerator `Num_{ball}(vi, t, u)` checked positive in
`check_ball_tri_It` of `verify.cpp` and `verify_dyadic.py`. -/
noncomputable def ballTriEvalNum (T : TriCertData3D) (vi : Fin 3) (t : ℝ) (u : Space3) : ℝ :=
  let den := (T.denom : ℝ)
  let um := 1 - t
  let u2 := um ^ 2
  let Ys : Space3 := (t * u.1, t * u.2.1, t * u.2.2)
  let Y : Fin 3 → ℝ := ![Ys.1, Ys.2.1, Ys.2.2]
  let cw0 := certCoeff3D T.cwInt den 0
  let Pw := poly3DP 1 T.cwInt den Ys
  let W_red := cw0 * besselHw0_3 t + Pw
  let W_val := cw0 * (1 - t * (besselP3 t) ^ 2) + u2 * Pw
  let Lw : ℝ := -(Real.pi ^ 2) * W_val -
    ∑ k : Fin 3,
      let Mk := poly3DDk k 1 T.cwInt den Ys
      let Mkk := poly3DDkk k 1 T.cwInt den Ys
      let dg := -2 * um * Pw + u2 * Mk
      let d2g := 2 * Pw - 4 * um * Mk + u2 * Mkk
      let wkk := cw0 * 2 * besselGp3 t + cw0 * 4 * besselGpp3 t * Y k + 2 * dg + 4 * Y k * d2g
      (1 / 2 : ℝ) * triA T vi k * wkk
  let p2 := (besselP3 t) ^ 2
  let an_c := -4 * besselPD1_3 t * (besselP3 t + t * besselPD1_3 t)
  let Wpot : ℝ := besselW0_3 t +
    ∑ k : Fin 3, ((triA T vi k - 1) * an_c + triC T vi k * p2) * Y k
  let dJ_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let ck0 := certCoeff3D ck den 0
      let M := poly3DP 1 ck den Ys
      let Mk := poly3DDk k 1 ck den Ys
      ck0 * 2 * besselU0_3 t + ck0 * 4 * besselU0D1_3 t * Y k +
        um * M + 2 * Y k * (-M + um * Mk)
    else 0
  let Jsq_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let ck0 := certCoeff3D ck den 0
      let M := poly3DP 1 ck den Ys
      let Gk_red := ck0 * 2 * besselK0_3 t + M
      Y k * Gk_red ^ 2 / triA T vi k
    else 0
  W_red * (Wpot + Lw - dJ_sum) - Jsq_sum

/-- Complete certificate condition checked for a `"ball"` triangle by `verify.cpp` and
`verify_dyadic.py`. -/
def BallTriCert3D (T : TriCertData3D) : Prop :=
  T.isOuter = false ∧
  0 < T.pqDenom ∧ 0 < T.rDen ∧ 0 < T.denom ∧
  T.rNum0 = T.rDen ∧ T.rNum1 = T.rDen ∧ T.rNum2 = T.rDen ∧
  (∀ vi : Fin 3,
    0 ≤ (triVert T vi).1 ∧ 0 ≤ (triVert T vi).2 ∧
    (triVert T vi).1 + (triVert T vi).2 ≤ T.pqDenom) ∧
  (∀ vi k : Fin 3, (triFluxActive T vi k = false ↔ triA T vi k = 0)) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Space3, IsSimplex3 u → 0 < ballTriEvalWRed T t u) ∧
  (∀ vi : Fin 3,
    (∀ j k : Fin 3, 0 < triEvalMExt T vi j k) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Space3, IsSimplex3 u → 0 < ballTriEvalNum T vi t u))

/-- Polynomial ellipsoid weight factor `P_w(s eh₁, s eh₂, s eh₃)` on `E(y) = s < 1`. -/
noncomputable def outerTriEvalPw (T : TriCertData3D) (s : ℝ) (eh : Space3) : ℝ :=
  poly3DP 1 T.cwInt (T.denom : ℝ) (s * eh.1, s * eh.2.1, s * eh.2.2)

/-- Outer-ellipsoid Zone B (`{|y|² < 1}`) Barta numerator `Num_{zoneB}(vi, t, u)` checked positive
in `check_outer_zoneB_It` of `verify.cpp` and `verify_dyadic.py`. -/
noncomputable def outerTriEvalZoneBNum (T : TriCertData3D) (vi : Fin 3) (t : ℝ) (u : Space3) : ℝ :=
  let den := (T.denom : ℝ)
  let Ys : Space3 := (t * u.1, t * u.2.1, t * u.2.2)
  let Y : Fin 3 → ℝ := ![Ys.1, Ys.2.1, Ys.2.2]
  let Rsq : Fin 3 → ℝ := fun k => (triR T k) ^ 2
  let Eps : Space3 := (Ys.1 / Rsq 0, Ys.2.1 / Rsq 1, Ys.2.2 / Rsq 2)
  let Ep : Fin 3 → ℝ := ![Eps.1, Eps.2.1, Eps.2.2]
  let uE := 1 - (Eps.1 + Eps.2.1 + Eps.2.2)
  let uE2 := uE ^ 2
  let uE3 := uE ^ 3
  let cw0 := certCoeff3D T.cwInt den 0
  let Pw := poly3DP 1 T.cwInt den Eps
  let W_val := cw0 * (1 - t * (besselP3 t) ^ 2) + uE3 * Pw
  let Lw : ℝ := -(Real.pi ^ 2) * W_val -
    ∑ k : Fin 3,
      let Mk := poly3DDk k 1 T.cwInt den Eps
      let Mkk := poly3DDkk k 1 T.cwInt den Eps
      let dg := -3 * uE2 * Pw + uE3 * Mk
      let d2g := 6 * uE * Pw - 6 * uE2 * Mk + uE3 * Mkk
      let wkk := cw0 * 2 * besselGp3 t + cw0 * 4 * besselGpp3 t * Y k +
        (2 * dg + 4 * Ep k * d2g) / Rsq k
      (1 / 2 : ℝ) * triA T vi k * wkk
  let p2 := (besselP3 t) ^ 2
  let an_c := -4 * besselPD1_3 t * (besselP3 t + t * besselPD1_3 t)
  let Wpot : ℝ := besselW0_3 t +
    ∑ k : Fin 3, ((triA T vi k - 1) * an_c + triC T vi k * p2) * Y k
  let dJ_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let ck0 := certCoeff3D ck den 0
      let M := poly3DP 1 ck den Eps
      let Mk := poly3DDk k 1 ck den Eps
      let Gp := uE2 * M
      ck0 * 2 * besselU0_3 t + ck0 * 4 * besselU0D1_3 t * Y k +
        Gp + 2 * Ep k * (-2 * uE * M + uE2 * Mk)
    else 0
  let Jsq_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let ck0 := certCoeff3D ck den 0
      let M := poly3DP 1 ck den Eps
      let Gk_tot := ck0 * 2 * besselU0_3 t + uE2 * M
      Y k * Gk_tot ^ 2 / triA T vi k
    else 0
  W_val * (Wpot + Lw - dJ_sum) - Jsq_sum

/-- Outer-ellipsoid Zone A (`{|y|² ≥ 1 ∧ E(y) < 1}`) Barta numerator `Num_{zoneA}(vi, s, eh)`
checked positive in `check_outer_zoneA_Is` of `verify.cpp` and `verify_dyadic.py`. -/
noncomputable def outerTriEvalZoneANum (T : TriCertData3D) (vi : Fin 3) (s : ℝ) (eh : Space3) : ℝ :=
  let den := (T.denom : ℝ)
  let uE := 1 - s
  let uE2 := uE ^ 2
  let uE3 := uE ^ 3
  let Rsq : Fin 3 → ℝ := fun k => (triR T k) ^ 2
  let Eps : Space3 := (s * eh.1, s * eh.2.1, s * eh.2.2)
  let Ep : Fin 3 → ℝ := ![Eps.1, Eps.2.1, Eps.2.2]
  let Y : Fin 3 → ℝ := ![Rsq 0 * Eps.1, Rsq 1 * Eps.2.1, Rsq 2 * Eps.2.2]
  let T_val : ℝ := Y 0 + Y 1 + Y 2
  let T2_val : ℝ := T_val ^ 2
  let Pw := poly3DP 1 T.cwInt den Eps
  let Lw : ℝ := -(Real.pi ^ 2) * (uE3 * Pw) -
    ∑ k : Fin 3,
      let Mk := poly3DDk k 1 T.cwInt den Eps
      let Mkk := poly3DDkk k 1 T.cwInt den Eps
      let dg := -3 * uE2 * Pw + uE3 * Mk
      let d2g := 6 * uE * Pw - 6 * uE2 * Mk + uE3 * Mkk
      let wkk := (2 * dg + 4 * Ep k * d2g) / Rsq k
      (1 / 2 : ℝ) * triA T vi k * wkk
  let T2_W : ℝ := ∑ k : Fin 3,
    ((ppwDelta3 + triC T vi k) * T_val * Y k + (triA T vi k - 3) * Y k)
  let dJ_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let M := poly3DP 1 ck den Eps
      let Mk := poly3DDk k 1 ck den Eps
      uE2 * M + 2 * Ep k * (-2 * uE * M + uE2 * Mk)
    else 0
  let Jred_sq_sum : ℝ := ∑ k : Fin 3,
    if triFluxActive T vi k then
      let ck := triFluxArr T vi k
      let M := poly3DP 1 ck den Eps
      Y k * M ^ 2 / triA T vi k
    else 0
  Pw * (T2_W + T2_val * (Lw - dJ_sum)) - uE * T2_val * Jred_sq_sum

/-- Complete certificate condition checked for an `"outer"` triangle by `verify.cpp` and
`verify_dyadic.py`. -/
def OuterTriCert3D (T : TriCertData3D) : Prop :=
  T.isOuter = true ∧
  0 < T.pqDenom ∧ 0 < T.rDen ∧ 0 < T.denom ∧
  T.rDen < T.rNum0 ∧ T.rDen < T.rNum1 ∧ T.rDen < T.rNum2 ∧
  (∀ vi : Fin 3,
    0 ≤ (triVert T vi).1 ∧ 0 ≤ (triVert T vi).2 ∧
    (triVert T vi).1 + (triVert T vi).2 ≤ T.pqDenom) ∧
  (∀ vi k : Fin 3, (triFluxActive T vi k = false ↔ triA T vi k = 0)) ∧
  0 ≤ certCoeff3D T.cwInt (T.denom : ℝ) 0 ∧
  (∀ s ∈ Ico (0 : ℝ) 1, ∀ eh : Space3, IsSimplex3 eh → 0 < outerTriEvalPw T s eh) ∧
  (∀ vi : Fin 3,
    (∀ j k : Fin 3, 0 < triEvalMExt T vi j k) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Space3, IsSimplex3 u → 0 < outerTriEvalZoneBNum T vi t u) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ eh : Space3, IsSimplex3 eh →
      1 ≤ s * ((triR T 0) ^ 2 * eh.1 + (triR T 1) ^ 2 * eh.2.1 + (triR T 2) ^ 2 * eh.2.2) →
      0 < outerTriEvalZoneANum T vi s eh))

/-- Unified triangle certificate predicate (`BallTriCert3D` when `isOuter = false`,
`OuterTriCert3D` when `isOuter = true`). -/
def TriCertHolds3D (T : TriCertData3D) : Prop :=
  if T.isOuter then OuterTriCert3D T else BallTriCert3D T

/-! ## 5. Exact Rational Certificate Data (`certificate_data.json`, 73 Regions) -/

/-- Regime I corner certificate (`0 ≤ p + q ≤ 1 / 8`). -/
def certRegime1 : Regime1Data3D :=
  { h1Num := 1
    h1Den := 8
    denom := 1048576
    cP1 := #[-372471, -447273, -1133131, 1079366, -1540077]
    cPAs := #[3778672, -1129013, 2377325, 3538561, 3050389]
    cP2 := #[
    #[-14038, 427770, -1097907, 376776, 269507],
    #[19603, 122819, -437500, 550874, -204014],
    #[69660, -921518, 3670016, -3670016, 1021097],
    #[1509921, -2965396, 3670016, 1478249, -2853267],
    #[-264584, 464844, -140701, 396925, 181205]
  ]
    cQ2 := #[
    #[-319744, 1401234, 297267, -3670016, 2324975],
    #[-9608, -299744, 1382853, -2195743, 1103988],
    #[11087, -199205, 1159736, -3670016, 3670016],
    #[-664170, 3321658, -3670016, 3670016, -2896479],
    #[-695756, -3670016, 3298023, 337646, 3640373],
    #[383441, -609608, -3670016, 3668922, 3670016],
    #[-41018, 595415, -2477911, 3665742, -1618369],
    #[-270394, 1727842, -3605613, 3616082, -1472395],
    #[557573, -1954930, 2883384, -2651784, 561378],
    #[441307, -2774052, 3412602, -3621825, 3111102]
  ]
    delta1 := 139211
    cQuad1 := 551262
    cQuad2 := -13348 }

/-- Trapezoid triangle certificate 0 (`kind = "ball"`, `verts = [[0, 2], [1, 2], [0, 3]]`). -/
def certTri0 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (0, 2)
    v1 := (1, 2)
    v2 := (0, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[700859, 345695, 318626, 318619, 271984, 347103, 345056, 232133, 347054, 232137, 171018, 395618, 392351, 257093, 392344, 253920, 128720, 395525, 257057, 128717, 20507]
    cwInt := #[700859, 345695, -81207, -81228, -221133, 166638, 321036, -76692, 166533, -76626, -81765, -35508, -104064, 27795, -103959, 48768, 31005, -35475, 27768, 30951, -22290]
    g0 := (-1342608, -1342555)
    g1 := (-1961500, -1051296)
    g2 := (-1971802, -1971732)
    f00 := #[899202, -110265, -145368, -131122, 573962, 203710, 354938, 149025, 230413, -17199, -515852, 119457, 420155, -226223, 353790, -8936, -461691, 51951, -143956, -280245, 166686]
    f01 := #[899187, -110291, -131237, -145198, 573849, 230303, 355141, -16810, 203605, 149238, -516143, 52472, 352078, -143587, 420095, -8632, -279536, 119361, -226862, -461407, 167262]
    f02 := #[1247944, -51081, -207066, -206929, 193939, -396052, -313754, -183274, -396647, -183142, -68151, 450397, 662578, 488153, 662320, 447774, -424586, 451137, 488260, -425005, -198225]
    f10 := #[828474, -117484, -75942, -97938, 334473, 140721, 295460, -112590, 146265, -119607, -140257, 140493, 399599, 133856, 401982, 202278, -134833, 138881, 138059, -153393, -141946]
    f11 := #[909007, -160062, -77240, -118939, 353364, 144787, 322803, -115652, 168166, -94195, -138369, 148543, 414490, 142034, 400933, 203860, -153349, 137901, 132928, -130550, -141484]
    f12 := #[1275996, -98008, -41343, -63358, 267222, -30433, -20798, -296221, -26288, -300293, -148633, 67290, 184660, -31797, 181918, -52921, -251807, 59441, -35040, -250152, -160204]
    f20 := #[818547, -138831, -59804, -55882, 240918, 134846, 286326, -117715, 141116, -108608, -169375, 145403, 379321, 92930, 401837, 119644, -72186, 153448, 71640, -65524, -139922]
    f21 := #[818536, -138866, -56018, -59786, 240947, 140819, 286661, -108644, 135416, -117987, -169734, 154855, 402422, 71355, 377400, 119731, -65678, 143657, 93774, -70845, -140146]
    f22 := #[1380971, -69785, 12274, 12570, 224499, -23962, -13613, -286937, -24234, -287171, -159088, 50478, 112892, -27747, 112775, 577, -168238, 49922, -26279, -167692, -147849] }

/-- Trapezoid triangle certificate 1 (`kind = "ball"`, `verts = [[1, 1], [2, 1], [1, 2]]`). -/
def certTri1 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (1, 1)
    v1 := (2, 1)
    v2 := (1, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[784175, 263402, 246555, 235258, 212730, 283731, 252450, 194817, 223590, 169884, 135119, 339198, 300391, 231295, 261340, 191537, 126885, 221562, 148674, 81646, 23464]
    cwInt := #[784175, 263402, -50541, -84432, -152016, 162069, 204234, -6396, 49428, -88212, -80817, -35732, -69822, 1104, -40443, 33162, 32235, -6836, 15480, 12225, -7105]
    g0 := (-1341955, -339289)
    g1 := (-1968707, -39756)
    g2 := (-1975135, -958612)
    f00 := #[893457, -130734, -125681, 50607, 389481, 189531, 230743, 246836, 150026, 70340, -172617, 126404, 347007, -81110, 139551, -176623, -489459, -56226, -380408, -327806, -9203]
    f01 := #[1006560, -41287, -224474, -31809, 332040, 233594, 152666, -12260, 51243, 2280, -237998, 29992, 282673, 32093, 255838, 172800, -125438, 27619, -229876, -322844, -36651]
    f02 := #[1190750, 15100, -234964, -71009, 155207, -209633, -223020, -269938, -258605, -182377, -102102, 316665, 529215, 593262, 380151, 294153, -123129, 234402, 123322, -274815, -136217]
    f10 := #[820930, -134388, -67408, 6467, 201833, 144587, 192252, -22473, 49980, -96721, -113866, 136994, 319320, 178170, 243237, 159748, -25861, 52329, 25315, -102231, -99799]
    f11 := #[1006723, -135503, -62006, 23288, 229416, 113337, 139739, -77227, 24550, -126903, -107111, 134295, 282136, 132484, 193242, 81428, -86939, 38845, -31021, -157498, -121111]
    f12 := #[1208723, -61876, -25256, 71474, 216015, 22462, -31419, -181908, -46492, -219634, -131605, 83609, 151299, 52935, 59304, -30628, -129384, -12597, -116081, -219539, -122276]
    f20 := #[813883, -150158, -55724, 22368, 150951, 140466, 184626, -22253, 50002, -91128, -124192, 143086, 315744, 139685, 243054, 111220, -10303, 53702, 14994, -57132, -109051]
    f21 := #[926861, -92914, -36069, 49018, 188197, 106514, 126865, -74846, 13967, -140796, -125865, 143143, 270839, 84093, 181464, 57701, -47694, 42688, -23266, -98474, -125409]
    f22 := #[1298550, -72755, -5159, 93162, 194446, 29821, -26672, -173661, -48746, -221341, -141882, 77111, 107694, 38306, 44427, -3630, -110737, -14655, -72381, -171368, -116292] }

/-- Trapezoid triangle certificate 2 (`kind = "ball"`, `verts = [[2, 0], [3, 0], [2, 1]]`). -/
def certTri2 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (2, 0)
    v1 := (3, 0)
    v2 := (2, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[754918, 292835, 272371, 251224, 251163, 307247, 248121, 247980, 195245, 194991, 195015, 361200, 288192, 288026, 212356, 211169, 212016, 126772, 127283, 127050, 126258]
    cwInt := #[754918, 292835, -61392, -124833, -125016, 166020, 104166, 103686, -43104, -87366, -43428, -36263, -36498, -36333, 8559, 12000, 8709, 1874, 8496, 8304, 1867]
    g0 := (-1343367, 671448)
    g1 := (-1958202, 978528)
    g2 := (-1958097, 51138)
    f00 := #[881822, -167411, -107044, 219696, 220559, 195626, 281144, 280999, 108523, 6483, 108039, 123230, 88176, 87364, -283793, -174021, -285481, -166194, -185282, -185096, -165925]
    f01 := #[1102459, -8551, -231646, 114452, 108580, -9774, -192924, -60008, -88705, -161343, -71916, 219544, 524558, 307472, 166715, 122396, 6199, -56818, -177201, -193191, -70019]
    f02 := #[1102615, -7890, -231935, 107262, 114837, -10513, -60804, -194179, -71831, -162759, -88982, 219974, 309808, 525444, 6358, 122649, 165536, -70733, -188242, -177715, -57345]
    f10 := #[848637, -67300, -112595, 174371, 174988, 152542, 84330, 83792, -44770, -92213, -44983, 145154, 267037, 266721, 127934, 210393, 127255, -42667, -41391, -41866, -42748]
    f11 := #[1103580, -108085, -154884, 166263, 168501, 73712, -51708, -54981, -95694, -192200, -86733, 130244, 207316, 192942, 34006, 31449, -11685, -52933, -147985, -155918, -79733]
    f12 := #[1103667, -107855, -154872, 167672, 166949, 73494, -54663, -52847, -87109, -192606, -96134, 130178, 193088, 206891, -11056, 31060, 32945, -79439, -155716, -148837, -53344]
    f20 := #[848840, -66906, -112816, 193013, 158314, 152867, 84406, 83811, -42629, -91675, -46394, 144811, 268561, 263381, 127739, 209406, 124694, -41942, -41148, -43825, -43896]
    f21 := #[1021176, -74485, -140291, 181652, 147832, 69470, -52990, -57081, -92288, -195967, -91780, 125872, 205323, 191079, 35957, 30276, -14766, -51953, -149163, -159150, -82471]
    f22 := #[1185422, -143251, -171397, 188792, 152733, 79119, -51240, -50615, -80060, -189394, -98918, 135173, 194607, 207532, -9305, 29606, 29788, -76089, -155478, -150632, -55047] }

/-- Trapezoid triangle certificate 3 (`kind = "ball"`, `verts = [[1, 2], [1, 1], [0, 2]]`). -/
def certTri3 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (1, 2)
    v1 := (1, 1)
    v2 := (0, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[776684, 270887, 253210, 241907, 219284, 289462, 258137, 201021, 229453, 175772, 140887, 343682, 305302, 236563, 266319, 196843, 132936, 226841, 153883, 86715, 28738]
    cwInt := #[776684, 270887, -53031, -86940, -154809, 161787, 203442, -3516, 49578, -87192, -80382, -35961, -68982, -372, -39813, 32562, 32694, -6684, 15291, 11616, -6958]
    g0 := (-1975512, -958294)
    g1 := (-1341865, -339314)
    g2 := (-1364819, -1262443)
    f00 := #[813160, -151840, -53996, 22611, 145589, 141297, 183595, -22053, 48704, -91568, -125050, 140708, 313971, 140285, 243300, 111410, -11457, 53116, 12086, -52586, -109535]
    f01 := #[927028, -92498, -33280, 48954, 185185, 106397, 125099, -75343, 13864, -141324, -124400, 141026, 271259, 83424, 179952, 55073, -43121, 41835, -19567, -95783, -128143]
    f02 := #[1299147, -71384, -2408, 94671, 193371, 30446, -27162, -172200, -49126, -218053, -142242, 78145, 107267, 35872, 41235, 1249, -108974, -11881, -69280, -172399, -115401]
    f10 := #[894630, -127463, -123392, 52716, 389986, 183279, 203916, 214723, 143726, 61663, -178963, 128504, 380807, -54055, 162227, -165596, -443628, -55991, -354158, -330611, -5566]
    f11 := #[1005916, -43482, -226876, -30783, 335734, 262560, 163640, -26472, 52545, 8158, -245435, -7724, 249338, 59251, 250117, 153321, -121582, 26598, -247701, -323810, -29245]
    f12 := #[1186388, 1305, -237702, -61984, 163897, -170537, -200281, -252797, -272488, -182464, -103345, 289615, 486700, 542482, 377753, 297378, -130291, 255565, 131906, -278733, -135947]
    f20 := #[871348, -169754, -90162, 33532, 179481, 161804, 201267, -11015, 48189, -94615, -120542, 134569, 320826, 164309, 250907, 149435, -18649, 55108, 23859, -88003, -102128]
    f21 := #[900119, -80504, -56607, 57581, 206478, 109861, 120819, -80457, 12822, -136576, -113336, 129212, 274507, 116511, 191765, 75514, -74356, 40837, -28564, -143295, -123914]
    f22 := #[1265451, -77671, -30600, 88457, 206112, 31771, -30914, -180222, -47782, -217605, -136794, 78527, 139543, 46282, 57414, -19718, -120453, -10803, -103624, -207856, -121201] }

/-- Trapezoid triangle certificate 4 (`kind = "ball"`, `verts = [[2, 1], [2, 0], [1, 1]]`). -/
def certTri4 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (2, 1)
    v1 := (2, 0)
    v2 := (1, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[794858, 252920, 237336, 216261, 215430, 275786, 217429, 215598, 165955, 163866, 162744, 331971, 260661, 258450, 186687, 183478, 182282, 104246, 101628, 99186, 96849]
    cwInt := #[794858, 252920, -46752, -109977, -112470, 162102, 100512, 94512, -40941, -89430, -45588, -36299, -35910, -34050, 8436, 16152, 10854, 2244, 8919, 8733, 1987]
    g0 := (-1972373, 60097)
    g1 := (-1342577, 668319)
    g2 := (-1343220, -259538)
    f00 := #[818484, -140309, -66190, 118239, 89508, 150428, 91795, 85766, -39746, -81236, -52467, 132863, 251861, 242441, 103942, 138376, 93240, -32657, -40569, -45930, -41495]
    f01 := #[1032949, -51019, -39332, 156561, 146314, 69888, -34111, -44987, -78030, -170325, -83458, 114234, 157996, 128551, 16996, 10065, -22728, -52689, -141198, -141799, -84864]
    f02 := #[1195246, -120309, -62169, 156556, 138864, 72999, -41295, -42154, -75552, -173788, -90820, 116567, 131857, 151211, -15847, 6282, 3074, -76741, -139487, -151095, -61186]
    f10 := #[894196, -127873, -127469, 193981, 205773, 189325, 255579, 255060, 104106, 22640, 95478, 126819, 143022, 126918, -256673, -192357, -268317, -164759, -220889, -221231, -164943]
    f11 := #[1101153, -13010, -237311, 107137, 115611, 46228, -164095, -58253, -84531, -152675, -71429, 150007, 477318, 291909, 169747, 145978, -2648, -51496, -173554, -195698, -75232]
    f12 := #[1103344, -3693, -241695, 98216, 112484, 31613, -57201, -177035, -80791, -166697, -89965, 164312, 294285, 479803, 18128, 153151, 156690, -57916, -170773, -168501, -57234]
    f20 := #[907154, -90441, -134657, 242042, 225882, 167806, 106787, 87731, -8679, -151404, -52109, 135993, 253432, 214538, -125892, 18819, -121902, -147618, -126574, -111236, -95063]
    f21 := #[986151, -83914, -197646, 187445, 162849, 168831, -49847, -7776, -89819, -181595, -101451, 41834, 320454, 167137, 137971, 57624, -31076, -46892, -149024, -160750, -64228]
    f22 := #[1146928, -162317, -231518, 201815, 173379, 172858, 24171, -45930, -76835, -163323, -95527, 94324, 202898, 337841, -9071, 59484, 79714, -74401, -206009, -186981, -60958] }

/-- Trapezoid triangle certificate 5 (`kind = "ball"`, `verts = [[0, 3], [1, 3], [0, 4]]`). -/
def certTri5 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (0, 3)
    v1 := (1, 3)
    v2 := (0, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[644669, 399297, 373609, 373597, 301517, 430042, 428611, 257562, 429992, 257543, 186236, 508868, 506869, 312069, 506848, 309705, 136678, 508788, 312001, 136630, 6349]
    cwInt := #[644669, 399297, -77064, -77100, -293340, 246363, 484212, -109602, 246285, -109644, -52503, -59728, -176631, 49023, -176580, 92490, 37992, -59694, 49011, 37926, -47105]
    g0 := (-2006148, -2006089)
    g1 := (-2622236, -1714753)
    g2 := (-2630755, -2630594)
    f00 := #[856664, -59917, -261927, -255732, 807878, 296019, 525032, 98654, 354620, -50184, -1036174, 187803, 649491, -213732, 557556, 98726, -486500, 95567, -213376, -342872, 545301]
    f01 := #[856696, -59801, -256252, -261856, 808293, 355968, 526375, -51184, 295937, 97057, -1037295, 94454, 554736, -212135, 648096, 100466, -342781, 187698, -213238, -484582, 545723]
    f02 := #[1286871, -244643, -254242, -254555, 223362, -484715, -437837, 17418, -483623, 19001, 60192, 569456, 953057, 616587, 952458, 703890, -776491, 568961, 614306, -777436, -280007]
    f10 := #[767289, -118321, -148420, -175705, 426616, 211833, 451713, -167112, 207992, -195408, -176011, 211480, 614270, 216560, 609153, 366132, -182329, 203411, 232634, -197500, -168546]
    f11 := #[847403, -164936, -147973, -202032, 455715, 207436, 494764, -185270, 252494, -138413, -176419, 218183, 628055, 243182, 621423, 367410, -196711, 209017, 220450, -175968, -169513]
    f12 := #[1359707, -159480, -96999, -118795, 263711, -34663, -5461, -362229, -32113, -368000, -101819, 112390, 322017, -2411, 315642, 2468, -300089, 94455, -6966, -296074, -195483]
    f20 := #[752478, -153665, -123216, -116668, 309190, 206167, 436294, -158589, 197740, -158356, -195456, 213976, 593129, 152681, 611311, 216043, -103660, 230533, 131024, -99553, -185811]
    f21 := #[752613, -153249, -116835, -123360, 308993, 197893, 436215, -158436, 206523, -160590, -196299, 230349, 611459, 131291, 593259, 215117, -99825, 212482, 156432, -101245, -186493]
    f22 := #[1468852, -117088, -18797, -18088, 212141, -30178, 4197, -350943, -31142, -351291, -106182, 77694, 203673, -13269, 202704, 22496, -230313, 79051, -9440, -229559, -183620] }

/-- Trapezoid triangle certificate 6 (`kind = "ball"`, `verts = [[1, 2], [2, 2], [1, 3]]`). -/
def certTri6 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (1, 2)
    v1 := (2, 2)
    v2 := (1, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[681104, 364748, 343952, 330897, 283777, 404556, 369732, 257825, 340974, 231597, 177989, 487191, 444982, 318423, 405150, 272834, 157126, 369748, 234688, 114368, 16910]
    cwInt := #[681104, 364748, -62388, -101553, -242913, 244200, 357786, -30936, 131784, -109974, -74451, -59369, -134955, 15450, -102870, 45348, 30735, -25231, 34029, 20664, -30474]
    g0 := (-2005478, -1011267)
    g1 := (-2626483, -714301)
    g2 := (-2636030, -1635092)
    f00 := #[848775, -88544, -241879, -43269, 630975, 299479, 405302, 210868, 187921, -71119, -723894, 183664, 509979, -181135, 324679, -83945, -378624, 18798, -231716, -185524, 491760]
    f01 := #[929439, -102115, -282461, -105066, 611263, 327794, 389542, -54681, 154136, 23218, -548686, 113101, 469726, 6491, 426156, 100328, -121444, 89462, -265150, -413153, 81548]
    f02 := #[1246363, -135803, -307703, -122590, 230690, -371072, -297148, -69387, -408015, -141335, -33731, 599683, 880573, 638052, 663109, 280585, -656650, 401140, 279923, -479592, -228758]
    f10 := #[765536, -125378, -147703, -64403, 354299, 218511, 359406, -55372, 126234, -136452, -139215, 212006, 508466, 259382, 438756, 271600, -72728, 119249, 99306, -147785, -148105]
    f11 := #[942759, -148987, -153658, -76905, 394357, 191775, 330259, -108139, 115082, -157394, -152216, 206402, 490470, 215025, 395618, 191763, -136432, 114041, 60685, -169635, -160305]
    f12 := #[1291959, -125800, -143303, -18743, 278441, 12932, -8592, -278426, -70087, -338603, -140572, 134765, 259480, 64799, 157822, -25469, -222058, 26402, -91108, -273060, -170299]
    f20 := #[752443, -155140, -127150, -39118, 264134, 213043, 353889, -55642, 122641, -124832, -163220, 217066, 488331, 221025, 440333, 193285, -27858, 132265, 59167, -73601, -148398]
    f21 := #[858893, -112281, -115100, -32779, 300462, 184376, 296748, -104393, 86729, -182723, -181798, 206965, 470593, 141974, 374324, 129379, -67084, 124943, 55977, -105349, -152155]
    f22 := #[1393418, -104926, -88963, 35017, 240180, 14290, -4245, -269849, -72377, -334693, -149790, 118345, 185999, 53413, 110019, 15865, -161743, 24832, -61352, -190994, -159324] }

/-- Trapezoid triangle certificate 7 (`kind = "ball"`, `verts = [[2, 1], [3, 1], [2, 2]]`). -/
def certTri7 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (2, 1)
    v1 := (3, 1)
    v2 := (2, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[731775, 314947, 300557, 276999, 252647, 366123, 303419, 247861, 244318, 196448, 164443, 451485, 377052, 315008, 301325, 239656, 181758, 215332, 150488, 92382, 36942]
    cwInt := #[731775, 314947, -43170, -113844, -186900, 239868, 244860, 57624, 15801, -109506, -77712, -60160, -98229, -24069, -30669, 43104, 37491, -1572, 14916, 7167, -13393]
    g0 := (-2006144, -5747)
    g1 := (-2636492, 298834)
    g2 := (-2641009, -620903)
    f00 := #[840636, -117723, -202876, 125403, 459465, 262399, 258338, 203286, 163659, -30017, -291547, 198701, 484206, 100640, 84544, -190669, -396389, -129630, -347820, -219914, 124960]
    f01 := #[1032330, -48442, -371450, 38944, 366426, 368527, 107319, -42162, -14348, -154657, -246138, 38429, 424143, 245126, 318223, 281948, -131186, 2447, -205587, -321932, -82368]
    f02 := #[1181261, -94718, -374628, 2568, 229289, 15268, -104367, -191934, -159875, -205904, -105824, 295554, 584520, 674746, 247173, 318721, -179503, 84101, -44199, -314122, -155254]
    f10 := #[749381, -162450, -126343, 21786, 187008, 224009, 253803, 46946, 21136, -123677, -128622, 202241, 438762, 301310, 273648, 246337, 33916, 26016, 2059, -100784, -107308]
    f11 := #[1042340, -119377, -120785, 71128, 249478, 158734, 134565, -79290, -18590, -177032, -128167, 189560, 348526, 210341, 184288, 93411, -73441, 3601, -99592, -200017, -144198]
    f12 := #[1232014, -72731, -96702, 110747, 227904, 73998, -31515, -162896, -78308, -254800, -131901, 141761, 230559, 142246, 48308, 4271, -98201, -52403, -167823, -250578, -135293]
    f20 := #[742859, -177370, -114851, 34206, 140857, 216569, 246056, 49058, 22822, -117918, -134907, 216044, 436918, 269776, 278044, 205582, 36192, 27515, 1991, -62138, -117290]
    f21 := #[964547, -72329, -89736, 87954, 217561, 146520, 123451, -80242, -23931, -189179, -143744, 195581, 337745, 164663, 176947, 79758, -43149, 7890, -77787, -137578, -149994]
    f22 := #[1318807, -89854, -84447, 124146, 210228, 77020, -29258, -155908, -82006, -258755, -139277, 140915, 191104, 117544, 42319, 26902, -91554, -50330, -114564, -208785, -133250] }

/-- Trapezoid triangle certificate 8 (`kind = "ball"`, `verts = [[3, 0], [4, 0], [3, 1]]`). -/
def certTri8 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (3, 0)
    v1 := (4, 0)
    v2 := (3, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[764060, 282948, 271854, 237308, 237299, 341452, 252287, 252266, 172899, 172954, 172875, 431411, 326218, 326203, 220211, 219038, 220167, 89492, 90918, 90911, 89433]
    cwInt := #[764060, 282948, -33282, -136920, -136947, 242076, 156438, 156366, -56307, -112230, -56325, -60331, -65220, -65166, 18780, 30264, 18792, -229, 3234, 3258, -243]
    g0 := (-2007590, 1003769)
    g1 := (-2640944, 1320425)
    g2 := (-2640468, 396049)
    f00 := #[831084, -147170, -190020, 285480, 285683, 266682, 278474, 278179, 64294, -72137, 63751, 198791, 258976, 259466, -284061, -188801, -284404, -157111, -165154, -164323, -156435]
    f01 := #[1116525, -46001, -397011, 165081, 153932, 183643, -177845, -30266, -114204, -220099, -78335, 202000, 668054, 446802, 204093, 227852, -8089, -76827, -223230, -253133, -107371]
    f02 := #[1116534, -45948, -397110, 153852, 165098, 184173, -30682, -177852, -78674, -220113, -114184, 201135, 446693, 668243, -6991, 228074, 203649, -106768, -253600, -223083, -76897]
    f10 := #[747942, -165460, -130635, 106384, 106532, 226709, 160177, 160120, -69124, -111526, -69123, 208049, 381746, 381818, 158357, 245791, 158346, -50003, -53162, -53288, -50067]
    f11 := #[1142061, -86426, -128725, 177985, 183057, 121031, -34954, -47629, -103923, -211931, -104123, 173795, 248516, 224464, 31276, 39866, -15672, -80117, -196359, -187618, -113676]
    f12 := #[1142061, -86413, -128752, 182999, 178037, 120909, -47598, -35081, -104087, -211999, -103919, 173750, 224464, 248516, -15534, 39747, 31129, -113673, -187583, -196444, -80182]
    f20 := #[748446, -164333, -131460, 127919, 87687, 226991, 159273, 161756, -64201, -111783, -73676, 207766, 384228, 380942, 159926, 247279, 157706, -48506, -52302, -55561, -51213]
    f21 := #[1061435, -50168, -114238, 188819, 173216, 115781, -35903, -50198, -98584, -211307, -107800, 169051, 248898, 223590, 33139, 40410, -18408, -78750, -196512, -191105, -115353]
    f22 := #[1222128, -123977, -146296, 193268, 167974, 125736, -45438, -34830, -99503, -212340, -108880, 177837, 228302, 249947, -13498, 38974, 29406, -111866, -189994, -199519, -81828] }

/-- Trapezoid triangle certificate 9 (`kind = "ball"`, `verts = [[1, 3], [1, 2], [0, 3]]`). -/
def certTri9 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (1, 3)
    v1 := (1, 2)
    v2 := (0, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[683086, 362771, 342240, 329113, 282043, 402808, 368534, 256141, 339657, 229167, 177061, 485372, 443904, 316471, 403899, 271577, 157497, 369209, 232782, 111652, 15254]
    cwInt := #[683086, 362771, -61593, -100974, -242184, 243297, 359712, -32226, 132606, -115308, -72762, -59103, -135450, 15399, -105393, 50160, 35127, -25194, 36867, 20055, -32571]
    g0 := (-2637547, -1636051)
    g1 := (-2005324, -1011232)
    g2 := (-2029841, -1936905)
    f00 := #[745848, -171504, -115677, -39982, 232870, 211568, 347953, -51514, 127150, -122277, -163269, 214630, 498140, 193684, 428392, 180885, -44388, 128382, 56590, -72636, -153098]
    f01 := #[855821, -120086, -102050, -29945, 278991, 180505, 298085, -102143, 91035, -180239, -181016, 217138, 461957, 128945, 361742, 124298, -68184, 115228, 35572, -107576, -151213]
    f02 := #[1399716, -91257, -57811, 59709, 226001, 23200, -2971, -259804, -65801, -324843, -133165, 109596, 175275, 31085, 105895, 12748, -173805, 9800, -67970, -187859, -167501]
    f10 := #[847869, -91686, -238562, -38239, 633561, 297098, 399826, 221943, 157341, -40124, -743547, 184222, 503855, -170443, 343108, -66932, -435139, 59697, -240426, -240625, 532109]
    f11 := #[930170, -99655, -285509, -110431, 619896, 319283, 408320, -65656, 159079, 37251, -585341, 130348, 476051, 13642, 398649, 113944, -153088, 88614, -276728, -449782, 125013]
    f12 := #[1248018, -130271, -311237, -118189, 220695, -353725, -296444, -89720, -426267, -137284, -16177, 563816, 805483, 703916, 628244, 379098, -662913, 402215, 324328, -508071, -239300]
    f20 := #[805571, -186780, -161639, -29372, 280754, 239830, 371789, -39524, 123652, -129459, -154856, 210861, 513176, 222065, 446115, 230139, -51919, 130652, 75768, -109674, -151135]
    f21 := #[830953, -102359, -132335, -21102, 306378, 183609, 289049, -113673, 86157, -180783, -163645, 203386, 471917, 168258, 378899, 153085, -100735, 114174, 49376, -148455, -163121]
    f22 := #[1363871, -103859, -94435, 46067, 241500, 25923, -9680, -269724, -70367, -321117, -127816, 111576, 216029, 45132, 128683, -3380, -193181, 20914, -82511, -244022, -173615] }

/-- Trapezoid triangle certificate 10 (`kind = "ball"`, `verts = [[2, 2], [2, 1], [1, 2]]`). -/
def certTri10 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (2, 2)
    v1 := (2, 1)
    v2 := (1, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[721135, 325653, 309668, 286130, 262111, 374594, 312579, 255780, 252889, 204243, 172979, 460469, 386531, 321828, 310780, 246410, 188665, 223966, 157892, 98620, 44335]
    cwInt := #[721135, 325653, -47955, -118569, -190626, 242733, 254604, 57924, 18846, -110070, -76770, -59962, -100224, -25596, -32976, 36384, 37089, -1964, 15705, 5562, -13922]
    g0 := (-2640420, -621362)
    g1 := (-2006305, -5947)
    g2 := (-2030350, -926279)
    f00 := #[742088, -179747, -116001, 32183, 145833, 218163, 249174, 49940, 23986, -111406, -135626, 214478, 447092, 265781, 284159, 194454, 40849, 29227, 1187, -70620, -115369]
    f01 := #[963104, -76253, -94357, 87398, 222380, 148035, 128422, -73851, -23933, -189855, -139879, 204423, 344540, 161279, 183986, 71272, -49823, 11258, -77960, -139970, -153108]
    f02 := #[1317950, -92336, -85552, 125346, 211611, 81087, -23323, -157546, -81850, -257591, -138641, 141485, 187869, 122443, 41855, 12043, -88715, -51032, -113134, -219200, -133964]
    f10 := #[838801, -122623, -205785, 116278, 466111, 269158, 293679, 220326, 195251, -52770, -319694, 197753, 454469, 70300, 31016, -161947, -369777, -154821, -293121, -146475, 153433]
    f11 := #[1030258, -54502, -368818, 40380, 372487, 343657, 81908, -31391, -16189, -155827, -253477, 75358, 494686, 227281, 355332, 220206, -83525, 6063, -202797, -294771, -82805]
    f12 := #[1180222, -98566, -361273, 9809, 229154, -32526, -140620, -173653, -172336, -184575, -100050, 344176, 637054, 666246, 306742, 215260, -213726, 91159, -81335, -334679, -158540]
    f20 := #[804561, -189349, -166818, 58509, 198241, 250988, 277511, 66291, 24716, -116939, -129047, 202679, 449629, 303856, 289830, 261843, 29578, 30330, 8776, -121065, -105056]
    f21 := #[933063, -72773, -132309, 98856, 247436, 158437, 126538, -80421, -22003, -181428, -126930, 178241, 353318, 221160, 195900, 97662, -93444, 7406, -100902, -220423, -146055]
    f22 := #[1281031, -107634, -132297, 121574, 229504, 86033, -25603, -168586, -78113, -255352, -133190, 142419, 247577, 141989, 58503, -12957, -108191, -50273, -178419, -272486, -140145] }

/-- Trapezoid triangle certificate 11 (`kind = "ball"`, `verts = [[3, 1], [3, 0], [2, 1]]`). -/
def certTri11 : TriCertData3D :=
  { isOuter := false
    pqDenom := 16
    rDen := 16
    denom := 1048576
    v0 := (3, 1)
    v1 := (3, 0)
    v2 := (2, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[776527, 270478, 260830, 226795, 225876, 331934, 242847, 241340, 164754, 163385, 161810, 422975, 317924, 316337, 212124, 209306, 208665, 84764, 83640, 81456, 77903]
    cwInt := #[776527, 270478, -28944, -131049, -133806, 242256, 154200, 150672, -55074, -112848, -58392, -60815, -65181, -63657, 16854, 28542, 18837, 409, 3312, 2835, -377]
    g0 := (-2639394, 392711)
    g1 := (-2007394, 1000819)
    g2 := (-2008026, 71746)
    f00 := #[745874, -170683, -127485, 119016, 83773, 225701, 158164, 154835, -62989, -108872, -77346, 210193, 379963, 369038, 152021, 240591, 147257, -46178, -53456, -59474, -53177]
    f01 := #[1061827, -50547, -101614, 184149, 174705, 118148, -27212, -47368, -96704, -204980, -105956, 169593, 242770, 218458, 34625, 37506, -22231, -75621, -197628, -196553, -118701]
    f02 := #[1223116, -120957, -132766, 187790, 170528, 125981, -41098, -36205, -96504, -209498, -110066, 174753, 224106, 241008, -14230, 33925, 21806, -110951, -193726, -209275, -84458]
    f10 := #[839215, -120175, -210412, 263435, 275603, 270730, 286573, 279092, 57452, -77021, 41646, 199493, 274065, 258653, -264444, -181285, -264155, -138361, -141987, -140207, -129511]
    f11 := #[1116118, -48686, -388946, 160228, 157756, 184453, -158083, -33449, -109075, -196040, -64928, 185043, 642207, 450574, 184551, 172437, -15744, -75616, -241751, -283152, -121760]
    f12 := #[1119039, -36719, -400703, 145266, 162441, 179683, -28949, -162930, -97842, -232114, -113561, 200610, 429517, 640183, 27575, 205470, 168522, -84479, -224146, -215133, -80209]
    f20 := #[858166, -62199, -236305, 291000, 280305, 258099, 159403, 137158, -43708, -216853, -117118, 206426, 365667, 342200, -120885, 92650, -102073, -148506, -128178, -58296, -47320]
    f21 := #[1003606, -113232, -334656, 234112, 204821, 269309, -36103, -5866, -116034, -247970, -112149, 105724, 465605, 277194, 163125, 93956, -1425, -67471, -181961, -199965, -92588]
    f22 := #[1157157, -212294, -376429, 257496, 236201, 287448, 47078, -27359, -75432, -214588, -119137, 145044, 334738, 492732, 37590, 75464, 73192, -128162, -304325, -254900, -85916] }

/-- Trapezoid triangle certificate 12 (`kind = "ball"`, `verts = [[0, 2], [1, 2], [0, 3]]`). -/
def certTri12 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 2)
    v1 := (1, 2)
    v2 := (0, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[450572, 589790, 549771, 549749, 452063, 620775, 620949, 399686, 620676, 399669, 310264, 717296, 716836, 471754, 716765, 468607, 254234, 717136, 471671, 254211, 110968]
    cwInt := #[450572, 589790, -120057, -120123, -413181, 333069, 667314, -74148, 332904, -74118, -12216, -85506, -259008, 40266, -258990, 60576, 26115, -85435, 40284, 26082, -53425]
    g0 := (-2664384, -2664290)
    g1 := (-3878826, -2077904)
    g2 := (-3883047, -3882948)
    f00 := #[832073, 47909, -385393, -388618, 992054, 365510, 681742, -194354, 412697, -306844, -1525461, 261633, 848821, -51984, 792382, 221011, -102879, 205846, 128919, -15514, 817091]
    f01 := #[832030, 47834, -389315, -385197, 991896, 414753, 683511, -306674, 365498, -194196, -1525340, 203947, 789908, 128857, 846619, 220453, -14159, 261362, -52548, -103007, 817099]
    f02 := #[1215567, -779702, -234484, -234183, 459571, -264396, -147127, 449622, -264876, 449278, 87991, 600215, 1174560, 224689, 1175037, 133798, -1099014, 600466, 225077, -1098855, -283482]
    f10 := #[639513, -121705, -140621, -228813, 394389, 227923, 546107, -182296, 241178, -202237, -188898, 293967, 841806, 280127, 822630, 431358, -170242, 264803, 281684, -195603, -198519]
    f11 := #[799266, -220662, -149981, -268063, 462737, 240769, 662882, -174444, 336447, -115771, -190421, 310240, 869017, 295705, 855221, 446648, -193126, 286325, 281374, -150576, -199082]
    f12 := #[1463327, -249438, -113998, -159648, 250143, -17884, 84674, -369708, 233, -379462, -97646, 164583, 418457, 32412, 413443, 42758, -319235, 130597, 31658, -308227, -176449]
    f20 := #[620738, -175041, -104918, -114041, 288042, 243151, 597307, -155099, 276468, -104475, -221892, 277154, 677474, 164827, 686762, 201150, -106251, 291640, 133182, -91925, -180936]
    f21 := #[620763, -174954, -114146, -104732, 288002, 276541, 597219, -104472, 242894, -155236, -221879, 291762, 686775, 133218, 677308, 201113, -91917, 277072, 164704, -106287, -180962]
    f22 := #[1640818, -252327, -54966, -54884, 198317, -6016, 116242, -368246, -6133, -368245, -112054, 118010, 228018, -19555, 227975, 15619, -215006, 117914, -19582, -215064, -156841] }

/-- Trapezoid triangle certificate 13 (`kind = "ball"`, `verts = [[1, 1], [2, 1], [1, 2]]`). -/
def certTri13 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 1)
    v1 := (2, 1)
    v2 := (1, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[654351, 390378, 376436, 349084, 300342, 467863, 402183, 293086, 339603, 239319, 189775, 582329, 503364, 385610, 426206, 307696, 200180, 346621, 221330, 111755, 23925]
    cwInt := #[654351, 390378, -41826, -123882, -270108, 316107, 402246, 40116, 95439, -118374, -61593, -82330, -171861, -16767, -100611, 51552, 32925, -15314, 33663, 8196, -34752]
    g0 := (-2663344, -680409)
    g1 := (-3893814, -82835)
    g2 := (-3895705, -1909362)
    f00 := #[817505, -7311, -336695, 19732, 661011, 353350, 358710, 91902, 75751, -243444, -898679, 261765, 642971, 59078, 432044, -43371, -231271, 80773, -230471, 57857, 715290]
    f01 := #[958402, -97018, -458832, -56466, 639449, 489618, 481096, -82536, 103699, -107031, -614396, 168018, 489782, 217240, 349136, 244329, -32244, 56452, -265028, -410334, 97248]
    f02 := #[1212645, -317237, -452774, -15150, 322041, -20597, -118108, 91887, -347974, -107540, -23817, 512332, 957847, 654437, 601101, 155954, -778428, 293240, 171878, -531536, -239690]
    f10 := #[622430, -164596, -116567, -70250, 206569, 238226, 373073, 3631, 100215, -147371, -161430, 290668, 632905, 331464, 456329, 274963, -12918, 87401, 55007, -91060, -147874]
    f11 := #[996186, -166676, -144126, -29602, 315536, 215686, 331917, -87283, 67255, -204690, -178999, 293348, 552888, 222904, 358698, 162796, -72322, 77817, -4688, -159533, -165761]
    f12 := #[1359488, -105349, -119022, 81993, 238703, 70657, 9719, -212988, -90372, -330972, -132534, 192400, 270398, 118184, 117657, 36067, -151667, -20258, -111594, -231088, -161448]
    f20 := #[609053, -200772, -93139, -12231, 132796, 246714, 387890, 23407, 122808, -106676, -171091, 290581, 556394, 229066, 390379, 157223, -6073, 95687, 28487, -60944, -158097]
    f21 := #[836144, -84971, -90624, 38859, 248749, 221123, 310540, -64501, 37496, -231745, -200292, 288650, 450014, 124301, 292035, 84396, -51574, 76760, -28608, -113157, -171034]
    f22 := #[1523244, -155324, -102371, 112147, 216035, 91868, 31863, -202938, -92885, -337830, -140415, 167192, 174160, 69901, 76371, 10039, -149241, -30733, -83557, -198737, -161761] }

/-- Trapezoid triangle certificate 14 (`kind = "ball"`, `verts = [[2, 0], [3, 0], [2, 1]]`). -/
def certTri14 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 0)
    v1 := (3, 0)
    v2 := (2, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[736416, 309413, 304123, 255194, 255177, 407351, 285519, 285167, 180611, 180231, 180698, 532392, 391185, 390844, 253207, 251550, 252483, 82111, 82224, 81869, 82682]
    cwInt := #[736416, 309413, -15870, -162657, -162708, 325554, 213690, 211680, -61092, -124362, -60729, -86705, -99531, -98493, 19968, 34284, 19545, -3553, -8091, -9468, -3294]
    g0 := (-2666715, 1333357)
    g1 := (-3903573, 1951697)
    g2 := (-3902265, 106299)
    f00 := #[787005, -103232, -288101, 341430, 343596, 346796, 327228, 323484, -79455, -296700, -85813, 277080, 343435, 360268, -271879, -323727, -284095, 4973, 202890, 221788, 14474]
    f01 := #[1120598, -114209, -530099, 220762, 219326, 290820, -112872, -17258, -119471, -227540, -115963, 301834, 854969, 700903, 116799, 111603, 8197, -102807, -311898, -340110, -103852]
    f02 := #[1120413, -114631, -528549, 216970, 219672, 300033, -28565, -110886, -104567, -225447, -117796, 276640, 742356, 858664, -5718, 91408, 109307, -120372, -307822, -318098, -103433]
    f10 := #[616670, -175703, -125746, 65125, 66000, 246353, 196076, 195652, -85477, -126623, -85051, 314804, 491312, 489129, 193048, 256797, 190243, -72826, -38931, -41109, -69814]
    f11 := #[1198405, -92947, -158892, 190596, 203461, 157131, -7314, -34137, -123697, -243271, -128492, 260822, 309389, 240154, 37790, 64215, -304, -89576, -191975, -148565, -136963]
    f12 := #[1198485, -92672, -158089, 203817, 190047, 157219, -33938, -7674, -130000, -241474, -125424, 260433, 240491, 306598, 1795, 62500, 38303, -138407, -147683, -192311, -87131]
    f20 := #[618307, -171868, -128367, 112619, 25892, 246444, 191423, 202085, -73705, -128713, -96714, 314882, 501000, 486391, 195888, 263713, 191349, -67732, -39099, -46494, -72503]
    f21 := #[1038909, -18515, -125748, 207654, 186419, 143157, -10363, -41088, -111565, -241002, -136152, 251385, 311529, 241106, 41949, 64179, -6213, -86244, -191827, -156135, -142543]
    f22 := #[1356469, -170518, -200288, 221663, 174687, 169949, -30169, -7470, -119857, -242552, -135909, 267733, 252906, 311968, 4458, 61610, 37589, -133978, -152748, -201832, -92041] }

/-- Trapezoid triangle certificate 15 (`kind = "ball"`, `verts = [[1, 2], [1, 1], [0, 2]]`). -/
def certTri15 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 2)
    v1 := (1, 1)
    v2 := (0, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[640837, 403870, 388272, 361256, 312186, 478597, 412757, 303318, 349975, 249238, 201119, 591976, 512951, 394809, 435110, 315979, 210330, 355429, 228821, 118572, 33720]
    cwInt := #[640837, 403870, -46794, -127842, -275052, 317769, 402594, 40380, 93999, -122004, -58149, -82869, -171690, -16692, -100395, 51060, 34047, -14598, 33594, 2205, -36949]
    g0 := (-3895468, -1908230)
    g1 := (-2663393, -680110)
    g2 := (-2696346, -2515602)
    f00 := #[608934, -200952, -93384, -12059, 131404, 245497, 385805, 22058, 121196, -106299, -171363, 293712, 554655, 227215, 391636, 155530, -5925, 94381, 26073, -60390, -161334]
    f01 := #[837105, -82953, -90327, 40499, 250508, 219454, 308261, -64474, 34964, -232651, -191769, 286764, 451280, 123184, 290243, 81362, -49992, 76498, -29337, -115350, -174236]
    f02 := #[1522530, -156991, -99027, 117260, 210570, 93023, 31539, -202982, -93560, -329837, -129899, 167298, 173038, 70282, 73968, 10710, -149924, -30493, -83093, -205304, -166476]
    f10 := #[816373, -10782, -335673, 21665, 662865, 353060, 364836, 96323, 80234, -270902, -893029, 263071, 642115, 65672, 425219, -93519, -243748, 80214, -247640, 180404, 700224]
    f11 := #[958553, -97358, -456461, -53741, 646419, 486559, 477411, -93589, 104758, -114297, -622504, 166624, 487847, 239341, 341471, 246133, -44009, 53077, -289714, -360816, 90119]
    f12 := #[1209813, -326330, -444219, -1103, 320930, -20557, -136221, 87600, -379188, -57670, -13648, 501210, 1002900, 660660, 658278, 36206, -765305, 333045, 99407, -572574, -243930]
    f20 := #[726964, -233486, -197427, 20021, 194139, 307674, 418971, 47086, 97339, -134411, -167200, 288586, 640236, 308850, 479060, 266499, -262, 102169, 52525, -83191, -151029]
    f21 := #[784833, -50595, -150008, 53526, 269731, 204504, 265642, -103055, 28416, -229704, -175984, 268349, 525822, 196386, 354971, 144681, -67290, 80550, -10340, -161132, -174113]
    f22 := #[1462696, -156582, -150764, 109601, 225028, 97655, 9473, -215374, -97559, -319103, -123470, 178173, 257563, 104798, 114803, 38179, -142551, -15966, -106186, -239550, -170249] }

/-- Trapezoid triangle certificate 16 (`kind = "ball"`, `verts = [[2, 1], [2, 0], [1, 1]]`). -/
def certTri16 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 1)
    v1 := (2, 0)
    v2 := (1, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[745912, 299952, 295608, 247754, 245698, 399517, 281005, 276512, 175200, 173174, 170696, 524938, 387566, 383192, 254285, 246793, 244444, 78896, 77133, 74228, 69512]
    cwInt := #[745912, 299952, -13032, -156594, -162762, 324759, 225570, 210948, -61068, -121956, -62244, -86741, -104829, -97161, 24717, 31260, 23328, -3394, -9483, -10854, -5434]
    g0 := (-3901827, 98809)
    g1 := (-2666959, 1328167)
    g2 := (-2667741, -531946)
    f00 := #[619009, -171266, -130939, 114098, 40044, 259523, 208561, 205393, -76313, -123138, -100821, 295244, 505054, 481628, 215924, 257638, 186684, -60259, -41125, -51028, -75849]
    f01 := #[1036297, -26620, -140877, 209436, 190697, 156133, -11185, -36908, -110516, -239282, -137242, 255893, 324155, 239753, 59874, 57653, -10580, -84409, -193381, -156720, -146113]
    f02 := #[1354250, -174476, -212388, 219189, 183801, 176726, -24149, -19846, -118577, -245105, -134348, 270197, 252489, 305644, 5015, 52729, 29918, -132211, -153269, -208274, -99360]
    f10 := #[796405, -72311, -300177, 295500, 328962, 329543, 277268, 271401, 13350, -227520, -63141, 287607, 467696, 429453, -260657, -154540, -271478, -91931, 42544, 98820, -23065]
    f11 := #[1117121, -127968, -546049, 229794, 230943, 413495, -135848, 14979, -125527, -227694, -84259, 171860, 815233, 589916, 203372, 102972, 62043, -97315, -316206, -349361, -139363]
    f12 := #[1119937, -112802, -547259, 203728, 225857, 369118, -32552, -114966, -114013, -251520, -121851, 206275, 635833, 814634, 143938, 116123, 124297, -93936, -287821, -291511, -106378]
    f20 := #[811636, -25594, -327413, 333076, 326360, 329493, 217925, 182411, -51095, -321124, -240123, 289407, 517704, 463816, -161050, 80409, -147690, -179275, -20117, 122197, 88955]
    f21 := #[939788, -106037, -455467, 280860, 221495, 395262, -33589, -39410, -128953, -311328, -122633, 129127, 659871, 421473, 241113, 71899, 61881, -81987, -233210, -235612, -104099]
    f22 := #[1238721, -322805, -556961, 325010, 290862, 435565, 105846, 8442, -39468, -232808, -129406, 211246, 565963, 740908, 127468, 40637, 9322, -148055, -393917, -344471, -117500] }

/-- Trapezoid triangle certificate 17 (`kind = "ball"`, `verts = [[0, 3], [1, 3], [0, 4]]`). -/
def certTri17 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 3)
    v1 := (1, 3)
    v2 := (0, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209717, 820163, 768848, 768769, 619528, 887218, 885079, 615055, 887021, 614907, 400509, 1037232, 1035044, 746433, 1034943, 740377, 434409, 1036885, 746093, 434279, 219446]
    cwInt := #[209717, 820163, -153945, -154182, -601905, 509055, 1005750, 281052, 508938, 280638, -55152, -138041, -408090, -101502, -408039, -226092, -25407, -138034, -101517, -25146, 56340]
    g0 := (-3970186, -3969992)
    g1 := (-5154118, -3389067)
    g2 := (-5155610, -5155404)
    f00 := #[739955, 136890, -506477, -503673, 1096603, 444893, 839611, -629053, 504806, -756216, -1615067, 434457, 1368462, 322612, 1283998, 845148, 453665, 349644, 480215, 525961, 679838]
    f01 := #[739972, 137125, -504894, -506271, 1095819, 506164, 840498, -754828, 444283, -630754, -1612932, 349525, 1282864, 479259, 1368048, 847010, 523218, 434364, 325677, 454920, 678176]
    f02 := #[1026877, -1959492, -588056, -586962, 1458424, 581117, 1546591, 564984, 583591, 563319, -804220, 907907, 2213364, 23228, 2208360, -220550, -758890, 902813, 19402, -757452, 219695]
    f10 := #[517781, -113464, -224816, -304472, 410851, 284869, 731436, -36951, 225949, -123580, -428733, 498350, 1398078, 616283, 1313525, 1013117, -80259, 357533, 703355, -175792, -27261]
    f11 := #[667616, -252779, -201085, -383521, 528032, 280225, 973449, -37328, 454811, 100149, -420947, 474337, 1426806, 712247, 1446085, 1083006, -152666, 478661, 615111, -41470, -47369]
    f12 := #[1510400, -669040, -639141, -728933, 736637, 247424, 801351, -405480, 260925, -370233, -876133, 482779, 1144086, 266700, 1118224, 430739, -78105, 464253, 283020, -71071, 298847]
    f20 := #[474304, -237131, -152026, -120577, 216866, 293369, 842178, 45306, 246857, 109060, -422272, 489711, 1251120, 495236, 1219640, 615230, -80723, 396313, 460462, -106854, -22063]
    f21 := #[474376, -236878, -120859, -151928, 217294, 246868, 841984, 109306, 293282, 44901, -422712, 396435, 1219821, 461080, 1250553, 614763, -106905, 489238, 494529, -80401, -21881]
    f22 := #[1713624, -587837, -522933, -522202, 671151, 220375, 753336, -401389, 219753, -402362, -934721, 428134, 778197, 122778, 777561, 195341, -106781, 427547, 122070, -106086, 346978] }

/-- Trapezoid triangle certificate 18 (`kind = "ball"`, `verts = [[1, 2], [2, 2], [1, 3]]`). -/
def certTri18 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 2)
    v1 := (2, 2)
    v2 := (1, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[320082, 717467, 683283, 650711, 553493, 815620, 742701, 543320, 672442, 475110, 395337, 976773, 890854, 683616, 803957, 587437, 398171, 720452, 504568, 317534, 188276]
    cwInt := #[320082, 717467, -102552, -200268, -491922, 499563, 757044, 144066, 265461, -69762, 17454, -137705, -331074, -48156, -259947, -22044, -33012, -62208, 58062, 36621, -54723]
    g0 := (-3959095, -2014397)
    g1 := (-5160661, -1422735)
    g2 := (-5162085, -3231405)
    f00 := #[778068, 244223, -592400, -253716, 981853, 493591, 726688, -340267, 243359, -786003, -1979037, 423691, 909066, 206221, 583558, 395799, 336113, 114794, 307450, 652236, 1482288]
    f01 := #[867829, -10844, -643367, -287020, 1026446, 503980, 765656, -320079, 280900, -213663, -1445529, 567978, 1293580, 557077, 901270, 362870, 41575, 191527, -137557, -466880, 617839]
    f02 := #[1128124, -1198663, -590429, 70387, 670841, 286298, 483271, 1048178, -362966, 176601, 94618, 882648, 1447399, 215056, 963773, -188546, -1660962, 454307, 521010, -836092, -287622]
    f10 := #[492939, -183967, -169372, -181933, 264222, 283994, 585444, -10202, 190383, -181105, -108407, 491467, 1125773, 556256, 873760, 541237, -102801, 181124, 250201, -174951, -181871]
    f11 := #[860934, -214218, -236215, -194264, 496722, 308290, 715194, -39951, 247952, -230548, -271602, 502170, 1065803, 447530, 798495, 449740, -166653, 216303, 233800, -152062, -188205]
    f12 := #[1472361, -364863, -346600, -46838, 277701, 149680, 233646, -181141, -105152, -460781, -106284, 424961, 601376, 205786, 410785, 91532, -308706, 61786, -5034, -239842, -148400]
    f20 := #[468122, -254646, -127612, -87900, 167213, 303950, 640591, 48952, 228067, -67450, -123064, 471542, 1000273, 439210, 756435, 314016, -69399, 188746, 166045, -106210, -189250]
    f21 := #[694671, -142272, -156437, -70679, 357628, 306789, 653774, 17664, 174172, -260872, -295673, 479878, 873041, 264727, 642346, 258746, -111546, 219237, 116804, -130439, -175381]
    f22 := #[1636625, -399974, -302493, 24022, 239385, 158603, 259862, -158446, -89874, -460020, -109922, 375982, 403235, 137271, 288857, 32918, -271532, 39328, -44029, -184474, -136597] }

/-- Trapezoid triangle certificate 19 (`kind = "ball"`, `verts = [[2, 1], [3, 1], [2, 2]]`). -/
def certTri19 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 1)
    v1 := (3, 1)
    v2 := (2, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[523913, 517208, 508224, 451633, 399596, 662259, 532619, 431962, 397917, 315610, 274497, 842316, 692327, 592659, 534653, 437910, 341124, 354103, 250568, 165874, 86996]
    cwInt := #[523913, 517208, -26952, -196725, -352836, 489057, 539820, 248100, 35577, -110466, -22461, -136997, -252891, -104064, -102660, -216, -21267, -1957, 21255, -18678, -54915]
    g0 := (-3962426, -23703)
    g1 := (-5177748, 577799)
    g2 := (-5177721, -1256867)
    f00 := #[725746, 72829, -483221, 112706, 731742, 488619, 544498, 109468, 48532, -671400, -1352879, 423420, 642259, 213673, 66788, -352496, -69478, 48939, 344346, 1119514, 1349653]
    f01 := #[999816, -136135, -764248, 84550, 681711, 577853, 362407, -95220, -11795, -319053, -623647, 600959, 1265009, 904212, 465842, 294366, -120884, 386, -319218, -388339, 73635]
    f02 := #[1141083, -689061, -723490, 213835, 487413, 304046, 124515, 515995, -242104, -49137, 70957, 865899, 1659450, 1024860, 437152, -224603, -1238700, 148440, -88925, -685010, -306091]
    f10 := #[480062, -213824, -159680, -70990, 135460, 306639, 443646, 143461, 45289, -160428, -90533, 481407, 972909, 638604, 522038, 430816, 51886, 36271, 20635, -108440, -166613]
    f11 := #[1058446, -158662, -284885, 76004, 382653, 295932, 363916, 1661, -31981, -269148, -190320, 506636, 757249, 412222, 336354, 185319, -71816, 24976, -78987, -219975, -191562]
    f12 := #[1360849, -241362, -331839, 156281, 268743, 218118, 105292, -49811, -165926, -355949, -72231, 439897, 478684, 330400, 118169, 76696, -177064, -81022, -176549, -270273, -188750]
    f20 := #[465713, -253641, -138549, -11880, 63269, 333340, 455896, 200319, 56610, -125735, -91306, 453245, 909422, 558291, 495455, 330256, 51318, 34570, 24614, -79460, -180941]
    f21 := #[903415, -64877, -205625, 112681, 317861, 275355, 330332, 2546, -41532, -297029, -207596, 479239, 667847, 305931, 305455, 138508, -57898, 29605, -60010, -165566, -195964]
    f22 := #[1518046, -306268, -337313, 182838, 248006, 245871, 112580, -25261, -161630, -362029, -68118, 417013, 386111, 274300, 103911, 61842, -184386, -70572, -123905, -237385, -193064] }

/-- Trapezoid triangle certificate 20 (`kind = "ball"`, `verts = [[3, 0], [4, 0], [3, 1]]`). -/
def certTri20 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 0)
    v1 := (4, 0)
    v2 := (3, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[643052, 398915, 403345, 322694, 322681, 572625, 387923, 387770, 226534, 227999, 226506, 765301, 560642, 560270, 348498, 351284, 348437, 96730, 101039, 100990, 96510]
    cwInt := #[643052, 398915, 13290, -228663, -228702, 494550, 364794, 363954, -59817, -110766, -59823, -141454, -172080, -172317, -12192, -15618, -11451, -13705, -37017, -37119, -13880]
    g0 := (-3964910, 1982376)
    g1 := (-5182876, 2591339)
    g2 := (-5181964, 743323)
    f00 := #[710340, 28010, -478902, 405186, 406065, 502292, 504550, 503124, -508963, -832785, -509877, 432953, 367284, 370503, -307367, -837946, -303652, 596024, 1404082, 1401726, 593529]
    f01 := #[1113311, -294452, -776184, 345780, 331208, 361014, 97533, 2628, -100413, -242790, -53372, 752104, 1444229, 1566950, -268256, -308395, -59286, -166457, -431782, -480909, -216337]
    f02 := #[1113457, -293968, -776122, 331400, 345572, 362193, 4124, 98661, -56025, -244861, -100096, 747803, 1573582, 1437810, -58347, -307701, -268118, -214864, -480085, -431212, -166749]
    f10 := #[482269, -206016, -173849, 49024, 49627, 324172, 286468, 286441, -69264, -138463, -69788, 478971, 793526, 792621, 236727, 392756, 236415, -80734, -80020, -80086, -80783]
    f11 := #[1226529, -165025, -342506, 262579, 267665, 280143, 66281, 54683, -141586, -281025, -165033, 499918, 490518, 434119, 12438, 73063, -14209, -120186, -253878, -249162, -163920]
    f12 := #[1226593, -164805, -342133, 267509, 262500, 280207, 54873, 64988, -165234, -280926, -141074, 499545, 434287, 489431, -14136, 72975, 12443, -163785, -248999, -254295, -120605]
    f20 := #[484010, -201535, -176567, 102944, 524, 322736, 272147, 297989, -66684, -142816, -72600, 481121, 808466, 790536, 238364, 399186, 241416, -72546, -71401, -91990, -89197]
    f21 := #[1070125, -84735, -289313, 271382, 239004, 255100, 55292, 43181, -130728, -280556, -175281, 485403, 487444, 430559, 33003, 80790, -28933, -114837, -251932, -254034, -166358]
    f22 := #[1382050, -246951, -402601, 296521, 254154, 301381, 61276, 75003, -153161, -279532, -150281, 514486, 450320, 505638, -528, 68250, -5616, -160584, -249142, -258371, -126220] }

/-- Trapezoid triangle certificate 21 (`kind = "ball"`, `verts = [[1, 3], [1, 2], [0, 3]]`). -/
def certTri21 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 3)
    v1 := (1, 2)
    v2 := (0, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[319403, 718152, 683854, 651298, 554084, 816072, 743359, 543798, 673095, 475671, 395830, 977104, 891420, 684018, 804759, 588134, 398544, 721183, 505267, 318102, 188712]
    cwInt := #[319403, 718152, -102894, -200562, -492204, 499548, 758154, 144072, 265953, -69354, 17442, -137702, -331548, -48030, -260268, -21660, -33036, -62360, 58074, 36732, -54678]
    g0 := (-5162004, -3231481)
    g1 := (-3959041, -2014546)
    g2 := (-3983086, -3831967)
    f00 := #[468169, -254496, -127659, -88276, 167468, 304069, 640884, 48503, 227757, -67681, -123109, 471113, 1000863, 439629, 757997, 314505, -69680, 189309, 166448, -106474, -189492]
    f01 := #[694565, -142545, -156668, -71017, 357461, 306877, 654000, 17459, 174325, -260933, -295798, 479769, 874372, 265094, 644231, 259386, -111801, 219867, 117108, -130858, -175519]
    f02 := #[1636575, -400075, -302559, 23610, 239664, 158499, 260075, -158475, -89522, -459927, -110353, 376203, 403766, 137501, 289656, 33033, -271975, 39891, -43997, -184796, -136351]
    f10 := #[777760, 243275, -591558, -254293, 982445, 493185, 725534, -339886, 246896, -784782, -1978640, 423668, 912168, 205185, 583204, 398405, 334471, 111568, 303323, 650892, 1481223]
    f11 := #[867460, -12015, -643396, -286736, 1026961, 507370, 764135, -318716, 280928, -212512, -1443850, 564541, 1294317, 554053, 905635, 366565, 35862, 192007, -137702, -470952, 616323]
    f12 := #[1128445, -1197570, -590738, 69045, 670385, 284789, 482839, 1047006, -363594, 174171, 94148, 883897, 1448272, 217161, 965636, -180898, -1659443, 455648, 526663, -833419, -287303]
    f20 := #[590230, -281846, -270711, -34109, 261735, 398169, 704407, 102330, 187732, -107250, -122535, 481289, 1118735, 521584, 888146, 474927, -59736, 214582, 232976, -131046, -196663]
    f21 := #[646663, -92547, -251717, -50532, 371463, 272292, 570958, -46828, 139655, -283746, -285036, 439866, 956502, 357313, 759353, 372772, -134120, 229304, 173717, -161471, -196969]
    f22 := #[1576577, -406446, -373608, 16725, 258568, 173086, 248298, -164653, -104759, -445628, -104749, 362508, 523828, 188384, 380254, 90050, -281136, 66364, -22203, -235664, -142732] }

/-- Trapezoid triangle certificate 22 (`kind = "ball"`, `verts = [[2, 2], [2, 1], [1, 2]]`). -/
def certTri22 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 2)
    v1 := (2, 1)
    v2 := (1, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[522130, 518988, 509783, 453338, 401053, 663647, 533892, 433577, 399328, 316879, 275965, 843538, 692627, 594802, 536861, 438839, 342939, 354679, 250468, 166906, 88729]
    cwInt := #[522130, 518988, -27615, -196950, -353805, 489207, 538554, 250374, 34920, -111144, -21459, -137042, -254664, -103104, -98340, -1938, -21837, -2279, 18369, -19083, -54995]
    g0 := (-5177906, -1257225)
    g1 := (-3962495, -23575)
    g2 := (-3990796, -1861418)
    f00 := #[466801, -250952, -140434, -9418, 66661, 333706, 457677, 200495, 53217, -124459, -91043, 455039, 902090, 565355, 497689, 332388, 56482, 35858, 22569, -77303, -178112]
    f01 := #[903524, -64739, -208585, 113734, 321195, 278167, 325920, 4141, -42109, -291372, -208145, 474710, 668522, 308766, 307516, 138181, -55566, 30763, -66726, -161004, -195391]
    f02 := #[1516641, -309590, -344545, 182940, 248133, 244974, 113928, -27886, -158910, -362529, -68532, 420243, 387734, 279314, 103720, 63846, -179884, -74725, -123909, -234359, -192047]
    f10 := #[728244, 81040, -486948, 108595, 721711, 485213, 513059, 121711, 60185, -707089, -1334646, 425563, 707171, 185381, 99953, -367267, -89492, 23230, 380528, 1227448, 1337541]
    f11 := #[996356, -147787, -761885, 94878, 686988, 628357, 357453, -90598, -17215, -326077, -601482, 524755, 1211322, 968339, 485500, 302875, -205920, 2329, -300078, -386425, 42151]
    f12 := #[1139166, -695004, -721508, 215586, 491539, 293804, 163219, 493400, -218081, -43632, 66440, 898326, 1598191, 1060487, 369698, -250969, -1212781, 116670, -130555, -674576, -302939]
    f20 := #[601354, -250334, -298368, 73758, 194585, 423179, 522329, 222803, 40925, -160860, -75335, 462578, 980628, 688396, 569932, 538917, 78854, 41150, 38361, -168752, -162156]
    f21 := #[839197, -67283, -320925, 138686, 357013, 296730, 304147, -33093, -37536, -270117, -179707, 431310, 764862, 485152, 370262, 219224, -128192, 21437, -109948, -289798, -212246]
    f22 := #[1444484, -344801, -472124, 188291, 283786, 271970, 106422, -58052, -151686, -344234, -57592, 443026, 574788, 385773, 153752, 54793, -195961, -83545, -219927, -354932, -205596] }

/-- Trapezoid triangle certificate 23 (`kind = "ball"`, `verts = [[3, 1], [3, 0], [2, 1]]`). -/
def certTri23 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 1)
    v1 := (3, 0)
    v2 := (2, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[649446, 392515, 397800, 318655, 315647, 569577, 381637, 377510, 225332, 223217, 219228, 761365, 552547, 551029, 347188, 344070, 337059, 102371, 100280, 96542, 88712]
    cwInt := #[649446, 392515, 15855, -221580, -230604, 499476, 346182, 339468, -58389, -111420, -58653, -146481, -175692, -164508, 3531, 7758, -1830, -10175, -33132, -35058, -14546]
    g0 := (-5182710, 736114)
    g1 := (-3964338, 1974755)
    g2 := (-3964628, 113037)
    f00 := #[484961, -196317, -182327, 93459, 2151, 314595, 268405, 278751, -77654, -156415, -86764, 510767, 795571, 765227, 270360, 396722, 245044, -79883, -65936, -77055, -103986]
    f01 := #[1075099, -72718, -265258, 253855, 238173, 242737, 52458, 23945, -132441, -272139, -175721, 456962, 506337, 413674, 49869, 92797, -15496, -103881, -241494, -229140, -175321]
    f02 := #[1385083, -233985, -375644, 279563, 246093, 282359, 45471, 59556, -151063, -278004, -152807, 485123, 435678, 497385, 7499, 88797, -6430, -161568, -225104, -255948, -122965]
    f10 := #[718342, 52193, -487257, 396503, 418089, 480776, 393464, 422508, -415854, -815009, -486579, 449588, 555226, 470205, -243880, -770140, -295354, 395045, 1092004, 1189191, 499396]
    f11 := #[1114452, -294412, -786975, 337282, 343296, 530542, 102683, 30629, -116421, -227988, -51947, 532334, 1260643, 1479945, -118041, -194253, -123821, -144766, -437480, -486478, -221755]
    f12 := #[1114864, -284406, -789067, 314275, 340574, 455468, 60612, 97285, -115313, -275569, -109667, 620721, 1371135, 1325095, -5147, -173834, -214974, -138733, -401030, -393375, -158861]
    f20 := #[730419, 90483, -496272, 385632, 380860, 455611, 292942, 199037, -292291, -505274, -477132, 462207, 643806, 689844, -140534, 59674, -149616, 140995, 306921, 444232, 524494]
    f21 := #[953872, -225093, -685506, 362559, 305192, 532513, 118904, 78, -134227, -346464, -89382, 465799, 1060493, 756326, 37458, 36844, 64125, -119348, -303184, -349764, -172577]
    f22 := #[1235436, -482229, -868352, 429370, 412654, 735295, 253553, 149487, -40801, -325005, -130959, 457302, 978399, 1190281, 95431, 16791, -284483, -202078, -441465, -400711, -166781] }

/-- Trapezoid triangle certificate 24 (`kind = "ball"`, `verts = [[0, 4], [1, 4], [0, 5]]`). -/
def certTri24 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 4)
    v1 := (1, 4)
    v2 := (0, 5)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209731, 802546, 771312, 770946, 586806, 963775, 962475, 645208, 963556, 644590, 292681, 1172476, 1167826, 880643, 1167648, 872907, 406431, 1172211, 879263, 405947, 149189]
    cwInt := #[209731, 802546, -93702, -94800, -647220, 671091, 1336578, 537816, 672630, 536304, -235155, -207459, -629625, -139992, -630600, -317088, -102864, -208165, -141963, -101706, 229018]
    g0 := (-5225152, -5224708)
    g1 := (-6313752, -4662429)
    g2 := (-6302626, -6302362)
    f00 := #[652596, 255973, -626206, -603512, 1022611, 555863, 975346, -451053, 592407, -859098, -1570598, 573419, 1830782, 69478, 1761888, 1175551, 277142, 506929, 327943, 460618, 804817]
    f01 := #[652810, 257327, -608143, -627377, 1020725, 600474, 981052, -856401, 554341, -464895, -1566560, 501334, 1758005, 328058, 1828288, 1193915, 452727, 574660, 90928, 306645, 798391]
    f02 := #[1248958, -1838717, -1552461, -1549064, 2103203, 568234, 2494567, 95728, 583778, 98662, -2298459, 2122565, 4581773, 951450, 4560516, 907546, -466734, 2097216, 908414, -465907, 1075794]
    f10 := #[493094, 175205, -384531, -398171, 460046, 276159, 603058, -304279, 118243, -503949, -674845, 754249, 1853559, 849872, 1794452, 1900937, -24510, 409066, 1165454, -201182, 123119]
    f11 := #[612804, -43342, -423405, -557023, 721165, 363016, 1242568, -403745, 542835, -225965, -845603, 900868, 2092848, 1184904, 2105398, 1944062, -158757, 642774, 782751, 10036, 157887]
    f12 := #[1532781, -1145070, -1474940, -1633362, 1751869, 803699, 2278071, -581440, 832148, -450136, -2424867, 1102734, 2476443, 638309, 2438347, 1291665, 105687, 1237954, 844506, 157904, 1170280]
    f20 := #[430271, -541, -301458, -222896, 196832, 245835, 798436, -77073, 76803, -247958, -746432, 782502, 2118621, 899083, 2062368, 1262544, 9651, 708393, 789389, -53925, 206162]
    f21 := #[429353, -3123, -222903, -299441, 193435, 76565, 801903, -246396, 245794, -84831, -728653, 715337, 2061654, 797388, 2120997, 1253108, -49715, 781389, 880605, 25474, 209071]
    f22 := #[1780566, -899990, -1314336, -1310826, 1658746, 617395, 2092771, -596137, 620658, -610437, -2595114, 943080, 1895377, 436268, 1908473, 944300, 55316, 952890, 408581, 49776, 1295200] }

/-- Trapezoid triangle certificate 25 (`kind = "ball"`, `verts = [[1, 3], [2, 3], [1, 4]]`). -/
def certTri25 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 3)
    v1 := (2, 3)
    v2 := (1, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209717, 815063, 789333, 748918, 607492, 978483, 909846, 674727, 832451, 589248, 350186, 1186366, 1124470, 909243, 1032697, 781222, 475567, 952894, 678855, 399653, 199318]
    cwInt := #[209717, 815063, -77190, -198435, -622713, 644640, 1119948, 557790, 449034, 287406, -149205, -196147, -483552, -142797, -442020, -371514, -104457, -112768, -125481, 59430, 156173]
    g0 := (-5225119, -3348412)
    g1 := (-6325701, -2784741)
    g2 := (-6342771, -4544722)
    f00 := #[636528, 181524, -564912, -267130, 992222, 580651, 1025485, -334225, 191937, -1107571, -1373436, 548849, 967778, 241269, 747999, 578797, -231377, 414930, 512612, 1110155, 590826]
    f01 := #[760342, 36805, -691610, -422828, 977249, 308172, 937971, -604284, 392060, -688598, -721802, 1181210, 2279080, 668829, 1371198, 1070055, 123112, 357728, 330816, 446077, -148540]
    f02 := #[1106211, -1840776, -1350767, -666659, 1788026, 806771, 2238003, 246621, 737800, -567315, -1668907, 1674366, 3564131, 1422576, 2327546, 146530, -275619, 662224, -41795, 497974, 693381]
    f10 := #[441942, 20673, -292408, -266493, 319995, 261377, 594467, -66899, 111350, -338887, -507837, 780085, 1669525, 968796, 1255240, 1338060, 30490, 216629, 584292, -96395, 42565]
    f11 := #[725487, -247404, -417572, -364052, 714999, 423595, 1185950, 124075, 409847, 9367, -836074, 790257, 1720121, 1097559, 1472087, 1223822, -41692, 409308, 503339, 166526, 167814]
    f12 := #[1518004, -753565, -1268171, -782246, 1122364, 618403, 1293783, -286765, 205636, -768051, -1625574, 960745, 1709721, 691963, 1265058, 741260, 21473, 381398, 233237, 446673, 714680]
    f20 := #[368602, -176337, -176819, -164454, 71636, 238989, 713813, 82817, 138340, -7428, -505515, 794859, 1713939, 905593, 1338698, 914924, 21058, 279339, 486657, -71993, 87843]
    f21 := #[560258, -160912, -196085, -194050, 351527, 241944, 925781, 257154, 253156, -27529, -836870, 681866, 1580707, 790786, 1305088, 782698, -72721, 439421, 432475, 171568, 277043]
    f22 := #[1739937, -617976, -1098528, -596773, 1055905, 498963, 1188506, -282392, 171928, -869723, -1733000, 866911, 1309601, 479519, 963536, 385096, -30639, 331209, 130662, 375968, 791570] }

/-- Trapezoid triangle certificate 26 (`kind = "ball"`, `verts = [[2, 2], [3, 2], [2, 3]]`). -/
def certTri26 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 2)
    v1 := (3, 2)
    v2 := (2, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209719, 822248, 801146, 731606, 635797, 995047, 860172, 676757, 708797, 537683, 460605, 1202735, 1079015, 906542, 886871, 701836, 514194, 714060, 525418, 367248, 252122]
    cwInt := #[209719, 822248, -63306, -271926, -559353, 645009, 898008, 372372, 203499, -44832, 33777, -201216, -374178, -78534, -300480, -158850, -148299, -39761, 54048, 36687, -44550]
    g0 := (-5215879, -1374780)
    g1 := (-6330845, -806703)
    g2 := (-6345683, -2609549)
    f00 := #[689103, 334157, -683067, -111907, 1010606, 633243, 1057124, -246978, 31736, -1442767, -2275029, 543049, 423865, 274880, -140328, -64276, 109855, 207810, 961439, 1885557, 1722699]
    f01 := #[899824, -74613, -879812, -172689, 1005887, 191381, 700135, -135099, 195275, -277177, -1243674, 1548421, 2607950, 1165617, 956322, 420011, -344968, 121920, -234473, -562494, 446320]
    f02 := #[1050071, -1583841, -917137, 332351, 904719, 498208, 890470, 1552167, -376528, -42409, 7802, 1431711, 2604785, 836123, 769387, -763269, -1944928, 369761, 503459, -648663, -236464]
    f10 := #[391074, -130618, -187345, -158369, 163482, 250326, 462596, 51856, 115401, -272696, 56392, 786155, 1460962, 871800, 871711, 805958, -82468, 113527, 189696, -223766, -193492]
    f11 := #[912396, -227179, -446300, -101824, 612934, 424043, 833405, 131428, 149102, -315020, -399384, 806797, 1378849, 804591, 789924, 514871, -198891, 162108, 199446, -55864, -157114]
    f12 := #[1446780, -556434, -715062, 19217, 389091, 368489, 510275, 70573, -209669, -563892, -186524, 749370, 1053517, 495433, 451129, 168828, -447553, -18806, 53576, -102951, -94498]
    f20 := #[351963, -232159, -126954, -113988, 33029, 261344, 532257, 96148, 125965, -115799, 26878, 773638, 1418296, 782794, 897954, 538128, -17985, 96377, 181227, -133444, -217282]
    f21 := #[762472, -115183, -261481, -25257, 433849, 315676, 715985, 156000, 80700, -340768, -381886, 734811, 1233258, 539503, 680690, 369260, -126142, 188366, 114245, -138294, -166027]
    f22 := #[1615384, -580401, -632860, 91825, 340092, 327052, 500294, 129368, -182761, -531278, -180061, 701832, 774615, 459089, 388759, 126863, -374375, -6918, -57936, -136236, -85389] }

/-- Trapezoid triangle certificate 27 (`kind = "ball"`, `verts = [[3, 1], [4, 1], [3, 2]]`). -/
def certTri27 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 1)
    v1 := (4, 1)
    v2 := (3, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[487413, 547680, 559234, 467871, 415603, 785967, 593757, 495692, 388825, 317550, 286589, 1022185, 844668, 760001, 574663, 487170, 401960, 315770, 226189, 153276, 96038]
    cwInt := #[487413, 547680, 34662, -239427, -396231, 645537, 685992, 411210, 2289, -109464, 9189, -205694, -270462, -92877, -163140, -148806, -99759, 5228, 17787, -51048, -64600]
    g0 := (-5218743, 615549)
    g1 := (-6349747, 1186062)
    g2 := (-6359635, -643281)
    f00 := #[635879, 167772, -611350, 194147, 737639, 662974, 976639, 535149, -260459, -1435730, -1554982, 544749, 96445, 63820, -616430, -1072320, -868043, 442889, 1855363, 2834220, 1551680]
    f01 := #[1037364, -175622, -1011136, 159804, 690503, 147264, 314861, -836, -37447, -240824, -563904, 1733931, 2720005, 1688593, 326689, -63091, -684060, -67496, -630607, -565254, 33041]
    f02 := #[1123180, -885498, -964696, 383683, 545771, 63056, 451032, 639056, -419002, 4937, 114916, 1627350, 2914516, 2387943, -58647, -916375, -1252637, 313764, -127229, -785818, -319468]
    f10 := #[396763, -108740, -200273, -61584, 107219, 270544, 298347, 29557, 23942, -191802, 13182, 792623, 1265449, 962421, 548469, 640716, 119541, 7758, -59041, -215972, -160417]
    f11 := #[1084804, -235068, -564174, 198172, 505914, 454572, 485804, 194628, -119054, -331898, -204777, 842956, 1126221, 788058, 310258, 185922, -127970, -3433, -124569, -302429, -205398]
    f12 := #[1336523, -434342, -664831, 259723, 335473, 408522, 330921, 128394, -268698, -370804, -41898, 821266, 884743, 731206, 107971, 54142, -219279, -133848, -243423, -325255, -201799]
    f20 := #[374242, -165335, -170305, -30272, 9232, 276550, 323505, 98348, 5923, -163730, 21119, 790453, 1297434, 939536, 541693, 544828, 103083, 11275, -41390, -144903, -189061]
    f21 := #[941261, -114028, -407339, 201795, 409396, 354658, 425751, 167440, -111868, -349132, -218431, 793575, 1025427, 644841, 312793, 166088, -82348, -1792, -118026, -257974, -196201]
    f22 := #[1495548, -492670, -658398, 293909, 304357, 389259, 327596, 175131, -250406, -363842, -30364, 801804, 770553, 654134, 115823, 92804, -232842, -127961, -213109, -266516, -204393] }

/-- Trapezoid triangle certificate 28 (`kind = "ball"`, `verts = [[4, 0], [5, 0], [4, 1]]`). -/
def certTri28 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 0)
    v1 := (5, 0)
    v2 := (4, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[573764, 462463, 483131, 365666, 365621, 720098, 478089, 477935, 256888, 258965, 256816, 967029, 745744, 745477, 424677, 428760, 424452, 107997, 116116, 116038, 107830]
    cwInt := #[573764, 462463, 62004, -290391, -290526, 648897, 550530, 549876, -35943, -59154, -35889, -206335, -183201, -183213, -109167, -205644, -108972, -28132, -72636, -72789, -28218]
    g0 := (-5220900, 2610324)
    g1 := (-6355794, 3177747)
    g2 := (-6355048, 1333452)
    f00 := #[626722, 142476, -603130, 444981, 445984, 665812, 801216, 797722, -896519, -1456206, -898834, 550993, 50812, 53677, -697759, -1555211, -691953, 1131028, 2812385, 2812796, 1132378]
    f01 := #[1091052, -509370, -1003974, 448785, 425100, 99548, 335659, 179818, -52856, -193035, 28586, 1721131, 2582494, 2684626, -596784, -854966, -263539, -217095, -534212, -616159, -296822]
    f02 := #[1090730, -510281, -1003507, 425319, 449325, 102443, 179690, 338397, 28688, -193899, -52488, 1717336, 2684768, 2574010, -265123, -857949, -600180, -298127, -612972, -534894, -217451]
    f10 := #[390282, -126515, -191800, 26376, 26840, 283559, 150665, 150389, 13167, -111384, 12981, 790224, 1091298, 1091265, 328390, 555934, 327270, -84535, -190554, -190800, -84852]
    f11 := #[1210383, -349134, -628637, 361096, 364749, 461149, 244206, 320124, -130486, -246434, -188056, 869534, 915921, 824498, -49265, 28290, -63315, -145500, -336375, -363606, -192696]
    f12 := #[1210356, -349102, -628300, 364405, 361102, 461191, 320104, 243800, -188285, -246398, -130301, 869793, 824506, 915050, -63059, 28078, -49897, -192715, -363543, -336502, -145672]
    f20 := #[392001, -122084, -194365, 81973, -23716, 282875, 129493, 167952, -1814, -116677, 32866, 790783, 1099335, 1090874, 332094, 567460, 323670, -80240, -184630, -194526, -101225]
    f21 := #[1059523, -257765, -544453, 363819, 318066, 421749, 218686, 300667, -123277, -248472, -197924, 834089, 908466, 815332, -22302, 34074, -73249, -140676, -344930, -374662, -199065]
    f22 := #[1359489, -444903, -720384, 411872, 360187, 502736, 333064, 272264, -170072, -240788, -133415, 908274, 850670, 933188, -49054, 37246, -86460, -194014, -371272, -346581, -153687] }

/-- Trapezoid triangle certificate 29 (`kind = "ball"`, `verts = [[1, 4], [1, 3], [0, 4]]`). -/
def certTri29 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 4)
    v1 := (1, 3)
    v2 := (0, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209717, 815075, 789226, 748915, 607487, 978534, 909848, 674564, 832879, 589361, 350120, 1186534, 1124690, 908970, 1033195, 781529, 475432, 953837, 679485, 399816, 199293]
    cwInt := #[209717, 815075, -77547, -198480, -622764, 645471, 1120692, 557556, 450372, 288204, -149337, -196465, -483744, -143484, -442197, -370146, -104073, -113130, -125622, 59364, 156319]
    g0 := (-6342590, -4545042)
    g1 := (-5225019, -3348743)
    g2 := (-5236803, -5126352)
    f00 := #[368897, -175468, -177715, -164928, 72886, 239132, 713142, 82960, 137799, -8482, -506294, 795203, 1715123, 905370, 1341262, 916810, 20693, 279900, 489008, -72061, 88081]
    f01 := #[560218, -160967, -196353, -195301, 351672, 242070, 926309, 255867, 253562, -27468, -836653, 682555, 1583071, 791296, 1308585, 786054, -72734, 440814, 435120, 172025, 276707]
    f02 := #[1739625, -618759, -1099209, -598702, 1056933, 499503, 1190219, -283670, 173123, -869005, -1734434, 867133, 1311501, 478758, 967334, 386973, -30004, 332999, 133029, 375211, 792479]
    f10 := #[635203, 177352, -562329, -266178, 994868, 579684, 1025250, -338017, 197615, -1101355, -1372961, 549665, 970279, 245425, 745571, 582910, -225514, 409946, 490498, 1102834, 590184]
    f11 := #[759349, 33561, -689254, -422702, 980422, 309299, 935764, -602585, 393756, -681221, -727036, 1179850, 2282177, 651774, 1377256, 1068516, 116557, 358421, 320029, 444402, -144817]
    f12 := #[1107278, -1837225, -1352571, -668560, 1785845, 808502, 2227370, 245938, 721371, -566960, -1669122, 1671784, 3579853, 1417121, 2362340, 163979, -274352, 682716, -28220, 496618, 693752]
    f20 := #[477348, -240122, -340203, -90908, 186933, 443221, 928507, 176371, 138536, -58962, -516417, 667493, 1807854, 1017475, 1492236, 1167638, 54019, 356646, 544193, -37807, 56583]
    f21 := #[521590, -81489, -323891, -169383, 356919, 226660, 794412, 111543, 211781, -150793, -818085, 496553, 1646248, 928222, 1389513, 886808, -64830, 431659, 482028, 180938, 272302]
    f22 := #[1683102, -631542, -1170703, -609702, 1055787, 557459, 1108667, -251518, 188983, -867681, -1680891, 845251, 1458832, 595748, 1023128, 502968, -7012, 426187, 228546, 376711, 756054] }

/-- Trapezoid triangle certificate 30 (`kind = "ball"`, `verts = [[2, 3], [2, 2], [1, 3]]`). -/
def certTri30 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 3)
    v1 := (2, 2)
    v2 := (1, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209726, 822248, 801080, 731621, 635787, 995047, 860205, 676658, 708954, 537732, 460513, 1202785, 1079133, 906287, 887004, 701972, 514049, 714368, 525622, 367315, 252083]
    cwInt := #[209726, 822248, -63504, -271881, -559383, 645405, 898512, 372234, 203880, -44568, 33561, -201364, -374373, -79131, -300858, -158298, -148122, -39879, 53955, 36855, -44343]
    g0 := (-6345621, -2609759)
    g1 := (-5215827, -1374988)
    g2 := (-5235316, -3192822)
    f00 := #[352075, -231858, -127203, -114076, 33747, 261047, 532077, 96353, 126572, -115755, 26341, 774055, 1418637, 781967, 898250, 538287, -17615, 95802, 181941, -133787, -216254]
    f01 := #[762329, -115615, -261696, -25648, 434257, 315896, 717092, 155894, 81457, -340135, -382528, 735134, 1234283, 539483, 680346, 370082, -126534, 188465, 114492, -137922, -165058]
    f02 := #[1615391, -580276, -633456, 90895, 340821, 327541, 500643, 128087, -182220, -532122, -181783, 701886, 774889, 458736, 389648, 126537, -373576, -6933, -57883, -135204, -84458]
    f10 := #[689026, 333971, -683015, -112557, 1011479, 632960, 1059125, -251656, 32931, -1440159, -2276591, 543383, 421874, 280215, -142602, -61965, 117541, 207467, 953914, 1883723, 1722275]
    f11 := #[899512, -75689, -878651, -172498, 1006743, 189111, 698942, -135188, 195496, -277211, -1242883, 1551489, 2611966, 1158551, 958144, 427631, -346741, 122277, -233476, -565298, 445784]
    f12 := #[1049824, -1584587, -917337, 331863, 905869, 503133, 889534, 1554681, -375577, -44842, 6305, 1425977, 2609075, 826030, 769997, -761361, -1945678, 369270, 507302, -646214, -235675]
    f20 := #[474514, -258041, -305281, -20669, 152813, 442682, 661243, 152038, 102648, -180864, 22619, 665698, 1582441, 941828, 957968, 791265, -53456, 146560, 249881, -213189, -176001]
    f21 := #[709611, -83571, -385613, -6730, 453047, 310448, 641740, 64974, 78681, -366666, -374774, 667215, 1292030, 723653, 787700, 497646, -207083, 166481, 162457, -170393, -144122]
    f22 := #[1554549, -600783, -741605, 83391, 366645, 391021, 460035, 115181, -178862, -526724, -174522, 745741, 981022, 533042, 473753, 143672, -362390, 28495, -25351, -158371, -92753] }

/-- Trapezoid triangle certificate 31 (`kind = "ball"`, `verts = [[3, 2], [3, 1], [2, 2]]`). -/
def certTri31 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 2)
    v1 := (3, 1)
    v2 := (2, 2)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[488819, 546285, 557920, 466677, 414355, 784902, 592599, 494298, 387950, 316487, 285496, 1021158, 843438, 758428, 573836, 486121, 400659, 315235, 225397, 152484, 94993]
    cwInt := #[488819, 546285, 34905, -238824, -395790, 646041, 685722, 409848, 2643, -109560, 9213, -206073, -271290, -93480, -162969, -147576, -99264, 5131, 17691, -50652, -64715]
    g0 := (-6361873, -642725)
    g1 := (-5218632, 615254)
    g2 := (-5234283, -1226026)
    f00 := #[376402, -159137, -172368, -28264, 14573, 277541, 315941, 89272, 5676, -160212, 22447, 790349, 1295389, 934976, 548267, 539417, 108580, 7844, -41991, -138856, -184810]
    f01 := #[940957, -114975, -414157, 201714, 412483, 360946, 428141, 163631, -112444, -352688, -219222, 802106, 1037256, 640516, 316650, 161066, -78112, -183, -115005, -250714, -194030]
    f02 := #[1494745, -494562, -667910, 292239, 306070, 396016, 324501, 168844, -250372, -369075, -32496, 812770, 766937, 659104, 112809, 94194, -227008, -124433, -208343, -260015, -202712]
    f10 := #[637469, 173051, -614398, 190493, 735421, 661910, 971430, 524990, -259842, -1432248, -1556864, 545696, 104373, 76023, -606684, -1049828, -852547, 441403, 1847900, 2819295, 1551999]
    f11 := #[1037187, -176282, -1011323, 159387, 691347, 153828, 318981, 3219, -37426, -242858, -563323, 1726757, 2708029, 1675829, 326862, -65549, -680473, -66709, -624000, -561662, 28938]
    f12 := #[1122516, -887601, -963497, 384161, 546841, 74506, 450363, 644906, -415389, 4577, 115089, 1613207, 2895872, 2364725, -57034, -915255, -1257324, 307308, -131954, -782296, -319464]
    f20 := #[529227, -114416, -388135, 126827, 227177, 469130, 383496, 71801, 768, -161263, 45202, 656657, 1335212, 1083634, 577513, 788632, 114094, 39622, -8125, -288066, -144044]
    f21 := #[862555, -160508, -620005, 247856, 472258, 465064, 421207, 149514, -108735, -339512, -204631, 772170, 1189134, 920691, 363618, 237263, -219045, -7144, -144981, -372248, -212158]
    f22 := #[1408118, -577823, -910955, 325470, 372308, 531501, 340884, 135931, -247306, -359755, -30591, 938923, 1067581, 875497, 145310, 17921, -283216, -117784, -271947, -401281, -216032] }

/-- Trapezoid triangle certificate 32 (`kind = "ball"`, `verts = [[4, 1], [4, 0], [3, 1]]`). -/
def certTri32 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 1)
    v1 := (4, 0)
    v2 := (3, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[569068, 466894, 487774, 373029, 368217, 724430, 484777, 474639, 263327, 263591, 255404, 963333, 737546, 730030, 444684, 437202, 425324, 115855, 125981, 124625, 99209]
    cwInt := #[569068, 466894, 62640, -281595, -296031, 647328, 545208, 513252, -47511, -64566, -42408, -213529, -224265, -200421, -63777, -142074, -66132, -21933, -51441, -46176, -29246]
    g0 := (-6350905, 1320032)
    g1 := (-5219503, 2598061)
    g2 := (-5219210, 738822)
    f00 := #[387441, -133801, -200851, 65741, -12889, 285781, 217830, 232999, -48309, -172645, -21385, 787824, 1091628, 1061891, 380468, 613084, 310127, -95862, -129812, -160102, -133633]
    f01 := #[1078966, -205030, -524299, 339887, 310829, 404781, 188391, 233983, -140594, -298341, -244447, 757949, 870733, 772603, 48904, 113350, -47704, -126219, -258263, -286667, -198329]
    f02 := #[1374939, -391971, -680728, 368794, 344185, 468826, 273605, 207764, -204853, -309417, -141522, 820594, 809948, 837564, 10964, 93437, -72437, -185641, -279145, -274184, -151060]
    f10 := #[641556, 189771, -611358, 390445, 434193, 624408, 656233, 647555, -812890, -1244634, -901521, 567401, 361197, 283202, -633904, -1003184, -630635, 1038309, 2436959, 2303584, 1111721]
    f11 := #[1104536, -476123, -1056631, 450620, 426552, 460685, 242512, 217151, -84625, -307754, 66756, 1304217, 2438190, 2145788, -455664, -565381, -210673, -203407, -472413, -534849, -353426]
    f12 := #[1102883, -466042, -1034324, 368067, 443362, 345426, 180577, 281414, 36667, -329425, -69281, 1389116, 2252147, 2373884, -236318, -529090, -596012, -254170, -522481, -400792, -214662]
    f20 := #[653226, 220862, -598886, 406414, 452934, 576403, 379938, 321792, -552449, -915294, -845379, 587903, 559370, 563854, -391603, -82328, -499918, 499042, 691602, 981460, 955101]
    f21 := #[949532, -393292, -968332, 467408, 371896, 592737, 298821, 244500, -129106, -412509, -5128, 1110318, 1969566, 1322404, -155547, -103098, 94517, -155340, -284206, -486596, -181127]
    f22 := #[1208067, -702722, -1193396, 499633, 540032, 766861, 589886, 418066, 94950, -454600, -92512, 1177512, 1662008, 2167102, 156473, -168170, -607614, -332479, -341869, -414764, -220328] }

/-- Trapezoid triangle certificate 33 (`kind = "ball"`, `verts = [[0, 5], [1, 5], [0, 6]]`). -/
def certTri33 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 5)
    v1 := (1, 5)
    v2 := (0, 6)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209723, 749138, 897568, 860783, 527484, 898239, 927227, 782484, 898900, 750179, 202765, 692362, 761079, 1002194, 791120, 1029266, 366821, 838308, 964945, 365416, 109695]
    cwInt := #[209723, 749138, 445290, 334935, -664962, -443277, -491916, 639420, -220584, 666300, -309195, -58789, -254499, 337407, -276714, 636438, -592542, -25181, 196797, -513282, 334714]
    g0 := (-6376247, -6384245)
    g1 := (-7287478, -5868342)
    g2 := (-7270579, -7167101)
    f00 := #[605097, 351907, 13987, 74717, 673635, 859889, 1407971, -1183832, 9264, -613467, -247713, -511133, -1197052, -29631, -619198, -778868, -2007491, 572461, -41511, -1711525, 401545]
    f01 := #[569359, 281828, -235261, -62782, 943731, 1113243, 2071405, -887723, 698558, -1198929, -1228989, -421001, -1063149, -233202, -1391566, -126897, -1134285, -204328, 33555, -1676771, 1110188]
    f02 := #[969821, -3289923, -2354126, -2217769, 3690811, 4743111, 6834047, -10858, 4131621, 238891, -3694029, -1240200, -637563, 1718442, -337570, 3660813, -729393, -584504, 1768088, -1040873, 1839116]
    f10 := #[460659, 309050, -37957, 13782, 571039, 869037, 1414133, -1397230, -483135, -316092, -212598, -318753, -1930790, -70854, 403777, -154103, -347217, 1126717, -307344, -1390719, 130610]
    f11 := #[617589, 213745, -7471, -59185, 1037513, 301333, 2590452, -909303, 804748, -1163642, -1110570, 1013130, -1667586, -1164059, -2174902, -326416, -792962, -283618, -106714, -1616068, 886990]
    f12 := #[1019404, -3256038, -2294704, -2339320, 3696454, 4697765, 6387229, 327799, 3946838, 296050, -3820680, -1183833, 729022, 460423, 428215, 2999649, -979767, -293732, 1765518, -988779, 1929225]
    f20 := #[414926, 148219, 97069, -7894, 672508, 779905, 830127, -1132386, 959626, -750115, 96767, -304859, 118099, -1005888, -178222, -1075290, -91946, -312903, -1661750, 557206, -572213]
    f21 := #[277874, -288984, 59796, 228124, 913429, 1708232, 1414296, -849440, 818163, -467988, 131848, -1012715, -749158, -1326667, -229417, -1417359, 290591, -185475, -2923343, 917947, -844024]
    f22 := #[1251048, -2910964, -2690935, -2174007, 3608235, 4054572, 5961310, 507988, 1235046, 51392, -4295813, 145747, 1941150, 464430, 4643055, 641701, -814546, 3882387, 820666, -507352, 2270749] }

/-- Trapezoid triangle certificate 34 (`kind = "ball"`, `verts = [[1, 4], [2, 4], [1, 5]]`). -/
def certTri34 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 4)
    v1 := (2, 4)
    v2 := (1, 5)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209722, 783678, 893827, 740777, 566298, 901868, 1035283, 796834, 888506, 590577, 266687, 688992, 1207684, 1021855, 1146629, 924944, 459616, 1071809, 763816, 357145, 138937]
    cwInt := #[209722, 783678, 330447, -128703, -652140, -306324, 1106142, 722322, 571890, 403080, -246693, -118809, -59991, 289779, -662220, -483156, -473982, -155056, -125010, -3003, 254092]
    g0 := (-6394480, -4620730)
    g1 := (-7292208, -4104888)
    g2 := (-7296601, -5739818)
    f00 := #[789613, 964187, -214597, -640340, 336013, 442588, -1451515, -1850308, 336297, 26979, -497561, -231503, 3323578, 1098233, 1612120, 915231, -1541839, 574277, 962915, 77579, 465225]
    f01 := #[502910, -392634, -1112255, -154181, 1427580, 4391255, 1782508, -895560, 418228, -746436, -1246619, -3244643, 245452, 331681, 1506394, 260609, 1617315, 472493, -12085, 358477, 310162]
    f02 := #[1120609, -2383871, -2814420, -860746, 2650083, 5439051, 3352185, 835847, 452300, -916418, -2730894, -1995904, 1350423, 1301693, 4990854, 472119, -918407, 1692118, 549531, 399768, 1291970]
    f10 := #[425755, 206982, 92364, -353418, 521525, 627553, 241723, -1376241, 933341, -17226, 93717, -158693, 502426, 234461, -85133, 907174, -662043, -257692, 896237, 220635, -253722]
    f11 := #[665710, -66726, -851252, -443761, 1238572, 1957442, 863342, -665476, 498830, -415428, -1163652, -254155, 2487217, -1395085, 2527838, 1179594, 1592433, 486973, -394061, 397740, 176649]
    f12 := #[1273808, -2019753, -2687671, -1140317, 2458048, 4310907, 2933964, 442934, 71756, -877965, -2853450, -967307, 4264548, 1190499, 4294938, -16039, -627695, 2261197, 623733, 490505, 1387059]
    f20 := #[319141, -61610, 52707, -64240, 11985, 773286, 381186, 402047, -72672, -270068, -86393, -107234, 1031895, 34823, 1612458, 927425, 146619, 448072, 852280, -256430, -162882]
    f21 := #[465023, -82986, -353434, -227104, 445599, 683922, 1108378, 161064, 219647, -329354, -1002142, 564372, 2078387, 749773, 1895144, 1214677, -329226, 622680, 652139, 164499, 433882]
    f22 := #[1722964, -1169592, -2006145, -996176, 1965564, 1253765, 2531733, 107203, 531836, -1140820, -2905034, 588438, 2020877, 878043, 2031513, 549712, -859582, 786259, 319454, 425104, 1463143] }

/-- Trapezoid triangle certificate 35 (`kind = "ball"`, `verts = [[2, 3], [3, 3], [2, 4]]`). -/
def certTri35 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 3)
    v1 := (3, 3)
    v2 := (2, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209717, 796502, 900477, 715522, 586470, 910110, 1023311, 811098, 761607, 543448, 320605, 720801, 1232264, 997916, 1070000, 854101, 532556, 848134, 605319, 351634, 188216]
    cwInt := #[209717, 796502, 311925, -242940, -630096, -283026, 1222884, 723918, 381195, 227748, -167499, -104600, -13482, 169596, -609630, -706734, -399990, -86623, -66516, 108279, 189309]
    g0 := (-6400310, -2729891)
    g1 := (-7272368, -2238737)
    g2 := (-7276206, -3982825)
    f00 := #[746055, 821384, -107857, -505358, 303999, 382273, -1303984, -1921407, 299857, 375770, -201468, -178289, 2863687, 1365615, 277414, 253284, -1313145, 558522, 839209, 532040, 195656]
    f01 := #[588040, -665594, -1377096, 106565, 1325594, 4512873, 1471822, -466124, 250868, -703879, -242731, -2911870, 1513412, 444988, 1378837, 635583, 1457073, 260177, 39963, 19920, -677296]
    f02 := #[1077673, -2064746, -2625751, -173565, 2142044, 5616717, 2282325, 784361, 204935, -1678627, -2120313, -2433742, 1634404, 978404, 3505012, -229822, -415825, 757847, 419462, 1410776, 921009]
    f10 := #[451581, 277597, 14071, -239798, 489898, 729231, 43415, -1094427, 555226, -114584, -171157, -210135, 63453, -392366, -22490, 648587, -210507, -489, 1074591, 641882, 3085]
    f11 := #[709437, -457335, -1096380, -97600, 1190056, 2047542, 1026540, -145062, 321054, -330820, -204413, 223983, 2644964, -307629, 1918784, 974023, 723057, 262619, -363772, -80599, -778706]
    f12 := #[1251557, -1632961, -2493394, -463266, 1860777, 3691608, 2221635, 714867, -203622, -1639783, -2151615, -226927, 3822546, 1062478, 2559679, -364295, -555315, 1288437, 625232, 1514021, 973932]
    f20 := #[287398, -160007, 88308, -92099, 5409, 721602, 401824, 583160, -20971, -223959, -40607, -48808, 1011159, 172714, 1204881, 815444, 182682, 264382, 589569, -246786, -148117]
    f21 := #[601193, -201200, -486142, -117832, 605332, 728470, 1168582, 554554, 198457, -316019, -1084966, 414966, 1925022, 926234, 1326219, 950249, -260504, 337719, 475561, 322042, 423842]
    f22 := #[1672898, -888533, -1748574, -444654, 1360067, 1084484, 1686408, 172435, 25526, -1228987, -2070694, 498780, 1653498, 763801, 1226736, 265148, -660224, 262343, 225950, 724045, 968712] }

/-- Trapezoid triangle certificate 36 (`kind = "ball"`, `verts = [[3, 2], [4, 2], [3, 3]]`). -/
def certTri36 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 2)
    v1 := (4, 2)
    v2 := (3, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[210191, 804500, 904601, 697556, 606014, 926738, 984367, 812687, 650319, 509076, 419868, 746670, 1191238, 1003595, 970522, 792840, 613612, 632799, 479159, 349398, 247746]
    cwInt := #[210191, 804500, 300303, -320832, -595458, -233892, 1120260, 639432, 179121, 60036, 37020, -124241, -5928, 186597, -459954, -657714, -358503, -29990, 21942, 49386, 1684]
    g0 := (-6398804, -760892)
    g1 := (-7255582, -293361)
    g2 := (-7259563, -2082296)
    f00 := #[736340, 788966, -134385, -412151, 309044, 446327, -1094306, -1708710, 515610, 207998, -558776, -181138, 2160546, 1345936, -422896, -62608, -1276007, 169986, 790207, 1220946, 754295]
    f01 := #[744593, -710323, -1658365, 339215, 1243824, 4372072, 969552, 228079, -623, -550525, -663724, -2308169, 1919962, 55262, 1275457, 734027, 1004639, 95688, -132072, -638435, -102106]
    f02 := #[942137, -2032913, -2025803, 612419, 1372601, 4928448, 1300536, 1272361, -259872, -896954, -541228, -2223831, 1795103, 1191007, 1510815, -877036, -911842, 224583, 699657, 268730, 58070]
    f10 := #[430672, 200985, 39661, -67078, 512089, 732329, -138606, -702571, 456417, 260550, -588545, -185314, 721, -664226, -348319, -379307, -194118, 30702, 508299, 938232, 650437]
    f11 := #[875697, -459604, -1501469, 148372, 1135776, 2469360, 840118, -57546, 17127, -643337, -705310, 88159, 2640621, 861226, 1337403, 698659, 345093, 110236, 3594, -504686, -87533]
    f12 := #[1109656, -1624034, -1851271, 245991, 1075218, 2779097, 1062478, 1265603, -67423, -735810, -496180, 279381, 3413307, 1289028, 1531469, -432895, -1169880, 100672, 548829, 247375, 60169]
    f20 := #[303322, -131415, 81002, 3647, 19039, 718758, 296042, 415474, -46792, -158522, 301954, -37727, 697952, 110353, 796184, 773310, 322101, 165609, 298405, -238083, -193164]
    f21 := #[747309, -294752, -741459, 119289, 670358, 891406, 990226, 579708, 20387, -434939, -610932, 527244, 1666752, 1002770, 933712, 611778, -203582, 132028, 237382, 17051, -11030]
    f22 := #[1491171, -991834, -1414194, 146084, 648627, 1076938, 1126751, 425930, -268397, -718670, -511993, 526665, 1397033, 969324, 687782, 142669, -561453, -3870, 115923, 200788, 112283] }

/-- Trapezoid triangle certificate 37 (`kind = "outer"`, `verts = [[4, 1], [5, 1], [4, 2]]`). -/
def certTri37 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 1)
    v1 := (5, 1)
    v2 := (4, 2)
    rNum0 := 24
    rNum1 := 18
    rNum2 := 17
    bwInt := #[73509, 943273, 684296, 948601, 1012156, 5509, 440878, 556237, 684501, 767927, 828061, 88166, 10017, 6475, 87823, 108869, 151397, 136976, 130040, 127677, 123161]
    cwInt := #[73509, 943273, -776931, 15984, 206649, -1259430, -1492476, -1181652, -808284, -1497342, -758934, 1181254, 1490016, 977901, 479373, 273642, -71409, -13997, -372690, -619794, -267827]
    g0 := (-6875286, 1334217)
    g1 := (-7978099, 1898608)
    g2 := (-7973841, 33385)
    f00 := #[-27744, -1629554, 2379063, 1008372, 569978, -567416, -1057388, -944424, 538926, 1733826, 1790518, -387752, 249936, 945929, -586037, -928436, -1760949, -946331, -3742134, -4769799, -2012477]
    f01 := #[91909, -3524738, 3306173, 1645073, 1111162, -874584, -3843072, -3676712, -1619043, -2150841, 102485, -759216, -124973, -1137095, -601880, -2071071, -2430494, -1229671, -4680975, -6424176, -2946467]
    f02 := #[117286, -4596677, 3939800, 2172474, 1938072, -506022, -4082720, -5930310, -2558381, -5236200, -1998209, -1707580, -1369502, 353198, -1671070, -2429398, -1596909, -2001809, -6331765, -7497688, -3148983]
    f10 := #[-38669, -1247018, 2106574, 1517047, 1291542, -383796, -1879320, -1743795, -1124512, -2721561, -484345, -278766, 80309, -398531, 64970, -5592, -1043801, -348620, -1036630, -1639146, -1386818]
    f11 := #[96670, -3719024, 3348208, 1734388, 1792652, -163175, -2131627, -2571127, -1975659, -3534911, -1782739, 91445, 84800, -189780, -481441, -695787, -1241099, -847105, -2756113, -3681333, -2570603]
    f12 := #[401061, -3803910, 2117994, 1612454, 1925801, -624503, -2348089, -4315241, -2450510, -4500909, -2166362, -192679, -128374, -1015507, -686831, -1042118, -3238212, -2071361, -3649769, -4534760, -2371708]
    f20 := #[-39760, -1254585, 2120387, 1488168, 1421272, -371801, -1699405, -1946785, -1002576, -2922328, -790757, -280599, 32963, -372189, -21113, -45279, -778550, -419912, -956775, -1445702, -1378872]
    f21 := #[109217, -3076441, 2732076, 1610788, 1827400, -126720, -1887978, -2648445, -1654291, -3341333, -1907328, 127478, 68748, -218967, -493941, -602293, -1099984, -758085, -2357862, -3122344, -2450281]
    f22 := #[453267, -4212294, 2238165, 1702613, 2052949, -694894, -2317056, -4619350, -2405489, -4863203, -2559145, -216810, -166863, -926639, -644359, -895523, -3198705, -1996686, -3289023, -4335186, -2458542] }

/-- Trapezoid triangle certificate 38 (`kind = "ball"`, `verts = [[5, 0], [6, 0], [5, 1]]`). -/
def certTri38 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 0)
    v1 := (6, 0)
    v2 := (5, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[537110, 480887, 624000, 368236, 363807, 674483, 637913, 631093, 257071, 255084, 251256, 528092, 848652, 843550, 576164, 556767, 563765, 109504, 110489, 107652, 99326]
    cwInt := #[537110, 480887, 429339, -337953, -351240, -277890, 759384, 745038, 4458, 23568, 13587, -104244, 101076, 113403, -231444, -553002, -236850, -37888, -112074, -116427, -43908]
    g0 := (-6403219, 3192366)
    g1 := (-7251220, 3616047)
    g2 := (-7251463, 1790209)
    f00 := #[655581, 528813, 54009, -19265, 2431, 377711, -1152433, -1106682, 304643, 607356, 249398, -160385, 1716019, 1636094, -1779964, -1349488, -1852422, 505930, 1487910, 1517741, 550803]
    f01 := #[966142, -1034724, -1973588, 796816, 817320, 4791297, 212573, 399500, -174432, -373926, -184509, -2508326, 2529239, 1218998, 288201, -57979, 710548, -172719, -495721, -505156, -198120]
    f02 := #[951070, -1068400, -1931025, 778021, 806212, 4674341, 419673, 218476, -156363, -323776, -154876, -2421461, 1261192, 2566028, 698343, -139108, 206563, -182002, -517403, -503239, -182261]
    f10 := #[374635, 20722, 165237, 204504, 224664, 742648, -299770, -268596, 311718, 489096, 255266, -217288, -580842, -666265, -739080, -303684, -744457, 340319, 1062119, 1067656, 382968]
    f11 := #[1066303, -864862, -1693509, 676830, 662632, 2614054, 101070, 384525, -172308, -350521, -41359, 244795, 2823631, 2032636, 170575, -37420, 93072, -165883, -461565, -577189, -296921]
    f12 := #[1061988, -863273, -1677227, 618621, 664656, 2496833, 409815, 132486, -80671, -370998, -153662, 361462, 2041281, 2805345, 128283, -58742, 73597, -227738, -479074, -409165, -173102]
    f20 := #[377654, 34812, 148501, 173880, 178875, 739164, -254451, -388210, 364328, 619562, 301882, -206140, -407959, -598306, -575915, 375578, -405553, 223879, 596811, 776083, 419550]
    f21 := #[966117, -627295, -1498458, 597054, 531379, 2275859, 26846, 308028, -175756, -425226, -108491, 246028, 2551129, 1495448, 278870, 55088, 49967, -149830, -390859, -515986, -170004]
    f22 := #[1185215, -1026703, -1844771, 684800, 699847, 2712059, 627327, 232387, 9336, -345215, -140058, 370570, 1842746, 2646173, 286851, 27901, -64899, -261929, -468458, -505963, -194715] }

/-- Trapezoid triangle certificate 39 (`kind = "ball"`, `verts = [[1, 5], [1, 4], [0, 5]]`). -/
def certTri39 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 5)
    v1 := (1, 4)
    v2 := (0, 5)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209725, 787805, 845965, 754644, 569560, 951911, 995008, 747225, 916204, 612835, 265457, 982577, 1145649, 1003889, 1145332, 915060, 431280, 1104304, 810007, 367773, 135585]
    cwInt := #[209725, 787805, 174480, -99483, -654735, 143358, 1093224, 717030, 584163, 458616, -257574, -123066, -412527, 93639, -580320, -345864, -394041, -168181, -122472, -52185, 260089]
    g0 := (-7071344, -5835240)
    g1 := (-6398698, -4633295)
    g2 := (-6382429, -6295875)
    f00 := #[403261, 112326, -123848, -188320, 621470, 701097, 800834, -617321, 674345, -1074882, 178797, 116727, 442965, -2252140, 459415, 1174508, 733830, -10576, 949812, 516700, -572212]
    f01 := #[597022, 305672, -501571, -437978, 710871, 233785, 233009, -947421, 436907, -695686, -347935, 1128231, 3164781, 605129, 2383391, 1023614, 107101, 477312, -918836, 989590, -476710]
    f02 := #[1476685, -1817066, -2606593, -1554030, 2453081, 1327418, 4298722, 147549, 254952, -984299, -3222504, 3921581, 3849638, 1121687, 4156381, 222172, -327596, 3195690, 328333, 719912, 1618024]
    f10 := #[695867, 719757, -419051, -540600, 567310, 477903, 206912, -1250495, 263556, -601902, -954783, 205878, 1510458, 865083, 1003590, 1530362, -1078851, 396004, 1133680, 90626, 608935]
    f11 := #[626071, -16602, -816039, -462984, 1236782, 1766942, 1442267, -803222, 530938, -505135, -1484075, -251358, 1651602, 394098, 1703296, 601465, 1172539, 492073, -104180, 211853, 619412]
    f12 := #[1135924, -2337665, -2352098, -1124847, 2615609, 3629315, 3383214, 701934, 486083, -524896, -2713710, -352947, 2302825, 1275062, 4122209, 540757, -925960, 1933457, 784009, 12091, 1294536]
    f20 := #[411813, -114981, -83446, -78232, 65436, 572834, 963274, 129591, 62302, -272186, -261651, 216247, 1576772, 490591, 1782327, 1237085, 80795, 597501, 771775, -164976, -68056]
    f21 := #[435296, 15665, -271752, -235007, 318549, 283879, 845629, 39311, 197903, -263218, -922559, 224128, 1785298, 1002481, 1964815, 1215816, -239610, 688242, 665691, 56031, 351984]
    f22 := #[1715066, -1087377, -1828981, -1126021, 1928821, 1087810, 2281659, -9632, 590748, -907849, -2871830, 981183, 2085136, 888380, 1929605, 707920, -617727, 868788, 348824, 261466, 1451413] }

/-- Trapezoid triangle certificate 40 (`kind = "ball"`, `verts = [[2, 4], [2, 3], [1, 4]]`). -/
def certTri40 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 4)
    v1 := (2, 3)
    v2 := (1, 4)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[209718, 800074, 861630, 726432, 589397, 956984, 981413, 774920, 788986, 559223, 313666, 969771, 1183555, 1012175, 1069048, 835704, 500129, 887389, 640603, 360471, 181507]
    cwInt := #[209718, 800074, 184668, -220926, -632031, 101394, 1160550, 743802, 408588, 260808, -195162, -116365, -259911, 53802, -505032, -614802, -369081, -100347, -73926, 100533, 208626]
    g0 := (-7085736, -4070952)
    g1 := (-6407907, -2746836)
    g2 := (-6406608, -4518205)
    f00 := #[389791, 60426, -87070, -131623, 655060, 786461, 744225, -471048, 826141, -757188, -147275, 26709, -382874, -2224879, -39033, 979830, 560238, -390206, 1348299, 822307, -145188]
    f01 := #[697524, 93363, -765250, -278081, 784137, 273746, 213211, -501382, 269753, -506631, -254677, 1784398, 3284697, 873232, 2276300, 697409, 131028, 306485, -325340, 190001, -601831]
    f02 := #[1448118, -1482170, -2527119, -807634, 1873026, 1343452, 3046759, 525040, 126698, -1589172, -2471236, 3591183, 3948478, 1422269, 2432856, -120162, -474863, 1425933, 499939, 1431135, 1166365]
    f10 := #[700672, 722213, -364053, -479257, 502876, 451266, -90707, -1319438, 385489, -453018, -863112, 174286, 1519311, 1053145, 147855, 1175458, -1044323, 210214, 1016208, 783286, 556598]
    f11 := #[664586, -437788, -1063278, -119296, 1192001, 2444440, 1143388, -228344, 350985, -415363, -338700, -518899, 2261368, -326380, 1672198, 844310, 1649912, 289034, -166127, -18982, -581671]
    f12 := #[1103146, -1986880, -2312915, -349974, 2139113, 3815802, 2402839, 916099, 5365, -1559655, -2196280, -702115, 2843320, 1275454, 2866120, -899535, -708747, 1160962, 632599, 1318204, 973648]
    f20 := #[378764, -208333, -12257, -111902, 2859, 597792, 729595, 365832, 50489, -150522, -195725, 177240, 1551287, 635691, 1354693, 1053201, 112727, 341599, 599505, -142354, -78673]
    f21 := #[575629, -104694, -396728, -169589, 494881, 440781, 951112, 409314, 218781, -314930, -1089011, 433859, 1763410, 1033117, 1428337, 961535, -198723, 358853, 492631, 307104, 417664]
    f22 := #[1674485, -783864, -1639414, -541861, 1376526, 901534, 1519034, 158154, 94404, -1149790, -2144308, 750661, 1696971, 858855, 1182408, 403622, -498016, 377805, 286142, 668461, 1008316] }

/-- Trapezoid triangle certificate 41 (`kind = "ball"`, `verts = [[3, 3], [3, 2], [2, 3]]`). -/
def certTri41 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 3)
    v1 := (3, 2)
    v2 := (2, 3)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[210349, 806047, 884407, 703938, 605130, 941863, 968315, 792956, 676012, 520974, 398927, 904169, 1163572, 997550, 976266, 788959, 572101, 680072, 512239, 360021, 235551]
    cwInt := #[210349, 806047, 235080, -306327, -602751, -62712, 1116102, 656796, 222549, 107718, -15858, -74246, -144648, 113016, -450420, -635148, -372354, -42197, 3714, 81891, 48113]
    g0 := (-7137491, -2165079)
    g1 := (-6406226, -791917)
    g2 := (-6399210, -2608538)
    f00 := #[391142, 58813, -30774, -11398, 670838, 857617, 469387, -225485, 611096, -339997, -637531, -113637, -911830, -2142753, -64622, 404482, 199232, -218066, 897126, 706894, 496065]
    f01 := #[784346, -170457, -1065491, 18229, 812385, 734776, 403826, -56482, 61514, -527920, -267316, 1868713, 2944306, 1089223, 1617139, 426264, -115750, 142905, -117185, -244452, -431014]
    f02 := #[1308890, -1482993, -2031741, -14107, 1126633, 1244529, 1724699, 1294290, -93560, -1143183, -901917, 2865680, 3697254, 1548679, 1473419, -211051, -1228970, 480681, 501594, 720847, 290925]
    f10 := #[704439, 710270, -264610, -352292, 455203, 497555, -447195, -1011285, 344095, -379318, -971686, -255, 1350170, 528782, -323977, -194723, -1153164, 254089, 1093783, 1654992, 831611]
    f11 := #[760263, -672081, -1437662, 215176, 1175127, 3243349, 974867, 255019, 94570, -372534, -340578, -963967, 2267710, 49415, 1289931, 1105838, 672146, 122078, -171184, -865285, -352405]
    f12 := #[976039, -1918211, -1841566, 358613, 1461522, 3357085, 1539803, 1312244, -164971, -1245724, -852406, -582961, 2903356, 1488720, 959528, -1058002, -1048621, 335857, 1000195, 695008, 230124]
    f20 := #[397414, -187698, 67676, -59421, 69576, 641369, 540772, 382082, 49767, -65200, 180854, 41928, 1087113, 472520, 940129, 870618, 210254, 196297, 383828, -145050, -176491]
    f21 := #[715867, -230093, -644707, 31616, 635328, 688881, 935605, 503218, 76154, -383342, -721593, 496904, 1617395, 999967, 982094, 669917, -168886, 168069, 296640, 133518, 67681]
    f22 := #[1489510, -874298, -1396057, -21514, 768074, 881223, 1051829, 401733, -204270, -818511, -833710, 625961, 1379140, 942435, 708624, 215834, -517246, 60729, 166434, 358843, 287774] }

/-- Trapezoid triangle certificate 42 (`kind = "outer"`, `verts = [[4, 2], [4, 1], [3, 2]]`). -/
def certTri42 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 2)
    v1 := (4, 1)
    v2 := (3, 2)
    rNum0 := 23
    rNum1 := 19
    rNum2 := 17
    bwInt := #[140265, 876501, 794903, 780910, 941268, 94761, 249050, 609794, 225792, 574967, 734003, 141943, 38742, 5536, 64839, 8571, 221749, 85318, 47974, 136114, 107851]
    cwInt := #[140265, 876501, -244794, -286773, 194301, -1855632, -2701572, -1499256, -1378581, -1624260, -816096, 1365868, 2820288, 1037280, 2463507, 1292040, 207288, 874171, 896505, 117366, -146855]
    g0 := (-7880052, -3007)
    g1 := (-6815265, 1302318)
    g2 := (-6795936, -569144)
    f00 := #[-56617, -1362580, 2068557, 2371055, 1805303, 53699, -1893984, -2044084, -2327483, -3906721, -1472678, -379526, -491488, -466088, 83415, -137137, -615477, 211620, -353976, -746272, -1484024]
    f01 := #[208429, -2751882, 2126774, 2466931, 1997420, -408677, -2832370, -3321635, -3431955, -5221878, -2969110, -172087, -54265, -402284, 402632, -224647, -791995, 1626326, 1395588, -573365, -1599980]
    f02 := #[681626, -3426631, 1070019, 1536086, 2117862, -1023173, -2894944, -5033501, -3899671, -5939252, -2981311, -471280, -368123, -963391, -408015, -434025, -3027615, -340219, -554577, -2022038, -1732232]
    f10 := #[-54995, -1757111, 2304611, 2130925, 810496, -64781, -1390688, -562301, -1633817, -1114102, 1157542, -600962, -258200, 368216, 1060526, 52421, -319830, 910574, 776685, -2337402, -1864964]
    f11 := #[293290, -2847024, 2366608, 2560561, 722469, -1891615, -5356415, -4215774, -3781341, -5042739, 265268, -1130307, -1463191, -1053942, 501384, -1294631, -2708709, 1194455, 1010750, -2085057, -2053420]
    f12 := #[250660, -4167952, 3356469, 2631838, 2099240, -1855981, -3761831, -6074855, -3081581, -7676517, -2534403, -859214, -1288861, -2480222, -796319, -2197252, -2427024, 421972, -886525, -3432366, -2519139]
    f20 := #[-72934, -1868937, 2548641, 2640312, 1632789, -71489, -2014382, -1602260, -2311241, -3150638, -592899, -475696, -810815, -476785, 228112, -239845, -1436243, 504657, 40716, -1873067, -1721148]
    f21 := #[187801, -2604909, 1821645, 2361199, 1589171, -452714, -3027466, -3190169, -3181284, -5070424, -2282677, -238079, -38418, -436557, 1083380, -193480, -1748912, 1218760, 1671749, -1331353, -1905015]
    f22 := #[372648, -4289152, 2337509, 2142839, 1986190, -823102, -2786450, -4628294, -3269263, -5766623, -2716654, -440835, -406125, -1360573, -159066, -1349369, -3657605, 123926, -668021, -3282453, -2499012] }

/-- Trapezoid triangle certificate 43 (`kind = "ball"`, `verts = [[5, 1], [5, 0], [4, 1]]`). -/
def certTri43 : TriCertData3D :=
  { isOuter := false
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 1)
    v1 := (5, 0)
    v2 := (4, 1)
    rNum0 := 16
    rNum1 := 16
    rNum2 := 16
    bwInt := #[516015, 501930, 642368, 394662, 376114, 687138, 661912, 631845, 284604, 271164, 260327, 562727, 852478, 834565, 599712, 572527, 548621, 149890, 133303, 118785, 101695]
    cwInt := #[516015, 501930, 421314, -321804, -377448, -287004, 760872, 691758, -8370, 13908, 30087, -73513, 56952, 127971, -236862, -487080, -248190, -21866, -90363, -116730, -52874]
    g0 := (-7236246, 1752243)
    g1 := (-6401229, 3161149)
    g2 := (-6399560, 1309242)
    f00 := #[378606, 28580, 159994, 200355, 270839, 755744, -343099, -279329, 318157, 586926, 104232, -222801, -540780, -1093465, -481077, -390866, -551993, 254194, 889624, 944200, 517168]
    f01 := #[998452, -542575, -1606619, 549168, 611860, 2486706, 178543, 107367, -213464, -572222, -231746, 247321, 2358292, 1865093, 311705, 114521, -13081, -116490, -281861, -344851, -212177]
    f02 := #[1158507, -1081987, -1761898, 621124, 690981, 2382206, 448943, 376635, 62152, -168322, -85107, 859178, 2376411, 2636013, 264172, 34483, -281556, -293573, -655411, -541536, -211503]
    f10 := #[635288, 463323, 86789, 2160, 72080, 382086, -1171510, -919645, 359917, 486308, 231588, -155564, 1630696, 1251738, -1198848, -2634823, -1725180, 394731, 1428141, 1537380, 533505]
    f11 := #[970981, -1045974, -1925342, 813206, 895920, 4755217, 284171, 313608, -223019, -352560, -128822, -2429108, 1982786, 1768418, 376803, 718071, 28759, -139321, -563326, -662416, -298128]
    f12 := #[953333, -1041057, -1833873, 705549, 772942, 4212734, 460078, 186846, -267411, -384878, -134444, -2007324, 2155107, 2401867, -148368, 301777, 122414, -20120, -293211, -400385, -185851]
    f20 := #[529434, 142819, 154704, 74547, 100450, 711474, -600555, -644019, 486721, 719254, 389492, -342177, 323651, 178628, -19844, 475956, -162998, 125723, 493459, 585750, 419653]
    f21 := #[923588, -633936, -1494111, 619947, 625180, 2602559, 194948, 324054, -213559, -455891, -129208, -236953, 1748363, 1260696, 332790, 221139, -34626, -116611, -400189, -468259, -217307]
    f22 := #[1135183, -1028061, -1755951, 646289, 694023, 2864422, 620514, 278576, -87546, -327028, -109620, -223281, 1537842, 1955035, 179858, 121922, -194401, -121465, -412170, -460534, -200268] }

/-- Trapezoid triangle certificate 44 (`kind = "outer"`, `verts = [[0, 6], [1, 6], [0, 7]]`). -/
def certTri44 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 6)
    v1 := (1, 6)
    v2 := (0, 7)
    rNum0 := 33
    rNum1 := 31
    rNum2 := 17
    bwInt := #[19828, 909877, 5246, 5262, 814657, 5269, 5277, 5274, 5283, 5266, 338238, 53035, 127477, 54863, 106867, 5429, 5335, 107638, 53481, 5314, 63549]
    cwInt := #[19828, 909877, -2713893, -2713845, -285660, 2713962, 5427876, 571488, 2713908, 571344, -1143597, -856911, -2347407, -137046, -2409231, -570600, 1143696, -802302, -141090, 1143729, 582929]
    g0 := (-8300102, -8221541)
    g1 := (-9273518, -7592073)
    g2 := (-9203331, -9147259)
    f00 := #[9960, -989666, 2902343, 2922642, 1403231, -2792742, -5535053, -3352960, -3344527, -3164746, -1582053, 1048920, 2544190, 1778599, 2997348, 2597110, 3357359, 1673273, 1781639, 2799915, 1996913]
    f01 := #[15398, -937320, 2532856, 2564152, 1288153, -2599621, -4451819, -2558120, -2510261, -2883523, -1901956, 1430475, 2698443, 2020284, 1989443, 1819855, 2036671, 934700, 1150471, 3377761, 2640527]
    f02 := #[200246, -6467799, 10565477, 9178576, 3590238, -1255908, -2115607, -3404884, -664484, -4118363, -9863604, 1107653, 1067030, -3336129, 689108, -1754158, 2532028, 6121, -2370857, 3790343, 4596030]
    f10 := #[22406, -521330, 1508936, 1618991, 1616517, -1232464, -1574315, -2389834, -1369790, -1610429, -2191830, 222454, -265844, 409556, -65443, -84089, 917155, -99010, -90816, -226017, 619494]
    f11 := #[72524, -1028254, 2036293, 2236765, 2261903, -859605, -1416224, -1529522, -1633103, -2391133, -2920158, -203376, -69785, -86810, -159464, -74444, -240509, 444129, 218378, 529743, 779825]
    f12 := #[387973, -5903684, 7636673, 4631081, 3523091, 749485, 11572, -1505132, 973429, -607230, -10282601, 330589, 86535, 584094, 97907, 153399, -249496, 714785, 918083, 752326, 5528505]
    f20 := #[60680, -387430, 828827, 880248, 1490326, -555632, -674353, -865312, -611060, -413078, -2656021, 157093, -142569, -236177, -32322, -146319, 691811, -17410, -139538, -10816, 882902]
    f21 := #[65543, -362712, 719905, 847286, 1478572, -345901, -665924, -351157, -822736, -794335, -3046784, -56062, -13253, -91288, -22309, -132639, 1922, 403060, -112302, 795067, 1233398]
    f22 := #[652624, -5502990, 5115187, 4296712, 3630041, 1423380, 542200, -593901, 1435058, -1140454, -10155174, 510915, 119957, 648850, 120822, 162716, 557476, 620540, 663707, 588029, 5537147] }

/-- Trapezoid triangle certificate 45 (`kind = "outer"`, `verts = [[1, 5], [2, 5], [1, 6]]`). -/
def certTri45 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 5)
    v1 := (2, 5)
    v2 := (1, 6)
    rNum0 := 38
    rNum1 := 29
    rNum2 := 17
    bwInt := #[233037, 711975, 5244, 5245, 610671, 5254, 5254, 5333, 5249, 5247, 174794, 213096, 496744, 747132, 412509, 5960, 5748, 176257, 8938, 26402, 42586]
    cwInt := #[233037, 711975, -2120193, -2120190, -303912, 2120223, 4240440, 608358, 2120202, 607836, -1003719, -498909, -645780, 1921188, -898467, -604134, 1004697, -535730, -292857, 1067178, 638242]
    g0 := (-8198824, -6233816)
    g1 := (-9188349, -5641350)
    g2 := (-9171154, -7299265)
    f00 := #[-25388, -1147812, 5566870, 3699552, 1121494, -8626456, -8907853, 84165, -1143322, 457865, 809469, 4333158, 2667252, -7912580, -947424, -12160488, -3832052, -2625401, -7078533, 552601, -1775652]
    f01 := #[-17634, -1675082, 7017406, 4671309, 1336813, -10220500, -11896891, 809503, -2929397, -436573, -991742, 3656357, 2612519, -7548030, -1395672, -6210125, -320137, -1318325, -2837232, 1162515, 1044163]
    f02 := #[978768, -3461374, 1421360, -303295, 2922027, -732519, 1745744, -9537930, 3694247, -6918295, -8812689, 1587220, -2221708, -2678944, -967270, -2036931, 10685185, -1601626, -293447, 8572058, 4572284]
    f10 := #[74682, -372130, 1126988, 1612285, 1431867, -1038334, -1347202, -2754278, -1954360, -1226023, -1664158, 310895, -108096, 243846, -23057, -111085, -70051, -26070, -128192, -233475, 358052]
    f11 := #[226147, -1078979, 1429965, 2098698, 1864490, -408784, -1247000, -568686, -2268558, -1548509, -3677050, 12242, 22137, -6825, -9389, -11786, -116435, 1035416, 453281, 1044649, 1934806]
    f12 := #[1001822, -3505635, 2052321, -188599, 2739385, -388522, -276477, -1422298, 556205, -850189, -8680240, 83290, 4598, 18142, 13449, -50567, -528389, 810554, 1113085, 2396113, 4750310]
    f20 := #[88903, -309756, 727376, 1077963, 1344949, -547450, -662032, -1761062, -1172772, -779359, -1712094, 155406, -91126, 59258, -28704, -69217, -2190, -29984, -103294, -123163, 251694]
    f21 := #[176155, -609459, 733163, 1316787, 1427755, -117909, -624477, -370322, -1620050, -492440, -3217141, 22712, 28836, 779, 43822, -11568, -62671, 779851, 172319, 753152, 1381679]
    f22 := #[1153704, -3494133, 1042682, 145911, 2861223, -82765, -124097, -1017767, 829717, -694501, -8926450, 115979, 13138, 67531, 17134, -14622, -364732, 659800, 789554, 1501124, 5122149] }

/-- Trapezoid triangle certificate 46 (`kind = "outer"`, `verts = [[2, 4], [3, 4], [2, 5]]`). -/
def certTri46 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 4)
    v1 := (3, 4)
    v2 := (2, 5)
    rNum0 := 38
    rNum1 := 23
    rNum2 := 17
    bwInt := #[275059, 696532, 5245, 328188, 630578, 5260, 5260, 5264, 5250, 5401, 257823, 1399414, 73785, 575719, 5502, 5535, 5293, 5592, 22982, 124887, 30847]
    cwInt := #[275059, 696532, -2073861, -1105032, -197862, 2073906, 2210154, 395838, 136218, -1540998, -920403, 702837, -899547, 1513401, -135537, 1542534, 920433, 277874, 1792056, 2247222, 452580]
    g0 := (-8164539, -4111523)
    g1 := (-9153113, -3478307)
    g2 := (-9140930, -5208404)
    f00 := #[-45653, -1240387, 6379629, 2440535, 1185462, -10281289, -2759400, 856015, -254276, -1029932, 16467, 5510558, -4157158, -12496890, -5780340, -9061489, -1771067, -455860, -138531, 3125590, -788528]
    f01 := #[77909, -1925422, 6964340, 2587754, 1719638, -11159933, -3533587, -699563, -860323, -3016379, -2595098, 1194382, -3253765, -3628677, -2587830, -1834613, -887748, 149334, 3798118, 5143213, 1697756]
    f02 := #[1032450, -2950826, -595615, 1574511, 2453634, 1817802, 512016, -8283713, -2770464, -12711317, -6670697, 6549, -1170851, -2406560, -387152, -2677241, 6610585, -1453007, 6686699, 8340621, 2169341]
    f10 := #[52759, -460450, 1924396, 1578440, 1260898, -1773804, -2746595, -2190194, -1340124, -1551356, -1566960, -20898, -53160, 116881, -86645, -160255, -99721, 135081, -127231, -306936, 274706]
    f11 := #[292414, -1478614, 2221687, 1868377, 3089177, -976182, -738015, -679403, -1626045, -4521358, -5469357, -92344, 52918, -23228, -49218, -17739, -262481, 1370474, 217168, 2018603, 1640083]
    f12 := #[1042861, -2983764, 912373, 53300, 2179376, -84506, -385347, -2102302, -798252, -5794688, -6551656, 149666, 42572, -31304, 39605, -155473, -778027, 914543, 913369, 2358866, 2680643]
    f20 := #[67950, -407437, 1523529, 1369146, 1289169, -1150648, -2099178, -2032806, -1173832, -1138202, -1729442, -178201, -91479, 41830, -76184, -156344, -15562, 83893, -147844, -230424, 375522]
    f21 := #[237164, -1076662, 1473011, 1633516, 3020568, -616122, -607680, -346921, -1503355, -3816654, -5078404, -42428, 54684, -2101, -51764, -23960, -136825, 1035580, -53355, 1155595, 691721]
    f22 := #[1137959, -3168350, 789930, 225729, 2305853, -97188, -121054, -1442172, -470006, -5856581, -7189498, 108577, 45394, 35386, 59763, -85897, -455049, 874695, 374138, 519971, 3377549] }

/-- Trapezoid triangle certificate 47 (`kind = "outer"`, `verts = [[3, 3], [4, 3], [3, 4]]`). -/
def certTri47 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 3)
    v1 := (4, 3)
    v2 := (3, 4)
    rNum0 := 38
    rNum1 := 19
    rNum2 := 17
    bwInt := #[268409, 707947, 5248, 676436, 668953, 5328, 5281, 5332, 359692, 423164, 374336, 1170027, 6241, 336722, 5574, 5432, 5373, 70139, 18369, 55661, 40907]
    cwInt := #[268409, 707947, -2108097, -94533, -116982, 2108337, 189264, 234468, -855699, -1285668, -766869, 461840, -91992, 876696, 856479, 1286070, 766740, 312424, 378681, 424176, 216811]
    g0 := (-8173848, -2042694)
    g1 := (-9153177, -1474931)
    g2 := (-9143269, -3269576)
    f00 := #[-55163, -1275638, 6554872, 1019728, 896711, -10123422, 1578126, 2046879, 352383, 398116, 1070609, 5080572, -10608589, -13169374, -1537435, -3571296, -2249370, 593277, 362802, -441212, -1995569]
    f01 := #[220551, -2107263, 5520458, 1512266, 1576382, -7062584, -1989994, -2388416, -1160869, -2518237, -974011, -1645121, -4398711, -2690428, -1326509, -239435, -640484, -246240, -234177, -1285977, -887820]
    f02 := #[876268, -3044378, 1408348, 935551, 1956423, -54136, -3959596, -8012192, -2599307, -7705552, -4714280, -137383, -2393639, -4089065, -166386, -1926869, 6549625, -1817567, -1832277, -133243, 350614]
    f10 := #[61855, -440126, 1685701, 1121462, 1280044, -1503337, -1682331, -1535004, -1039780, -1635498, -1686193, -4799, 2057, -96016, 32912, -117190, 168456, -37269, -137950, -273497, 274166]
    f11 := #[390760, -1773450, 2011260, 1492597, 2546553, -88864, -308585, -482603, -1848914, -3901341, -3739278, 94007, 156884, -2810, 143044, -18220, -105475, 341516, -41012, -197481, 135147]
    f12 := #[952982, -2895953, 1044827, 180579, 1801896, 292528, -451140, -1243996, -2320449, -5450050, -4791011, 257723, 19540, 155050, -46531, -102065, -261404, -313218, -559003, 252647, 1327167]
    f20 := #[68772, -413917, 1489528, 1032684, 1295828, -1236982, -1459610, -1399509, -950176, -1410869, -1838955, -74924, -16537, -98760, 31222, -111863, 202501, -41155, -140225, -245354, 382722]
    f21 := #[320902, -1404724, 1528161, 1394674, 2519808, -62986, -323227, -411227, -1556425, -3640974, -3716047, 86620, 129802, -572, 84354, -30196, -88797, 347819, -164969, -157467, 88065]
    f22 := #[1054128, -3088347, 892411, 196925, 1890914, 313581, -346535, -1141932, -2104603, -5489991, -5226199, 255463, 24569, 162333, -33903, -91146, -167627, -338540, -591108, -3742, 1600145] }

/-- Trapezoid triangle certificate 48 (`kind = "outer"`, `verts = [[4, 2], [5, 2], [4, 3]]`). -/
def certTri48 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 2)
    v1 := (5, 2)
    v2 := (4, 3)
    rNum0 := 38
    rNum1 := 17
    rNum2 := 17
    bwInt := #[291324, 686470, 5264, 785628, 679152, 5275, 5298, 5364, 735284, 579456, 429467, 1079163, 6263, 248552, 5452, 5400, 5363, 92296, 66542, 40535, 46860]
    cwInt := #[291324, 686470, -2043618, 297474, -21954, 2043651, -594744, 44508, -448506, -1193124, -727101, 392660, 300234, 707277, 448866, 1193136, 726798, -443142, -791148, -271146, 109445]
    g0 := (-8164577, 84577)
    g1 := (-9162288, 649062)
    g2 := (-9156880, -1180336)
    f00 := #[-68459, -1319994, 7081356, 244028, 838443, -11298473, 3638218, 1983561, 1790476, 1197956, 808923, 5562430, -12343423, -12624110, -90059, 1274151, 208874, -1856960, -2636955, -2100822, -1528102]
    f01 := #[373211, -2241137, 4377389, 1033755, 1945017, -4530242, -5350925, -3960418, 286553, -1978318, -1431770, -1576268, -5834821, -1518352, 2990618, -300271, -260599, -2710685, -5828839, -5054050, -1748564]
    f02 := #[818386, -2791227, 1477678, 395841, 1753327, 256179, -5853833, -7207292, 815342, -3519939, -3477618, -508995, -1803418, -3907331, -447926, -362486, 4438927, -5092840, -9255042, -5000571, -632492]
    f10 := #[53108, -475334, 2118008, 913958, 1268126, -2722295, -1397401, -1786148, -327814, -2223623, -1440943, 869007, 64891, 49724, -137929, -169378, 176813, -944122, 6818, -604558, 25088]
    f11 := #[488820, -2043631, 2207649, 1021474, 2138973, -49984, -864658, -836359, 145516, -2297127, -2744967, 159291, 10919, -64414, -713845, 43071, -235010, -2317887, -3174767, -1344663, -910163]
    f12 := #[890463, -2710342, 1016531, 764646, 1798958, 62071, -851731, -1952571, -1163050, -4475920, -3963144, 285823, -59626, 65813, -55760, -210429, -676617, -2355974, -2128935, -1198013, 417656]
    f20 := #[59490, -453303, 1933920, 856094, 1317743, -2426572, -1264227, -1727242, -222479, -2187813, -1606045, 757185, 37601, 37410, -173906, -151212, 224176, -924438, -27283, -556079, 112160]
    f21 := #[406735, -1712064, 1885516, 978246, 2087090, -4913, -616073, -811065, 246969, -2203279, -2830598, 149346, 29025, -53798, -600228, 40137, -209824, -1957503, -2872564, -1086237, -800448]
    f22 := #[984405, -2950258, 978898, 763054, 1888751, 87000, -783756, -1914080, -1075752, -4726135, -4382847, 281712, -49574, 78337, -58993, -188203, -612990, -2150288, -1940957, -1168053, 502821] }

/-- Trapezoid triangle certificate 49 (`kind = "outer"`, `verts = [[5, 1], [6, 1], [5, 2]]`). -/
def certTri49 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 1)
    v1 := (6, 1)
    v2 := (5, 2)
    rNum0 := 38
    rNum1 := 17
    rNum2 := 17
    bwInt := #[284507, 696627, 5249, 761868, 705043, 5302, 5313, 5283, 641466, 588117, 506621, 1232481, 51629, 161883, 5498, 5428, 5401, 57595, 48079, 52611, 46750]
    cwInt := #[284507, 696627, -2074134, 195723, 25248, 2074293, -391062, -50292, -556929, -1093002, -620514, 535695, 334320, 494787, 557292, 1093488, 620766, -277826, -712407, -464751, -54611]
    g0 := (-8168483, 2084516)
    g1 := (-9162366, 2609726)
    g2 := (-9158078, 761764)
    f00 := #[-53543, -1275346, 6670399, 395701, 720493, -10595270, 2734679, 2146584, 1860316, 1723032, 968209, 5178112, -12075657, -12102935, -224451, -113082, -80726, -2335176, -3985294, -2878226, -1471708]
    f01 := #[524366, -2264939, 2461118, 1279987, 1569162, -1012555, -7082940, -5031082, -574993, -2239175, -912960, -864793, -3936332, -1910190, 2592466, 520910, -620249, -2396871, -5932603, -6082393, -2434825]
    f02 := #[701499, -2664307, 2198703, 641707, 1409566, -1194459, -5729777, -6298674, 323353, -2651338, -2135078, -781683, -2019031, -4093266, 312374, -128493, 2454944, -3859135, -7754347, -5521015, -1507312]
    f10 := #[65786, -436742, 1724161, 1013128, 1190920, -2011735, -1377642, -1516217, -518361, -2395117, -1122159, 556742, -30451, -27686, -30679, -82585, 60532, -753738, -318845, -536892, -238648]
    f11 := #[591608, -2216739, 1784154, 1257798, 1742854, 22076, -1104736, -831261, -801293, -2856443, -2306154, 157889, 7436, -34859, -650680, -52724, -205812, -1894590, -2399578, -1301887, -1200818]
    f12 := #[783945, -2559448, 1313550, 1063332, 1474213, 79636, -844013, -1466662, -1620424, -3828806, -2646518, 218994, -33718, 39109, -132683, -152551, -564267, -1903122, -1682355, -1464074, -469630]
    f20 := #[68907, -426675, 1640848, 960713, 1239524, -1861842, -1296643, -1510901, -413921, -2364931, -1249546, 486049, -36805, -39634, -78287, -77267, 100400, -759475, -316060, -516480, -187697]
    f21 := #[507305, -1905673, 1533207, 1191640, 1739355, 43682, -889770, -820297, -575638, -2695747, -2380150, 157981, 19436, -30127, -565401, -45255, -191418, -1691466, -2227386, -1138339, -1142380]
    f22 := #[872848, -2826293, 1392573, 1031442, 1533837, 97451, -792961, -1502935, -1518497, -4027350, -2959586, 216356, -29468, 43604, -128741, -143364, -540282, -1801850, -1605371, -1454520, -537953] }

/-- Trapezoid triangle certificate 50 (`kind = "outer"`, `verts = [[6, 0], [7, 0], [6, 1]]`). -/
def certTri50 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (6, 0)
    v1 := (7, 0)
    v2 := (6, 1)
    rNum0 := 38
    rNum1 := 17
    rNum2 := 17
    bwInt := #[285697, 696918, 5253, 730324, 729755, 5300, 5315, 5310, 571004, 584730, 570528, 1164357, 118114, 133703, 5468, 5441, 5453, 49542, 48300, 50720, 51767]
    cwInt := #[285697, 696918, -2074995, 100218, 98511, 2075136, -200064, -196680, -578178, -1070586, -576192, 467298, 438288, 483378, 578451, 1071000, 576450, -169416, -596037, -589056, -167470]
    g0 := (-8165139, 4082299)
    g1 := (-9160013, 4580291)
    g2 := (-9159505, 2726854)
    f00 := #[-52901, -1274925, 6667787, 581186, 573765, -10571349, 2362804, 2379701, 1263757, 1779113, 1354297, 5097017, -11763400, -11800792, 55502, -187514, -106228, -1689431, -3444401, -3448846, -1859671]
    f01 := #[613325, -2466067, 2339497, 1302044, 1128173, -1077945, -6339658, -5420364, -1251514, -2258020, -540357, -755191, -3927112, -2230270, 1895523, 726255, -181626, -2038590, -5948932, -6712533, -2856740]
    f02 := #[618493, -2446732, 2194811, 1122423, 1299602, -909833, -5458541, -6542896, -543691, -2249537, -1257810, -695871, -2220290, -3903011, 92972, 431178, 2157405, -2841980, -6793543, -5937879, -2035058]
    f10 := #[65632, -437771, 1740802, 1097000, 1097327, -2008943, -1451994, -1474422, -814174, -2353204, -777262, 538701, -28676, -25112, 38961, -70953, 28284, -522025, -414116, -393567, -582506]
    f11 := #[687734, -2390960, 1595822, 1332953, 1395289, 106866, -1244595, -807070, -1635943, -3241587, -1955481, 214301, 49635, -22697, -579895, -98071, -157430, -1291182, -1657955, -1418080, -1476220]
    f12 := #[683918, -2400410, 1650331, 1383571, 1325097, 95922, -800838, -1272275, -1955027, -3251485, -1625999, 209916, -22717, 41231, -162446, -90658, -630241, -1416581, -1403746, -1736767, -1355506]
    f20 := #[65702, -437691, 1740133, 1047626, 1143913, -2004050, -1412949, -1521572, -702919, -2340111, -869101, 535024, -25861, -30098, -7712, -73723, 67800, -547158, -424701, -378741, -569937]
    f21 := #[600283, -2104787, 1443139, 1275504, 1417710, 110795, -1115464, -818898, -1369575, -3061300, -2029644, 214694, 51715, -22276, -551119, -98050, -150489, -1152639, -1591246, -1362062, -1503357]
    f22 := #[769306, -2692817, 1844389, 1355973, 1379942, 87838, -772419, -1390365, -1855391, -3435369, -1876127, 205140, -23399, 37441, -165849, -89385, -660770, -1388676, -1437326, -1824509, -1533142] }

/-- Trapezoid triangle certificate 51 (`kind = "outer"`, `verts = [[1, 6], [1, 5], [0, 6]]`). -/
def certTri51 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 6)
    v1 := (1, 5)
    v2 := (0, 6)
    rNum0 := 32
    rNum1 := 28
    rNum2 := 17
    bwInt := #[63466, 903114, 5250, 5258, 811481, 5277, 5273, 5274, 5258, 5251, 364046, 197143, 124565, 42588, 7726, 6207, 6453, 8115, 42033, 5306, 62993]
    cwInt := #[63466, 903114, -2693592, -2693568, -274899, 2693673, 5387274, 549942, 2693568, 549756, -1067406, -706052, -2335842, -163110, -2686278, -544296, 1070871, -894999, -164532, 1067592, 502184]
    g0 := (-9169194, -7330614)
    g1 := (-8229928, -6286921)
    g2 := (-8127710, -7915724)
    f00 := #[68951, -374788, 905293, 1065716, 1425858, -902073, -961645, -1064808, -923756, -580257, -2358289, 437200, -104063, -115560, 2897, -124549, 582030, 78368, -123433, -83637, 614352]
    f01 := #[126264, -790712, 1338737, 1570370, 1561260, -405435, -875260, -243660, -1322928, -789272, -3197212, -72654, -10557, -19198, -54709, -45766, -15469, 585733, 159480, 845614, 999499]
    f02 := #[642448, -5124146, 4713620, 2555894, 2989986, 934492, 475408, -731409, 1699984, -806486, -8722503, 318642, 134416, 450043, 180885, 173316, 413256, 1127176, 1010188, 1086038, 3850359]
    f10 := #[-15447, -1077421, 3318237, 3114415, 1091783, -2951477, -5397358, -1530497, -2892966, -1429338, -774894, 115379, 749752, -952553, 898392, -1864553, 3942833, 919767, -1546163, 2175859, 963649]
    f11 := #[-18808, -1672281, 4435161, 3938779, 1295494, -3309103, -5419558, -348703, -2626644, -1526761, -1947838, -497007, 17242, -1713414, 60104, -1987922, 2126830, 398155, -1040169, 3832892, 3196966]
    f12 := #[331675, -5584097, 8174789, 4530970, 3066179, -2764566, -714514, -4983504, 2359942, -5074955, -8555264, 621184, -367133, -6953603, -465888, -1058269, 5840119, 105076, -562793, 5831049, 3384522]
    f20 := #[86320, -798440, 1754049, 1975430, 1965559, -1184563, -1463982, -2147817, -1375837, -988832, -2191359, 223583, -177952, 68572, -64076, -111076, 286205, -121154, -143043, -161278, 136664]
    f21 := #[68875, -772472, 1492747, 1839783, 1687339, -727636, -1313779, -733967, -1692198, -1162934, -3287551, -97848, -11265, -25324, -95165, -55507, -139938, 648463, 26681, 648162, 1354218]
    f22 := #[510063, -5391331, 4569721, 3525808, 2953061, 594050, 271157, -218501, 1581855, -952717, -8820268, 358367, 136520, 594946, 175798, 184011, 496331, 1008819, 873797, 1332061, 3749783] }

/-- Trapezoid triangle certificate 52 (`kind = "outer"`, `verts = [[2, 5], [2, 4], [1, 5]]`). -/
def certTri52 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 5)
    v1 := (2, 4)
    v2 := (1, 5)
    rNum0 := 37
    rNum1 := 26
    rNum2 := 17
    bwInt := #[272116, 704109, 5243, 5243, 608003, 5243, 5243, 5243, 5243, 5243, 226515, 1071290, 504439, 458885, 5243, 5243, 5243, 5243, 11919, 13126, 33067]
    cwInt := #[272116, 704109, -2096598, -2096598, -288318, 2096598, 4193196, 576636, 2096598, 576636, -856146, 367181, -599010, 1072608, -2096598, -576636, 856146, -698866, -268290, 879795, 473422]
    g0 := (-9159032, -5311942)
    g1 := (-8150968, -4174015)
    g2 := (-8106164, -5944686)
    f00 := #[105706, -266637, 540035, 1141994, 1267726, -620773, -980117, -1874799, -1071230, 57943, -1523111, -38559, -55363, -53790, -73274, -96529, -217223, -133663, -32840, -40558, 80709]
    f01 := #[293391, -739353, 274725, 1202177, 685787, -457765, -587954, 17635, -1449456, 40239, -2880736, -52918, -11780, -3644, 39944, -31250, -45636, 1011357, 360324, 1087776, 1243463]
    f02 := #[1182325, -2984576, -269063, 235483, 2106015, -497678, -75046, -1100691, 1179090, -1105116, -6744265, -45718, -7445, -52423, -215, -87298, -389410, 1040595, 814647, 1402488, 2730202]
    f10 := #[-49437, -1238166, 6060505, 3466039, 1019290, -8984144, -4825979, 1161305, -611390, 130685, 828731, 3775218, -1330800, -11090784, -6605964, -15288964, -1612150, -2253808, -4159903, 562514, -1892220]
    f11 := #[71627, -1912914, 7008075, 3876717, 1003837, -12770135, -7738311, 1985621, -1501540, -310061, -1697647, 4145784, -1290817, -7554891, -3185659, -5665047, 1448782, -658434, -1792352, 2158374, 2836047]
    f12 := #[1028129, -2821348, -508167, -1218504, 2172056, 1272097, 3296734, -8887580, 3795023, -5698222, -6583788, 705818, -2387162, -2664884, -1878557, -1349199, 9310295, 124013, 1547911, 4268050, 2542141]
    f20 := #[143385, -641474, 1510241, 2367169, 1701191, -1409418, -2399482, -3246255, -2036558, -846105, -1404950, -151941, -131455, 17286, -159907, -202451, -578278, -237030, -141742, -204972, 118177]
    f21 := #[196874, -871249, 592435, 1818393, 1222271, -1084652, -1468941, -241411, -2025903, -1269342, -3661003, -119428, -28869, -28091, -169500, 38731, -148456, 1188768, 469497, 1215414, 2421457]
    f22 := #[1050200, -3240225, 47374, 255788, 2057625, -877733, -279957, -984085, 1167855, -1694987, -6835426, -35961, -15308, -42854, 32166, -110738, -340837, 1391231, 1131330, 2718654, 2860572] }

/-- Trapezoid triangle certificate 53 (`kind = "outer"`, `verts = [[3, 4], [3, 3], [2, 4]]`). -/
def certTri53 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 4)
    v1 := (3, 3)
    v2 := (2, 4)
    rNum0 := 37
    rNum1 := 20
    rNum2 := 17
    bwInt := #[245684, 733401, 5256, 609516, 694827, 5359, 5285, 5317, 56428, 303775, 379683, 1120916, 8713, 278830, 5752, 5568, 5437, 104410, 9829, 46277, 46857]
    cwInt := #[245684, 733401, -2184435, -371655, -115722, 2184744, 743484, 231810, -1287609, -1603002, -829710, 387206, -361767, 704325, 1288923, 1604334, 829887, 1030273, 1578927, 974439, 258888]
    g0 := (-9154105, -3246995)
    g1 := (-8184827, -2055214)
    g2 := (-8144044, -3868086)
    f00 := #[59647, -439838, 1613321, 1188416, 1316863, -1541619, -1640027, -1463653, -1200325, -1311286, -1989899, 139151, -15487, -42382, 43693, -111335, 299749, 60775, -118592, -177552, 496975]
    f01 := #[307606, -1459273, 1741331, 1880267, 2747836, -181344, -512582, -331375, -2227847, -4770509, -4181851, 55837, 129681, 18296, 80622, -46588, -63007, 972934, 525395, 794481, 151939]
    f02 := #[1017296, -3183595, 1060862, 500846, 2049834, 167904, -189834, -1372908, -2432722, -5857062, -5723355, 181211, 51914, 146090, 6426, -62611, -152165, -29234, 431743, 356620, 1738868]
    f10 := #[-63475, -1301958, 6281597, 1551953, 921915, -8730859, 825118, 2060755, -335082, -107646, 781192, 3616329, -9475791, -13299274, -4397672, -6423378, -1320986, 1459864, 1220705, 438068, -1561872]
    f11 := #[185408, -2211110, 5708723, 2282138, 1646569, -6867123, -1670274, -2231754, -2142115, -4483991, -1916636, -2169496, -2467379, -3476796, -3207392, -1182013, -10814, 904859, 3310922, 2134950, 731395]
    f12 := #[819927, -3225107, 2072876, 1681284, 2141684, -617476, -2474568, -7534372, -4001365, -9591262, -5084474, -684603, -2622486, -4924823, -807463, -1406311, 5953560, 590621, 2952969, 1917569, 565383]
    f20 := #[60660, -937607, 3541241, 1715875, 1681807, -4661265, -3195073, -2545077, -703464, -2123826, -1295500, 1458427, 99766, 21274, -343062, -113037, -258650, -304828, -276704, -281810, -265777]
    f21 := #[198772, -1587010, 2219330, 1939175, 2583424, -945039, -622306, -865218, -1743510, -5416066, -4347764, 28140, 88952, 10956, -76138, -160261, -226483, 316721, 2047061, 2230973, 914625]
    f22 := #[902634, -3416313, 1016456, 869934, 1964753, -434867, -748587, -1656349, -2662385, -6812762, -5346199, 169044, 37584, 45299, -174602, -195088, -430762, 472098, 1490377, 1401665, 837252] }

/-- Trapezoid triangle certificate 54 (`kind = "outer"`, `verts = [[4, 3], [4, 2], [3, 3]]`). -/
def certTri54 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 3)
    v1 := (4, 2)
    v2 := (3, 3)
    rNum0 := 32
    rNum1 := 17
    rNum2 := 17
    bwInt := #[28650, 956630, 5394, 1122646, 979536, 5403, 5645, 5725, 980321, 868047, 764828, 280317, 9038, 57629, 5919, 5625, 5624, 226003, 162624, 114017, 100310]
    cwInt := #[28650, 956630, -2853708, 498048, 68718, 2853735, -994590, -135450, -925023, -1665030, -712842, -676340, 507447, 223410, 925092, 1662924, 711546, -303652, -856779, -785451, -212196]
    g0 := (-9272249, -1139837)
    g1 := (-8276875, 134000)
    g2 := (-8265522, -1731577)
    f00 := #[-2717, -645373, 2042479, 1068573, 1412621, -1348660, -1374510, -1891660, -871481, -3260797, -1544365, -242555, 13579, 12224, 574393, -47749, 896735, -797899, -177395, -417021, -332175]
    f01 := #[182080, -2546369, 3150621, 1822250, 2556152, 391361, -1672324, -1625419, -799641, -3657845, -2540507, 233452, 238139, -116104, -922423, -9794, -276345, -2090804, -3310097, -2216286, -1990508]
    f02 := #[421164, -4823811, 5312931, 1535337, 1989517, 806725, -1372334, -2652804, -1962900, -5665939, -3524546, 371867, -93175, 422639, -139593, -158079, -1148327, -2492756, -2773480, -3150835, -1160760]
    f10 := #[-6652, -1080782, 3260055, 263878, 817452, -3134736, -1414980, -2179760, 1233430, 56817, -168631, 916200, 1283182, 1274119, 2071699, 4445871, 3331821, -1152237, 354100, 675637, 385771]
    f11 := #[18971, -3526035, 6913960, 1959967, 2588651, -1821259, -5582092, -3383879, -803505, -3496923, -1525519, -312582, -1504364, -820216, 4012888, 2282494, 1727324, -3174638, -7558794, -8684717, -3312757]
    f12 := #[101893, -5168172, 9090802, 829994, 1688134, -2497223, -4307172, -3276206, 851158, -3328865, -2458682, 520208, -867281, -4029347, 1028364, 3606024, 1948271, -6612175, -12257663, -9251418, -2683873]
    f20 := #[3787, -1090270, 3226689, 811918, 1391003, -3144986, -1785372, -2687039, -75920, -1632871, -975849, 1128177, 302669, 405378, 520325, 67736, 189162, -453540, -1188281, -667340, 115188]
    f21 := #[54367, -2738875, 4139978, 1589530, 1891093, 234383, -2336907, -1555475, -192005, -1637927, -340299, 268396, 219460, -10550, -618950, -400208, -336968, -2804920, -8188801, -8881031, -3474971]
    f22 := #[189991, -5436247, 7720640, 1404925, 1820465, 332664, -1545486, -1704742, -1039513, -5062192, -2803742, 341377, -36934, 261368, -464626, -346955, -1011657, -4357520, -10179619, -8875090, -2761576] }

/-- Trapezoid triangle certificate 55 (`kind = "outer"`, `verts = [[5, 2], [5, 1], [4, 2]]`). -/
def certTri55 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 2)
    v1 := (5, 1)
    v2 := (4, 2)
    rNum0 := 37
    rNum1 := 17
    rNum2 := 17
    bwInt := #[235598, 744218, 5250, 820965, 761501, 5315, 5307, 5316, 707020, 617134, 538729, 708217, 32465, 179643, 5943, 5574, 5568, 79914, 83670, 62246, 57778]
    cwInt := #[235598, 744218, -2216904, 230241, 51849, 2217099, -460140, -103302, -572076, -1326684, -720165, -36196, 311349, 574437, 573813, 1327890, 720723, -322469, -595215, -333006, -18124]
    g0 := (-9175323, 762529)
    g1 := (-8203676, 2080963)
    g2 := (-8196312, 198776)
    f00 := #[59853, -455654, 1589577, 1021084, 1291834, -1320405, -1250440, -1376771, -774107, -2407302, -1436266, -45342, -76399, -136821, 93685, -57698, 250560, -403010, -362333, -367424, -101099]
    f01 := #[455659, -2096343, 1943540, 1296326, 2099361, 216767, -837187, -917876, -761089, -3296643, -2773157, 145190, 114177, -37599, -316760, -70435, -164742, -1469821, -1961952, -856482, -1365767]
    f02 := #[795303, -3092470, 2004504, 1266250, 1862423, 242094, -871904, -1611642, -1842635, -4717845, -3522536, 153749, -34016, 76706, -153090, -115293, -524912, -1710865, -1274841, -1631348, -365969]
    f10 := #[-71608, -1332107, 6483382, 399573, 744354, -9051943, 2782985, 2032822, 1523629, 1085468, 777820, 3328086, -9822250, -10096151, 368071, 607785, 421769, -1738631, -2019105, -1586371, -1193849]
    f11 := #[398883, -2695691, 4655156, 1297013, 1819522, -3625437, -5548184, -4371818, -493210, -2611576, -1226115, -1407316, -5391417, -2110475, 2971929, 78451, 28962, -2688420, -6213128, -6083902, -2484061]
    f12 := #[605645, -2999477, 3330345, 953942, 1695506, -1489570, -5307872, -6360302, -174334, -3582747, -2581870, -1036079, -2285541, -4507481, -223079, 236041, 3112272, -4086824, -7911839, -5346420, -1437381]
    f20 := #[-185, -1118212, 4923250, 738914, 1107035, -7255402, 383110, -214481, 428287, -210573, -264440, 2692242, -3637662, -4095202, -1420682, -1026484, -1053622, -464109, -1462383, -1312374, -122707]
    f21 := #[312966, -2360675, 3817540, 1132720, 1604096, -1343307, -2282486, -2199695, -200131, -1783939, -1198613, -815902, -1463415, -700657, -9639, -751691, -665485, -2368236, -6126525, -6104185, -2083768]
    f22 := #[666495, -3367474, 3467655, 1137187, 1756609, -1450018, -2361639, -3878152, -905894, -4215429, -2859452, -896927, -723475, -1606106, -734829, -801907, -720407, -3453730, -7344587, -5771466, -1551959] }

/-- Trapezoid triangle certificate 56 (`kind = "outer"`, `verts = [[6, 1], [6, 0], [5, 1]]`). -/
def certTri56 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (6, 1)
    v1 := (6, 0)
    v2 := (5, 1)
    rNum0 := 32
    rNum1 := 17
    rNum2 := 17
    bwInt := #[20986, 969582, 5380, 1057797, 1038938, 5371, 5626, 5678, 885557, 855748, 856838, 244631, 24722, 30489, 5805, 5529, 5665, 120836, 128804, 122393, 113678]
    cwInt := #[20986, 969582, -2892606, 264645, 208068, 2892579, -527814, -414348, -781365, -1628430, -754368, -724924, 321222, 281634, 781164, 1626060, 753435, -332026, -849897, -839550, -309604]
    g0 := (-9279606, 2753101)
    g1 := (-8279909, 4109156)
    g2 := (-8278080, 2217388)
    f00 := #[-8493, -668831, 2131522, 1218202, 1321994, -1383810, -1609141, -1784920, -1123673, -3155558, -1299656, -295747, 4300, 14064, 703584, -108309, 821272, -624046, -337484, -321142, -585849]
    f01 := #[248128, -3352836, 3977639, 1859090, 2169877, 550645, -2072291, -1413452, -1623127, -4211668, -2377886, 294695, 320392, -105639, -1041793, -89898, -190610, -1876965, -3142049, -2468793, -2420970]
    f02 := #[310385, -4247269, 5110726, 2031879, 2008119, 637574, -1301412, -2420499, -2209971, -4777535, -2353501, 296831, -100496, 347524, -192482, -87056, -1202079, -2349013, -2593584, -3419099, -2067162]
    f10 := #[-4922, -1084906, 3250394, 624643, 671836, -3145855, -2037380, -2069963, 271739, -203039, 204593, 1074643, 1428838, 1445820, 2480257, 4125296, 2466815, -21784, 628843, 633724, 29525]
    f11 := #[52177, -4418374, 8036857, 1847325, 1908883, -1741870, -4288068, -3411529, -1356356, -3306010, -774726, 339171, -1779043, -754255, 1936476, 2391051, 1049056, -3337690, -8718623, -9835611, -4427737]
    f12 := #[57235, -4337066, 7755169, 1618968, 1740402, -1630718, -3478756, -3996721, -537793, -3152740, -1458273, 361345, -788162, -1799912, 1103475, 2412271, 1801115, -4627808, -9895686, -8372512, -3063072]
    f20 := #[189, -1082294, 3242738, 765344, 908781, -3160500, -2218248, -2520519, 23868, -932554, -429783, 1136129, 800890, 857658, 1218155, 2058003, 1542503, 49830, 830669, 1155476, 566257]
    f21 := #[53730, -3805728, 6419741, 1688174, 1722156, -122374, -3433925, -2587109, -1028417, -2766735, -582800, 381364, -337747, 112869, 811109, 739108, 378822, -2996866, -8100977, -9532154, -4230007]
    f22 := #[75535, -4860985, 8273949, 1736911, 1840240, -427342, -2612326, -3089528, -657558, -3630129, -1704586, 334030, 103014, -662145, 168880, 910058, 537915, -4602082, -10081728, -9089242, -3383694] }

/-- Trapezoid triangle certificate 57 (`kind = "outer"`, `verts = [[0, 7], [1, 7], [0, 8]]`). -/
def certTri57 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (0, 7)
    v1 := (1, 7)
    v2 := (0, 8)
    rNum0 := 43
    rNum1 := 41
    rNum2 := 17
    bwInt := #[43939, 779647, 5492, 5333, 664961, 29936, 450919, 954458, 7645, 457795, 143360, 3041350, 3127586, 1697190, 3487435, 2066063, 1516544, 4287654, 1685204, 8721, 44737]
    cwInt := #[43939, 779647, -2322465, -2322942, -344058, 2395797, 7318446, 6381912, 2329878, 3402888, -1220745, 2188371, 4297446, -1036092, 5443389, 594180, 60105, 3501071, 1973847, -1483863, 829893]
    g0 := (-9324384, -9332938)
    g1 := (-10336526, -8914417)
    g2 := (-10336523, -10292987)
    f00 := #[54398, -342667, 526881, 698596, 543302, 236310, -128738, 385898, -101305, -96889, -404853, -346667, -146103, -192633, -86552, -18161, 345494, -131872, -12600, 55397, -676768]
    f01 := #[52207, -364031, 534350, 735144, 680626, 23818, -82898, -339237, -147746, -1059166, 427539, -92789, -54156, -31710, -98659, -27652, -5489, -147700, -108899, -74123, -842369]
    f02 := #[647698, -5391819, 1544251, 4958971, 4737884, 752835, 191107, -824866, 586237, -350800, -12642321, 131088, 19720, 110499, 18141, 27301, -992354, 81311, 103030, -1040826, 9308344]
    f10 := #[]
    f11 := #[62242, -556790, 1290785, 1197787, 874845, -1419585, 302351, -250223, -428911, -2460188, 1357816, -522509, 38068, -96840, -108137, -3817, -34175, -269321, 459663, 648237, -2711651]
    f12 := #[689051, -5431451, 4240194, 3093003, 4938010, -1227665, 138082, -130550, 1042581, -1859705, -12976354, -716842, -3601, 54473, 13088, 20136, -663433, 362719, 436554, -2492623, 9345421]
    f20 := #[]
    f21 := #[]
    f22 := #[823089, -5437355, 2122107, 5629626, 5270854, 453810, -732257, 351385, -238259, 301059, -13611310, 174723, -465737, 261957, -639517, 87511, -245644, -469500, 170450, -274777, 9801403] }

/-- Trapezoid triangle certificate 58 (`kind = "outer"`, `verts = [[1, 6], [2, 6], [1, 7]]`). -/
def certTri58 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 6)
    v1 := (2, 6)
    v2 := (1, 7)
    rNum0 := 43
    rNum1 := 34
    rNum2 := 17
    bwInt := #[129822, 744108, 5276, 5244, 624812, 5413, 5321, 625516, 5247, 5253, 132738, 3897410, 362791, 5710, 399107, 9425, 833084, 405415, 6849, 73702, 38652]
    cwInt := #[129822, 744108, -2216496, -2216592, -357888, 2216907, 4433454, 4437216, 2216601, 715830, -1118334, 3152891, -1144728, -4078437, -1035378, -4412646, -119682, -338702, -353136, 1323654, 770766]
    g0 := (-9303461, -7630166)
    g1 := (-10349421, -7207585)
    g2 := (-10263348, -8690960)
    f00 := #[74556, -319497, 343161, 1015836, 820693, 39319, -152105, -443080, -660842, -1390291, -90217, 23490, -46111, 9905, -32402, -23924, -63485, -128516, -75522, -207056, -952163]
    f01 := #[122084, -832496, 905655, 1725330, 2126726, -12350, -298659, -1095005, -1395655, -1723965, -2496010, -10683, 4406, -65636, -21789, -26339, -249959, 359848, 94048, 88798, 608449]
    f02 := #[819893, -4394564, 1608806, 1650404, 3583410, 370742, -265095, -1021782, 186884, -759617, -10521496, 83860, -4909, -15114, -7360, -25803, -959136, 267740, 297597, 364586, 6638238]
    f10 := #[]
    f11 := #[31960, -1338498, 5753815, 4203430, 1607778, -6763204, -11035495, -3625849, -4256889, -2039445, 662709, -725455, 2014113, -1522521, 2256965, -1122031, -3359340, 319973, -3970663, 268633, -1910546]
    f12 := #[751560, -4843721, 7659966, 3554587, 3920039, -2965341, -1951365, -4942373, 931113, -9387752, -11315946, -273164, -469081, 2845936, -57700, -1380192, -14300552, 2377537, -5157800, 17026049, 7073175]
    f20 := #[]
    f21 := #[102399, -458685, 572759, 879508, 1766943, -272751, -363566, -1518468, -871710, -1229614, -2643623, -94382, -11144, -196195, 33871, -39330, -204407, 496346, 228473, 577410, 430664]
    f22 := #[1007571, -4405689, 3303052, 1538815, 3886553, 707278, -273379, -3954977, 509022, -1558652, -10945833, 312450, -27147, -418721, -8510, -50193, -1167870, 353025, 371080, -299438, 6553553] }

/-- Trapezoid triangle certificate 59 (`kind = "outer"`, `verts = [[2, 5], [3, 5], [2, 6]]`). -/
def certTri59 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 5)
    v1 := (3, 5)
    v2 := (2, 6)
    rNum0 := 43
    rNum1 := 27
    rNum2 := 17
    bwInt := #[119378, 800290, 5316, 5247, 691778, 5417, 5638, 727596, 5248, 5247, 223060, 3974764, 621818, 6174, 110453, 5914, 1144280, 15237, 35159, 12266, 44593]
    cwInt := #[119378, 800290, -2384922, -2385129, -325536, 2385225, 4772190, 4984752, 2385132, 651072, -1080618, 3174171, -537858, -4656945, -2071653, -4983096, 163830, -785056, -235803, 1101675, 650457]
    g0 := (-9312784, -5559819)
    g1 := (-10355707, -5091674)
    g2 := (-10300242, -6722416)
    f00 := #[69103, -375530, 575624, 1736724, 812588, 47379, -1442234, -1168062, -1745553, -1255811, 211626, -62233, -66981, 19073, -47838, -111092, -13311, -12722, -96028, -328257, -1029673]
    f01 := #[140608, -1272335, 1411482, 2437707, 1856295, -302633, -831286, -921821, -2260177, -1722453, -4432956, -8104, 30143, -72309, -72919, -48891, -409770, 1295700, 304493, 1355425, 3315856]
    f02 := #[659306, -4507134, 2971825, 1438089, 3130071, 506181, -397331, -1107910, 1223070, -1283222, -9180684, 117282, -4158, 52590, -14825, -145006, -1177960, 1291982, 1275854, 3697819, 5013231]
    f10 := #[]
    f11 := #[70972, -1720236, 7131905, 3550118, 1508477, -7213024, -9109915, -4725356, -2257509, -1703406, -2374810, -3519655, 1075737, -1275711, -1713618, -258104, -3800314, 78222, -1873908, 3339466, 3432542]
    f12 := #[668898, -4684650, 7205323, 1423120, 3391022, -2638458, -2791406, -4742631, 3002135, -5826340, -9552185, -87376, -525679, 616782, 10735, -1675082, -9625103, 721532, -1881180, 8047019, 4936680]
    f20 := #[]
    f21 := #[140049, -913449, 2074246, 1915409, 1988841, -173967, -2653453, -3181708, -2316322, -1887998, -4542580, -163957, -293929, -375494, -159007, -57863, -647648, 1508298, 649412, 1190871, 2689243]
    f22 := #[838578, -4568902, 4575775, 749467, 3481449, 744859, -1416483, -4374263, 1383048, -1971850, -10085436, 365382, -157623, -437206, -65718, -132330, -2068703, 1665929, 1236049, 2740859, 5598303] }

/-- Trapezoid triangle certificate 60 (`kind = "outer"`, `verts = [[3, 4], [4, 4], [3, 5]]`). -/
def certTri60 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 4)
    v1 := (4, 4)
    v2 := (3, 5)
    rNum0 := 43
    rNum1 := 22
    rNum2 := 17
    bwInt := #[96995, 837826, 5307, 447373, 772947, 5598, 300576, 836990, 5250, 72188, 393628, 3870619, 444995, 293278, 11245, 21393, 1270697, 5615, 65818, 18155, 45092]
    cwInt := #[96995, 837826, -2497557, -1171359, -194637, 2498430, 4114332, 5379372, -155010, -1861836, -943320, 3031920, -1624782, -4321695, -1598790, -4803360, -250608, 494158, 2238177, 1906776, 345223]
    g0 := (-9358619, -3445014)
    g1 := (-10359916, -2995651)
    g2 := (-10347879, -4656400)
    f00 := #[55457, -415566, 916279, 1334461, 494497, -302237, -2548763, -935497, -1007094, -539752, 945712, -43600, 105537, 411, -3216, -196292, 445138, -101242, -66135, -552299, -1501234]
    f01 := #[165043, -1828241, 2136848, 2145634, 3286928, -472395, -901693, -1176166, -1910070, -6363309, -6169621, 1914, 45801, -110701, -427302, -266197, -728438, 1548021, 1707170, 4721692, 2918579]
    f02 := #[550448, -4522154, 3832127, 1954415, 2426755, 962368, -683302, -1314426, -1894488, -7056016, -6487113, 170066, -9426, 193403, -163099, -448444, -1675529, 732501, 2780940, 4787470, 1934498]
    f10 := #[]
    f11 := #[80290, -2261028, 8715927, 2515776, 2041943, -8188177, -4437682, -1245998, -1517743, -5264229, -3234244, -4486914, -452492, -468191, -1499413, -513826, -1198742, 863999, 5638832, 8014601, 1919331]
    f12 := #[641607, -4479545, 5463595, 3291659, 2782828, -990993, -1259135, -1996502, -4363851, -12701928, -6767137, -806657, -132727, 675743, -218711, -907441, -2950709, -23794, 3859218, 7371151, 1927254]
    f20 := #[]
    f21 := #[195803, -1383522, 2649178, 1884521, 3443500, -904242, -4187616, -2893003, -2002347, -6598224, -6161118, -381423, -361577, -388608, -729840, -163473, -1004071, 1617692, 1780035, 3349243, 2428376]
    f22 := #[746412, -4548559, 4382346, 1708300, 2699035, 626100, -1823130, -2552110, -2035028, -7779910, -7154036, 593555, -214910, -56626, -121938, -434389, -2433165, 984717, 1869603, 3401275, 2411547] }

/-- Trapezoid triangle certificate 61 (`kind = "outer"`, `verts = [[4, 3], [5, 3], [4, 4]]`). -/
def certTri61 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 3)
    v1 := (5, 3)
    v2 := (4, 4)
    rNum0 := 43
    rNum1 := 18
    rNum2 := 17
    bwInt := #[87240, 849291, 5479, 879750, 817770, 6643, 939907, 1117562, 672518, 625186, 525590, 3805835, 1129633, 256299, 1638112, 2111667, 2414075, 92028, 65586, 68530, 70197]
    cwInt := #[87240, 849291, -2531436, 91377, -94563, 2534928, 5423814, 6861624, -713073, -1338258, -781977, 2953052, -2146221, -6018093, 4404, 1696320, 1335267, -135567, -387975, -124299, 97446]
    g0 := (-9373193, -1378461)
    g1 := (-10361245, -875381)
    g2 := (-10360962, -2664507)
    f00 := #[47501, -439689, 1108535, 571829, 401666, -151382, -1435182, -1267948, 69206, 89615, 1088096, -355849, -32887, -97543, -137212, -121807, 426753, -604636, 97945, -277778, -1545372]
    f01 := #[168371, -2441735, 2094001, 1319892, 2283534, 93071, -365429, -353634, -753541, -2796711, -2644655, 40271, 60941, -29957, -493737, -69153, -299447, -1252286, -3002902, -2369331, -1214560]
    f02 := #[355161, -4840519, 5198350, 1000603, 2025202, 925125, -57339, -258703, -1965023, -5823266, -4647728, 129809, 15494, 281990, -35287, -210905, -1317665, -2136792, -3129575, -2781681, -180626]
    f10 := #[]
    f11 := #[100377, -2877206, 7695452, 1397791, 1953796, -6101297, 1874474, 1264315, -690541, -2138641, -1136869, -3960844, 695908, -177054, -328883, -169228, 73378, -1433182, -3562193, -4511829, -1826963]
    f12 := #[483480, -4613055, 5336097, 1087922, 2170442, -1684294, 930758, 80180, -1630750, -6659887, -4527017, -510203, -37920, 830771, -9503, -235170, -945903, -3864336, -6404424, -3622524, -417431]
    f20 := #[]
    f21 := #[240335, -1830847, 1868324, 1259250, 2352439, -160604, -2215676, -1008581, -438887, -2713086, -2763833, -88634, -189337, -154185, -602266, -156573, -265935, -1403300, -3024281, -2344674, -1246635]
    f22 := #[634923, -4631830, 3103103, 1024865, 2246613, 1184087, -872623, -1008105, -1909393, -6029169, -4938313, 771971, -99735, 107093, -148465, -141143, -1005175, -2149219, -3206981, -2839437, -79822] }

/-- Trapezoid triangle certificate 62 (`kind = "outer"`, `verts = [[5, 2], [6, 2], [5, 3]]`). -/
def certTri62 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 2)
    v1 := (6, 2)
    v2 := (5, 3)
    rNum0 := 43
    rNum1 := 17
    rNum2 := 17
    bwInt := #[73943, 861632, 5363, 977071, 854331, 6555, 712392, 967775, 830702, 734079, 629982, 1975827, 1251843, 1644881, 1291438, 1592320, 2037772, 115373, 105226, 93917, 84328]
    cwInt := #[73943, 861632, -2568807, 346317, -21903, 2572383, 3549540, 5818278, -785424, -1414146, -651144, 1110619, -159993, -881397, 401475, 919242, 973899, -307152, -740379, -540366, -104257]
    g0 := (-9394043, 752795)
    g1 := (-10364425, 1233521)
    g2 := (-10364397, -588349)
    f00 := #[36917, -473675, 1392732, 358782, 376427, -82817, -1369230, -1673637, 763450, 952726, 1214637, -926362, -73266, -124195, 242066, -145929, 391931, -1150794, 24678, -162085, -1625085]
    f01 := #[222271, -2891089, 2961200, 1662173, 2089587, 324467, -606658, -34281, -749866, -2747495, -1729040, 54254, 140568, -13052, -1018255, -108078, -190864, -2470837, -5274813, -4406838, -2421526]
    f02 := #[328810, -4468228, 4989646, 1258328, 1637936, 665779, 155902, -523298, -1617415, -4782149, -2910075, 76893, 8263, 229518, -55093, -180880, -1437042, -3195071, -5084752, -4888019, -1583787]
    f10 := #[]
    f11 := #[397074, -2550365, 2191863, 1844632, 2454888, -260719, -1508504, -325703, -527742, -3010183, -1292249, -148687, -49237, -39901, -1071463, -133898, -154172, -2742904, -6355063, -7272301, -2647326]
    f12 := #[524430, -3998535, 3586115, 732815, 1691126, -554438, -158969, -559465, 574316, -3771128, -2646226, -319376, -41861, -10742, -72656, -111294, -1018544, -5201238, -8838386, -6330795, -1715212]
    f20 := #[]
    f21 := #[346075, -2102682, 1638337, 1648993, 2076766, -301228, -1694440, -474787, -294973, -2355065, -1283342, 28301, 9584, -107387, -1578325, -218316, -167722, -2311537, -5912439, -5885584, -2179538]
    f22 := #[609729, -4276399, 2901321, 1261806, 1849148, 121584, -325896, -1212201, -1007045, -4970114, -3125959, 5697, -70608, 152703, -173337, -182116, -1186592, -3107496, -6745029, -5434053, -1479127] }

/-- Trapezoid triangle certificate 63 (`kind = "outer"`, `verts = [[6, 1], [7, 1], [6, 2]]`). -/
def certTri63 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (6, 1)
    v1 := (7, 1)
    v2 := (6, 2)
    rNum0 := 43
    rNum1 := 17
    rNum2 := 17
    bwInt := #[51216, 887973, 5333, 961997, 901307, 5971, 680236, 850076, 818195, 752246, 721234, 4192234, 1156958, 1314330, 1284510, 1407695, 1786575, 82421, 100541, 87481, 75966]
    cwInt := #[51216, 887973, -2647920, 222072, 40002, 2649834, 3605274, 4988454, -653478, -1338510, -580221, 3302347, -374385, -1103379, 441591, 634806, 855489, -374146, -854454, -784821, -271788]
    g0 := (-9402264, 2720416)
    g1 := (-10364294, 3206176)
    g2 := (-10364195, 1360273)
    f00 := #[47892, -439819, 979678, 363484, 380664, 779172, -1730959, -2055076, 781050, 1142582, 936317, -1135012, -133269, -139209, 701502, 34524, 818657, -970369, -597767, -587563, -1170020]
    f01 := #[210491, -3413285, 4943068, 1489331, 1776333, 714929, -228011, -203098, -783800, -2539134, -1204871, 26331, 361077, 51336, -1099509, -303613, -330211, -2686860, -6146413, -5805260, -3006510]
    f02 := #[249760, -4245565, 6214119, 1427206, 1404510, 934666, -92223, 66727, -1366241, -3624439, -1712497, 45337, 61310, 468787, -272548, -315631, -1200687, -3482462, -6184994, -6012964, -2367778]
    f10 := #[]
    f11 := #[411647, -2969972, 3601143, 1639316, 1976503, -427286, -887261, -445610, -553709, -2366077, -620014, -973354, 458699, -232302, -890310, -225341, -182243, -2891625, -6940350, -8644779, -3395028]
    f12 := #[447203, -3779044, 4915979, 1131540, 1475426, -638307, -321540, -477109, 224767, -2895260, -1437481, -1196912, -225786, 458974, -154395, -202384, -872940, -4910811, -8315206, -7106156, -2540092]
    f20 := #[]
    f21 := #[393124, -2438194, 2238826, 1502685, 1736649, -34617, -2055987, -1053393, -267405, -1711056, -505291, 80170, -31728, -143273, -1596227, -349500, -391635, -2576698, -6961437, -7489509, -3168783]
    f22 := #[567927, -3946272, 3388740, 1471522, 1588854, 808098, -1024010, -1723477, -732030, -3342213, -1655474, 614027, -113488, 47132, -394641, -339971, -1499169, -3512959, -7977620, -7322178, -2624414] }

/-- Trapezoid triangle certificate 64 (`kind = "outer"`, `verts = [[7, 0], [8, 0], [7, 1]]`). -/
def certTri64 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (7, 0)
    v1 := (8, 0)
    v2 := (7, 1)
    rNum0 := 43
    rNum1 := 17
    rNum2 := 17
    bwInt := #[43865, 895866, 5315, 944218, 935415, 5854, 719878, 773884, 781751, 744188, 768529, 4260500, 1351825, 1402837, 1348495, 1289477, 1536270, 71359, 83348, 83399, 68469]
    cwInt := #[43865, 895866, -2671653, 145056, 118647, 2673270, 3997266, 4374120, -632457, -1437474, -619305, 3363017, -104409, -301818, 374619, 243654, 600756, -337106, -776382, -762972, -326739]
    g0 := (-9401192, 4686513)
    g1 := (-10364562, 5166424)
    g2 := (-10364520, 3303805)
    f00 := #[47405, -442107, 945627, 360240, 372344, 1088945, -1791850, -1918552, 853935, 1309662, 806530, -1442282, -140951, -143550, 885415, 63496, 882702, -973339, -647303, -655770, -911650]
    f01 := #[228820, -3860475, 5847586, 1527907, 1774775, 888052, 49337, -182010, -1278650, -3291489, -1461774, 24520, 450934, 60721, -1104808, -342708, -336479, -2562284, -5862493, -5861098, -3171584]
    f02 := #[220095, -3861967, 5722579, 1726769, 1481193, 854915, -171842, 88131, -1532389, -3362751, -1310495, 19638, 59497, 462881, -333165, -341488, -1057365, -3198702, -5881707, -5898487, -2466071]
    f10 := #[]
    f11 := #[451074, -3332847, 4014844, 1633294, 1829534, -231360, -936062, -490022, -953176, -2683521, -763594, -853077, 364702, -222934, -927476, -216123, -183325, -2782050, -7026702, -8071081, -3644399]
    f12 := #[442392, -3329533, 3830312, 1700058, 1582293, -122287, -509087, -874714, -707683, -2778626, -1007311, -748723, -221899, 383147, -188376, -214110, -892661, -3798446, -7786026, -6832778, -2664553]
    f20 := #[]
    f21 := #[437349, -2803000, 2532170, 1558654, 1751559, 234749, -1838429, -1064027, -728403, -2470991, -835162, 52663, 10976, -147523, -1410547, -299116, -371140, -2482286, -6571727, -7553016, -3281087]
    f22 := #[524331, -3630847, 3482407, 1790214, 1675515, 478852, -1006826, -1648511, -720321, -2972957, -1177370, 219661, -136604, 13666, -351348, -296425, -1439774, -3533547, -7840634, -7417963, -2900330] }

/-- Trapezoid triangle certificate 65 (`kind = "outer"`, `verts = [[1, 7], [1, 6], [0, 7]]`). -/
def certTri65 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (1, 7)
    v1 := (1, 6)
    v2 := (0, 7)
    rNum0 := 42
    rNum1 := 37
    rNum2 := 17
    bwInt := #[148867, 727004, 5244, 5243, 614567, 5254, 5254, 225939, 5248, 5258, 159803, 430463, 422008, 155106, 346710, 6290, 142928, 64462, 464500, 5867, 33743]
    cwInt := #[148867, 727004, -2165280, -2165283, -337311, 2165310, 4330626, 1998792, 2165298, 674712, -1026981, -296571, -915081, -1211925, -1140960, -1992666, 115863, -662557, 1040355, 1028763, 671031]
    g0 := (-10274890, -8803885)
    g1 := (-9371079, -7730893)
    g2 := (-9245520, -9210526)
    f00 := #[]
    f01 := #[79697, -543161, 1477261, 1454624, 1794022, -1055690, -2233556, -3952363, -1821679, -3732930, -2124974, -448990, 158993, -488278, 444481, 149742, 32334, 1077371, 1148499, 457751, 941736]
    f02 := #[938868, -4729369, 9377137, 3748958, 3627904, -4220539, -695002, -8610756, -637926, -2260997, -10748964, -3877642, -134478, -293771, 44320, 30176, -1844412, 269936, 178748, 59057, 6382204]
    f10 := #[13909, -491706, 2443569, 2170004, 492282, -3802464, -6983685, -612665, -4188642, 367168, 827170, 1699172, 4643021, 3134608, 5049627, 854121, -6435352, 3003740, -2594630, -4794925, -520839]
    f11 := #[45825, -1095870, 4468130, 3811092, 1497477, -6721867, -10323236, -3573591, -4926148, -2128793, 329003, 3294563, 4675454, 601475, 4219125, -3108884, -5122872, 2055978, -3176638, -2471521, -910740]
    f12 := #[751153, -4745234, 9026163, 5362708, 3435003, -3395841, -3697282, -6691988, -3702580, -7427823, -9987166, 1330770, 437430, -6745608, -339623, -2947711, -1722660, 1054701, -2643717, 9336322, 5971166]
    f20 := #[77809, -298984, 383069, 573094, 920620, 163194, -129422, 140955, -220913, -178858, -1416955, -203783, -78960, -139727, -57993, -42868, 201114, -82379, -43212, -20063, 103107]
    f21 := #[75771, -316293, 327105, 617732, 1369812, 56439, -110522, -225673, -336053, -906231, -2114935, 16481, -5543, -36143, -23136, -43742, -48042, 61179, -89494, 216996, 528540]
    f22 := #[1090755, -4029357, 1465055, 1524001, 3291311, 637252, 212373, -565386, 308405, -1273410, -9589590, 172829, 43889, 94775, 43529, 35692, -312421, 167075, 60506, -396903, 5837336] }

/-- Trapezoid triangle certificate 66 (`kind = "outer"`, `verts = [[2, 6], [2, 5], [1, 6]]`). -/
def certTri66 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (2, 6)
    v1 := (2, 5)
    v2 := (1, 6)
    rNum0 := 42
    rNum1 := 30
    rNum2 := 17
    bwInt := #[122558, 786804, 5245, 5244, 681468, 5259, 5256, 231385, 5247, 5247, 219409, 1717292, 399760, 7613, 215061, 5486, 131812, 130254, 45921, 23702, 37614]
    cwInt := #[122558, 786804, -2344677, -2344680, -316008, 2344719, 4689426, 1988856, 2344689, 632034, -1070169, 930446, -1161243, -1665786, -1715307, -1987494, 93030, -656559, -194004, 1125525, 636987]
    g0 := (-10325610, -7039866)
    g1 := (-9401557, -5832787)
    g2 := (-9265471, -7448251)
    f00 := #[]
    f01 := #[59616, -1218145, 4698760, 3132654, 1920976, -3771696, -6702481, -5400574, -2865550, -2687829, -3435758, -2240051, -330648, -682063, 297350, -280057, -652377, 429548, -299907, 2040928, 3440101]
    f02 := #[789618, -4818741, 10896512, 1974344, 3538933, -5669401, -2088707, -8527547, 1686003, -4351743, -10049336, -4971705, -292822, -352780, -48804, -117103, -2559376, 1187835, 861815, 3608687, 5393981]
    f10 := #[24487, -472731, 2020153, 1621688, 448426, -2626987, -5163669, -1114365, -845051, 968599, 1047023, 497498, 3268955, 2405861, 1681898, -6367490, -2797404, -782335, -5364171, -2074447, -1006864]
    f11 := #[26496, -1761563, 7133090, 4538458, 1669209, -9424110, -12631080, -3803895, -3376331, -1512610, -711994, 1517650, 2351992, -4240242, 1989286, -3867300, -3110651, -424869, -3396136, 450781, 881809]
    f12 := #[623515, -4716122, 9795101, 2192588, 3323814, -3193461, -3408274, -6373422, 2965958, -6523322, -9339028, 1306003, -1225454, -6442473, -727478, -2749628, -2790598, -918194, -1370552, 8427271, 4995138]
    f20 := #[75926, -347544, 414565, 1177715, 1155864, 196331, -579607, -501451, -973238, -1057354, -1130701, -94253, -107758, -42055, -71439, -89138, 191900, -145957, -114544, -124384, -347183]
    f21 := #[117649, -808948, 854293, 1718596, 1885155, -65162, -285645, -584706, -1531375, -1092318, -3614043, 13547, 34011, -46825, 12546, -7044, -112110, 547713, 147644, 871605, 1443773]
    f22 := #[884282, -4276595, 3221814, 852190, 3302318, 603554, -27576, -678822, 905428, -1352642, -9786404, 123740, 22597, 108498, 38124, 31700, -434421, 709022, 811281, 1165466, 5905771] }

/-- Trapezoid triangle certificate 67 (`kind = "outer"`, `verts = [[3, 5], [3, 4], [2, 5]]`). -/
def certTri67 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (3, 5)
    v1 := (3, 4)
    v2 := (2, 5)
    rNum0 := 42
    rNum1 := 24
    rNum2 := 17
    bwInt := #[107962, 815156, 5332, 312452, 730304, 6066, 6761, 610611, 5257, 5312, 299189, 2856228, 280802, 594485, 40091, 6254, 526587, 6073, 82196, 17947, 48024]
    cwInt := #[107962, 815156, -2429472, -1508112, -254556, 2431674, 3024798, 4140786, 586527, -1333728, -1038789, 2038870, -692478, -2120973, -490824, -2300988, -1029120, 112502, 1819101, 1998114, 526213]
    g0 := (-10336157, -4997520)
    g1 := (-9365060, -3669114)
    g2 := (-9327228, -5381941)
    f00 := #[]
    f01 := #[36330, -1843041, 7831854, 2727934, 1977293, -7243380, -4894671, -3825367, -1303073, -4239254, -2891508, -2356303, -1035073, -626385, -1142577, -498428, -1455262, 327987, 2960918, 8102823, 1923725]
    f02 := #[761910, -4497914, 5300717, 2839149, 3293211, -1729166, -2632084, -2139483, -3438178, -12489998, -8621894, -1063151, -252640, 506590, -338652, -608646, -4006130, 2037971, 880291, 9141139, 3722113]
    f10 := #[45367, -444255, 1352374, 1634145, 429600, -1045888, -3452157, -2053996, -1403015, -957592, 1993669, 110952, 260651, 236929, 223527, -176921, -2163, 125125, -193610, -928553, -2213871]
    f11 := #[160607, -1876920, 3288946, 2470778, 3239809, -1010564, -1713775, -1970877, -1844257, -5598190, -6488199, -49817, 25859, -146654, -620437, -369176, -1106156, 1272731, 1528292, 5313226, 4370565]
    f12 := #[551366, -4445621, 5046058, 1605655, 2773600, 895252, -1137166, -2064939, -760378, -5610317, -7687650, 247161, -7641, 117613, -199849, -581184, -2595452, 940717, 2941866, 6162420, 3278663]
    f20 := #[57855, -399243, 877775, 1376311, 658276, -283746, -1741521, -844850, -1130489, -1108872, 390492, -123390, 8277, 51026, 4034, -139579, 99486, -48671, -55778, -263809, -923157]
    f21 := #[138323, -1363262, 1690319, 2013842, 3216195, -360772, -592069, -809365, -1666631, -4591378, -5957680, 1391, 60132, -76709, -141911, -116204, -420606, 1177916, 795705, 2885368, 2737429]
    f22 := #[698954, -4433419, 2913704, 1300248, 2942596, 760107, -356174, -729709, -263503, -5345096, -8475647, 196510, 12547, 142833, -28579, -193417, -1060230, 1070000, 1720142, 3338976, 4242550] }

/-- Trapezoid triangle certificate 68 (`kind = "outer"`, `verts = [[4, 4], [4, 3], [3, 4]]`). -/
def certTri68 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (4, 4)
    v1 := (4, 3)
    v2 := (3, 4)
    rNum0 := 42
    rNum1 := 19
    rNum2 := 17
    bwInt := #[104872, 826066, 5547, 805400, 771949, 6655, 527054, 976267, 551770, 544310, 430029, 4118750, 764255, 531299, 682308, 1340355, 1818858, 79180, 50418, 57709, 53027]
    cwInt := #[104872, 826066, -2461557, -61998, -162351, 2464881, 3253038, 6149022, -698892, -1241838, -863409, 3289360, -918240, -4412739, -399867, 297324, 479022, 14004, -99867, 186876, 252721]
    g0 := (-10339655, -2926102)
    g1 := (-9363239, -1589832)
    g2 := (-9341225, -3381574)
    f00 := #[]
    f01 := #[87775, -2329612, 7177421, 1338274, 1854261, -5944929, 763081, 480385, -504467, -1796402, -911249, -4381963, 555916, -236395, -442068, -231190, 7563, -792936, -1931753, -1722988, -1444732]
    f02 := #[541373, -4866432, 5879550, 1201071, 2545187, -1384668, 290585, -224207, -2609013, -8407999, -6195830, -461622, -65320, 446548, -124227, -139652, -1069629, -2423556, -4993709, -659499, 1066314]
    f10 := #[46710, -443946, 1213149, 819036, 497752, -817765, -1797222, -1421325, -283106, -370788, 1026354, 88685, 6837, -16693, -129149, -205635, 50561, -620882, -234580, -298859, -1396379]
    f11 := #[217890, -2319513, 2263654, 1324675, 2706671, -171317, -390595, -584188, -977245, -3259246, -3638502, 19424, 48360, -73245, -453401, -159691, -335591, -680014, -1247420, -1051365, -130142]
    f12 := #[445318, -4444829, 3316337, 512061, 2190858, 488430, -389365, -693047, -2142158, -5728189, -5541953, 119655, -25201, 130351, -142389, -235864, -1296632, -1081867, -1626271, -479659, 1078005]
    f20 := #[52239, -422311, 971867, 821692, 580101, -353506, -1134772, -546014, -606344, -693697, 325268, -91253, 5418, -23443, -58419, -107162, 64241, -263647, -159482, -151031, -948302]
    f21 := #[193375, -1797172, 922930, 1222930, 2717604, -80936, -238672, -376397, -850384, -3312368, -3769054, 36233, 58526, -38660, -127361, -85847, -186240, -385642, -776909, -514570, -276994]
    f22 := #[572616, -4534529, 1490057, 438878, 2308855, 400167, -239257, -550729, -1954506, -5829105, -6008961, 111003, -2749, 73416, -71449, -125581, -797314, -752511, -1073065, -703708, 1398999] }

/-- Trapezoid triangle certificate 69 (`kind = "outer"`, `verts = [[5, 3], [5, 2], [4, 3]]`). -/
def certTri69 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (5, 3)
    v1 := (5, 2)
    v2 := (4, 3)
    rNum0 := 42
    rNum1 := 17
    rNum2 := 17
    bwInt := #[119371, 810479, 5410, 968764, 785513, 6905, 672529, 951676, 838634, 707330, 497393, 1875068, 988897, 1226045, 1457378, 1668996, 2083241, 198188, 103498, 97016, 79452]
    cwInt := #[119371, 810479, -2415207, 474855, -74898, 2419692, 3053004, 5827392, -865245, -1418808, -789462, 1060104, -581883, -2095074, 1218435, 1720014, 1345359, -221901, -711702, -257178, 133333]
    g0 := (-10344785, -745853)
    g1 := (-9371632, 633826)
    g2 := (-9364196, -1195409)
    f00 := #[]
    f01 := #[317717, -2310259, 2812763, 1854975, 2740447, -1459276, -2037587, -284462, -408911, -3896066, -1413284, -333907, -166875, -94313, -2551756, -327804, -241542, -2611748, -5520167, -6077715, -2412424]
    f02 := #[550266, -4392300, 4571450, 2452, 2172267, -1581938, 73098, -1701697, 2139003, -5198382, -4651234, -492098, -65892, -191763, -212558, -257583, -2474477, -6663145, -10565876, -5148516, -354162]
    f10 := #[40612, -462718, 1405221, 520349, 605269, -677434, -1116914, -1584016, 94250, -7536, 466157, -286034, -50186, -94955, -31778, -163655, -83423, -945981, 69525, 92915, -1316582]
    f11 := #[286056, -2791787, 1989956, 1800074, 2548092, 157432, -694845, 32081, -845505, -2950614, -2561097, 62890, 31871, -7818, -693342, -33933, -57845, -2473463, -4209100, -2622589, -1811134]
    f12 := #[438704, -4046281, 2165555, 875289, 1979228, 176798, 90475, -733249, -1762254, -5492548, -4289342, 62526, -3979, 61778, 3784, -75416, -1038003, -2831135, -3443245, -3196568, -118230]
    f20 := #[43105, -454173, 1296526, 541581, 636152, -409168, -1020582, -1226553, -141236, -34393, 290004, -404235, -53589, -107936, -38474, -113055, 36532, -596662, 39252, 14266, -1384970]
    f21 := #[244770, -2306567, 1133186, 1629318, 2517073, 83937, -523013, -16831, -613327, -3052612, -2971462, 54608, 38622, -1867, -409535, -41026, -82397, -2009812, -3143266, -1648087, -1740776]
    f22 := #[511699, -4339117, 1754446, 896937, 2079795, 223763, 80335, -687881, -1779793, -5828450, -4767922, 60075, 8253, 84544, 6836, -94810, -932998, -2346781, -2398808, -2753854, 52924] }

/-- Trapezoid triangle certificate 70 (`kind = "outer"`, `verts = [[6, 2], [6, 1], [5, 2]]`). -/
def certTri70 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (6, 2)
    v1 := (6, 1)
    v2 := (5, 2)
    rNum0 := 42
    rNum1 := 17
    rNum2 := 17
    bwInt := #[76859, 859082, 5346, 970597, 850895, 6012, 510913, 748049, 831112, 744156, 641696, 4580366, 1000122, 1263105, 792123, 1099445, 1453387, 97403, 75521, 67441, 62654]
    cwInt := #[76859, 859082, -2561208, 334545, -24561, 2563206, 2364312, 4505340, -753000, -1309524, -603036, 3719286, 283473, -709500, 79929, 384498, 490941, -343224, -932688, -747786, -168831]
    g0 := (-10345450, 1234209)
    g1 := (-9386252, 2623779)
    g2 := (-9382258, 764050)
    f00 := #[]
    f01 := #[383264, -2584430, 3367724, 1767792, 2289659, -415606, -1537423, -672605, -396674, -2388453, -873575, -884138, 374891, -288927, -1334447, -314281, -257102, -2810155, -6816288, -8336760, -2981765]
    f02 := #[504199, -4060218, 5406207, 594924, 1531100, -319812, -512313, -788665, 957522, -3078907, -2242191, -858712, -266580, 392102, -247725, -251005, -1331626, -5476413, -9168935, -7006648, -2009195]
    f10 := #[43095, -462808, 1244128, 484590, 556722, -420371, -934684, -1705305, 701330, 335236, 718664, -321844, -96593, 5963, 23673, -283231, 262228, -1525653, -226743, -527654, -1381867]
    f11 := #[291583, -3257402, 3714530, 1764630, 2105303, 420197, -731559, -387422, -1006535, -2713730, -1684859, 74955, 69212, -67705, -1199157, -170730, -299156, -2582536, -5250751, -3733545, -2340734]
    f12 := #[336128, -3886477, 4060334, 1148097, 1469984, 546303, -351950, -739363, -1445345, -4011701, -2424282, 117545, -65651, 186146, -186600, -280092, -1275743, -3204322, -4201786, -4071570, -1352917]
    f20 := #[44706, -457796, 1181152, 511311, 563468, -307569, -950694, -1407221, 502687, 279083, 698406, -337395, -91953, -21553, -56029, -259603, 349510, -1207060, -157308, -456505, -1558309]
    f21 := #[250480, -2786910, 2766114, 1625872, 2033769, 264119, -610229, -381731, -790481, -2597034, -1796132, 57879, 49030, -67545, -927343, -139610, -282838, -2193112, -4577333, -3234331, -2278585]
    f22 := #[392070, -4250334, 4255711, 1188128, 1535685, 661446, -245006, -712434, -1478352, -4343596, -2749001, 124534, -48952, 199407, -134954, -252668, -1277782, -2941361, -3777348, -4012966, -1375154] }

/-- Trapezoid triangle certificate 71 (`kind = "outer"`, `verts = [[7, 1], [7, 0], [6, 1]]`). -/
def certTri71 : TriCertData3D :=
  { isOuter := true
    pqDenom := 8
    rDen := 16
    denom := 1048576
    v0 := (7, 1)
    v1 := (7, 0)
    v2 := (6, 1)
    rNum0 := 42
    rNum1 := 17
    rNum2 := 17
    bwInt := #[59678, 879735, 5334, 951215, 892615, 6028, 523531, 634039, 805757, 752034, 721746, 4659069, 1165641, 1307741, 801225, 878471, 1125668, 77249, 78816, 68986, 63251]
    cwInt := #[59678, 879735, -2623203, 214440, 38640, 2625285, 2680302, 3694950, -650814, -1272366, -551247, 3777252, 584097, 171549, -70695, -370224, 140019, -366112, -947097, -900354, -303877]
    g0 := (-10346369, 3205585)
    g1 := (-9388877, 4598309)
    g2 := (-9387795, 2726912)
    f00 := #[]
    f01 := #[429982, -2903433, 3776461, 1621454, 1882038, -179865, -1234326, -737304, -538782, -2034764, -456967, -891954, 362731, -293255, -980023, -217303, -221375, -2860296, -7260587, -8592659, -3567737]
    f02 := #[488382, -3643901, 4913184, 1092679, 1392581, -169857, -652838, -940968, 214007, -2291559, -1198404, -923910, -283342, 362363, -196579, -208427, -974633, -4561285, -8779998, -7471447, -2648614]
    f10 := #[44735, -459567, 1112047, 479799, 529894, 117948, -1077073, -1573139, 930330, 501395, 756219, -587323, -131021, -62971, 315849, -299284, 522924, -1870341, -396323, -586577, -1513421]
    f11 := #[310110, -3667083, 4567191, 1639121, 1870675, 634417, -670776, -486920, -1290499, -2987847, -1560825, 84375, 175420, -77281, -1395858, -237707, -337344, -2494996, -5012075, -3954767, -2569539]
    f12 := #[284620, -3565358, 4271234, 1386796, 1325566, 633941, -521962, -496776, -1541096, -3243298, -1574428, 95701, -84556, 281296, -284124, -301132, -1221646, -3050961, -4103030, -4146764, -1756609]
    f20 := #[45398, -457379, 1085972, 500031, 523934, 129039, -1106559, -1398293, 760533, 481187, 817144, -564327, -121507, -74543, 192211, -278155, 583843, -1564024, -330490, -562540, -1705176]
    f21 := #[269895, -3211018, 3666257, 1540643, 1810818, 458535, -600796, -490508, -1083453, -2802544, -1593249, 65438, 139429, -76908, -1168230, -214108, -339477, -2175872, -4563466, -3690431, -2571302]
    f22 := #[332078, -3969337, 4805855, 1423106, 1381820, 764770, -405646, -495943, -1554076, -3537438, -1812384, 108733, -66181, 293340, -233998, -291910, -1287881, -2888163, -3930064, -4273324, -1924123] }

/-- Complete list of the 72 trapezoid mesh triangles covering `1 / 8 ≤ p + q ≤ 1`. -/
def certTriangles3D : List TriCertData3D :=
  [certTri0, certTri1, certTri2, certTri3, certTri4, certTri5, certTri6, certTri7, certTri8, certTri9, certTri10, certTri11, certTri12, certTri13, certTri14, certTri15, certTri16, certTri17, certTri18, certTri19, certTri20, certTri21, certTri22, certTri23, certTri24, certTri25, certTri26, certTri27, certTri28, certTri29, certTri30, certTri31, certTri32, certTri33, certTri34, certTri35, certTri36, certTri37, certTri38, certTri39, certTri40, certTri41, certTri42, certTri43, certTri44, certTri45, certTri46, certTri47, certTri48, certTri49, certTri50, certTri51, certTri52, certTri53, certTri54, certTri55, certTri56, certTri57, certTri58, certTri59, certTri60, certTri61, certTri62, certTri63, certTri64, certTri65, certTri66, certTri67, certTri68, certTri69, certTri70, certTri71]

/-- **Master 3D Certificate Hypothesis (`ThreeDimPPWBartaCoverHolds`)**:
Asserts that `certRegime1` and all 72 triangles in `certTriangles3D` satisfy their pointwise
continuum and algebraic positivity obligations, as certified by the dual `standard`-tier
interval-arithmetic verifiers in `certificates/ppw-eigenvalue-sum-conjecture-3d/` (`verify.cpp`
and `verify_dyadic.py`). -/
def ThreeDimPPWBartaCoverHolds : Prop :=
  Regime1CornerCert3D certRegime1 ∧
  ∀ T ∈ certTriangles3D, TriCertHolds3D T

end TruthMines.PPWEigenvalueSumConjecture3D
