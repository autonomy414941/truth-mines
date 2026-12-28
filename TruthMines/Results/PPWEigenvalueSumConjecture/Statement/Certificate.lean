module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Real.Sqrt
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Statement
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Statement.Bessel

/-!
# Exact Rational 9-Slab Witness and Certificate Specification (`PlanarPPWBartaCoverHolds`)

Extracted verbatim from `BesselQuotientCalculus.lean` (`abLimitGamma`, `abNum`, `abDen`) and
`CertificateData.lean` (`PlanarPPWBartaCoverHolds` and its exact dyadic rational data).
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

/-- Boundary limit constant $\gamma = -j_{1,1} J_0(j_{1,1}) / (j_{0,1} J_1(j_{0,1})) > 0$. -/
def abLimitGamma : ℝ :=
  -(firstZeroBesselJ1 * realBesselJ 0 firstZeroBesselJ1) /
    (firstZeroBesselJ0 * realBesselJ 1 firstZeroBesselJ0)

/-- Numerator `(j_{1,1} / 2) S₁((j_{1,1} / 2)² t)` of the interior squared-radius profile. -/
def abNum (t : ℝ) : ℝ :=
  (firstZeroBesselJ1 / 2) * besselReducedSeries 1 ((firstZeroBesselJ1 / 2) ^ 2 * t)

/-- Denominator `S₀((j_{0,1} / 2)² t)` of the interior squared-radius profile. -/
def abDen (t : ℝ) : ℝ :=
  besselReducedSeries 0 ((firstZeroBesselJ0 / 2) ^ 2 * t)

end

/-! ## Dyadic Rational Coefficient Lookup and Chebyshev / Monomial Bases -/

/-- Common dyadic denominator `2 ^ 30 = 1073741824` of `certificate_data.json`. -/
def certDenom : ℝ := (2 : ℝ) ^ 30

/-- Common rational denominator `200` of the slab endpoints `h_a, h_b ∈ [0, 1]`. -/
def certHDen : ℝ := 200

/-- Rational coefficient `cs[idx] / denom` (defaulting to `0` out of bounds). -/
noncomputable def certCoeff (cs : Array ℤ) (denom : ℝ) (idx : ℕ) : ℝ :=
  ((cs.getD idx 0 : ℤ) : ℝ) / denom

/-- Shifted Chebyshev polynomial `T_k(2 v - 1)` on `v ∈ [0, 1]`. -/
def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, v => 2 * v - 1
  | k + 2, v => 2 * (2 * v - 1) * chebT (k + 1) v - chebT k v

/-- First derivative `(d/dv) T_k(2 v - 1)` via the exact three-term recurrence of `verify.cpp`. -/
def chebTD1 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 2
  | k + 2, v => 4 * chebT (k + 1) v + 2 * (2 * v - 1) * chebTD1 (k + 1) v - chebTD1 k v

/-- Second derivative `(d²/dv²) T_k(2 v - 1)` via the exact three-term recurrence of `verify.cpp`. -/
def chebTD2 : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | k + 2, v => 8 * chebTD1 (k + 1) v + 2 * (2 * v - 1) * chebTD2 (k + 1) v - chebTD2 k v

/-- Bivariate total-degree `≤ deg` shifted Chebyshev polynomial evaluation
`∑_{0 ≤ d ≤ deg} ∑_{0 ≤ a ≤ d} c_{offset + d(d+1)/2 + a} T_a(2 x - 1) T_{d-a}(2 z - 1)`. -/
noncomputable def bivarChebP (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    ∑ a ∈ Finset.range (d + 1),
      certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebT a x * chebT (d - a) z

/-- Partial derivative `∂_x` of `bivarChebP`. -/
noncomputable def bivarChebPx (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    ∑ a ∈ Finset.range (d + 1),
      certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebTD1 a x * chebT (d - a) z

/-- Partial derivative `∂_z` of `bivarChebP`. -/
noncomputable def bivarChebPz (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    ∑ a ∈ Finset.range (d + 1),
      certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebT a x * chebTD1 (d - a) z

/-- Second partial derivative `∂_{xx}` of `bivarChebP`. -/
noncomputable def bivarChebPxx (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    ∑ a ∈ Finset.range (d + 1),
      certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebTD2 a x * chebT (d - a) z

/-- Second partial derivative `∂_{zz}` of `bivarChebP`. -/
noncomputable def bivarChebPzz (deg offset : ℕ) (cs : Array ℤ) (denom x z : ℝ) : ℝ :=
  ∑ d ∈ Finset.range (deg + 1),
    ∑ a ∈ Finset.range (d + 1),
      certCoeff cs denom (offset + d * (d + 1) / 2 + a) * chebT a x * chebTD2 (d - a) z

/-- Univariate polynomial evaluation `∑_{0 ≤ k < cs.size} (cs[k] / denom) * t ^ k`. -/
noncomputable def poly1DP (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size, certCoeff cs denom k * t ^ k

/-- First derivative of `poly1DP`. -/
noncomputable def poly1DD1 (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size,
    if k = 0 then 0 else (k : ℝ) * certCoeff cs denom k * t ^ (k - 1)

/-- Second derivative of `poly1DP`. -/
noncomputable def poly1DD2 (cs : Array ℤ) (denom t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range cs.size,
    if k ≤ 1 then 0 else (k : ℝ) * ((k - 1 : ℕ) : ℝ) * certCoeff cs denom k * t ^ (k - 2)

/-! ## Exact Bessel-Quotient Radial Functions on `t ∈ [0, 1)` -/

/-- Spectral gap constant `Δ = j_{1,1}² - j_{0,1}²` of the unit disk. -/
noncomputable def ppwDelta : ℝ :=
  firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2

/-- Normalized radial profile `p(t) = abNum t / (γ * abDen t)` (`p(1⁻) = 1`). -/
noncomputable def besselP (t : ℝ) : ℝ :=
  abNum t / (abLimitGamma * abDen t)

/-- First derivative `p'(t)` on `t < 1`. -/
noncomputable def besselPD1 (t : ℝ) : ℝ :=
  (deriv abNum t * abDen t - abNum t * deriv abDen t) / (abLimitGamma * (abDen t) ^ 2)

/-- Second derivative `p''(t)` on `t < 1`. -/
noncomputable def besselPD2 (t : ℝ) : ℝ :=
  ((deriv (deriv abNum) t * abDen t - abNum t * deriv (deriv abDen) t) * abDen t -
    2 * (deriv abNum t * abDen t - abNum t * deriv abDen t) * deriv abDen t) /
    (abLimitGamma * (abDen t) ^ 3)

/-- Isotropic weight quotient `H_{w₀}(t) = (1 - t p(t)²) / (1 - t)²` on `t < 1`. -/
noncomputable def besselHw0 (t : ℝ) : ℝ :=
  (1 - t * (besselP t) ^ 2) / (1 - t) ^ 2

/-- Logarithmic Bessel derivative factor `F(t) = (1 - t) abDen'(t) / abDen(t)` on `t < 1`. -/
noncomputable def besselF (t : ℝ) : ℝ :=
  (1 - t) * deriv abDen t / abDen t

/-- Isotropic vector-field quotient `K₀(t) = H_{w₀}(t) F(t)` on `t < 1`. -/
noncomputable def besselK0 (t : ℝ) : ℝ :=
  besselHw0 t * besselF t

/-- Isotropic radial drift `u₀(t) = (1 - t) K₀(t)` on `t < 1`. -/
noncomputable def besselU0 (t : ℝ) : ℝ :=
  (1 - t) * besselK0 t

/-- Derivative `u₀'(t)` of `(1 - t p(t)²) abDen'(t) / abDen(t)` on `t < 1`. -/
noncomputable def besselU0D1 (t : ℝ) : ℝ :=
  (-(besselP t) ^ 2 - 2 * t * besselP t * besselPD1 t) * (deriv abDen t / abDen t) +
    (1 - t * (besselP t) ^ 2) *
      ((deriv (deriv abDen) t * abDen t - (deriv abDen t) ^ 2) / (abDen t) ^ 2)

/-- First derivative `g'(t)` of `1 - t p(t)²` on `t < 1`. -/
noncomputable def besselGp (t : ℝ) : ℝ :=
  -(besselP t) ^ 2 - 2 * t * besselP t * besselPD1 t

/-- Second derivative `g''(t)` of `1 - t p(t)²` on `t < 1`. -/
noncomputable def besselGpp (t : ℝ) : ℝ :=
  -4 * besselP t * besselPD1 t - 2 * t * ((besselPD1 t) ^ 2 + besselP t * besselPD2 t)

/-- Isotropic potential `W₀(t) = Δ t p(t)² - (p(t)² + (p(t) + 2 t p'(t))²)` on `t < 1`. -/
noncomputable def besselW0 (t : ℝ) : ℝ :=
  ppwDelta * (t * (besselP t) ^ 2) -
    ((besselP t) ^ 2 + (besselP t + 2 * t * besselPD1 t) ^ 2)

/-- Anisotropic potential coefficient `W_{1,rad}(t) = 4 p'(t) (p(t) + t p'(t))` on `t < 1`. -/
noncomputable def besselW1Rad (t : ℝ) : ℝ :=
  4 * besselPD1 t * (besselP t + t * besselPD1 t)

/-- Anisotropic Bessel second-derivative quotient `(1 - t) abDen''(t) / abDen(t)` on `t < 1`. -/
noncomputable def besselV0AnisoU (t : ℝ) : ℝ :=
  (1 - t) * (deriv (deriv abDen) t / abDen t)

/-! ## Slab Data Structures and Verifier-Identical Pointwise Formulas -/

/-- Exact rational witness parameters for Slab 0 (`regime1_oh2_disk`, `h ∈ [0, h_b / h_den]`). -/
structure Regime1SlabData where
  hANum : ℤ
  hBNum : ℤ
  hDen : ℤ
  cP1Num : Array ℤ
  cP1Den : ℤ
  c0Shift : ℤ
  degP2 : ℕ
  degK2 : ℕ
  degPA : ℕ
  cPA : Array ℤ
  cP2 : Array ℤ
  cK21 : Array ℤ
  cK22 : Array ℤ
  alpha2 : ℤ

/-- Endpoint `(cu1, cu2, alpha)` of a Regime-II disk or ellipse slab. -/
structure SlabEndpointData where
  cu1 : Array ℤ
  cu2 : Array ℤ
  alpha : ℤ

/-- Exact rational witness parameters for Slabs 1–5 (`regime2_disk`). -/
structure DiskSlabData where
  hANum : ℤ
  hBNum : ℤ
  hDen : ℤ
  degW : ℕ
  degU : ℕ
  cw : Array ℤ
  ep0 : SlabEndpointData
  ep1 : SlabEndpointData

/-- Exact rational witness parameters for Slabs 6–8 (`regime2_ellipse`). -/
structure EllipseSlabData where
  hANum : ℤ
  hBNum : ℤ
  hDen : ℤ
  r1Num : ℤ
  r1Den : ℤ
  r2Num : ℤ
  r2Den : ℤ
  degEW : ℕ
  degEU : ℕ
  cw : Array ℤ
  ep0 : SlabEndpointData
  ep1 : SlabEndpointData

/-- Exact boundary-cancellation constant `pa_const = 1 / 3 + 2 * P₁(1)` in Slab 0. -/
noncomputable def regime1PAConst (sl : Regime1SlabData) : ℝ :=
  (1 : ℝ) / 3 + 2 * poly1DP sl.cP1Num (sl.cP1Den : ℝ) 1

/-- Polynomial `P_A(t) = pa_const + (1 - t) * P_{A,sub}(t)` in Slab 0. -/
noncomputable def regime1PA (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  regime1PAConst sl + (1 - t) * poly1DP sl.cPA certDenom t

/-- First derivative `P_A'(t)` in Slab 0. -/
noncomputable def regime1PAD1 (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  -poly1DP sl.cPA certDenom t + (1 - t) * poly1DD1 sl.cPA certDenom t

/-- Auxiliary profile `A(t) = (1 - t) P_A(t)` in Slab 0. -/
noncomputable def regime1A (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  (1 - t) * regime1PA sl t

/-- First derivative `A'(t)` in Slab 0. -/
noncomputable def regime1AD1 (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  -regime1PA sl t + (1 - t) * regime1PAD1 sl t

/-- First-order radial source `S₁(t)` in Slab 0 (`verify.cpp` / `verify_arb.py`). -/
noncomputable def regime1S1 (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  let u := 1 - t
  let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
  let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
  let P1dd := poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t
  let g1d := -2 * u * P1 + u ^ 2 * P1d
  let g1dd := 2 * P1 - 4 * u * P1d + u ^ 2 * P1dd
  let J1t := (1 - 3 * t) * P1 + t * u * P1d
  let S1w1 := -(6 * g1d + 2 * t * g1dd) - 4 * besselF t * J1t
  besselW1Rad t - ppwDelta * (besselP t) ^ 2 + 2 * besselGpp t +
    4 * besselU0D1 t + 4 * (besselK0 t) ^ 2 / besselHw0 t + S1w1

/-- First-order angular balancing profile `B(t)` in Slab 0 (`B(1⁻) = 0`). -/
noncomputable def regime1B (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * regime1S1 sl t - 2 * regime1A sl t -
    t * regime1AD1 sl t - 2 * t * besselF t * regime1PA sl t

/-- Quotient `K_B(t) = B(t) / (1 - t)` on `t ∈ [0, 1)`. -/
noncomputable def regime1KB (sl : Regime1SlabData) (t : ℝ) : ℝ :=
  regime1B sl t / (1 - t)

/-- The 5 pointwise functions (`mode = 0..4`) checked by `verify_regime1_slab` in `verify.cpp`
and `verify_arb.py`. -/
noncomputable def regime1EvalMode (sl : Regime1SlabData) (mode : ℕ) (t c : ℝ) : ℝ :=
  let h1 : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  let c0 : ℝ := (sl.c0Shift : ℝ)
  let alp2 : ℝ := (sl.alpha2 : ℝ) / certDenom
  let u := 1 - t
  let u2 := u ^ 2
  let x2 := t * c
  let z2 := t * (1 - c)
  let q := x2 - z2
  if mode = 0 then
    bivarChebP sl.degP2 0 sl.cP2 certDenom x2 z2 + c0
  else if mode = 1 then
    besselHw0 t
  else
    let P1 := poly1DP sl.cP1Num (sl.cP1Den : ℝ) t
    if mode = 2 then
      besselHw0 t + h1 * (q * P1 - h1 * c0)
    else
      let P1d := poly1DD1 sl.cP1Num (sl.cP1Den : ℝ) t
      let P1dd := poly1DD2 sl.cP1Num (sl.cP1Den : ℝ) t
      let g1 := u2 * P1
      let g1d := -2 * u * P1 + u2 * P1d
      let g1dd := 2 * P1 - 4 * u * P1d + u2 * P1dd
      let F := besselF t
      let PA := regime1PA sl t
      let A := regime1A sl t
      let Ad := regime1AD1 sl t
      let KB := regime1KB sl t
      let B := regime1B sl t
      let Bd := deriv (regime1B sl) t
      let q2 := q ^ 2
      let K11r := q * PA - 2 * z2 * KB
      let K12r := q * PA + 2 * x2 * KB
      let d1G1 := (3 * x2 - z2) * A + 2 * x2 * q * Ad - 2 * z2 * B - 4 * x2 * z2 * Bd
      let d2G2 := (x2 - 3 * z2) * A + 2 * z2 * q * Ad + 2 * x2 * B + 4 * x2 * z2 * Bd
      let Lbase :=
        (2 * g1 + 4 * t * g1d + 2 * q2 * g1dd) +
          4 * F * (t * u * P1 + q2 * (-2 * P1 + u * P1d)) +
          4 * q2 * u * P1 * besselV0AnisoU t +
          (d1G1 - d2G2) + 4 * F * (x2 * K11r - z2 * K12r) + alp2 * (q * (besselP t) ^ 2)
      let P2v := bivarChebP sl.degP2 0 sl.cP2 certDenom x2 z2
      let P2x := bivarChebPx sl.degP2 0 sl.cP2 certDenom x2 z2
      let P2z := bivarChebPz sl.degP2 0 sl.cP2 certDenom x2 z2
      let P2xx := bivarChebPxx sl.degP2 0 sl.cP2 certDenom x2 z2
      let P2zz := bivarChebPzz sl.degP2 0 sl.cP2 certDenom x2 z2
      let dw1 := -2 * P2v + u * P2x
      let dw2 := -2 * P2v + u * P2z
      let d11p2 := (8 * x2 - 4 * u) * P2v - 16 * x2 * u * P2x + 2 * u2 * (P2x + 2 * x2 * P2xx)
      let d22p2 := (8 * z2 - 4 * u) * P2v - 16 * z2 * u * P2z + 2 * u2 * (P2z + 2 * z2 * P2zz)
      let Pk21 := bivarChebP sl.degK2 0 sl.cK21 certDenom x2 z2
      let Pk21x := bivarChebPx sl.degK2 0 sl.cK21 certDenom x2 z2
      let tk21 := (-2 * x2 + u) * Pk21 + 2 * x2 * u * Pk21x + 4 * F * x2 * Pk21
      let Pk22 := bivarChebP sl.degK2 0 sl.cK22 certDenom x2 z2
      let Pk22z := bivarChebPz sl.degK2 0 sl.cK22 certDenom x2 z2
      let tk22 := (-2 * z2 + u) * Pk22 + 2 * z2 * u * Pk22z + 4 * F * z2 * Pk22
      let L0val := Lbase - (1 / 2 : ℝ) * (d11p2 + d22p2) - 4 * F * (x2 * dw1 + z2 * dw2) - tk21 - tk22
      if mode = 3 then
        L0val - (x2 * K11r ^ 2 + z2 * K12r ^ 2) / besselHw0 t
      else
        let L1val :=
          (1 / 2 : ℝ) * (d11p2 - d22p2) + 4 * F * (x2 * dw1 - z2 * dw2) +
            4 * q * u * P2v * besselV0AnisoU t + tk21 - tk22
        let Haff1 := besselHw0 t + h1 * (q * P1 - h1 * c0)
        let t1r := (1 - (1 / 2 : ℝ) * h1) * K11r + h1 * Pk21
        let t2r := h1 * Pk21
        let t3r := (1 + (1 / 2 : ℝ) * h1) * K12r + h1 * Pk22
        let t4r := h1 * Pk22
        let num1 := x2 * (t1r ^ 2 + t2r ^ 2) + z2 * (t3r ^ 2 + (2 + h1) * t4r ^ 2)
        L0val + h1 * L1val - num1 / Haff1

/-- Complete certificate condition checked by `verify_regime1_slab` on Slab 0. -/
def Regime1SlabCert (sl : Regime1SlabData) : Prop :=
  let h1 : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  let alp2 : ℝ := (sl.alpha2 : ℝ) / certDenom
  0 < ppwDelta - 1 - h1 * (ppwDelta + 1) - h1 ^ 2 * |alp2| ∧
  0 < ppwDelta - h1 * ppwDelta - h1 ^ 2 * |alp2| ∧
  (∀ mode : ℕ, mode < 5 → ∀ t ∈ Ico (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
    0 < regime1EvalMode sl mode t c)

/-- Weight quotient `H(t, c)` checked by `verify_disk_slab` (`Slab{idx}_H`). -/
noncomputable def diskEvalH (sl : DiskSlabData) (t c : ℝ) : ℝ :=
  certCoeff sl.cw certDenom 0 * besselHw0 t +
    bivarChebP sl.degW 1 sl.cw certDenom (t * c) (t * (1 - c))

/-- Endpoint Barta deficit `E_{ep}(t, c)` checked by `verify_disk_slab` (`Slab{idx}_ep{e}`). -/
noncomputable def diskEvalEp (sl : DiskSlabData) (hep : ℝ) (ep : SlabEndpointData) (t c : ℝ) : ℝ :=
  let u := 1 - t
  let u2 := u ^ 2
  let x2 := t * c
  let z2 := t * (1 - c)
  let q := x2 - z2
  let cw0 := certCoeff sl.cw certDenom 0
  let Pw := bivarChebP sl.degW 1 sl.cw certDenom x2 z2
  let Pwx := bivarChebPx sl.degW 1 sl.cw certDenom x2 z2
  let Pwz := bivarChebPz sl.degW 1 sl.cw certDenom x2 z2
  let Pwxx := bivarChebPxx sl.degW 1 sl.cw certDenom x2 z2
  let Pwzz := bivarChebPzz sl.degW 1 sl.cw certDenom x2 z2
  let Hval := cw0 * besselHw0 t + Pw
  let wval := u2 * Hval
  let w11 := cw0 * (2 * besselGp t + 4 * x2 * besselGpp t) +
    ((8 * x2 - 4 * u) * Pw - 16 * x2 * u * Pwx + 2 * u2 * (Pwx + 2 * x2 * Pwxx))
  let w22 := cw0 * (2 * besselGp t + 4 * z2 * besselGpp t) +
    ((8 * z2 - 4 * u) * Pw - 16 * z2 * u * Pwz + 2 * u2 * (Pwz + 2 * z2 * Pwzz))
  let c10 := certCoeff ep.cu1 certDenom 0
  let c20 := certCoeff ep.cu2 certDenom 0
  let alp := (ep.alpha : ℝ) / certDenom
  let Pu1 := bivarChebP sl.degU 1 ep.cu1 certDenom x2 z2
  let Pu1x := bivarChebPx sl.degU 1 ep.cu1 certDenom x2 z2
  let Pu2 := bivarChebP sl.degU 1 ep.cu2 certDenom x2 z2
  let Pu2z := bivarChebPz sl.degU 1 ep.cu2 certDenom x2 z2
  let K1r := c10 * 2 * besselK0 t + Pu1
  let dU1 := c10 * (2 * besselU0 t + 4 * x2 * besselU0D1 t) + (-2 * x2 + u) * Pu1 + 2 * x2 * u * Pu1x
  let K2r := c20 * 2 * besselK0 t + Pu2
  let dU2 := c20 * (2 * besselU0 t + 4 * z2 * besselU0D1 t) + (-2 * z2 + u) * Pu2 + 2 * z2 * u * Pu2z
  besselW0 t + hep * (q * besselW1Rad t) + alp * (q * (besselP t) ^ 2) -
    firstZeroBesselJ0 ^ 2 * wval -
    (1 / 2 : ℝ) * ((1 - hep) * w11 + (1 + hep) * w22) -
    (1 - hep) * (dU1 + x2 * K1r ^ 2 / Hval) -
    (1 + hep) * (dU2 + z2 * K2r ^ 2 / Hval)

/-- Complete certificate condition checked by `verify_disk_slab` on Slabs 1–5. -/
def DiskSlabCert (sl : DiskSlabData) : Prop :=
  let ha : ℝ := (sl.hANum : ℝ) / (sl.hDen : ℝ)
  let hb : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  let alp0 : ℝ := (sl.ep0.alpha : ℝ) / certDenom
  let alp1 : ℝ := (sl.ep1.alpha : ℝ) / certDenom
  0 < ppwDelta - 1 - |alp0 - ha| ∧
  0 < ppwDelta - |alp0| ∧
  0 < ppwDelta - 1 - |alp1 - hb| ∧
  0 < ppwDelta - |alp1| ∧
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
    0 < diskEvalH sl t c ∧
    0 < diskEvalEp sl ha sl.ep0 t c ∧
    0 < diskEvalEp sl hb sl.ep1 t c)

/-- 1D ellipse boundary positivity expression checked across `c ∈ [0, 1]` (`N_ARC = 512`). -/
noncomputable def ellipseBoundaryVal (sl : EllipseSlabData) (hep : ℝ) (ep : SlabEndpointData)
    (c : ℝ) : ℝ :=
  let R1 : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
  let R2 : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)
  let alp : ℝ := (ep.alpha : ℝ) / certDenom
  let x2 := R1 ^ 2 * c
  let z2 := R2 ^ 2 * (1 - c)
  let invR2 := 1 / (x2 + z2)
  let qr2 := (x2 - z2) * invR2
  (ppwDelta - invR2) + hep * (-qr2 * invR2) + alp * qr2

/-- Inner-disk (`t < 1`) weight quotient checked by `verify_ellipse_slab` (`Slab{idx}_inner_H`). -/
noncomputable def ellipseEvalInnerH (sl : EllipseSlabData) (t c : ℝ) : ℝ :=
  let R1 : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
  let R2 : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)
  let x2 := t * c
  let z2 := t * (1 - c)
  let xh := x2 / R1 ^ 2
  let zh := z2 / R2 ^ 2
  let ru2 := ((1 - t) / (1 - (xh + zh))) ^ 2
  bivarChebP sl.degEW 3 sl.cw certDenom xh zh +
    certCoeff sl.cw certDenom 0 * ru2 * besselHw0 t +
    certCoeff sl.cw certDenom 1 * ru2 +
    certCoeff sl.cw certDenom 2 * ru2 * (x2 - z2)

/-- Outer-annulus (`s ∈ [0, 1]`) weight quotient checked by `verify_ellipse_slab`
(`Slab{idx}_outer_H`). -/
noncomputable def ellipseEvalOuterH (sl : EllipseSlabData) (s c : ℝ) : ℝ :=
  let R1 : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
  let R2 : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)
  let rEllSq := 1 / (c / R1 ^ 2 + (1 - c) / R2 ^ 2)
  let t := 1 + s * (rEllSq - 1)
  bivarChebP sl.degEW 3 sl.cw certDenom ((t * c) / R1 ^ 2) ((t * (1 - c)) / R2 ^ 2)

/-- Inner-disk (`t < 1`) endpoint Barta deficit checked by `verify_ellipse_slab`
(`Slab{idx}_inner_ep{e}`). -/
noncomputable def ellipseEvalInnerEp (sl : EllipseSlabData) (isHOne : Bool) (hep : ℝ)
    (ep : SlabEndpointData) (t c : ℝ) : ℝ :=
  let R1 : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
  let R2 : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)
  let invR1 := 1 / R1
  let invR2 := 1 / R2
  let invR1Sq := invR1 ^ 2
  let invR2Sq := invR2 ^ 2
  let u := 1 - t
  let u2 := u ^ 2
  let x2 := t * c
  let z2 := t * (1 - c)
  let xh := x2 * invR1Sq
  let zh := z2 * invR2Sq
  let ue := 1 - (xh + zh)
  let ue2 := ue ^ 2
  let ru := u / ue
  let ru2 := ru ^ 2
  let q := x2 - z2
  let cw0 := certCoeff sl.cw certDenom 0
  let cw1 := certCoeff sl.cw certDenom 1
  let cw2 := certCoeff sl.cw certDenom 2
  let Pew := bivarChebP sl.degEW 3 sl.cw certDenom xh zh
  let Pewx := bivarChebPx sl.degEW 3 sl.cw certDenom xh zh
  let Pewz := bivarChebPz sl.degEW 3 sl.cw certDenom xh zh
  let Pewxx := bivarChebPxx sl.degEW 3 sl.cw certDenom xh zh
  let Pewzz := bivarChebPzz sl.degEW 3 sl.cw certDenom xh zh
  let Hval := Pew + cw0 * ru2 * besselHw0 t + cw1 * ru2 + cw2 * ru2 * q
  let wval := ue2 * Pew + cw0 * u2 * besselHw0 t + cw1 * u2 + cw2 * u2 * q
  let w11 :=
    invR1Sq * ((8 * xh - 4 * ue) * Pew - 16 * xh * ue * Pewx + 2 * ue2 * (Pewx + 2 * xh * Pewxx)) +
      cw0 * (2 * besselGp t + 4 * x2 * besselGpp t) + cw1 * (8 * x2 - 4 * u) +
      cw2 * (2 * u2 - 4 * u * (q + 4 * x2) + 8 * x2 * q)
  let w22 :=
    invR2Sq * ((8 * zh - 4 * ue) * Pew - 16 * zh * ue * Pewz + 2 * ue2 * (Pewz + 2 * zh * Pewzz)) +
      cw0 * (2 * besselGp t + 4 * z2 * besselGpp t) + cw1 * (8 * z2 - 4 * u) +
      cw2 * (-2 * u2 - 4 * u * (q - 4 * z2) + 8 * z2 * q)
  let alp := (ep.alpha : ℝ) / certDenom
  let Pu2 := bivarChebP sl.degEU 3 ep.cu2 certDenom xh zh
  let Pu2z := bivarChebPz sl.degEU 3 ep.cu2 certDenom xh zh
  let c20 := certCoeff ep.cu2 certDenom 0
  let c21 := certCoeff ep.cu2 certDenom 1
  let c22 := certCoeff ep.cu2 certDenom 2
  let K2r := invR2 * Pu2 + ru * (c20 * 2 * besselK0 t + c21 + c22 * q)
  let dU2 :=
    invR2 * ((-2 * zh + ue) * Pu2 + 2 * zh * ue * Pu2z) +
      c20 * (2 * besselU0 t + 4 * z2 * besselU0D1 t) +
      c21 * (-2 * z2 + u) + c22 * ((x2 - 3 * z2) * u - 2 * z2 * q)
  let term1 :=
    if isHOne then (0 : ℝ)
    else
      let Pu1 := bivarChebP sl.degEU 3 ep.cu1 certDenom xh zh
      let Pu1x := bivarChebPx sl.degEU 3 ep.cu1 certDenom xh zh
      let c10 := certCoeff ep.cu1 certDenom 0
      let c11 := certCoeff ep.cu1 certDenom 1
      let c12 := certCoeff ep.cu1 certDenom 2
      let K1r := invR1 * Pu1 + ru * (c10 * 2 * besselK0 t + c11 + c12 * q)
      let dU1 :=
        invR1 * ((-2 * xh + ue) * Pu1 + 2 * xh * ue * Pu1x) +
          c10 * (2 * besselU0 t + 4 * x2 * besselU0D1 t) +
          c11 * (-2 * x2 + u) + c12 * ((3 * x2 - z2) * u - 2 * x2 * q)
      (1 - hep) * (dU1 + x2 * K1r ^ 2 / Hval)
  besselW0 t + hep * (q * besselW1Rad t) + alp * (q * (besselP t) ^ 2) -
    firstZeroBesselJ0 ^ 2 * wval -
    (1 / 2 : ℝ) * ((1 - hep) * w11 + (1 + hep) * w22) -
    term1 - (1 + hep) * (dU2 + z2 * K2r ^ 2 / Hval)

/-- Outer-annulus (`s ∈ [0, 1]`) endpoint Barta deficit checked by `verify_ellipse_slab`
(`Slab{idx}_outer_ep{e}`). -/
noncomputable def ellipseEvalOuterEp (sl : EllipseSlabData) (isHOne : Bool) (hep : ℝ)
    (ep : SlabEndpointData) (s c : ℝ) : ℝ :=
  let R1 : ℝ := (sl.r1Num : ℝ) / (sl.r1Den : ℝ)
  let R2 : ℝ := (sl.r2Num : ℝ) / (sl.r2Den : ℝ)
  let invR1 := 1 / R1
  let invR2 := 1 / R2
  let invR1Sq := invR1 ^ 2
  let invR2Sq := invR2 ^ 2
  let invRellSq := c * invR1Sq + (1 - c) * invR2Sq
  let rEllSq := 1 / invRellSq
  let t := 1 + s * (rEllSq - 1)
  let x2 := t * c
  let z2 := t * (1 - c)
  let xh := x2 * invR1Sq
  let zh := z2 * invR2Sq
  let ue := (1 - s) * (1 - invRellSq)
  let ue2 := ue ^ 2
  let invT := 1 / t
  let qt := (x2 - z2) * invT
  let W0 := ppwDelta - invT
  let W1 := -qt * invT
  let Fd := qt
  let alp := (ep.alpha : ℝ) / certDenom
  let Pew := bivarChebP sl.degEW 3 sl.cw certDenom xh zh
  let Pewx := bivarChebPx sl.degEW 3 sl.cw certDenom xh zh
  let Pewz := bivarChebPz sl.degEW 3 sl.cw certDenom xh zh
  let Pewxx := bivarChebPxx sl.degEW 3 sl.cw certDenom xh zh
  let Pewzz := bivarChebPzz sl.degEW 3 sl.cw certDenom xh zh
  let Hval := Pew
  let wval := ue2 * Pew
  let w11 :=
    invR1Sq * ((8 * xh - 4 * ue) * Pew - 16 * xh * ue * Pewx + 2 * ue2 * (Pewx + 2 * xh * Pewxx))
  let w22 :=
    invR2Sq * ((8 * zh - 4 * ue) * Pew - 16 * zh * ue * Pewz + 2 * ue2 * (Pewz + 2 * zh * Pewzz))
  let Pu2 := bivarChebP sl.degEU 3 ep.cu2 certDenom xh zh
  let Pu2z := bivarChebPz sl.degEU 3 ep.cu2 certDenom xh zh
  let K2r := invR2 * Pu2
  let dU2 := invR2 * ((-2 * zh + ue) * Pu2 + 2 * zh * ue * Pu2z)
  let term1 :=
    if isHOne then (0 : ℝ)
    else
      let Pu1 := bivarChebP sl.degEU 3 ep.cu1 certDenom xh zh
      let Pu1x := bivarChebPx sl.degEU 3 ep.cu1 certDenom xh zh
      let K1r := invR1 * Pu1
      let dU1 := invR1 * ((-2 * xh + ue) * Pu1 + 2 * xh * ue * Pu1x)
      (1 - hep) * (dU1 + x2 * K1r ^ 2 / Hval)
  W0 + hep * W1 + alp * Fd -
    firstZeroBesselJ0 ^ 2 * wval -
    (1 / 2 : ℝ) * ((1 - hep) * w11 + (1 + hep) * w22) -
    term1 - (1 + hep) * (dU2 + z2 * K2r ^ 2 / Hval)

/-- Complete certificate condition checked by `verify_ellipse_slab` on Slabs 6–8. -/
def EllipseSlabCert (sl : EllipseSlabData) : Prop :=
  let ha : ℝ := (sl.hANum : ℝ) / (sl.hDen : ℝ)
  let hb : ℝ := (sl.hBNum : ℝ) / (sl.hDen : ℝ)
  let alp0 : ℝ := (sl.ep0.alpha : ℝ) / certDenom
  let alp1 : ℝ := (sl.ep1.alpha : ℝ) / certDenom
  let isHOne0 : Bool := decide (sl.hANum = sl.hDen)
  let isHOne1 : Bool := decide (sl.hBNum = sl.hDen)
  0 < ppwDelta - |alp0| ∧
  0 < ppwDelta - |alp1| ∧
  (∀ c ∈ Icc (0 : ℝ) 1,
    0 < ellipseBoundaryVal sl ha sl.ep0 c ∧
    0 < ellipseBoundaryVal sl hb sl.ep1 c) ∧
  (∀ t ∈ Ico (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
    0 < ellipseEvalInnerH sl t c ∧
    0 < ellipseEvalInnerEp sl isHOne0 ha sl.ep0 t c ∧
    0 < ellipseEvalInnerEp sl isHOne1 hb sl.ep1 t c) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ c ∈ Icc (0 : ℝ) 1,
    0 < ellipseEvalOuterH sl s c ∧
    0 < ellipseEvalOuterEp sl isHOne0 ha sl.ep0 s c ∧
    0 < ellipseEvalOuterEp sl isHOne1 hb sl.ep1 s c)

/-! ## Concrete 9-Slab Rational Data from `certificate_data.json` -/

/-- Slab 0 (`regime1_oh2_disk`, `h ∈ [0/200, 36/200]`) from `certificate_data.json`. -/
def certSlab0 : Regime1SlabData where
  hANum := 0
  hBNum := 36
  hDen := 200
  cP1Num := #[
    38, 3, 72, 31
  ]
  cP1Den := 100
  c0Shift := 3
  degP2 := 4
  degK2 := 6
  degPA := 5
  cPA := #[
    -6071251890, 8126848845, -20805818133, 12253055460, -2605683309
  ]
  cP2 := #[
    1467389159, 2489382039, 1311281954, 966621633, 2347178025, 100954238, 302642008, 773228398, 196231551, -29861565,
    67538729, 135392506, -4729229, -37459885, 691573
  ]
  cK21 := #[
    -158381669, 3120423, -2067247199, 2095559786, -1950249275, -1356553949, 2327143101, 2580460627, -1450939446, 784895473,
    1149294625, 2970395375, 1210222214, 1433905701, 442913065, 284539524, 1277023996, 1574168467, 1424692868, 657715290,
    43365580, 60666959, 339692026, 558028130, 551269456, 333367970, 45217640, 1203146
  ]
  cK22 := #[
    1716338090, 1431288351, -415598272, 2098924363, -3060859666, 168996116, 2065148706, 571219305, -1134671201, 1511798084,
    791608608, 1922729774, 820599742, 1594000607, 925210465, 71168489, 439576235, 1119471043, 1490482164, 979100624,
    287463219, 6720770, 42311027, 262117690, 549944530, 544210776, 282657302, 64806310
  ]
  alpha2 := 74195135

/-- Slab 1 (`regime2_disk`, `h ∈ [36/200, 56/200]`) from `certificate_data.json`. -/
def certSlab1 : DiskSlabData where
  hANum := 36
  hBNum := 56
  hDen := 200
  degW := 4
  degU := 7
  cw := #[
    1073741824, 90725159, -106918895, 293338098, -89007903, 70862139, 137830597, -19636829, -51180355, 64165361,
    35162918, -1027866, -9191956, -4172098, 12735805, 3736749
  ]
  ep0 := {
    cu1 := #[
      800283555, -229955559, 145420684, 715645225, -320009104, 373420540, 559097390, -91985423, 34195088, 648209651,
      -92378566, 17512155, 183209155, 335135850, -296344588, -282914816, 17587883, 182196036, 278505800, -153877938,
      -482465500, -114869142, 7145901, 79408687, 136443148, -4976311, -211958267, -167478011, -16813357, 2150399,
      17372263, 28406473, 8312197, -40226488, -50634246, -18988093, -388932
  ]
    cu2 := #[
      792064807, -66114770, 418133089, 867641535, -250562300, 592432376, 862687956, -191831853, -297033647, 891936616,
      769243614, -64095368, -299515475, 16981772, 944813946, 505981946, -14591676, -116799374, -154343843, 234365055,
      670923616, 213295446, -1959545, -26729131, -68805807, -14393830, 197776386, 271396025, 52985289, -14529,
      -2825147, -11067673, -13268804, 15793886, 57916536, 52858378, 8113507
  ]
    alpha := -1721509782
  }
  ep1 := {
    cu1 := #[
      775373832, -274564498, 208714422, 380034306, -113663863, -171978762, 141526881, 51636390, -101925680, -56978459,
      57415826, 13122979, 106716575, -71048221, -75921549, -8590385, -13135194, 15023836, 57791709, -43870996,
      -74492073, -16462207, 3209382, -30717632, 2866033, 26875151, -39297363, -36149499, -4402772, 1558742,
      146170, -14627442, 9175999, -4005598, -14934276, -6703129, 59427
  ]
    cu2 := #[
      774341190, -339115977, 211423753, 264470385, -70542741, -31955405, 68202115, -154760, -93250811, -54489078,
      -35545142, 61330582, -7293814, -55656520, -93751787, -45067336, 20468660, 77772716, -27787479, -18394375,
      -39953094, -11366147, 2139828, 21367197, 24214154, -15915936, 4878476, 7856984, 3359597, 220696,
      963232, 4382448, 4460472, -2952543, 6478934, 9227096, 2362213
  ]
    alpha := -2604633164
  }

/-- Slab 2 (`regime2_disk`, `h ∈ [56/200, 84/200]`) from `certificate_data.json`. -/
def certSlab2 : DiskSlabData where
  hANum := 56
  hBNum := 84
  hDen := 200
  degW := 4
  degU := 7
  cw := #[
    1073741824, 255021466, -16696454, 591227180, -96476680, 279798119, 253688644, -23800109, -41466386, 148888875,
    59816502, -823185, -11581139, 724319, 25900102, 5778606
  ]
  ep0 := {
    cu1 := #[
      808630092, -124439244, -1570556, 1186194173, -642463857, 632624294, 1294703675, -179631400, -67882943, 1556477975,
      239150576, 49797345, 260251234, 758658888, 116601370, -283985741, 43624053, 310036248, 534265654, 57118935,
      -514633314, -153251413, 16204828, 134668490, 244574136, 101744408, -217531818, -225578119, -25620563, 4197327,
      29337768, 48426937, 33500010, -34909637, -67010860, -29179863, -613577
  ]
    cu2 := #[
      796465476, 570226304, 1090723852, 1879817237, -264248178, 1633408074, 1488378049, -309816467, -391371682, 1406106749,
      1040879853, -102781664, -523209154, -125867026, 1131208492, 621337945, -21983887, -191203993, -312712574, 143389683,
      759279890, 262770751, -2887637, -39705212, -110459932, -81697195, 176311067, 317028683, 68825041, -15993,
      -4150663, -15547935, -23726647, 2682852, 58195662, 64331122, 11018940
  ]
    alpha := -2666556148
  }
  ep1 := {
    cu1 := #[
      766297718, -217788077, 189972629, 485776597, -128751692, -283450050, 195554036, 65652361, -55305831, -111031515,
      74123665, -10579038, 148918356, -26329761, -97148967, -26940459, -10523640, -28622416, 81740582, 9880925,
      -99198519, -56881158, 15032157, -24270666, -40997468, 47511123, -2111516, -90340299, -19559408, 1687272,
      21455273, -25045950, -9998582, 16439243, -23276941, -24021092, -299083
  ]
    cu2 := #[
      760263197, -295079045, 219365569, 320708427, -101510815, -86531862, 119318998, 33223386, -162215263, -51764485,
      -71486598, 79462744, 40065825, -31757092, -104914247, -122761014, 17166426, 88534179, 42121185, 25428070,
      -91051710, -49028170, 3168424, 7967477, 35340007, 41673836, 1073783, -12000352, 1608869, 487774,
      528633, -1814737, 12805805, 11863745, -2430994, 12033186, 4664165
  ]
    alpha := -3895958807
  }

/-- Slab 3 (`regime2_disk`, `h ∈ [84/200, 116/200]`) from `certificate_data.json`. -/
def certSlab3 : DiskSlabData where
  hANum := 84
  hBNum := 116
  hDen := 200
  degW := 4
  degU := 7
  cw := #[
    1073741824, 538410857, 209019372, 1051970186, -77658007, 674570394, 410456976, -24802975, -2527929, 291572697,
    86730000, 13826, -12940768, 12065859, 46374708, 7003485
  ]
  ep0 := {
    cu1 := #[
      801228712, 157595598, -110678179, 1984720899, -1215596850, 846311019, 2367496618, -372301913, -668198757, 2696101393,
      983995019, 161318346, 45801464, 981402655, 1100352621, -51822955, 150363687, 460249858, 616097253, 456460883,
      -202346266, -132870648, 51748641, 251179166, 322521142, 242368290, -90407601, -202849281, -27033034, 10177253,
      56063660, 74320101, 66397650, -4821960, -60465305, -31225910, -666270
  ]
    cu2 := #[
      800348308, 1694551566, 2359306346, 3684836364, -68050861, 3644065361, 2491094830, -370272324, -122368018, 2351718522,
      1275492618, -147141938, -627665430, -65901865, 1225702096, 576477857, -37222404, -265422306, -374086376, 51437501,
      618702831, 220516537, -5079084, -60927442, -137620753, -122772073, 94305782, 248728600, 59039500, -53184,
      -6628454, -20033588, -30274385, -13665228, 36564844, 51597567, 9425251
  ]
    alpha := -3963321233
  }
  ep1 := {
    cu1 := #[
      753920958, -134728060, 143539230, 657396144, -118914839, -457911527, 236502602, 55437161, 71994015, -187463105,
      70798950, -22323142, 128186925, 63170524, -96410484, -52879837, 14399876, -82614118, 61754556, 83980816,
      -89263118, -91168968, 11211349, 10339274, -69143203, -271692, 68402013, -113886142, -44080008, -1851145,
      22552273, 15020618, -67646675, 25576083, -7366651, -49481508, -1133570
  ]
    cu2 := #[
      733932011, -201939820, 237314898, 445842891, -123768755, -192290285, 176922210, 82534900, -235305419, -103631291,
      -117543681, 70337196, 100771293, 13348442, -103952474, -216682318, 23828309, 39440589, 122932279, 145007513,
      -127129277, -118149384, 6082524, 8546348, -235644, 124554253, 60637933, -62035607, -15864782, 752309,
      2381182, -4060005, 2878486, 44714155, 270333, -1632589, 4665906
  ]
    alpha := -5332406785
  }

/-- Slab 4 (`regime2_disk`, `h ∈ [116/200, 146/200]`) from `certificate_data.json`. -/
def certSlab4 : DiskSlabData where
  hANum := 116
  hBNum := 146
  hDen := 200
  degW := 4
  degU := 7
  cw := #[
    1073741824, 840785501, 536832758, 1488130082, -28553167, 1172647683, 495812973, -23593062, 66476601, 442202678,
    76874306, 1404594, -14900655, 30294912, 59888809, 2057645
  ]
  ep0 := {
    cu1 := #[
      775670594, 420995877, -177749681, 2547935923, -1728758870, 576858278, 3155216331, -484449884, -1612387027, 3390775731,
      1954953050, 444393756, -403655127, 711538981, 2517969405, 504379228, 371736521, 640601661, 338401058, 915304639,
      640212351, 18655038, 124505182, 415450671, 299369165, 314461086, 197308965, 5153891, -5121662, 21572707,
      90740224, 85041298, 78719722, 36088757, -9906850, -6900377, -151981
  ]
    cu2 := #[
      828668853, 3146592947, 4167236452, 5892080594, 484414870, 6549741980, 3527910592, -323554754, 786460312, 3636998956,
      1242941498, -168760486, -511972483, 406665604, 1175296150, 263995346, -48377007, -288906609, -257015085, 91731673,
      238370858, 49114796, -6859936, -72505577, -122696382, -89026294, 11987279, 60403523, 12199123, -105385,
      -8267366, -19105275, -23725432, -16437753, 7164472, 13577180, 1716773
  ]
    alpha := -5389758267
  }
  ep1 := {
    cu1 := #[
      778675118, 11826136, 98252388, 1005142749, -164806103, -736547563, 377154853, 46521483, 180674797, -236417984,
      82752080, 6147613, 147672628, 67073695, -124824894, -91477026, -11691498, -71997366, -16383758, 10401696,
      -188279481, -91456244, 27331718, -38516436, -117724027, -103906572, -63934265, -151393113, -22320140, 3187049,
      37523673, -39663480, -118903101, -59695166, -46678343, -32411315, 955891
  ]
    cu2 := #[
      697217194, 86936835, 320372501, 968527345, -395189838, -110510765, 371462314, 13124182, -614521806, -308529894,
      -286794577, 60395062, 74395152, -192079262, -582976080, -365595478, 9714718, 54714317, 200232301, -36146772,
      -433969406, -147530169, 3201047, -4047234, 49378297, 157362122, -28225471, -130179695, -24396418, 555085,
      116517, -3344752, 24145445, 45409935, -2662031, -5533188, -377526
  ]
    alpha := -6468405965
  }

/-- Slab 5 (`regime2_disk`, `h ∈ [146/200, 170/200]`) from `certificate_data.json`. -/
def certSlab5 : DiskSlabData where
  hANum := 146
  hBNum := 170
  hDen := 200
  degW := 4
  degU := 7
  cw := #[
    1073741824, 1117563165, 1138289008, 1821736061, 9560201, 2041066521, 470311620, -26503951, 106651354, 746405813,
    54556286, 3333325, -24436641, 38906595, 114984385, 6423208
  ]
  ep0 := {
    cu1 := #[
      766207867, -10130690, 200489331, 864317982, -355989702, -511396628, 180952840, 98815148, -50461571, 58508988,
      -169147457, 153270474, 256227132, -242318638, 22383782, -246926989, -127115258, -6958840, -8784001, -245619876,
      -391502631, -206955735, 10413662, -312781004, -232664600, -144208132, -217498630, -295815400, -65479897, 44259739,
      -60140724, -226874888, -206576705, -119873807, -65129184, -75081646, -2273236
  ]
    cu2 := #[
      706638664, 354454265, 761687065, 1229586220, -642434886, 373928015, 127678745, -347717351, -995627486, -638884171,
      -796783887, -5058907, -429397834, -475346863, -1188966710, -573087305, 11417844, 1981408, -13735868, -240560162,
      -680680895, -142056029, -5674266, 17372426, 77791627, 80001134, -82875633, -167878000, 2425934, -102060,
      -7403454, 13325190, 41570963, 42447937, 4137022, -7017326, 7616429
  ]
    alpha := -6632306433
  }
  ep1 := {
    cu1 := #[
      827819884, 786085465, -24540088, 2964538466, -1675079107, -953005890, 3337640995, 1041322026, -3261063977, 2574813279,
      4014074598, 2730266905, 539813276, -2344417289, 5300427225, 2841694211, 1211816996, 3407677421, -902295650, 22364302,
      4083053295, 598554326, 240152267, 1299363026, 919512984, -682865617, 1212613072, 844661377, -171257438, 43693540,
      81509163, 349421094, -108043454, 124106589, 249775047, -197136228, -7659909
  ]
    cu2 := #[
      901980167, 5167689345, 6987379503, 8843534326, 1466637994, 11178175580, 4980481796, -131899396, 2450201700, 5783609712,
      1398750982, -180893136, -108538395, 1364146754, 1389884904, 122771404, -36508778, -299957789, 91469749, 324283179,
      -47686028, 23323012, -3544909, -52489483, -105490077, 64916950, -51742743, -66287397, 54675710, -65908,
      -4211386, -10843586, -15904116, 13850069, -37853950, 11308432, 23540453
  ]
    alpha := -7377443253
  }

/-- Slab 6 (`regime2_ellipse`, `h ∈ [170/200, 181/200]`, `R₁ = 11/4`, `R₂ = 28/25`) from `certificate_data.json`. -/
def certSlab6 : EllipseSlabData where
  hANum := 170
  hBNum := 181
  hDen := 200
  r1Num := 11
  r1Den := 4
  r2Num := 28
  r2Den := 25
  degEW := 5
  degEU := 7
  cw := #[
    -131762289, 48870941, -44773936, 802368071, 647516908, -169275910, 570891758, -483344110, -205056879, 261089783,
    -500387143, -544400261, 390769580, 149153286, -183386121, -520480043, 979060491, 263559447, 18594272, 51316998,
    -170520049, 54775794, 277058536, -26733602
  ]
  ep0 := {
    cu1 := #[
      -153667360, -222313324, -129597089, -1086196565, 1055623319, 1249860193, -614018340, -1202712850, -924028232, -84711609,
      736404735, 882788754, 623814464, 167937823, -28910627, -505139869, -576465130, -600721488, 86309455, -59626485,
      -42345125, 406301728, 333889485, 616496395, -5169413, -183783554, 90676468, -169684450, -155460457, -28786189,
      29475528, 116003897, -360721085, 284457427, -196376418, -186666183, 116288001, -286649633, 34469342
  ]
    cu2 := #[
      -71164706, -184496677, -116605444, -280714475, 604379802, 317386747, 45502551, -568709792, -193197661, -26481637,
      8353933, 542697966, -161644087, -155009486, -15548591, 61470449, -682110646, 79048411, -71795799, -58192586,
      6669129, -281798867, 683937756, 368823261, -67576364, -30496479, 207072873, -434554688, 305953958, 487712943,
      53603573, -1949020, -56484711, 80280772, -1293398, -155845426, 212365416, 23377871, 15351398
  ]
    alpha := -8137332119
  }
  ep1 := {
    cu1 := #[
      816707651, -333172908, -66455356, -218096275, 193422289, 204092228, -131895137, -181243206, -149243684, 64174270,
      123559075, 134853972, 55273890, -17093038, -58555377, -95881074, -56693725, 29571284, -3412040, 12197250,
      46261271, 52817429, -15690182, -55763540, 2702660, 6840315, -5156172, -32182579, -5589521, 41260668,
      27940870, 12588181, -1161611, -12791848, -509238, -540766, -25438030, -19104512, 67514782
  ]
    cu2 := #[
      238020310, -82879548, -42315058, -273917953, 290305811, 301324726, -107943605, -304317303, -287268201, -98508487,
      130173332, 247792582, 180917133, -23856523, 46129296, -81868497, -112508198, -79147334, 18689874, 27351052,
      182525, -19832682, 60749881, -18896302, -5476359, 52331467, -48796310, 11132322, -19440477, -56656798,
      97509419, -4571127, 26703000, -11893097, 20774044, -61940440, 21691221, 4127554, 62250112
  ]
    alpha := -8684986711
  }

/-- Slab 7 (`regime2_ellipse`, `h ∈ [181/200, 191/200]`, `R₁ = 149/50`, `R₂ = 28/25`) from `certificate_data.json`. -/
def certSlab7 : EllipseSlabData where
  hANum := 181
  hBNum := 191
  hDen := 200
  r1Num := 149
  r1Den := 50
  r2Num := 28
  r2Den := 25
  degEW := 5
  degEU := 7
  cw := #[
    -61884280, 1917266, -55951184, 632643481, 513968328, -176829239, 356643834, -347481065, -15715117, 178851055,
    -595640350, -286375868, 377255695, 145627229, -264773034, -349367110, 782671070, 229971461, 18814832, 47192336,
    -165784418, 91503576, 136629724, -13716761
  ]
  ep0 := {
    cu1 := #[
      57517736, 234283863, -313163050, -1032101675, 945914806, 1390745838, -428171132, -1273643468, -1235761733, -161106649,
      686414489, 1185997168, 587559834, 177998223, 1610378, -785699544, -616976612, -470596140, -163311101, -80601271,
      251182031, 466061390, 292365624, 477280362, -303522328, 58601419, -224030576, -150264331, 90107118, -76322979,
      -174503619, -163488817, -75195866, 208967559, -114850239, -413039369, 159737608, 60881905, -123044255
  ]
    cu2 := #[
      -84561324, -209231340, -161362317, -41911648, 770381815, 338750921, 212517060, -674724383, -423806290, -75031069,
      -55318816, 336838706, -100832134, -110735921, -147422770, 41737095, -467475057, 238325827, -241210625, -58722783,
      93380483, 59891273, 854430277, 269672580, 12408852, -368724463, 301610994, -338460566, 580915810, 422452895,
      -211926367, -1820117, 25145372, -95156323, 159263318, -264671121, 405454809, -135673970, -35344666
  ]
    alpha := -8610898901
  }
  ep1 := {
    cu1 := #[
      738172681, -293792660, -29311386, -142090151, 122410198, 136800089, -77447040, -118096184, -116198982, 34187444,
      74842004, 101498553, 78256514, -7814261, -31988306, -66260982, -71169998, -42451618, -2097765, 4437232,
      28311245, 52020927, 42365394, 25614795, -675500, 6591602, -239778, -26006206, -36882735, -28110005,
      -10392918, 11896348, -3220639, -13088938, 117627, 17877625, 24564095, 15587185, 8480901
  ]
    cu2 := #[
      160367139, -73250370, -119227286, -321470760, 316493043, 332680743, -95598478, -329030950, -271635595, -121968117,
      139558792, 249198516, 154754736, -12692157, 36189714, -91871073, -111820649, -98981003, 1420436, 55297689,
      -465059, -20335085, 97591227, 45334958, -10222057, 39437636, -56682852, 48495986, -45299856, -98685301,
      63705048, -4321723, 21501365, -8545228, 5092679, -18158294, -15187294, -20098853, 35790662
  ]
    alpha := -9096222065
  }

/-- Slab 8 (`regime2_ellipse`, `h ∈ [191/200, 200/200]`, `R₁ = 159/50`, `R₂ = 28/25`) from `certificate_data.json`. -/
def certSlab8 : EllipseSlabData where
  hANum := 191
  hBNum := 200
  hDen := 200
  r1Num := 159
  r1Den := 50
  r2Num := 28
  r2Den := 25
  degEW := 5
  degEU := 7
  cw := #[
    102500206, -88168008, 22006596, 304277576, 71298351, -189008299, 189064509, -77322490, -6470030, 81389359,
    -160262554, 12498407, -28062499, 24481374, -118459915, 147136060, 185510484, 43289639, 9813637, -39745888,
    1636011, 119485178, -137209104, 18064075
  ]
  ep0 := {
    cu1 := #[
      894264987, -369761266, -134785577, -333429284, 304690440, 305735010, -216636955, -280973639, -191556272, 99569473,
      203094380, 180822973, 41554632, -13581956, -96266854, -138279709, -50265428, 89304134, -13486059, 15255044,
      67851614, 55242310, -63087189, -172793102, -1359572, 10408815, -7773001, -31550695, 16645804, 136194430,
      143033296, 18191665, 5662972, -8355177, -2968336, -1380204, -66865301, -109558354, 16954921
  ]
    cu2 := #[
      70062176, 5789190, -169456030, -361440777, 345083029, 375873313, -112406547, -336018018, -309272997, -56711199,
      82230633, 257319726, 195944679, -54629082, 73654884, -30823379, -181587316, -106436232, 15823253, 24901067,
      -61195475, 41319154, 150303576, 6765257, 19085475, 33198214, -6181034, 4017327, -50209395, -112936477,
      68175152, -4071465, 48880341, -54479309, 51058713, -17473561, -68036634, 69771713, 3936765
  ]
    alpha := -9054957215
  }
  ep1 := {
    cu1 := #[
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0
  ]
    cu2 := #[
      278656346, 476891220, -422943109, -198972132, 537333038, 312925029, 58413331, -602692013, -145145921, 5225193,
      -56564883, 435406287, 54299734, -65155408, 13415505, 143841444, -368936901, -46999864, -9397465, -106853,
      9668228, -111696788, 282348194, 18991808, -7503157, 38612300, 38264068, -102129866, 206561237, -136186908,
      -60157109, -1754215, 4201600, 50549371, -103556927, 159034935, -72378898, -445621, -46981564
  ]
    alpha := -9298916250
  }

/-- **Finite Interval-Arithmetic Certificate Obligation (`PlanarPPWBartaCoverHolds`)**:
Exact conjunction of the 9 rational slab positivity conditions across
`[0, 36/200] ∪ [36/200, 56/200] ∪ [56/200, 84/200] ∪ [84/200, 116/200] ∪ [116/200, 146/200] ∪
[146/200, 170/200] ∪ [170/200, 181/200] ∪ [181/200, 191/200] ∪ [191/200, 200/200] = [0, 1]`
discharged independently by `certificates/ppw-eigenvalue-sum-conjecture/verify.cpp` (IEEE-754
`FE_UPWARD` directed rounding) and `certificates/ppw-eigenvalue-sum-conjecture/verify_arb.py`
(128-bit FLINT/Arb ball arithmetic). -/
def PlanarPPWBartaCoverHolds : Prop :=
  Regime1SlabCert certSlab0 ∧
  DiskSlabCert certSlab1 ∧
  DiskSlabCert certSlab2 ∧
  DiskSlabCert certSlab3 ∧
  DiskSlabCert certSlab4 ∧
  DiskSlabCert certSlab5 ∧
  EllipseSlabCert certSlab6 ∧
  EllipseSlabCert certSlab7 ∧
  EllipseSlabCert certSlab8

end TruthMines.PPWEigenvalueSumConjecture
