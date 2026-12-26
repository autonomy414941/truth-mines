/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement

/-!
# Global Proper-Time Mass Formula and Maximal-Slice-Free Redshift Bound on Smooth 4D Stationary Domains of Outer Communications

Formalizes the unconditional smooth (`C^∞`, without real analyticity, axisymmetry, maximal
hypersurfaces, or inner horizon boundary conditions) global Lorentzian time-separation asymptotic
and sub-asymptotic redshift bound (`Claim.stationary_proper_time_mass_formula`) on any
four-dimensional globally hyperbolic stationary domain of outer communications `(E = ℝ × Q, g, T)`
satisfying the timelike convergence condition `Ric_g(U, U) ≥ 0` (in particular, every stationary
pure-vacuum `Ric(g) = 0` black hole exterior) with positive ADM mass `M > 0`:

1. **Global Kepler Proper-Time Mass Formula**:
   For every pair of spatial orbits `q₁, q₂ ∈ Q`, there exists `C ≥ 0` such that for all stationary
   flow separations `s ≥ 1`, the global Lorentzian time separation (maximal elapsed proper time
   `lorentzDistance4` over all piecewise smooth future-directed causal curves in `E`, including
   arbitrary non-radial excursions into non-axisymmetric interior or ergoregion domains) satisfies
   $$\left|\tau_E\big((0, q_1), (s, q_2)\big) -
       \left(s - \frac{3}{2}(2\pi M)^{2/3} s^{1/3}\right)\right| \le C.$$
   Consequently, the ADM mass `M` is uniquely determined from the interior causal distance geometry
   by the universal exponent-`1/3` proper-time deficit
   `\lim_{s → +∞} s^{-1/3} (s - τ_E((0, q₁), (s, q₂))) = (3 / 2) (2π M)^{2/3}`.
2. **Unconditional Maximal-Slice-Free Strict Redshift Bound**:
   Throughout the entire domain of outer communications `E = ℝ × Q`,
   $$-1 < g_p(T, T) \qquad (\text{equivalently } f(p) := -g_p(T, T) < 1) \qquad \forall p \in E.$$

## External Literature Context and Exact Mathematical Delta

* **Y. Huang, J. Li, J. Li, and X.-P. Zhu** (*"The uniqueness of smooth stationary black holes"*,
  `arXiv:2611.16853v1`, Nov 12, 2026, Definition 1.1, Remark 1.3, & eq. `(1.3)`, pp. 4–5),
  **A. F. Radu** (*"Rigidity of stationary black holes with small ADM angular momentum"*,
  `arXiv:2610.09729`, Oct 2026), **P. T. Chruściel and R. M. Wald** (*"Maximal hypersurfaces in
  stationary asymptotically flat spacetimes"*, *Comm. Math. Phys.* **163** (1994), 561–604,
  `arXiv:gr-qc/9401004`), and **P. T. Chruściel and J. Lopes Costa** (*Astérisque* **321** (2008),
  `arXiv:0806.0016`): previous derivations of the global sub-asymptotic redshift bound
  `f = -g(T, T) < 1` (needed for denominator positivity `Re(q(1 + σ) + (1 - σ)) = 2 q + (1 - q)(1 - f) > 0`
  in the Harrison transformation across `{f ≤ 0}`) required a global smooth maximal Cauchy
  hypersurface `Σ₀` terminating on a compact smooth inner bifurcation sphere `S` (`N|_S = 0`,
  `Δ_h N = |k|_h^2 N`) together with `O₆` asymptotic decay (`arXiv:2611.16853v1`, Definition 1.1(1)).
  That elliptic boundary-value approach breaks down on degenerate (`κ = 0`) rotating or static
  black holes, whose spatial slices develop infinite cylindrical throats with no compact bifurcation
  boundary `S`. Here `-1 < g_p(T, T)` is established globally under `O₂` end decay with **no**
  maximal hypersurface, **no** bifurcation sphere, and **no** inner boundary assumption on `Q ⊆ ℝ³`.
* **L. M. Sokołowski** (*"On the twin paradox in static spacetimes: I. Schwarzschild metric"*,
  *Gen. Relativ. Gravit.* **44** (2012), 1267–1283, `arXiv:1203.0748`): integrated 1D radial
  out-and-back timelike geodesics in exact static Schwarzschild without establishing global
  proper-time maximization over non-radial, angular-momentum-carrying, or interior/ergoregion
  causal curves, or general non-static stationary spacetimes. Here the sharp upper and lower bounds
  are established over **all** piecewise smooth future-directed causal curves in any 4D globally
  hyperbolic stationary spacetime satisfying `Ric_g(U, U) ≥ 0` (covering pure vacuum `Ric(g) = 0`,
  electrovacuum, and stationary comparison metrics).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff ENNReal

namespace TruthMines.Results.StationaryProperTimeMass

/-! ### 1. Stationary Product Coordinates, Timelike Convergence, and Lorentzian Time Separation -/

/-- Stationary spatial projection `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃)` from `ℝ⁴` to `ℝ³`. -/
def spatialProj4 (x : Vec4) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i => x i.succ

/-- Stationary lift `(t, q) ↦ (t, q₀, q₁, q₂)` from `ℝ × ℝ³` to `ℝ⁴`. -/
def spacetimePoint4 (t : ℝ) (q : Vec3) : Vec4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cases t fun i => q i)

/-- Stationary cylinder `ℝ × W = {x ∈ ℝ⁴ | spatialProj4 x ∈ W}` over a spatial set `W ⊆ ℝ³`. -/
def stationaryCylinder4 (W : Set Vec3) : Set Vec4 :=
  {x : Vec4 | spatialProj4 x ∈ W}

/-- Open exterior `{u ∈ ℝ³ | R < ‖u‖}` of the closed Euclidean ball of radius `R` in `ℝ³`. -/
def exteriorBall3 (R : ℝ) : Set Vec3 :=
  {u : Vec3 | R < ‖u‖}

/-- Canonical stationary Killing generator `T = ∂₀ = e₀` on `ℝ⁴`. -/
def stationaryVec4 : VecField4 :=
  fun _ => basisVec4 0

/-- Complete stationary translation flow `ΦT s x = x + s • e₀` generated by `stationaryVec4`. -/
def stationaryFlow4 (s : ℝ) (x : Vec4) : Vec4 :=
  x + s • basisVec4 0

/-- Standard 4D Minkowski metric matrix `η = diag(-1, 1, 1, 1)`. -/
def minkowskiMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1]

/-- Lifted 4D stationary asymptotically flat end embedding
`Φ̂_end(t, y) = (t + τ_end(y), Φ_end(y))`, mapping `∂₀ = stationaryVec4` to `stationaryVec4`. -/
def stationaryEndMap4 (τ_end : Vec3 → ℝ) (Φ_end : Vec3 → Vec3) (x : Vec4) : Vec4 :=
  spacetimePoint4 (x 0 + τ_end (spatialProj4 x)) (Φ_end (spatialProj4 x))

/-- Leading Newtonian time-time metric component `-1 + 2 M / ‖y‖` on the asymptotic end. -/
def newtonianTimeComponent4 (M : ℝ) (x : Vec4) : ℝ :=
  -1 + 2 * M / ‖spatialProj4 x‖

/-- Directional derivative `u(f) = ∑_μ u^μ ∂_μ f(x)` of `f : ℝ⁴ → ℝ` along `u ∈ ℝ⁴` at `x`. -/
def dirDeriv4 (f : Vec4 → ℝ) (x : Vec4) (u : Vec4) : ℝ :=
  ∑ μ : Fin 4, u μ * pderiv4 μ f x

/-- Ricci quadratic form `Ric_g(u, u) = ∑_{μ,ν} Ric_{μν}(x) u^μ u^ν` at `x ∈ ℝ⁴`. -/
def ricciQuadForm4 (g : Sym2Field4) (x : Vec4) (u : Vec4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ricci4 g x μ ν * u μ * u ν

/-- Smooth (`C^∞`) four-dimensional Lorentzian metric on `Ω ⊆ ℝ⁴` satisfying the timelike
convergence (strong energy) condition `Ric_g(u, u) ≥ 0` for all `g`-timelike vectors `u`
(`g_x(u, u) < 0`). Every smooth Einstein pure-vacuum metric (`SatisfiesEinsteinVacuum4 g Ω`,
`Ric(g) = 0`) satisfies `SatisfiesTimelikeConvergence4 g Ω` identically. -/
structure SatisfiesTimelikeConvergence4 (g : Sym2Field4) (Ω : Set Vec4) : Prop where
  open_domain : IsOpen Ω
  smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω
  lorentzian : IsLorentzianMetric4 g Ω
  timelike_ricci_nonneg :
    ∀ x ∈ Ω, ∀ u : Vec4, quadForm4 (g x) u < 0 → 0 ≤ ricciQuadForm4 g x u

/-- Smooth future-directed causal curve piece `c : [a, b] → E` (`a < b`) oriented by a temporal
function `ϑ` (`g⁻¹(dϑ, dϑ) < 0`): `c` is `C^∞` at every parameter in `[a, b]` (matching
`TruthMines.Core.Geometry.Lorentzian.SmoothCurvePiece`), remains in `E`, and has causal velocity
`g(c'(s), c'(s)) ≤ 0` with `0 < dϑ(c'(s))` everywhere on `[a, b]`. -/
def IsFutureCausalPieceOn4
    (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (a b : ℝ) (c : ℝ → Vec4) : Prop :=
  a < b ∧
  MapsTo c (Icc a b) E ∧
  (∀ s ∈ Icc a b, ContDiffAt ℝ (⊤ : ℕ∞) c s) ∧
  (∀ s ∈ Icc a b,
    quadForm4 (g (c s)) (deriv c s) ≤ 0 ∧
    0 < dirDeriv4 ϑ (c s) (deriv c s))

/-- Piecewise-smooth future causal precedence `p ≤_E q` inside `E ⊆ ℝ⁴` with respect to `(g, ϑ)`. -/
def CausalIn4 (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (p q : Vec4) : Prop :=
  p ∈ E ∧ q ∈ E ∧
  Relation.ReflTransGen
    (fun x y => ∃ (a b : ℝ) (c : ℝ → Vec4),
      IsFutureCausalPieceOn4 g ϑ E a b c ∧ c a = x ∧ c b = y)
    p q

/-- Causal diamond `J⁺_E(p) ∩ J⁻_E(q) = {x ∈ E | p ≤_E x ∧ x ≤_E q}` inside `E`. -/
def causalDiamond4 (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (p q : Vec4) : Set Vec4 :=
  {x ∈ E | CausalIn4 g ϑ E p x ∧ CausalIn4 g ϑ E x q}

/-- Proper time `∫_a^b √(-g_{c(s)}(c'(s), c'(s))) ds` elapsed along a curve piece `c : [a, b] → ℝ⁴`. -/
def pieceProperTime4 (g : Sym2Field4) (a b : ℝ) (c : ℝ → Vec4) : ℝ :=
  ∫ s in a..b, Real.sqrt (-quadForm4 (g (c s)) (deriv c s))

/-- Witness-carrying finite concatenation of smooth future-directed causal curve pieces inside `E`
from `p` to `q` (matching `TruthMines.Core.Geometry.Lorentzian.TimeOrientation.CausalChainWithin`). -/
inductive FutureCausalChainIn4
    (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (p : Vec4) : Vec4 → Type where
  | nil (hp : p ∈ E) : FutureCausalChainIn4 g ϑ E p p
  | snoc {q r : Vec4} (prev : FutureCausalChainIn4 g ϑ E p q)
      (a b : ℝ) (c : ℝ → Vec4) (hpc : IsFutureCausalPieceOn4 g ϑ E a b c)
      (hstart : c a = q) (hfinish : c b = r) : FutureCausalChainIn4 g ϑ E p r

/-- Total elapsed proper time along a finite future-directed causal chain `P` in `E`. -/
def FutureCausalChainIn4.properTimeLength
    {g : Sym2Field4} {ϑ : Vec4 → ℝ} {E : Set Vec4} {p : Vec4} :
    {q : Vec4} → FutureCausalChainIn4 g ϑ E p q → ℝ
  | _, .nil _ => 0
  | _, .snoc prev a b c _ _ _ => prev.properTimeLength + pieceProperTime4 g a b c

/-- Real-valued global Lorentzian time separation (Lorentzian distance) `τ_E(p, q)` inside `E`:
the supremum of elapsed proper times over all piecewise-smooth future-directed causal chains in `E`
from `p` to `q` (`0` when `p` and `q` are not causally related, matching
`(TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.timeSeparation T p q).toReal`). -/
def lorentzDistance4
    (g : Sym2Field4) (ϑ : Vec4 → ℝ) (E : Set Vec4) (p q : Vec4) : ℝ :=
  (sSup {l : ℝ≥0∞ |
    ∃ P : FutureCausalChainIn4 g ϑ E p q, ENNReal.ofReal P.properTimeLength = l}).toReal

/-! ### 2. Smooth 4D Positive-Mass Stationary Domains of Outer Communications and Headline Claim -/

/-- Smooth (`C^∞`, without real analyticity) four-dimensional globally hyperbolic stationary domain
of outer communications `(E = ℝ × Q, g, T = ∂₀)` of ADM mass `M > 0`:
* **Arbitrary open spatial base `Q ⊆ ℝ³`**: imposes **no** restriction on the topology of `Q`,
  **no** maximal hypersurface hypothesis, and **no** inner horizon boundary or surface-gravity
  hypothesis (covering non-degenerate `κ > 0`, degenerate/extremal `κ = 0` infinite throats, and
  arbitrary `N ≥ 1` multi-black-hole exteriors).
* **Stationary Lorentzian metric with timelike convergence**: `g` is a `C^∞` Lorentzian metric on
  `E = ℝ × Q` satisfying `Ric_g(u, u) ≥ 0` on all timelike vectors (in particular, all pure-vacuum
  `Ric(g) = 0` spacetimes), with Killing field `T = stationaryVec4 = ∂₀`.
* **Rest-frame positive-mass `O₂` asymptotically flat outer end**: smooth diffeomorphism
  `Φ_end : exteriorBall3 R_end ↔ Q_end ⊆ Q` with stationary time shift `τ_end` on which
  `g_end = pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) g` satisfies
  `g_{00} = -1 + 2 M / r + O₂(r⁻²)`, `g_{0i} = O₂(r⁻²)`, and `g_{ij} = δ_{ij} + O₂(r⁻¹)` (`M > 0`).
* **Global hyperbolicity & domain-of-outer-communications visibility**: smooth stationary-equivariant
  temporal function `ϑ` on `E` (`T(ϑ) = 1`, `g⁻¹(dϑ, dϑ) < 0`) with compact causal diamonds
  `causalDiamond4 g ϑ E p q` in `E`, such that every `p ∈ E` lies causally to the future and to the
  past in `E` of `ℝ × Φ_end(exteriorBall3 R)` for every `R > R_end`. -/
structure SmoothStationaryMassDOC4 where
  Q : Set Vec3
  Q_open : IsOpen Q
  g : Sym2Field4
  timelike_convergence : SatisfiesTimelikeConvergence4 g (stationaryCylinder4 Q)
  killing_T : IsKillingField4 stationaryVec4 g (stationaryCylinder4 Q)
  M : ℝ
  M_pos : 0 < M
  R_end : ℝ
  R_end_pos : 0 < R_end
  Q_end : Set Vec3
  Q_end_open : IsOpen Q_end
  Q_end_sub_Q : Q_end ⊆ Q
  Φ_end : Vec3 → Vec3
  Φ_end_inv : Vec3 → Vec3
  τ_end : Vec3 → ℝ
  Φ_end_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_end (exteriorBall3 R_end)
  Φ_end_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Φ_end_inv Q_end
  τ_end_smooth : ContDiffOn ℝ (⊤ : ℕ∞) τ_end (exteriorBall3 R_end)
  Φ_end_maps : MapsTo Φ_end (exteriorBall3 R_end) Q_end
  Φ_end_inv_maps : MapsTo Φ_end_inv Q_end (exteriorBall3 R_end)
  Φ_end_left_inv : ∀ y ∈ exteriorBall3 R_end, Φ_end_inv (Φ_end y) = y
  Φ_end_right_inv : ∀ q ∈ Q_end, Φ_end (Φ_end_inv q) = q
  C_af : ℝ
  C_af_pos : 0 < C_af
  asymptotic_mass_decay :
    let g_end : Sym2Field4 := pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) g
    let h₀₀ : Vec4 → ℝ := fun z => g_end z 0 0 - newtonianTimeComponent4 M z
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 R_end),
      let r : ℝ := ‖spatialProj4 x‖
      |h₀₀ x| ≤ C_af / r ^ 2 ∧
      (∀ k : Fin 3, |pderiv4 k.succ h₀₀ x| ≤ C_af / r ^ 3) ∧
      (∀ j k : Fin 3, |pderiv4 j.succ (pderiv4 k.succ h₀₀) x| ≤ C_af / r ^ 4) ∧
      (∀ i : Fin 3, |g_end x 0 i.succ| ≤ C_af / r ^ 2) ∧
      (∀ k i : Fin 3, |pderiv4 k.succ (fun z => g_end z 0 i.succ) x| ≤ C_af / r ^ 3) ∧
      (∀ j k i : Fin 3,
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z 0 i.succ)) x| ≤ C_af / r ^ 4) ∧
      (∀ i l : Fin 3, |g_end x i.succ l.succ - minkowskiMat4 i.succ l.succ| ≤ C_af / r) ∧
      (∀ k i l : Fin 3,
        |pderiv4 k.succ (fun z => g_end z i.succ l.succ) x| ≤ C_af / r ^ 2) ∧
      (∀ j k i l : Fin 3,
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z i.succ l.succ)) x| ≤ C_af / r ^ 3)
  ϑ : Vec4 → ℝ
  ϑ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ϑ (stationaryCylinder4 Q)
  ϑ_stationary_rate :
    ∀ x ∈ stationaryCylinder4 Q, dirDeriv4 ϑ x (stationaryVec4 x) = 1
  ϑ_timelike_gradient :
    ∀ x ∈ stationaryCylinder4 Q, gradNormSq4 g ϑ x < 0
  exterior_causal_diamonds_compact :
    ∀ p ∈ stationaryCylinder4 Q, ∀ q ∈ stationaryCylinder4 Q,
      IsCompact (causalDiamond4 g ϑ (stationaryCylinder4 Q) p q)
  exterior_in_doc :
    ∀ R > R_end, ∀ p ∈ stationaryCylinder4 Q,
      ∃ a ∈ stationaryCylinder4 (Φ_end '' exteriorBall3 R),
      ∃ b ∈ stationaryCylinder4 (Φ_end '' exteriorBall3 R),
        CausalIn4 g ϑ (stationaryCylinder4 Q) a p ∧
        CausalIn4 g ϑ (stationaryCylinder4 Q) p b

/-- Exterior domain of outer communications `E = ℝ × Q` of `S : SmoothStationaryMassDOC4`. -/
def SmoothStationaryMassDOC4.exteriorDomain (S : SmoothStationaryMassDOC4) : Set Vec4 :=
  stationaryCylinder4 S.Q

/-- Universal Kepler asymptotic maximal proper-time profile
`s - (3 / 2) (2π M)^{2/3} s^{1/3}` for stationary flow separation `s` at ADM mass `M`. -/
def keplerProperTimeProfile4 (M s : ℝ) : ℝ :=
  s - (3 / 2 : ℝ) * (2 * Real.pi * M) ^ ((2 : ℝ) / 3) * s ^ ((1 : ℝ) / 3)

/-- **Headline Claim — Global Proper-Time Mass Formula and Maximal-Slice-Free Redshift Bound**:
In every smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic stationary domain of
outer communications `S : SmoothStationaryMassDOC4` (in particular, any stationary pure-vacuum
`Ric(g) = 0` black hole exterior of mass `M > 0`, with arbitrary interior horizon/ergoregion
geometry and without assuming maximal hypersurfaces or compact bifurcation boundaries):
1. For every pair of spatial orbits `q₁, q₂ ∈ S.Q`, the global Lorentzian time separation
   `lorentzDistance4 S.g S.ϑ S.exteriorDomain (0, q₁) (s, q₂)` equals
   `s - (3 / 2) (2π S.M)^{2/3} s^{1/3}` up to a bounded `O_{q₁, q₂}(1)` remainder for all `s ≥ 1`;
2. At every point `p ∈ S.exteriorDomain`, the stationary Killing norm satisfies the strict
   sub-asymptotic redshift bound `-1 < g_p(T, T)` (`f(p) = -g_p(T, T) < 1`). -/
def Claim.stationary_proper_time_mass_formula : Prop :=
  ∀ (S : SmoothStationaryMassDOC4),
    (∀ q₁ ∈ S.Q, ∀ q₂ ∈ S.Q,
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ s : ℝ, 1 ≤ s →
          |lorentzDistance4 S.g S.ϑ S.exteriorDomain
              (spacetimePoint4 0 q₁) (spacetimePoint4 s q₂) -
            keplerProperTimeProfile4 S.M s| ≤ C) ∧
    (∀ p ∈ S.exteriorDomain,
      -1 < killingNorm4 stationaryVec4 S.g p)

end TruthMines.Results.StationaryProperTimeMass
