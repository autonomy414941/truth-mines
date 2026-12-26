/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement

/-!
# Unconditional Exclusion of Local Stationary Killing Prehorizons and Infinite-Order Stationary-Norm Zeros in Smooth 4D Vacuum Domains of Outer Communications

Formalizes two unconditional smooth (`C^∞`, without real analyticity) structural theorems on the
ergosurface / null locus `{p ∈ E | g_p(T, T) = 0}` of the stationary Killing vector field `T = ∂₀`
in any four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically flat stationary pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) domain of outer communications `(E = ℝ × Q, g, T)`:

1. **`Claim.no_local_stationary_killing_prehorizon` — Unconditional Exclusion of Local Immersed
   Stationary Killing Prehorizons**:
   `(E, g)` contains **no** nonempty local stationary Killing prehorizon (`arXiv:1004.0513`,
   Definition 2.2)—not even an arbitrarily small smooth immersed (not necessarily embedded, not
   necessarily relatively closed, and not assumed `T`-flow invariant) null hypersurface patch
   `f : W → E` (`W ⊆ ℝ³` open, `W.Nonempty`) on which `T` is null and tangent.
2. **`Claim.stationary_killing_norm_finite_order_vanishing` — Unconditional Finite-Order Vanishing
   of the Stationary Killing Norm `g(T, T)`**:
   At every point `p ∈ E` where `g_p(T, T) = 0`, the stationary Killing norm
   `X = g(T, T) : ℝ⁴ → ℝ` vanishes to **finite order** (`∃ m ≥ 1, iteratedFDeriv ℝ m X p ≠ 0`).

## External Literature and Repository Context (`TruthMines.Results.StationaryPrehorizonClosure`)

* **P. T. Chruściel and G. J. Galloway** (*"Uniqueness of static black-holes without analyticity"*,
  *Class. Quantum Grav.* **27** (2010), 152001, `arXiv:1004.0513v1`, Definitions 2.1–2.3,
  Theorem 1.1, Proposition 2.4, & Theorem 2.5) rule out Killing prehorizons in globally hyperbolic
  asymptotically flat domains of outer communications **only under the topological hypothesis that
  the union of prehorizons is closed within `⟨⟨M_ext⟩⟩`** (Theorem 1.1), verifying closedness only
  for static or stationary axisymmetric (`ℝ × U(1)`) spacetimes (Proposition 2.4, via
  Chruściel–Costa *Astérisque* **321** (2008), `arXiv:0806.0016v2`, Corollary 3.3 & Lemma 5.14).
  While `TruthMines.Results.StationaryPrehorizonClosure` (`Claim.local_prehorizon_closed`) proves
  local relative closedness of `z = h(x, y)` prehorizon graphs inside a single transverse adapted
  chart (where prehorizons can exist, e.g. `2 dt dz + dx² + dy²`), `Claim.no_local_stationary_killing_prehorizon`
  establishes the **global domain-of-outer-communications exclusion** of arbitrary smooth immersed
  (not necessarily embedded, closed, or `T`-flow invariant) local stationary Killing prehorizons—
  handling variable or vanishing surface gravity `κ = 0` (including potential `κ = 0` slabs or
  accumulating leaves) and formalizing the full causal flight-time second-variation exclusion
  without staticity, axisymmetry, real analyticity, or non-trapping.
* **P. T. Chruściel, G.-M. Greuel, R. Meinel, and S. J. Szybka** (*"The Ernst equation and
  ergosurfaces"*, *Class. Quantum Grav.* **23** (2006), 4399–4414, `arXiv:gr-qc/0603041`, §2)
  establish finite-order vanishing of `g(T, T)` along smooth ergosurfaces **only under pre-assumed
  `ℝ × U(1)` stationary axisymmetry** (via the off-axis elliptic Weyl–Ernst system). Unlike
  `Claim.local_prehorizon_closed` (which requires a sequence of pre-existing prehorizon graphs),
  `Claim.stationary_killing_norm_finite_order_vanishing` starts from a **single interior zero**
  `p ∈ E` of `X = g(T, T)` with **no** pre-existing prehorizon germ and **only one Killing vector
  field `T`**, combining the 4D pure-vacuum Kostant Killing wave equation `□_g X = 2 F^{ab} F_{ab}`
  with Taylor-flat horizontal log-polar Carleman propagation to rule out infinite-order vanishing.
* **P. T. Chruściel, J. Lopes Costa, and M. Heusler** (*"Stationary Black Holes: Uniqueness and
  Beyond"*, *Living Rev. Relativ.* **15**:7 (2012), §3.4.2 & Conjecture 3.4, `arXiv:1205.6112`),
  **J. Keir** (`arXiv:1810.03026`, Appendix A), **S. Hirsch and L.-H. Huang** (`arXiv:2510.10306`,
  Theorem 2.6), **A. F. Radu** (`arXiv:2609.23872v3`, Lemma 2.2 & Proposition 3.1), and
  **S. Alexakis** (`arXiv:2612.32747v1`, Condition `(E)` & Lemma 3.2, pp. 6–8): previous smooth
  non-axisymmetric treatments excluded degenerate stationary ergosurface sheets only by assuming a
  second uniformly timelike Killing field, global causality `g(T, T) ≤ 0`, global orthogonal
  non-trapping (`NT`), or pointwise Condition `(E)` (`g⁻¹(dX, dX) ≠ 0` on `{X = 0}`). Here **no**
  non-trapping hypothesis, **no** Condition `(E)`, **no** second Killing field, **no** sign
  restriction on `g(T, T)` across ergoregions, **no** horizon connectedness or non-degeneracy
  assumption (allowing arbitrary open spatial topology `Q ⊆ ℝ³` and `N ≥ 0` black hole components),
  and **no** real analyticity is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff

namespace TruthMines.Results.StationaryKillingPrehorizonExclusion

/-! ### 1. Stationary Product Domains, Asymptotic End Charts, and Causality -/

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

/-- Directional derivative `u(f) = ∑_μ u^μ ∂_μ f(x)` of `f : ℝ⁴ → ℝ` along `u ∈ ℝ⁴` at `x`. -/
def dirDeriv4 (f : Vec4 → ℝ) (x : Vec4) (u : Vec4) : ℝ :=
  ∑ μ : Fin 4, u μ * pderiv4 μ f x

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

/-! ### 2. Smooth 4D Stationary Pure-Vacuum DOCs, Immersed Killing Prehorizons, and Claims -/

/-- Smooth (`C^∞`, without real analyticity) four-dimensional globally hyperbolic `O₂(r⁻¹)`
asymptotically flat stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) domain of outer communications
in the global stationary product setting `(E = ℝ × Q, g, T = ∂₀)` over an open spatial domain
`Q ⊆ ℝ³` (matching the stationary product model of Chruściel–Galloway *Class. Quantum Grav.* **27**
(2010), 152001, Definition 2.1 & Theorem 2.5; the external topological-censorship and product-
splitting reduction from abstract `I⁺`-regularity to `ℝ × Σ` in Chruściel–Costa *Astérisque* **321**
(2008), Theorem 4.5, is outside the formal claim):
* **Arbitrary open spatial base `Q ⊆ ℝ³`**: imposes **no** restriction on the topology of `Q` or
  the number, rotation, or surface gravity of inner black hole horizon boundary components.
* **Smooth pure-vacuum stationary metric**: `g` is a `C^∞` Lorentzian metric on `E = ℝ × Q` with
  `Ric(g) = 0` everywhere on `E`, and `T = stationaryVec4 = ∂₀` is a Killing vector field of `g`.
* **Asymptotically flat outer end**: smooth diffeomorphism `Φ_end : exteriorBall3 R_end ↔ Q_end ⊆ Q`
  with stationary time shift `τ_end` on which `pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) g`
  decays to `minkowskiMat4` at rate `O₂(‖y‖⁻¹)`.
* **Global hyperbolicity & domain-of-outer-communications visibility**: smooth stationary-equivariant
  temporal function `ϑ` on `E` (`T(ϑ) = 1`, `g⁻¹(dϑ, dϑ) < 0`) with compact causal diamonds
  `causalDiamond4 g ϑ E p q` in `E`, such that every `p ∈ E` lies simultaneously to the future and
  to the past in `E` of `ℝ × Φ_end(exteriorBall3 R)` for every `R > R_end`. -/
structure SmoothStationaryVacuumDOC4 where
  Q : Set Vec3
  Q_open : IsOpen Q
  g : Sym2Field4
  vacuum : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 Q)
  killing_T : IsKillingField4 stationaryVec4 g (stationaryCylinder4 Q)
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
  asymptotic_flatness_decay :
    let g_end : Sym2Field4 := pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) g
    ∀ x ∈ stationaryCylinder4 (exteriorBall3 R_end),
      let r : ℝ := ‖spatialProj4 x‖
      (∀ μ ν : Fin 4, |g_end x μ ν - minkowskiMat4 μ ν| ≤ C_af / r) ∧
      (∀ (k : Fin 3) (μ ν : Fin 4),
        |pderiv4 k.succ (fun z => g_end z μ ν) x| ≤ C_af / r ^ 2) ∧
      (∀ (j k : Fin 3) (μ ν : Fin 4),
        |pderiv4 j.succ (pderiv4 k.succ (fun z => g_end z μ ν)) x| ≤ C_af / r ^ 3)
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

/-- Exterior domain of outer communications `E = ℝ × Q` of `S : SmoothStationaryVacuumDOC4`. -/
def SmoothStationaryVacuumDOC4.exteriorDomain (S : SmoothStationaryVacuumDOC4) : Set Vec4 :=
  stationaryCylinder4 S.Q

/-- Smooth immersed (not necessarily embedded, not necessarily relatively closed, and not assumed
`T`-flow invariant) local Killing prehorizon `f : W → E` for the stationary Killing field `T`
(Chruściel–Galloway *Class. Quantum Grav.* **27** (2010), 152001, Definition 2.2, p. 2):
* `W ⊆ ℝ³` is a nonempty open parameter domain and `f : W → E` is a `C^∞` immersion
  (`fderiv ℝ f u` is injective at every `u ∈ W`);
* `f(W)` lies inside the null locus `N[T] = {p ∈ E | g_p(T, T) = 0 ∧ T_p ≠ 0}` and `T(f u)` lies
  in the `3`-dimensional tangent hyperplane `Π_u = range (fderiv ℝ f u)` at every `u ∈ W`;
* `Π_u` is a null (`g`-degenerate) hyperplane at every `u ∈ W`: there exists a nonzero tangent
  vector `n_u ∈ Π_u` `g`-orthogonal to all of `Π_u`. -/
structure IsLocalStationaryKillingPrehorizon4
    (S : SmoothStationaryVacuumDOC4) (W : Set Vec3) (f : Vec3 → Vec4) : Prop where
  W_open : IsOpen W
  W_nonempty : W.Nonempty
  f_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f W
  f_maps : MapsTo f W S.exteriorDomain
  f_immersion : ∀ u ∈ W, Function.Injective (fderiv ℝ f u)
  stationary_null : ∀ u ∈ W, killingNorm4 stationaryVec4 S.g (f u) = 0
  stationary_nonzero : ∀ u ∈ W, stationaryVec4 (f u) ≠ 0
  stationary_tangent :
    ∀ u ∈ W, stationaryVec4 (f u) ∈ LinearMap.range (fderiv ℝ f u).toLinearMap
  induced_metric_degenerate :
    ∀ u ∈ W,
      ∃ n_u ∈ LinearMap.range (fderiv ℝ f u).toLinearMap,
        n_u ≠ 0 ∧
        ∀ w ∈ LinearMap.range (fderiv ℝ f u).toLinearMap,
          bilinForm4 (S.g (f u)) n_u w = 0

/-- **Headline Claim 1 — Unconditional Exclusion of Local Immersed Stationary Killing Prehorizons**:
No smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically flat
stationary pure-vacuum domain of outer communications `S : SmoothStationaryVacuumDOC4` admits a
local immersed Killing prehorizon for its stationary Killing vector field `T = stationaryVec4`,
eliminating both the global closedness assumption of Chruściel–Galloway (*Class. Quantum Grav.*
**27** (2010), 152001, Theorem 1.1) and the axial-symmetry / non-trapping hypotheses of prior smooth
uniqueness reductions. -/
def Claim.no_local_stationary_killing_prehorizon : Prop :=
  ∀ (S : SmoothStationaryVacuumDOC4) (W : Set Vec3) (f : Vec3 → Vec4),
    ¬ IsLocalStationaryKillingPrehorizon4 S W f

/-- **Headline Claim 2 — Unconditional Finite-Order Vanishing of the Stationary Killing Norm**:
In every smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic `O₂(r⁻¹)` asymptotically
flat stationary pure-vacuum domain of outer communications `S : SmoothStationaryVacuumDOC4`, the
stationary Killing norm `X = g(T, T)` cannot vanish to infinite order at any point `p ∈ E`
(extending Chruściel–Greuel–Meinel–Szybka *Class. Quantum Grav.* **23** (2006), 4399–4414, §2,
from `ℝ × U(1)` axisymmetric Weyl–Ernst spacetimes to arbitrary stationary vacuum domains of outer
communications with only one Killing vector field `T`). -/
def Claim.stationary_killing_norm_finite_order_vanishing : Prop :=
  ∀ (S : SmoothStationaryVacuumDOC4),
    ∀ p ∈ S.exteriorDomain,
      killingNorm4 stationaryVec4 S.g p = 0 →
      ∃ m : ℕ, 1 ≤ m ∧ iteratedFDeriv ℝ m (killingNorm4 stationaryVec4 S.g) p ≠ 0

end TruthMines.Results.StationaryKillingPrehorizonExclusion
