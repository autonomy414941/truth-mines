/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Connected.Basic
public import TruthMines.Results.RotatingDegenerateHawkingRigidity.Statement

/-!
# Non-Trapping-Free Smooth (`C^∞`) Rotational Killing Extension Across Degenerate (`κ = 0`) Vacuum Ergoregions

Formalizes global smooth (`C^∞`, without real analyticity) extension of local horizon-collar
axisymmetry across the entire closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`—together with
connectedness / island-freeness of the ergoregion (derived from Condition `(E)`, pure vacuum, and
simple connectivity of `Q`), Papapetrou–Carter circularity,
nonvanishing two-Killing orbit-area invariant `W[T, Z] > 0` across the entire closed ergoregion
`{x ∈ E | g_x(T, T) ≥ 0}`, and local
timelike Killing coverage throughout the exterior domain `E = ℝ × Q`—for smooth four-dimensional
globally hyperbolic asymptotically flat stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) black hole
domains of outer communications adjoined to a **geometric rotating mean-degenerate (`⟨κ⟩ = 0`) `S²`
horizon** under pointwise exterior ergosurface gradient non-degeneracy (`Condition (E)`),
**without** assuming orthogonal non-trapping (`NT`), an a priori `"no islands of ergoregion"`
hypothesis, a pre-existing collar rotational Killing field, a bifurcation `2`-sphere, or real
analyticity.

## External Literature Context and Exact Mathematical Delta
* **S. Alexakis** (`arXiv:2612.32747v1`, Dec 20, 2026, Theorem 1.1, pp. 5–6, Theorem 1.2, p. 7,
  Observation 1, pp. 10–11, Lemma 2.7, p. 19, & Remark 3.8) proves rotational Killing extension
  across the ergoregion (Theorem 1.1) and exterior (Theorem 1.2) without `NT` only for
  **non-degenerate bifurcate** (`κ_i ≠ 0`) event horizons under both Condition `(E)`
  (`g⁻¹(dX, dX) ≠ 0` on `{X = 0} ∩ E` for `X = g(T, T)`, pp. 6–7) and an explicit `"no islands of
  ergoregion"` hypothesis (p. 6; in Observation 1, p. 11, `κ = 0` at a pole of an *assumed
  bifurcation `2`-sphere* is ruled out because a time-`2π/|ω|` isometry would fix the spacetime
  and contradict stationarity at infinity, whereas bifurcation-free degenerate black hole horizons
  are not treated).
* **A. F. Radu** (`arXiv:2609.23872v3`, Oct–Dec 2026, Assumption `NT`, p. 5, Theorem 1.2, pp. 5–6,
  & first step of Proposition 5.2, p. 53) proves ergoregion and ergosurface rotational Killing
  extension for non-degenerate bifurcate (`κ > 0`) horizons under global **orthogonal non-trapping
  (`NT`)**, and `TruthMines.DegenerateErgoregionKillingExtension` treats the degenerate (`κ = 0`)
  closed-ergoregion extension only under global `NT` and a pre-assumed `2π`-periodic collar
  rotational Killing field.
* **Y. Huang, J. Li, J. Li, and X.-P. Zhu** (`arXiv:2611.16853v1`, Nov 12, 2026, Theorem 1.1 &
  §1.3, p. 5) bypass `NT` for single non-degenerate (`κ > 0`) bifurcate horizons by combining the
  classical Harrison transformation with **A. F. Radu**'s small-ADM-angular-momentum black hole
  rigidity (`arXiv:2610.09729`, *"Rigidity of stationary black holes with small ADM angular
  momentum"*, Oct 2026) and a MOTS / receding-sphere area-charge barrier whose maximal-slice collar
  gap `2 κ M` vanishes at `κ = 0` and whose Ionescu–Klainerman recovery factor
  `2 Re((1 - σ)⁻¹) - 1 = 4 κ / d₀ > 0` (`arXiv:2611.16853v1`, p. 28, derived at a bifurcation
  fixed point unavailable on bifurcation-free degenerate horizons) likewise collapses at `κ = 0`,
  explicitly noting (§1.3, p. 5) that smooth non-analytic uniqueness in the degenerate (`κ = 0`)
  rotating regime remains open.
* **P. T. Chruściel and G. J. Galloway** (*Commun. Math. Phys.* **299** (2010), 797–809 /
  `arXiv:1004.0513v1`, Definition 2.3 & Theorem 2.5, p. 3; cf. Alexakis Lemma 3.14, p. 55) rule out
  spatially bounded `T`-invariant null quasi-horizons in globally hyperbolic asymptotically flat
  domains of outer communications.

## Model Scope and Three-Stage Role in Smooth Degenerate Kerr Uniqueness
Here `NontrappingFreeRotatingDegenerateVacuumExterior4` advances **Alexakis Theorem 1.1**
(`arXiv:2612.32747v1`, pp. 5–6) and **A. F. Radu Theorem 1.2** (`arXiv:2609.23872v3`, pp. 5–6,
together with ergosurface crossing) to the **bifurcation-free rotating mean-degenerate (`⟨κ⟩ = 0`)**
pure-vacuum regime under the following explicit entry scope:
* **Single `S²` horizon & simply connected exterior `Q`**: `Q = Ψ₃ '' exteriorBall3 1 ≅ ℝ³ \ B̄₁`
  has a single connected `S²` inner boundary `∂Q = Ψ₃ '' unitSphere2` (essential to constructing
  the global single-valued twist potential `Y₃` and deriving island-freeness from Condition `(E)`,
  whereas Alexakis `arXiv:2612.32747v1` allows disconnected horizon components and therefore
  assumes `"no islands"` at entry).
* **Two-sided smooth stationary vacuum collar `Ω₃` & stationary product exterior `E = ℝ × Q`**:
  `0 < r_in < 1` provides a two-sided ambient collar `ℝ × Ω₃` carrying the `ΦT`-invariant horizon
  defining function `f_H` of `RotatingMeanDegenerateHorizonData4`, and `E = ℝ × Q` carries an
  entry stationary-equivariant temporal function `ϑ` (`T(ϑ) = 1`, `g⁻¹(dϑ, dϑ) < 0`) with compact
  causal diamonds and two-way end visibility `exterior_in_doc`.
* **Three-stage decomposition**: (i) **this package** resolves rotational Killing synthesis and
  continuation across a connected open neighborhood `W_tot` of the horizon and entire closed
  ergoregion `{x ∈ E | g_x(T, T) ≥ 0}` without `NT` or analyticity (providing local timelike
  Killing fields `everywhere_locally_timelike_killing`, which do not by themselves assert global
  axial continuation across `{g(T, T) < 0}`); (ii) global outer continuation across the strictly
  timelike region `{g(T, T) < 0}` (`S.Q ⊆ W_tot`, which does not itself require `g_{0i} = O₂(r⁻²)`
  ADM rest-frame decay); and (iii) global degenerate-puncture Weyl–Ernst–Mazur Extremal Kerr
  identification in the ADM rest frame (`TruthMines.Results.SmoothExtremalKerrUniqueness`).
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Matrix Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
/-! ### 1. Stationary Product Domains, Asymptotic End Charts, Causality, and Circularity -/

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
`g(c'(s), c'(s)) ≤ 0` with `0 < dϑ(c'(s))` (in particular `c'(s) ≠ 0`) everywhere on `[a, b]`. -/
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

/-- Two-Killing Gram / orbit-area invariant `W[T, Z](x) = g_x(T, Z)² - g_x(T, T) g_x(Z, Z)`. -/
def orbitAreaInvariant4 (T Z : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  (bilinForm4 (g x) (T x) (Z x)) ^ 2 -
    killingNorm4 T g x * killingNorm4 Z g x

/-- Metric-lowered 1-form `(X♭)_α(x) = ∑_μ g_{αμ}(x) X^μ(x)`. -/
def covectorLower4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (α : Fin 4) : ℝ :=
  ∑ μ : Fin 4, g x α μ * X x μ

/-- Covariant derivative `(D_γ X♭)_δ(x) = ∂_γ (X♭)_δ(x) - ∑_σ Γ^σ_{γδ}(x) (X♭)_σ(x)`. -/
def covDerivCovec4 (g : Sym2Field4) (X : VecField4) (x : Vec4) (γ δ : Fin 4) : ℝ :=
  pderiv4 γ (fun y => covectorLower4 g X y δ) x -
    ∑ σ : Fin 4, christoffel4 g x σ γ δ * covectorLower4 g X x σ

/-- Top-degree Papapetrou–Carter circularity 4-form coefficient
`(T♭ ∧ Z♭ ∧ D X♭)_{0123}(x) = ∑_{σ ∈ S₄} sgn(σ) T_{σ(0)} Z_{σ(1)} D_{σ(2)} X_{σ(3)}`. -/
def papapetrouFourForm4 (T Z X : VecField4) (g : Sym2Field4) (x : Vec4) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      covectorLower4 g T x (σ 0) *
      covectorLower4 g Z x (σ 1) *
      covDerivCovec4 g X x (σ 2) (σ 3)

/-- Papapetrou–Carter circularity `T♭ ∧ Z♭ ∧ dT♭ = 0` and `T♭ ∧ Z♭ ∧ dZ♭ = 0` on `U ⊆ ℝ⁴`. -/
def SatisfiesPapapetrouCircularity4 (T Z : VecField4) (g : Sym2Field4) (U : Set Vec4) : Prop :=
  ∀ x ∈ U,
    papapetrouFourForm4 T Z T g x = 0 ∧
    papapetrouFourForm4 T Z Z g x = 0

/-! ### 2. Entry Hypotheses, Ergoregion Symmetry-Extension Conclusion, and Headline Claim -/

/-- Smooth (`C^∞`, non-analytic) four-dimensional globally hyperbolic asymptotically flat
stationary pure-vacuum (`Ric(g) = 0`, `Λ = 0`) black hole exterior `(E = ℝ × Q, g, T = ∂₀)`
adjoined along its smooth `S²` inner boundary `H = ℝ × ∂Q` inside `(Ω = ℝ × Ω₃, g)` to a
coordinate-free rotating mean-degenerate (`⟨κ⟩ = 0`) horizon `RotatingMeanDegenerateHorizonData4`,
satisfying pointwise exterior ergosurface gradient non-degeneracy (`Condition (E)`):

* **Coordinate-free rotating mean-degenerate horizon (`horizon_data`)**: `g` is a `C^∞` pure-vacuum
  Lorentzian metric on `ℝ × Ω₃` (`Ψ₃ : exteriorBall3 r_in ↔ Ω₃`, `0 < r_in < 1`,
  `Q = Ψ₃ '' exteriorBall3 1`), `T = stationaryVec4` is Killing, and `H = ℝ × Ψ₃(S²)` is a
  non-expanding null horizon with nonzero induced rotation and zero mean surface gravity
  `∫_{Σ₀} α dμ_γ = 0` (**no** pre-existing rotational Killing field `Z_col` and **no** constant
  surface gravity assumed at entry).
* **Single `O₂(r⁻¹)` stationary asymptotically flat outer end**: smooth spatial end chart
  `Φ_end : exteriorBall3 R_end ↔ Q_end ⊆ Q` with stationary time-shift `τ_end` covering the outer
  region of `Q` and proper at infinity, on which `pullbackSym2_4 (stationaryEndMap4 τ_end Φ_end) g`
  decays to `minkowskiMat4` at rate `O₂(‖y‖⁻¹)`.
* **Global hyperbolicity & domain-of-outer-communications visibility of `(E = ℝ × Q, g)`**: smooth
  stationary-equivariant temporal function `ϑ` on `E` (`T(ϑ) = 1`, `g⁻¹(dϑ, dϑ) < 0`) for which
  every causal diamond `causalDiamond4 g ϑ E p q` (`p, q ∈ E`) is compact in `E`, and every `p ∈ E`
  lies simultaneously to the future and to the past inside `E` of points in the outer asymptotic end
  `ℝ × Q_end` (`exterior_in_doc`).
* **Pointwise exterior ergosurface gradient non-degeneracy (`Condition (E)`)**:
  `g⁻¹(dX, dX) ≠ 0` at every point of `{x ∈ E | X(x) = 0}` for `X = g(T, T)` (Alexakis
  `arXiv:2612.32747v1`, Condition `(E)`, pp. 6–7).

Imposes **no** orthogonal non-trapping (`NT`), **no** `"no islands of ergoregion"` hypothesis,
**no** bifurcation `2`-sphere, **no** real analyticity, and **no** small-spin or near-Kerr
closeness. -/
structure NontrappingFreeRotatingDegenerateVacuumExterior4 where
  r_in : ℝ
  r_in_pos : 0 < r_in
  r_in_lt_one : r_in < 1
  Ω₃ : Set Vec3
  Q : Set Vec3
  Ψ₃ : Vec3 → Vec3
  Ψ₃_inv : Vec3 → Vec3
  Ψ₃_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₃ (exteriorBall3 r_in)
  Ψ₃_inv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₃_inv Ω₃
  Ψ₃_maps_ambient : MapsTo Ψ₃ (exteriorBall3 r_in) Ω₃
  Ψ₃_inv_maps_ambient : MapsTo Ψ₃_inv Ω₃ (exteriorBall3 r_in)
  Ψ₃_left_inv : ∀ u ∈ exteriorBall3 r_in, Ψ₃_inv (Ψ₃ u) = u
  Ψ₃_right_inv : ∀ q ∈ Ω₃, Ψ₃ (Ψ₃_inv q) = q
  Q_eq_image : Q = Ψ₃ '' exteriorBall3 1
  g : Sym2Field4
  f_H : Vec4 → ℝ
  ι : Vec3 → Vec4
  horizon_data :
    RotatingMeanDegenerateHorizonData4
      g stationaryVec4 stationaryFlow4
      (stationaryCylinder4 Ω₃)
      (stationaryCylinder4 (Ψ₃ '' unitSphere2))
      f_H ι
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
  end_covers_outer :
    ∃ R_cov > (1 : ℝ),
      ∀ q ∈ Q, R_cov < ‖Ψ₃_inv q‖ → q ∈ Q_end
  end_proper_at_infinity :
    ∀ B > R_end, ∃ R_B > (1 : ℝ),
      ∀ q ∈ Q_end, ‖Φ_end_inv q‖ ≤ B → ‖Ψ₃_inv q‖ ≤ R_B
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
  ergosurface_nondegenerate_gradient :
    ∀ x ∈ stationaryCylinder4 Q,
      killingNorm4 stationaryVec4 g x = 0 →
      gradNormSq4 g (killingNorm4 stationaryVec4 g) x ≠ 0

/-- Exterior domain of outer communications `E = ℝ × Q` of `S`. -/
def NontrappingFreeRotatingDegenerateVacuumExterior4.exteriorDomain
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) : Set Vec4 :=
  stationaryCylinder4 S.Q

/-- Spatial `S²` horizon cross-section `∂Q = Ψ₃(S²) ⊆ Ω₃` of `S`. -/
def NontrappingFreeRotatingDegenerateVacuumExterior4.horizonSection3
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) : Set Vec3 :=
  S.Ψ₃ '' unitSphere2

/-- Stationary inner horizon cylinder `H = ℝ × ∂Q ⊆ ℝ × Ω₃` of `S`. -/
def NontrappingFreeRotatingDegenerateVacuumExterior4.horizonCylinder
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) : Set Vec4 :=
  stationaryCylinder4 S.horizonSection3

/-- Open exterior ergoregion `{x ∈ E | g_x(T, T) > 0}` of `S`. -/
def NontrappingFreeRotatingDegenerateVacuumExterior4.openErgoregion
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 < killingNorm4 stationaryVec4 S.g x}

/-- Closed exterior ergoregion `{x ∈ E | g_x(T, T) ≥ 0}` in `E` of `S`. -/
def NontrappingFreeRotatingDegenerateVacuumExterior4.closedErgoregion
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) : Set Vec4 :=
  {x ∈ S.exteriorDomain | 0 ≤ killingNorm4 stationaryVec4 S.g x}

/-- Outcome of global smooth (`C^∞`) non-trapping-free rotational Killing synthesis and
continuation across the inner horizon `H = ℝ × ∂Q` and the entire closed exterior ergoregion
`{x ∈ E | g_x(T, T) ≥ 0}` of `S : NontrappingFreeRotatingDegenerateVacuumExterior4`:
1. Both the open exterior ergoregion `S.openErgoregion` and the closed exterior ergoregion
   `S.closedErgoregion` are nonempty and **connected** (`S.closedErgoregion ⊆ closure S.openErgoregion`,
   deriving absence of detached ergoregion islands in `E` from Condition `(E)`, pure vacuum, and
   simple connectivity of `Q` rather than assuming `"no islands"` at entry).
2. There exist a connected open spatial domain `W_tot ⊆ S.Ω₃` containing both the horizon
   cross-section `S.horizonSection3 = ∂Q` and the spatial projection of the entire closed exterior
   ergoregion (`S.closedErgoregion ⊆ stationaryCylinder4 (W_tot ∩ S.Q)`), a nonzero constant
   angular velocity `Ω_rot ≠ 0`, and a smooth effective `2π`-periodic `S¹` Killing flow `(Z, ΦZ)`
   on `U_tot = ℝ × W_tot` commuting with `(T, ΦT)` such that `K = T - Ω_rot • Z` makes `H` a
   degenerate (`κ = 0`) Killing horizon with affinely geodesic null generators.
3. `(T, Z)` satisfies Papapetrou–Carter circularity across `U_tot`, `Z` is strictly spacelike with
   nonvanishing orbit-area invariant `W[T, Z] > 0` everywhere on `S.closedErgoregion` (including
   both `S.openErgoregion` and the exterior ergosurface `{x ∈ E | g_x(T, T) = 0}`), and every
   exterior point `p ∈ E` admits a stationary open neighborhood carrying a smooth strictly timelike
   Killing vector field `K_p`. -/
structure NontrappingFreeErgoregionKillingExtension4
    (S : NontrappingFreeRotatingDegenerateVacuumExterior4) where
  open_ergoregion_connected : IsConnected S.openErgoregion
  closed_ergoregion_connected : IsConnected S.closedErgoregion
  closed_ergoregion_sub_closure_open :
    S.closedErgoregion ⊆ closure S.openErgoregion
  W_tot : Set Vec3
  W_tot_open : IsOpen W_tot
  W_tot_connected : IsConnected W_tot
  W_tot_inter_Q_connected : IsConnected (W_tot ∩ S.Q)
  W_tot_sub : W_tot ⊆ S.Ω₃
  horizon_sub_W_tot : S.horizonSection3 ⊆ W_tot
  closed_ergoregion_sub_W_tot :
    S.closedErgoregion ⊆ stationaryCylinder4 (W_tot ∩ S.Q)
  Z : VecField4
  ΦZ : ℝ → Vec4 → Vec4
  Ω_rot : ℝ
  Ω_rot_ne_zero : Ω_rot ≠ 0
  periodic_flow :
    IsEffectivePeriodicKillingFlow4
      S.g stationaryVec4 stationaryFlow4 Z ΦZ
      (stationaryCylinder4 W_tot) S.horizonCylinder
  degenerate_killing_horizon :
    IsDegenerateKillingHorizon4
      S.g (fun x => stationaryVec4 x - Ω_rot • Z x)
      (stationaryCylinder4 W_tot) S.horizonCylinder
  circularity :
    SatisfiesPapapetrouCircularity4
      stationaryVec4 Z S.g (stationaryCylinder4 W_tot)
  spacelike_and_orbit_area_pos_on_closed_ergoregion :
    ∀ x ∈ S.closedErgoregion,
      0 < killingNorm4 Z S.g x ∧
      0 < orbitAreaInvariant4 stationaryVec4 Z S.g x
  everywhere_locally_timelike_killing :
    ∀ p ∈ S.exteriorDomain,
      ∃ (V : Set Vec3) (K_p : VecField4),
        IsOpen V ∧ V ⊆ S.Q ∧ spatialProj4 p ∈ V ∧
        ContDiffOn ℝ (⊤ : ℕ∞) K_p (stationaryCylinder4 V) ∧
        IsKillingField4 K_p S.g (stationaryCylinder4 V) ∧
        ∀ x ∈ stationaryCylinder4 V, killingNorm4 K_p S.g x < 0

/-- **Headline Claim — Non-Trapping-Free Smooth (`C^∞`) Rotational Killing Synthesis and
Ergoregion Extension from a Rotating Mean-Degenerate (`⟨κ⟩ = 0`) 4D Pure-Vacuum Horizon**:
Every smooth (`C^∞`, without real analyticity) four-dimensional globally hyperbolic `O₂(r⁻¹)`
asymptotically flat stationary pure-vacuum black hole exterior
`S : NontrappingFreeRotatingDegenerateVacuumExterior4` adjoined to a coordinate-free rotating
mean-degenerate `S²` horizon under pointwise exterior ergosurface gradient non-degeneracy
(`Condition (E)`)—assuming **no** orthogonal non-trapping (`NT`), **no** `"no islands of
ergoregion"`, **no** pre-existing collar rotational Killing field, and **no** bifurcation
`2`-sphere—has a connected island-free ergoregion and admits a smooth effective `2π`-periodic
rotational Killing flow `(Z, ΦZ)` with `Ω_rot ≠ 0`, `κ = 0`, Papapetrou–Carter circularity,
`W[T, Z] > 0` across `{x ∈ E | g_x(T, T) ≥ 0}`, and local timelike Killing coverage across `E`,
extending across a connected stationary open neighborhood of both the inner horizon and the entire
closed ergoregion `{x ∈ E | g_x(T, T) ≥ 0}`. -/
def Claim.nontrapping_free_rotating_degenerate_ergoregion_killing_extension : Prop :=
  ∀ S : NontrappingFreeRotatingDegenerateVacuumExterior4,
    Nonempty (NontrappingFreeErgoregionKillingExtension4 S)

end TruthMines.Results.NontrappingFreeDegenerateErgoregionExtension
