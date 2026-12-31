/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-!
# Non-Quasianalytic Pure-Vacuum Killing Rigidity Across Trapped 5D Black-Ring Ergoregion Pockets

Formal specification on `ℝ⁵` (`E := Fin 5 → ℝ`) of smooth (`C^∞`, non-analytic) five-dimensional
stationary pure-vacuum (`Ric(g) = 0`) local Killing-circle continuation across zero-energy-trapped
black-ring ergoregion pockets `P ≅ D² × 𝕋² ⊂ (ℝ² \ {0}) × (ℝ² \ {0}) ⊂ ℝ⁴`.

On doubly-spinning Pomeransky–Sen'kov black rings near the lower extremal branch (such as the
certified rational configuration `(ν, λ) = (1/25, 1001/2500)` around `(ξ, η) = (-21/100, -351/100)`),
the outer ergoregion contains toroidal pockets `D² × 𝕋²` inside `{g(T, T) > 0}` whose core traps
`T`-orthogonal (`E = -g(T, γ') = 0`) null geodesics for all affine time `s ∈ ℝ`. Such trapped
zero-energy null rays defeat every strictly `T`-null-convex Carleman sweep across the pocket.

Despite the failure of strict `T`-null-convexity, straightening the collar symmetry on periodic
transverse slices and coupling the exact pure-vacuum Cartan–Bianchi wave-transport system in
parallel frames to a shrinking-slab Carleman cascade (`h ≍ (L / N)^{2/3}`, extending the abstract
`𝕋²` wave-transport threshold of `TruthMines.Results.LogarithmicWaveContinuation` to the `𝕋³`
quasilinear geometric pure-vacuum setting) forces Killing extension of every `C⁴`-nearby
`T`-commuting `2π`-periodic collar Killing circle across the pocket for every `C⁵`-nearby
stationary pure-vacuum metric `g` whose Levi-Civita covariant Riemann curvature derivatives
`∇^m Rm(g)` obey the divergence criterion `∑_{m ≥ 2} 1 / (m · B_m(g)^{2/3}) = ∞`.

In particular (`Claim.nonQuasianalyticLogFactorialRigidity`), pure-vacuum continuation holds across
the certified rational trapped Pomeransky–Sen'kov pocket `trappedPSPocket` whenever
`‖∇^m Rm(g)‖_{L^∞} ≤ C · A^m · m! · (log (e + m))^{p m}` for **any** `p ≤ 3 / 2`, including the
genuinely Denjoy–Carleman non-quasianalytic range `1 < p ≤ 3 / 2` where
`∑_{m ≥ 2} 1 / (m · (log (e + m))^p) < ∞` converges.
-/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Real

namespace TruthMines.Results.TrappedPocketNonQuasianalyticRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

/-- Iterated coordinate partial derivative `D_{ks 0} ⋯ D_{ks (m - 1)} f x` of order `m`. -/
def iterD : (m : ℕ) → (Fin m → I) → (E → ℝ) → E → ℝ
  | 0, _, f, x => f x
  | m + 1, ks, f, x => D (ks 0) (iterD m (fun r => ks r.succ) f) x

/-- Stationary time-translation flow `t ↦ t + s` along `e 0 = ∂_t`. -/
def shift (s : ℝ) (x : E) : E := x + s • e 0

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

def u1 (x : E) : ℝ := x 1 ^ 2 + x 2 ^ 2

def u2 (x : E) : ℝ := x 3 ^ 2 + x 4 ^ 2

def sigma0 (x : E) : ℝ := Real.sqrt ((u1 x + u2 x - 1) ^ 2 + 4 * u1 x)

/-- Ring C-metric `S²`-polar coordinate `ξ ∈ (-1, 1)` on `toroidalSector`. -/
def xi (x : E) : ℝ := -(u1 x + u2 x - 1) / sigma0 x

/-- Ring C-metric radial coordinate `η ∈ (-∞, -1)` on `toroidalSector`. -/
def eta (x : E) : ℝ := -(u1 x + u2 x + 1) / sigma0 x

/-- Open toroidal sector `ℝ_t × (ℝ² \ {0}) × (ℝ² \ {0}) ⊂ ℝ⁵` away from both orthogonal rotation axes. -/
def toroidalSector : Set E := {x : E | 0 < u1 x ∧ 0 < u2 x}

/-- Squared Euclidean distance `(ξ(x) - c₁)² + (η(x) - c₂)²` in the `(ξ, η)` ring base plane. -/
def baseDistSq (c₁ c₂ : ℝ) (x : E) : ℝ := (xi x - c₁) ^ 2 + (eta x - c₂) ^ 2

/-- Standard `2π`-periodic `𝕋²` biaxial action rotating `(x₁, x₂)` by `θ₁` and `(x₃, x₄)` by `θ₂`. -/
def torusFlow (θ₁ θ₂ : ℝ) (x : E) : E :=
  ![x 0,
    Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2,
    Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2,
    Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4,
    Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4]

/-- Primitive `2π`-periodic fiber circle flow `(θ, x) ↦ torusFlow (m₁ θ) (m₂ θ) x`. -/
def biaxialCircleFlow (m₁ m₂ : ℤ) (θ : ℝ) (x : E) : E :=
  torusFlow ((m₁ : ℝ) * θ) ((m₂ : ℝ) * θ) x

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

/-- Uniform `C⁵` metric component closeness on `W`. -/
def CloseMetricC5 (W : Set E) (g h : MetricField) (ε : ℝ) : Prop :=
  ∀ m ≤ 5, ∀ (ks : Fin m → I), ∀ x ∈ W, ∀ i j : I,
    |iterD m ks (fun y => g y i j - h y i j) x| < ε

/-- Uniform `C⁴` spatial closeness of both the circle flow `F(θ, ·)` (`θ ∈ [0, 2π]`) and its
infinitesimal generator `flowGen F` to `F₀` on `V`. -/
def CloseFlowC4 (V : Set E) (F F₀ : ℝ → E → E) (ε : ℝ) : Prop :=
  (∀ m ≤ 4, ∀ (ks : Fin m → I), ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ x ∈ V, ∀ i : I,
    |iterD m ks (fun y => F θ y i - F₀ θ y i) x| < ε) ∧
  (∀ m ≤ 4, ∀ (ks : Fin m → I), ∀ x ∈ V, ∀ i : I,
    |iterD m ks (fun y => flowGen F y i - flowGen F₀ y i) x| < ε)

/-- Iterated Levi-Civita covariant derivative `∇^m Rm(g)` of the `(1, 3)` Riemann tensor
`Coordinate.riemann D (Coordinate.christoffel D g)`, indexed as a `(1, 3 + m)` tensor
`x ↦ ks ↦ a ↦ b ↦ i ↦ j` (contravariant in `a`, covariant in `ks 0, ..., ks (m - 1), b, i, j`). -/
def iterCovRiemann (g : MetricField) :
    (m : ℕ) → E → (Fin m → I) → I → I → I → I → ℝ
  | 0, x, _, a, b, i, j =>
      Coordinate.riemann D (Coordinate.christoffel D g) x a b i j
  | m + 1, x, ks, a, b, i, j =>
      let Γ := Coordinate.christoffel D g
      let c := ks 0
      let tail : Fin m → I := fun r => ks r.succ
      let prev := iterCovRiemann g m
      D c (fun y => prev y tail a b i j) x +
        (∑ p : I, Γ x a c p * prev x tail p b i j) -
        (∑ r : Fin m, ∑ p : I, Γ x p c (tail r) * prev x (Function.update tail r p) a b i j) -
        (∑ p : I, Γ x p c b * prev x tail a p i j) -
        (∑ p : I, Γ x p c i * prev x tail a b p j) -
        (∑ p : I, Γ x p c j * prev x tail a b i p)

/-- Covariant Riemann curvature growth divergence criterion `∑_{m ≥ 2} 1 / (m · B_m^{2/3}) = ∞`
on `W`, formulated without `sSup` via existence of a monotone majorant `B : ℕ → ℝ` (`1 ≤ B m`)
controlling all `∇^l Rm(g)` (`l ≥ 1`) by `l! · (B l)^l` with non-summable Carleman step series. -/
def CurvatureGrowthDivergence (W : Set E) (g : MetricField) : Prop :=
  ∃ B : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ B m) ∧
    Monotone B ∧
    (∀ l : ℕ, 1 ≤ l → ∀ x ∈ W, ∀ (ks : Fin l → I) (a b i j : I),
      |iterCovRiemann g l x ks a b i j| ≤ (Nat.factorial l : ℝ) * (B l) ^ l) ∧
    ¬ Summable (fun m : ℕ =>
      1 / (((m + 2 : ℕ) : ℝ) * (B (m + 2)) ^ ((2 : ℝ) / 3)))

/-- Logarithmic-factorial covariant Riemann curvature growth class `C_p` on `W`:
`‖∇^m Rm(g)‖_{L^∞(W)} ≤ C · A^m · m! · (log (e + m))^{p m}` (`m ≥ 1`).
For `1 < p ≤ 3 / 2`, this class is Denjoy–Carleman non-quasianalytic while implying
`CurvatureGrowthDivergence W g`. -/
def LogFactorialCurvatureBound (W : Set E) (g : MetricField) (p : ℝ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
    ∀ m : ℕ, 1 ≤ m → ∀ x ∈ W, ∀ (ks : Fin m → I) (a b i j : I),
      |iterCovRiemann g m x ks a b i j| ≤
        C * A ^ m * (Nat.factorial m : ℝ) *
          (Real.log (Real.exp 1 + (m : ℝ))) ^ (p * (m : ℝ))

/-- Concentric toroidal pocket data `D² × 𝕋² ⊂ toroidalSector` centered at `(c₁, c₂)` in `(ξ, η)`
with radii `0 < r₁ < r₂ < r₃`, primitive fiber winding `(m₁, m₂)` (`Z₀ = m₁ ∂_ψ + m₂ ∂_φ`),
and reference metric `g₀` defined on an open neighborhood `U₀` of `outerClosure`. -/
structure TrappedPocketGeometry where
  c₁ : ℝ
  c₂ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  m₁ : ℤ
  m₂ : ℤ
  U₀ : Set E
  g₀ : MetricField

namespace TrappedPocketGeometry

/-- Inner core `{(ξ - c₁)² + (η - c₂)² < r₁²}` containing trapped zero-energy null geodesics. -/
def pocketCore (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector | baseDistSq R.c₁ R.c₂ x < R.r₁ ^ 2}

/-- Target pocket domain `{(ξ - c₁)² + (η - c₂)² < r₂²}` (`D² × 𝕋² × ℝ_t`) for Killing extension. -/
def pocketDomain (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector | baseDistSq R.c₁ R.c₂ x < R.r₂ ^ 2}

/-- Outer vacuum pocket chart `{(ξ - c₁)² + (η - c₂)² < r₃²}`. -/
def outerDomain (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector | baseDistSq R.c₁ R.c₂ x < R.r₃ ^ 2}

/-- Closed-radius outer pocket cylinder `{(ξ - c₁)² + (η - c₂)² ≤ r₃²}` inside `toroidalSector`. -/
def outerClosure (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector | baseDistSq R.c₁ R.c₂ x ≤ R.r₃ ^ 2}

/-- Open annular collar `{r₁² < (ξ - c₁)² + (η - c₂)² < r₃²}` surrounding `pocketCore`. -/
def collarDomain (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector | R.r₁ ^ 2 < baseDistSq R.c₁ R.c₂ x ∧ baseDistSq R.c₁ R.c₂ x < R.r₃ ^ 2}

/-- Closed interior sub-annulus `{((2 r₁ + r₂)/3)² ≤ baseDistSq ≤ ((r₂ + 2 r₃)/3)²}` covered by
every gauge-perturbed open collar `V_collar`. -/
def collarCore (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector |
    ((2 * R.r₁ + R.r₂) / 3) ^ 2 ≤ baseDistSq R.c₁ R.c₂ x ∧
    baseDistSq R.c₁ R.c₂ x ≤ ((R.r₂ + 2 * R.r₃) / 3) ^ 2}

/-- Connected open annular overlap `{((2 r₁ + r₂)/3)² < baseDistSq < r₂²}` inside both `collarCore`
and `pocketDomain`, on which the extended Killing circle agrees with the given collar flow. -/
def collarOverlap (R : TrappedPocketGeometry) : Set E :=
  {x ∈ toroidalSector |
    ((2 * R.r₁ + R.r₂) / 3) ^ 2 < baseDistSq R.c₁ R.c₂ x ∧
    baseDistSq R.c₁ R.c₂ x < R.r₂ ^ 2}

/-- Reference `2π`-periodic fiber Killing circle flow `biaxialCircleFlow R.m₁ R.m₂`. -/
def refFlow (R : TrappedPocketGeometry) : ℝ → E → E :=
  biaxialCircleFlow R.m₁ R.m₂

/-- Infinitesimal generator `Z₀ = m₁ ∂_ψ + m₂ ∂_φ` of `R.refFlow`. -/
def refGen (R : TrappedPocketGeometry) (x : E) : E :=
  flowGen R.refFlow x

end TrappedPocketGeometry

/-- Smooth non-constant `T`-orthogonal (`E = -g₀(T, γ') = 0`) null geodesic `γ : ℝ → ℝ⁵` of `R.g₀`
permanently trapped inside `R.pocketCore` for all affine time `s ∈ ℝ`. -/
def IsTrappedZeroEnergyNullGeodesic (R : TrappedPocketGeometry) (γ : ℝ → E) : Prop :=
  (∀ i : I, ContDiff ℝ ∞ (fun s => γ s i)) ∧
  (∀ s : ℝ, γ s ∈ R.pocketCore) ∧
  (∃ i : Fin 4, deriv (fun s => γ s i.succ) 0 ≠ 0) ∧
  (∀ s : ℝ, form (R.g₀ (γ s)) (e 0) (fun i => deriv (fun τ => γ τ i) s) = 0) ∧
  (∀ s : ℝ, form (R.g₀ (γ s))
    (fun i => deriv (fun τ => γ τ i) s) (fun i => deriv (fun τ => γ τ i) s) = 0) ∧
  (∀ s : ℝ, ∀ a : I,
    deriv (deriv (fun τ => γ τ a)) s +
      ∑ i : I, ∑ j : I,
        Coordinate.christoffel D R.g₀ (γ s) a i j *
          deriv (fun τ => γ τ i) s * deriv (fun τ => γ τ j) s = 0)

/-- Reference-pocket geometric hypotheses consumed by the pure-vacuum Carleman continuation theorem:
regularity, bi-axisymmetry, Ricci-flatness, and Lorentzian `span{T, Z₀}` across `R.outerClosure`. -/
structure IsPocketContinuationReference (R : TrappedPocketGeometry) : Prop where
  radii_pos : 0 < R.r₁ ∧ R.r₁ < R.r₂ ∧ R.r₂ < R.r₃
  in_chart_xi : |R.c₁| + R.r₃ < 1
  in_chart_eta : R.c₂ + R.r₃ < -1
  coprime_winding : Nat.Coprime R.m₁.natAbs R.m₂.natAbs
  open_U₀ : IsOpen R.U₀
  covers_outer : R.outerClosure ⊆ R.U₀
  smooth_g₀ : ∀ i j, ContDiffOn ℝ ∞ (fun x => R.g₀ x i j) R.U₀
  symm_g₀ : ∀ x ∈ R.U₀, (R.g₀ x).IsSymm
  det_neg_g₀ : ∀ x ∈ R.U₀, (R.g₀ x).det < 0
  spatial_pos_g₀ : ∀ x ∈ R.U₀, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (R.g₀ x) u u
  vacuum_g₀ : ∀ x ∈ R.U₀, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D R.g₀)) x i j = 0
  stationary_g₀ : ∀ s, ∀ x ∈ R.outerClosure, R.g₀ (shift s x) = R.g₀ x
  biaxial_isometry_g₀ : ∀ θ₁ θ₂, ∀ x ∈ R.outerClosure, ∀ u v,
    form (R.g₀ (torusFlow θ₁ θ₂ x))
      (fderiv ℝ (torusFlow θ₁ θ₂) x u) (fderiv ℝ (torusFlow θ₁ θ₂) x v) = form (R.g₀ x) u v
  lorentzian_span : ∀ x ∈ R.outerClosure,
    form (R.g₀ x) (e 0) (e 0) * form (R.g₀ x) (R.refGen x) (R.refGen x) -
      (form (R.g₀ x) (e 0) (R.refGen x)) ^ 2 < 0

/-- Trapped-ergoregion obstruction certificate: `R.outerClosure` lies strictly inside the stationary
ergoregion `{g₀(T, T) > 0}` and `R.pocketCore` permanently traps a non-constant `T`-orthogonal null
geodesic (ruling out global strictly `T`-null-convex sweeps across the pocket). -/
structure IsTrappedErgoregionObstruction (R : TrappedPocketGeometry) : Prop where
  ergoregion_g₀ : ∀ x ∈ R.outerClosure, 0 < R.g₀ x 0 0
  trapped_null_geodesic : ∃ γ : ℝ → E, IsTrappedZeroEnergyNullGeodesic R γ

/-- Smooth 5D stationary Lorentzian pure-vacuum (`Ric(g) = 0`) metric on an open neighborhood `U`
of `R.outerClosure` (assuming neither real analyticity nor `𝕋²`-axisymmetry). -/
structure StationaryPocketVacuum (R : TrappedPocketGeometry) (g : MetricField) (U : Set E) : Prop where
  domain : IsOpen U
  covers : R.outerClosure ⊆ U
  invariant : ∀ s, MapsTo (shift s) U U
  stationary : ∀ s, ∀ x ∈ U, g (shift s x) = g x
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U
  symmetric : ∀ x ∈ U, (g x).IsSymm
  determinant : ∀ x ∈ U, (g x).det < 0
  spatial : ∀ x ∈ U, ∀ u : E, u 0 = 0 → u ≠ 0 → 0 < form (g x) u u
  vacuum : ∀ x ∈ U, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0

/-- **Headline Theorem 1 (Covariant Curvature-Growth Rigidity Across `D² × 𝕋²` Pockets)**:
For every 5D stationary pure-vacuum pocket reference `R` satisfying
`IsPocketContinuationReference R`, there exist `ε_g > 0` and `ε_F > 0` such that every smooth
stationary pure-vacuum metric `g` within `C⁵`-distance `ε_g` of `R.g₀` on `R.outerDomain` that
admits a `C⁴`-nearby effective `2π`-periodic `T`-commuting Killing circle flow `F` on an open
stationary collar `V_collar` (`R.collarCore ⊆ V_collar ⊆ R.collarDomain`) and satisfies
`CurvatureGrowthDivergence` (`∑_{m ≥ 2} 1 / (m · B_m(g)^{2/3}) = ∞`) on `R.outerDomain` extends `F`
to an effective `2π`-periodic `T`-commuting Killing circle flow `F_ext` on an open stationary
pocket neighborhood `W_pocket` covering all of `R.pocketDomain` (including `R.pocketCore`) and
agreeing with `F` across `R.collarOverlap`. -/
def Claim.curvatureGrowthPocketRigidity : Prop :=
  ∀ R : TrappedPocketGeometry, IsPocketContinuationReference R →
    ∃ ε_g ε_F : ℝ, 0 < ε_g ∧ 0 < ε_F ∧
      ∀ (g : MetricField) (U V_collar : Set E) (F : ℝ → E → E),
        StationaryPocketVacuum R g U →
        CloseMetricC5 R.outerDomain g R.g₀ ε_g →
        IsOpen V_collar →
        R.collarCore ⊆ V_collar →
        V_collar ⊆ R.collarDomain →
        IsCircleKillingFlowOn g V_collar F →
        CloseFlowC4 V_collar F R.refFlow ε_F →
        CurvatureGrowthDivergence R.outerDomain g →
          ∃ (W_pocket : Set E) (F_ext : ℝ → E → E),
            IsOpen W_pocket ∧
            R.pocketDomain ⊆ W_pocket ∧
            W_pocket ⊆ R.outerDomain ∧
            IsCircleKillingFlowOn g W_pocket F_ext ∧
            ∀ θ : ℝ, ∀ x ∈ R.collarOverlap, F_ext θ x = F θ x

/-!
## Concrete Rational Doubly-Spinning Pomeransky–Sen'kov Trapped Pocket & Non-Quasianalytic `p ≤ 3/2` Specialization
-/

/-- Exact Cartesian 5D doubly-spinning Pomeransky–Sen'kov pure-vacuum black-ring metric at
`(ν, λ) = (1/25, 1001/2500)` (`s = √ν = 1/5`), smooth and rational in `(ξ, η)` across the trapped
ergoregion pocket `B((-21/100, -351/100), 1/5)` strictly outside the outer event horizon
`η_+ = (-1001 + √2001) / 200 ≈ -4.7813` and away from all rotation axes `ξ = ±1`, `η = -1`. -/
def referenceTrappedPS : MetricField := fun x i j =>
  let s_q : ℝ := 1 / 5
  let n_q : ℝ := 1 / 25
  let l_q : ℝ := 1001 / 2500
  let d_q : ℝ := 1 - n_q
  let e_q : ℝ := 1 + n_q - l_q
  let r_q : ℝ := 2 * e_q * (1 + n_q + l_q)
  let u₁ := u1 x
  let u₂ := u2 x
  let s₀ := sigma0 x
  let invS₀ := 1 / s₀
  let invS₀3 := invS₀ ^ 3
  let ξ := -(u₁ + u₂ - 1) * invS₀
  let η := -(u₁ + u₂ + 1) * invS₀
  let um := u₁ - u₂ + 1
  let dt : I → ℝ := fun k => e 0 k
  let du₁ : I → ℝ := fun k => 2 * x 1 * e 1 k + 2 * x 2 * e 2 k
  let du₂ : I → ℝ := fun k => 2 * x 3 * e 3 k + 2 * x 4 * e 4 k
  let dψ : I → ℝ := fun k => (-x 2 * e 1 k + x 1 * e 2 k) / u₁
  let dφ : I → ℝ := fun k => (-x 4 * e 3 k + x 3 * e 4 k) / u₂
  let dξ : I → ℝ := fun k => -2 * (um * du₁ k + 2 * u₁ * du₂ k) * invS₀3
  let dη : I → ℝ := fun k => -2 * (-2 * u₂ * du₁ k + um * du₂ k) * invS₀3
  let gPoly : ℝ → ℝ := fun z => (1 - z ^ 2) * (1 + l_q * z + n_q * z ^ 2)
  let hPoly : ℝ → ℝ → ℝ := fun u v =>
    1 + l_q ^ 2 - n_q ^ 2 + 2 * l_q * n_q * (1 - u ^ 2) * v +
      2 * u * l_q * (1 - v ^ 2 * n_q ^ 2) + u ^ 2 * v ^ 2 * n_q * (1 - l_q ^ 2 - n_q ^ 2)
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
  let dp2 := (ξ - η) ^ 2
  let fp := hPoly ξ η
  let hp := hPoly η ξ
  let up := gPoly ξ
  let vp := -gPoly η
  let ap := up * alPoly η - vp * bePoly ξ
  let bp := up * bePoly η - vp * alPoly ξ
  let jpMix := up * gaPoly η + vp * gaPoly ξ
  let mp := -l_q * s_q * (1 - ξ ^ 2) * η
  let jp := -l_q * (1 + η) *
    (1 + l_q - n_q + ξ ^ 2 * η * n_q * (1 - l_q - n_q) + 2 * n_q * ξ * (1 - η)) / e_q
  let c00 := -hp / fp
  let c01 := -r_q * mp / fp
  let c02 := -r_q * jp / fp
  let den := d_q ^ 2 * dp2 * fp * hp
  let c11 := (r_q * fp * bp - r_q ^ 2 * d_q ^ 2 * dp2 * mp ^ 2) / den
  let c12 := (r_q * fp * (-jpMix) - r_q ^ 2 * d_q ^ 2 * dp2 * mp * jp) / den
  let c22 := (r_q * fp * (-ap) - r_q ^ 2 * d_q ^ 2 * dp2 * jp ^ 2) / den
  let c33 := r_q * fp / (d_q ^ 2 * dp2 * up)
  let c44 := r_q * fp / (d_q ^ 2 * dp2 * vp)
  c00 * dt i * dt j +
    c01 * (dt i * dψ j + dψ i * dt j) +
    c02 * (dt i * dφ j + dφ i * dt j) +
    c11 * dψ i * dψ j +
    c12 * (dψ i * dφ j + dφ i * dψ j) +
    c22 * dφ i * dφ j +
    c33 * dξ i * dξ j +
    c44 * dη i * dη j

/-- Concrete rational zero-energy-trapped Pomeransky–Sen'kov ergoregion pocket `(ν, λ) = (1/25, 1001/2500)`
centered at `(c₁, c₂) = (-21/100, -351/100)` with radii `r₁ = 3/20 < r₂ = 17/100 < r₃ = 19/100 < 1/5`
and reference fiber Killing circle `Z₀ = 2 ∂_ψ + ∂_φ` (`m₁ = 2, m₂ = 1`). -/
def trappedPSPocket : TrappedPocketGeometry where
  c₁ := -21 / 100
  c₂ := -351 / 100
  r₁ := 3 / 20
  r₂ := 17 / 100
  r₃ := 19 / 100
  m₁ := 2
  m₂ := 1
  U₀ := {x ∈ toroidalSector | baseDistSq (-21 / 100) (-351 / 100) x < (1 / 5 : ℝ) ^ 2}
  g₀ := referenceTrappedPS

/-- **Headline Theorem 2 (Non-Quasianalytic `p ≤ 3/2` Pure-Vacuum Rigidity on `trappedPSPocket`)**:
`trappedPSPocket` is a certified zero-energy-trapped 5D pure-vacuum black-ring ergoregion pocket
(`IsPocketContinuationReference trappedPSPocket ∧ IsTrappedErgoregionObstruction trappedPSPocket`),
and for **every** logarithmic-factorial exponent `p ≤ 3 / 2` (including the genuinely
Denjoy–Carleman non-quasianalytic range `1 < p ≤ 3 / 2`), every `C⁵`-nearby smooth stationary
pure-vacuum metric `g` with a `C⁴`-nearby `T`-commuting `2π`-periodic Killing circle flow `F` on
`V_collar` satisfying `LogFactorialCurvatureBound trappedPSPocket.outerDomain g p` extends `F`
smoothly as a `2π`-periodic `T`-commuting Killing circle flow across `trappedPSPocket.pocketDomain`. -/
def Claim.nonQuasianalyticLogFactorialRigidity : Prop :=
  IsPocketContinuationReference trappedPSPocket ∧
  IsTrappedErgoregionObstruction trappedPSPocket ∧
  ∃ ε_g ε_F : ℝ, 0 < ε_g ∧ 0 < ε_F ∧
    ∀ (p : ℝ), p ≤ 3 / 2 →
      ∀ (g : MetricField) (U V_collar : Set E) (F : ℝ → E → E),
        StationaryPocketVacuum trappedPSPocket g U →
        CloseMetricC5 trappedPSPocket.outerDomain g trappedPSPocket.g₀ ε_g →
        IsOpen V_collar →
        trappedPSPocket.collarCore ⊆ V_collar →
        V_collar ⊆ trappedPSPocket.collarDomain →
        IsCircleKillingFlowOn g V_collar F →
        CloseFlowC4 V_collar F trappedPSPocket.refFlow ε_F →
        LogFactorialCurvatureBound trappedPSPocket.outerDomain g p →
          ∃ (W_pocket : Set E) (F_ext : ℝ → E → E),
            IsOpen W_pocket ∧
            trappedPSPocket.pocketDomain ⊆ W_pocket ∧
            W_pocket ⊆ trappedPSPocket.outerDomain ∧
            IsCircleKillingFlowOn g W_pocket F_ext ∧
            ∀ θ : ℝ, ∀ x ∈ trappedPSPocket.collarOverlap, F_ext θ x = F θ x

end TruthMines.Results.TrappedPocketNonQuasianalyticRigidity
