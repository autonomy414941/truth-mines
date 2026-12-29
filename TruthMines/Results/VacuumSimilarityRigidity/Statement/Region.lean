module

public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.ChartGeometry
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Observer variation and regular zoom charts for a collapsing vacuum region -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity

abbrev V := EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)

/-- The unit coordinate directions in smooth spacetime charts. -/
def axes : Module.Basis (Fin 4) ℝ V :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- Signed orthonormal coordinates, with first vector the observer. -/
def Adapted (g : LorentzianMetric I₄ M) {p : M} (t : TangentSpace I₄ p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) : Prop :=
  b 0 = t ∧ ∀ i j, g.form p (b i) (b j) =
    if i = j then (if i = 0 then -1 else 1) else 0

/-- In the rest space of the unit observer this is precisely
`h |D_X T| ≤ c (-dh X)` along every future causal direction. -/
def SlowVariation (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld) (h c : ℝ)
    {p : M} (v : TangentSpace I₄ p) : Prop :=
  ∀ X : TangentSpace I₄ p, g.FutureCausalAt (T p) X →
    g.FutureCausalAt (T p) ((c * (-g.form p v X)) • T p + h • D T p X) ∧
    g.FutureCausalAt (T p) ((c * (-g.form p v X)) • T p - h • D T p X)

/-- The rest-space length of a derivative of a unit observer. -/
def speed (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld) {p : M}
    (X : TangentSpace I₄ p) : ℝ :=
  Real.sqrt (g.form p (D T p X) (D T p X))

/-- The incoming collar in affine null gauge. The two one-form identities
are the null coframe description of
`-4 du dw + 4F du² + γ(dθ - b du, dθ - b du)` with
`L = ∂u + b + F∂w` and `R = ∂w`. No angular frame is fixed.
In particular R is minus twice the gradient of u, with Rw = 1.

Here q = w/u tends to zero at the incoming face. In scaled units the
transverse and angular rates can grow as q^(-1/2) and q^(-1/4).
These are bounds on actual covariant derivatives of the observer.
The two gradients, their causal signs and the rate in an arbitrary
causal direction are derived in the proof. -/
structure AffineCollar (g : LorentzianMetric I₄ M) (D : Conn) (T : Fld)
    (h s : M → ℝ) (c : ℝ) (U : Set M) where
  side : Set M
  side_open : IsOpen side
  inside : side ⊆ U
  u : M → ℝ
  w : M → ℝ
  F : M → ℝ
  L : Fld
  R : Fld
  diff_u : ∀ p ∈ side, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) u p
  diff_w : ∀ p ∈ side, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) w p
  scales : ∀ p ∈ side, u p ≤ w p ∧ w p < 0 ∧ -u p ≤ 1/16
  null_frame : ∀ p ∈ side, g.form p (L p) (L p) = 0 ∧ g.form p (R p) (R p) = 0 ∧
    g.form p (L p) (R p) = -2 ∧ T p = (1/2 : ℝ) • (L p + R p)
  du : ∀ p ∈ side, ∀ X, mvfderiv I₄ u p X = -g.form p (R p) X / 2
  dw : ∀ p ∈ side, ∀ X, mvfderiv I₄ w p X =
    -(g.form p (L p) X + F p * g.form p (R p) X) / 2
  height : ∀ p ∈ side, h p = Real.sqrt (-u p) + Real.sqrt (-w p)
  level : ∀ p ∈ side, s p = u p * w p
  bounds : ∀ p ∈ side,
    let r := -u p
    let q := -w p / r
    |F p| ≤ c/16 * q ∧
    r * speed g D T (L p) ≤ c/16 ∧
    r * Real.sqrt q * speed g D T (R p) ≤ c/16 ∧
    ∀ E : TangentSpace I₄ p, g.form p (L p) E = 0 → g.form p (R p) E = 0 →
      r * Real.sqrt (Real.sqrt q) * speed g D T E ≤ c/16 * Real.sqrt (g.form p E E)

/-- Local geometry only. The weight h charges the pathwise rate of the
observer. The independent function s cuts off escaping ends, including
null sides. The ambient spacetime itself may be an open subspacetime.
On the incoming collar use the explicit null-frame bounds above,
and on the rest of the domain use the coordinate-free condition.
An empty collar recovers the purely geometric version.
No bound, decay or integrability of curvature is part of these data. -/
structure Region (g : LorentzianMetric I₄ M) (D : Conn) where
  domain : Set M
  chart : OpenPartialHomeomorph M V
  observer : Fld
  h : M → ℝ
  s : M → ℝ
  φ : M → ℝ
  c : ℝ
  chart_ok : chart ∈ IsManifold.maximalAtlas I₄ ∞ M
  domain_open : IsOpen domain
  in_chart : domain ⊆ chart.source
  smooth_T : ContMDiff I₄ (I₄).tangent ∞ (T% observer)
  unit : ∀ p ∈ domain, g.form p (observer p) (observer p) = -1
  smooth_h : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ h domain
  smooth_s : ContMDiffOn I₄ 𝓘(ℝ, ℝ) ∞ s domain
  smooth_φ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ
  h_range : ∀ p ∈ domain, 0 < h p ∧ h p ≤ 1
  s_pos : ∀ p ∈ domain, 0 < s p
  φ_range : ∀ p, 0 ≤ φ p ∧ φ p ≤ 1
  base_compact : HasCompactSupport (fun p => 1 - φ p)
  base_in_chart : tsupport (fun p => 1 - φ p) ⊆ chart.source
  truncate : ∀ a : ℝ, 0 < a → ∃ K : Set M, IsCompact K ∧ K ⊆ domain ∧
    ∀ p ∈ domain, 0 < φ p → a ≤ s p → p ∈ K
  rate : 0 ≤ c ∧ 12 * c < 1
  collar : AffineCollar g D observer h s c domain
  core : ∀ p ∈ domain, p ∉ collar.side → ∃ v w : TangentSpace I₄ p,
    (∀ X, mvfderiv I₄ h p X = g.form p v X) ∧
    (∀ X, mvfderiv I₄ s p X = g.form p w X) ∧
    g.FutureCausalAt (observer p) (v - observer p) ∧
    g.FutureCausalAt (observer p) w ∧ SlowVariation g D observer (h p) c v

/-- A bounded coordinate condition number relative to the observer metric.
The scale may vary from point to point. It is normalized using the actual
metric volume density in the chart. -/
def RegularScale (g : LorentzianMetric I₄ M) (T : Fld)
    (e : OpenPartialHomeomorph M V) (C : ℝ) (y : V) : Prop :=
  let p := e.symm y
  ∃ l : ℝ, 0 < l ∧ l ^ 4 ≤ chartVolumeDensity g.toPseudoRiemannianMetric e y ∧
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p), Adapted g (T p) b ∧
      (∀ i j, |b.coord i (AtlasChart.field e (axes j) p)| ≤ C * l) ∧
      (∀ i j, |(mvfderiv I₄ e p (b j)) i| ≤ C / l)

/-- Closed reference patch, with open interior for testing the connection. -/
def patch : Set V := Metric.closedBall 0 1

/-- Zooms need neither a common radial variable nor any symmetry. -/
structure Zooms {g : LorentzianMetric I₄ M} {D : Conn} (r : Region g D) where
  e : ℕ → OpenPartialHomeomorph M V
  C : ℝ
  pos : 0 < C
  atlas : ∀ n, e n ∈ IsManifold.maximalAtlas I₄ ∞ M
  covers : ∀ n, patch ⊆ (e n).target
  location : ∀ n, ∀ y ∈ patch, (e n).symm y ∈ r.domain ∧ r.φ ((e n).symm y) = 1
  separated : Pairwise (fun i j => Disjoint ((e i).symm '' patch) ((e j).symm '' patch))
  regular : ∀ n, ∀ y ∈ patch, RegularScale g r.observer (e n) C y

end TruthMines.Results.VacuumSimilarityRigidity
