module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# Causal Untwisted Self-Similar Fill-Ins in Four-Dimensional Einstein Vacuum Spacetimes

Intrinsic one-sided geometric definitions for causal untwisted (Fefferman–Graham) self-similar
past-cone fill-ins in four-dimensional pure Einstein vacuum spacetimes (`Ric(g) = 0`, signature
`(-, +, +, +)`):

* **`IsVacuumOn`**: pure Einstein vacuum equation `Ric(g) = 0` restricted to a spacetime region
  `W ⊆ M` via a locally smooth metric-compatible torsion-free connection (implied for every `W`
  by `LorentzianMetric.IsVacuum`).
* **`IsIntrinsicHomotheticOn`**: smooth homothetic vector fields of conformal weight `2`
  (`ℒ_K g = 2 g`) on an open spacetime region `W ⊆ M`, matching the Fefferman–Graham and
  Shlapentokh-Rothman scaling convention `K = u ∂_u + v ∂_v`.
* **`homotheticBivector`**: the skew-symmetric `(0, 2)` tensor
  `ω_p(u, v) = (1/2) (g_p(D_u K, v) - g_p(D_v K, u))` (`ω = (1/2) d K^♭`) measuring the failure
  of the Fefferman–Graham straightness condition `D K = id`.
* **`IsBoundaryTangent`**: intrinsic curve-velocity characterization of `T_x(∂S) ⊆ T_x S` at
  boundary points `x ∈ J.boundary S` of a smooth manifold with boundary.
* **`IsCausalUntwistedHomotheticFillIn`**: a smooth spacelike immersion `ι : S → M` of a compact
  smooth 3-manifold with boundary `(S, 𝓡∂ 3)` into `(M, g)` with smooth unit timelike normal `N`,
  where `K` is smooth on a neighborhood `U` of `ι(S)` while `Ric(g) = 0` and `ℒ_K g = 2 g` are
  imposed **only on an open one-sided region `W` containing the interior `ι((𝓡∂ 3).interior S)`**
  (imposing no field equations on or beyond the null cone cross-section `ι(∂S)`), `-K` is
  future-directed causal on `S` (`g(K, K) ≤ 0` and `0 < g(K, N)`), and `∂S` is an untwisted
  null-cone cross-section (`g(K, K) = 0` and `K ⊥ T(∂S)` along `∂S`), without assuming
  straightness (`ω = 0`), strict interior timelikeness (`g(K, K) < 0`), spherical cross-section
  topology, or orientability of `M` or `S`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TruthMines.VacuumSelfSimilarRigidity

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

section VacuumAndHomothety

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth Lorentzian metric `g` is pure Einstein vacuum (`Ric(g) = 0`) on a region `W ⊆ M` if
its smooth metric-compatible torsion-free connection has vanishing bilinear Ricci tensor at every
point of `W`. Global `g.IsVacuum` immediately implies `IsVacuumOn g W` for every `W ⊆ M`. -/
def IsVacuumOn (g : LorentzianMetric I M) (W : Set M) : Prop :=
  ∃ D : CovariantDerivative I E (TangentSpace I : M → Type _),
    g.toPseudoRiemannianMetric.Compatible D ∧ ∃ ht : D.torsion = 0,
      ∃ hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V,
        ∀ p ∈ W, ricciTensor D hs ht p = 0

/-- A vector field `K` is an intrinsic smooth homothetic vector field of conformal weight `2`
(`ℒ_K g = 2 g`) on `W ⊆ M` if `K` is smooth on `W` and its metric Lie derivative equals `2 g`
on all local differentiable tangent-field tests at every point of `W`. -/
def IsIntrinsicHomotheticOn (g : PseudoRiemannianMetric I M)
    (K : PseudoRiemannianMetric.TangentField I M) (W : Set M) : Prop :=
  CMDiff[W] ∞ (T% K) ∧
    ∀ p ∈ W, ∀ X Y : PseudoRiemannianMetric.TangentField I M,
      MDiffAt (T% X) p → MDiffAt (T% Y) p →
      g.lieMetric K X Y p = 2 * g.form p (X p) (Y p)

/-- The homothetic bivector `ω_p(u, v) = (1/2) (g_p(D_u K, v) - g_p(D_v K, u))` (`ω = (1/2) d K^♭`),
whose vanishing is equivalent (under `ℒ_K g = 2 g`) to the Fefferman–Graham straightness condition
`D K p = id`. -/
def homotheticBivector (g : PseudoRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : PseudoRiemannianMetric.TangentField I M) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ :=
  let L := (g.form p).comp (D K p)
  (1 / 2 : ℝ) • (L - L.flip)

end VacuumAndHomothety

/-- A tangent vector `v ∈ T_x S` at a point `x` of a smooth manifold with boundary `(S, J)` is
tangent to the boundary `J.boundary S` if `v` is the velocity at `t = 0` of a smooth curve
`γ : ℝ → S` passing through `x` and remaining in `J.boundary S` on a neighborhood of `0`. -/
def IsBoundaryTangent {F K S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
    [TopologicalSpace S] [ChartedSpace K S] [IsManifold J ∞ S]
    (x : S) (v : TangentSpace J x) : Prop :=
  ∃ γ : ℝ → S,
    ContMDiffAt 𝓘(ℝ, ℝ) J ∞ γ 0 ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ J.boundary S) ∧
    TotalSpace.mk' F (γ 0) (mfderiv 𝓘(ℝ, ℝ) J γ 0 (1 : ℝ)) = TotalSpace.mk' F x v

section FillIn

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A **one-sided causal untwisted homothetic fill-in** `(S, ι, N)` in a Lorentzian manifold
`(M, g)`:
* `ι : S → M` is a smooth spacelike immersion (`0 < (ι* g)(v, v)` for `v ≠ 0`) of a smooth
  3-manifold with boundary `(S, 𝓡∂ 3)`, equipped with a smooth unit timelike normal field `N`
  (`g(N, N) = -1`, `N ⊥ dι(TS)`);
* `K` is smooth on an open neighborhood `U` of `ι(S)`, while the homothetic equation `ℒ_K g = 2 g`
  is required **only on an open one-sided region `W` containing `ι '' (𝓡∂ 3).interior S`** (no
  homothety or field equation is imposed outside `W`);
* `-K` is future-directed causal on `S` with respect to `N` (`g(K, K) ≤ 0` and `0 < g(K, N)` on
  `S`; strict interior timelikeness `g(K, K) < 0` is **not** assumed);
* along the boundary `∂S = (𝓡∂ 3).boundary S`, `K` is null (`g(K, K) = 0`) and orthogonal to
  `T(∂S)` (`g(K, dι(v)) = 0` for every boundary-tangent vector `v`), matching any cross-section of
  an untwisted Fefferman–Graham incoming null cone `{v = 0}`. -/
structure IsCausalUntwistedHomotheticFillIn
    (g : LorentzianMetric 𝓘(ℝ, E) M)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M)
    (U W : Set M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 3) S]
    [IsManifold (𝓡∂ 3) ∞ S]
    (ι : S → M)
    (N : (x : S) → TangentSpace 𝓘(ℝ, E) (ι x)) : Prop where
  open_smooth_nbhd : IsOpen U
  range_subset : Set.range ι ⊆ U
  smooth_field : CMDiff[U] ∞ (T% K)
  open_interior_region : IsOpen W
  interior_image_subset : ι '' (𝓡∂ 3).interior S ⊆ W
  homothetic_on_interior : IsIntrinsicHomotheticOn g.toPseudoRiemannianMetric K W
  smooth_immersion : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E) ∞ ι
  spacelike : ∀ (x : S) (v : TangentSpace (𝓡∂ 3) x),
    v ≠ 0 → 0 < g.sliceFlat (𝓡∂ 3) ι x v v
  smooth_normal : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E).tangent ∞
    (fun x => TotalSpace.mk' E (ι x) (N x))
  unit_timelike_normal : ∀ x : S, g.form (ι x) (N x) (N x) = -1
  normal_orth : ∀ (x : S) (v : TangentSpace (𝓡∂ 3) x),
    g.form (ι x) (N x) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E) ι x v) = 0
  causal_on_fillin : ∀ x : S, g.form (ι x) (K (ι x)) (K (ι x)) ≤ 0
  past_directed_on_fillin : ∀ x : S, 0 < g.form (ι x) (K (ι x)) (N x)
  boundary_null : ∀ x ∈ (𝓡∂ 3).boundary S, g.form (ι x) (K (ι x)) (K (ι x)) = 0
  boundary_untwisted : ∀ x ∈ (𝓡∂ 3).boundary S, ∀ v : TangentSpace (𝓡∂ 3) x,
    IsBoundaryTangent (𝓡∂ 3) x v →
    g.form (ι x) (K (ι x)) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E) ι x v) = 0

end FillIn

end TruthMines.VacuumSelfSimilarRigidity
end
