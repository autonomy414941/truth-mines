module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.BoundaryGeometry
public import TruthMines.Core.Geometry.Lorentzian.Vacuum

/-!
# One-Sided Straightness, Spacetime Flatness, and Outgoing-Shear Jump Obstruction for Causal Untwisted Four-Dimensional Einstein Vacuum Self-Similar Fill-Ins

Intrinsic geometric specification for one-sided causal untwisted (Fefferman–Graham) self-similar
past-cone fill-ins in four-dimensional pure Einstein vacuum spacetimes (`Ric(g) = 0`, signature
`(-, +, +, +)`), addressing the causal untwisted past fill-in rigidity and `C¹`-matching shear
obstruction motivated by Y. Shlapentokh-Rothman (*C. R. Mécanique* **353** (2025), §4.2.1–4.2.2,
pp. 398–400; *Ann. of Math.* **201** (2025) / `arXiv:2204.09891`, §1.1, pp. 8–9 & Footnote 7) by
replacing Fefferman–Graham's bulk straightness condition (`Ω ≡ 1`, `b ≡ 0`, equivalently
`ω = (1/2) d K^♭ ≡ 0`) with causality of `K` on the slice (`g(K, K) ≤ 0`):

* **`IsIntrinsicHomotheticOn`**: smooth homothetic vector field of conformal weight `2`
  (`ℒ_K g = 2 g`) on an open spacetime region `W ⊆ M`, matching the Fefferman–Graham and
  Shlapentokh-Rothman scaling convention `K = u ∂_u + v ∂_v`.
* **`homotheticBivector`**: the skew-symmetric `(0, 2)` tensor
  `ω_p(u, v) = (1/2) (g_p(D_u K, v) - g_p(D_v K, u))` (`ω = (1/2) d K^♭`) measuring the failure of
  Fefferman–Graham's straightness condition `D K = id`.
* **`IsCausalUntwistedHomotheticFillIn`**: a smooth spacelike immersion `ι : S → M` of an arbitrary
  compact Hausdorff smooth 3-manifold with boundary `(S, 𝓡∂ 3)` into `(M, g)` with smooth unit
  timelike normal `N`, where `g` and `K` are smooth on an open neighborhood `U` of `ι(S)` while
  `Ric(g) = 0` and `ℒ_K g = 2 g` are imposed **only on an open one-sided region `W` containing the
  interior `ι((𝓡∂ 3).interior S)`** (imposing no field or symmetry equation on or beyond the null
  cone cross-section `ι(∂S)`), `-K` is future-directed causal on `S` (`g(K, K) ≤ 0` and
  `0 < g(K, N)`), and `∂S` is an untwisted null-cone cross-section (`g(K, K) = 0` and
  `K ⊥ T(∂S)` along `∂S`), without assuming straightness (`ω = 0`), strict interior timelikeness
  (`g(K, K) < 0`), constant mean curvature, spherical topology of `S` or `∂S`, or orientability of
  `M` or `S`.
* **`IsC1MatchedRoundSphereNullSection`**: an exterior Lorentzian metric `g_ext` and its
  metric-compatible torsion-free Levi-Civita connection `D_ext` whose metric 0-jet and 1-jet match
  `g` (`g_ext = g` and `d(g_ext(Y, Z)) = d(g(Y, Z))`) along a smooth round 2-sphere cross-section
  `σ : S² → S` of `∂S` of radius `r₀ > 0`, equipped with a transverse null normal field `L`
  satisfying `g_ext(L, L) = 0`, `L ⊥ T((ι ∘ σ)(S²))`, and constant nonzero pairing
  `g_ext(K, L) = c₀ ≠ 0` along `(ι ∘ σ)(S²)`.
* **`Claim.untwistedFillInRigidity`**: proves simultaneously for every one-sided causal untwisted
  4D pure-vacuum homothetic fill-in that:
  1. `K` is strictly timelike throughout the interior (`g(K, K) < 0` on `(𝓡∂ 3).interior S`),
  2. `K` is straight along the entire slice up to the null cone (`ω = 0` and `D K = id` on `ι(S)`),
  3. the spacetime Riemann curvature tensor vanishes along the slice up to the null cone
     (`Rm(g) = 0` on `ι(S)`),
  4. any exterior spacetime `(g_ext, D_ext)` whose metric matches `g` to first order (`C¹`) along a
     round-`S²` boundary cross-section `σ : S² → S` has pure-trace transverse null second
     fundamental form `g_ext(D_ext_{d(ι ∘ σ)(u)} L, d(ι ∘ σ)(w)) = (c₀ / (2 r₀²)) (ι ∘ σ)* g_ext (u, w)`
     along that matched round cross-section (locking the transverse expansion to `c₀ / r₀²` and
     forcing the trace-free outgoing null shear `χ̂_L` to vanish identically on `S²`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TruthMines.Results.UntwistedSelfSimilarFillIn

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

/-- Two-dimensional Euclidean model space `ℝ²` for the round 2-sphere manifold structure. -/
abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean ambient space `ℝ³` for the unit 2-sphere and half-space `𝓡∂ 3`. -/
abbrev Euc3 : Type := EuclideanSpace ℝ (Fin (2 + 1))

/-- Canonical `Fact` instance enabling Mathlib's smooth 2-manifold structure on `RoundSphere2`. -/
instance instFactFinrankEuc3 : Fact (Module.finrank ℝ Euc3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit 2-sphere `S² ⊂ ℝ³` equipped with Mathlib's stereographic `C^∞` 2-manifold structure. -/
abbrev RoundSphere2 : Type := Metric.sphere (0 : Euc3) 1

/-- Canonical round unit-sphere Riemannian metric on `T_θ S²`, defined intrinsically as the
pullback of the Euclidean inner product on `ℝ³` under the smooth inclusion `S² ↪ ℝ³`. -/
def roundSphereMetric (θ : RoundSphere2)
    (u w : TangentSpace 𝓘(ℝ, Euc2) θ) : ℝ :=
  @inner ℝ Euc3 _
    (mfderiv 𝓘(ℝ, Euc2) 𝓘(ℝ, Euc3) (Subtype.val : RoundSphere2 → Euc3) θ u)
    (mfderiv 𝓘(ℝ, Euc2) 𝓘(ℝ, Euc3) (Subtype.val : RoundSphere2 → Euc3) θ w)

section Homothety

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A vector field `K` is an intrinsic smooth homothetic vector field of conformal weight `2`
(`ℒ_K g = 2 g`) on `W ⊆ M` if `K` is smooth on `W` and its metric Lie derivative equals `2 g` on
all local differentiable tangent-field tests at every point of `W`. -/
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

end Homothety

section FillInAndMatching

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A **one-sided causal untwisted homothetic fill-in** `(S, ι, N)` in a Lorentzian manifold
`(M, g)`:
* `ι : S → M` is a smooth spacelike immersion (`0 < (ι* g)(v, v)` for `v ≠ 0`) of a smooth
  3-manifold with boundary `(S, 𝓡∂ 3)`, equipped with a smooth unit timelike normal field `N`
  (`g(N, N) = -1`, `N ⊥ dι(TS)`);
* `K` is smooth on an open neighborhood `U` of `ι(S)`, while the homothetic equation `ℒ_K g = 2 g`
  is required **only on an open one-sided region `W` containing `ι '' (𝓡∂ 3).interior S`** (no
  homothety or vacuum field equation is imposed on or outside the null cone `ι(∂S)`);
* `-K` is future-directed causal on `S` with respect to `N` (`g(K, K) ≤ 0` and `0 < g(K, N)` on
  `S`; strict interior timelikeness `g(K, K) < 0` and straightness `ω = 0` are **not** assumed);
* along the boundary `∂S`, `K` is null (`g(K, K) = 0`) and orthogonal to `T(∂S)` (`g(K, dι(v)) = 0`
  for every `IsTangentialVector x v`), matching any cross-section of an untwisted Fefferman–Graham
  null cone `{v = 0}`. -/
structure IsCausalUntwistedHomotheticFillIn
    (g : LorentzianMetric 𝓘(ℝ, E) M)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M)
    (U W : Set M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (2 + 1)) S]
    [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    (ι : S → M)
    (N : (x : S) → TangentSpace 𝓘(ℝ, E) (ι x)) : Prop where
  open_smooth_nbhd : IsOpen U
  range_subset : Set.range ι ⊆ U
  smooth_field : CMDiff[U] ∞ (T% K)
  open_interior_region : IsOpen W
  interior_image_subset : ι '' (𝓡∂ (2 + 1)).interior S ⊆ W
  homothetic_on_interior : IsIntrinsicHomotheticOn g.toPseudoRiemannianMetric K W
  smooth_immersion : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, E) ∞ ι
  spacelike : ∀ (x : S) (v : TangentSpace (𝓡∂ (2 + 1)) x),
    v ≠ 0 → 0 < g.sliceFlat (𝓡∂ (2 + 1)) ι x v v
  smooth_normal : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, E).tangent ∞
    (fun x => TotalSpace.mk' E (ι x) (N x))
  unit_timelike_normal : ∀ x : S, g.form (ι x) (N x) (N x) = -1
  normal_orth : ∀ (x : S) (v : TangentSpace (𝓡∂ (2 + 1)) x),
    g.form (ι x) (N x) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, E) ι x v) = 0
  causal_on_fillin : ∀ x : S, g.form (ι x) (K (ι x)) (K (ι x)) ≤ 0
  past_directed_on_fillin : ∀ x : S, 0 < g.form (ι x) (K (ι x)) (N x)
  boundary_null : ∀ x : S, (𝓡∂ (2 + 1)).IsBoundaryPoint x →
    g.form (ι x) (K (ι x)) (K (ι x)) = 0
  boundary_untwisted : ∀ (x : S) (v : TangentSpace (𝓡∂ (2 + 1)) x),
    IsTangentialVector x v →
    g.form (ι x) (K (ι x)) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, E) ι x v) = 0

/-- Genuine first-order (`C¹`) metric matching of an exterior Lorentzian metric `g_ext` and its
metric-compatible torsion-free Levi-Civita connection `D_ext` to `g` along a smooth round 2-sphere
cross-section `σ : S² → S` of `∂S` of radius `r₀ > 0`, equipped with a smooth transverse null
normal field `L` satisfying `g_ext(L, L) = 0`, `L ⊥ T((ι ∘ σ)(S²))`, and constant nonzero pairing
`g_ext(K, L) = c₀ ≠ 0` along `(ι ∘ σ)(S²)` (compare Y. Shlapentokh-Rothman, *C. R. Mécanique*
**353** (2025), §4.2.2(1), p. 400). Equality of `D_ext L` and `D L` at `(ι ∘ σ)(θ)` is not assumed,
but derived from `metric_c0_match` and `metric_c1_match` via Koszul's formula. -/
structure IsC1MatchedRoundSphereNullSection
    (g : LorentzianMetric 𝓘(ℝ, E) M)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (2 + 1)) S]
    [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    (ι : S → M)
    (g_ext : LorentzianMetric 𝓘(ℝ, E) M)
    (D_ext : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (σ : RoundSphere2 → S)
    (V_ext : Set M)
    (L : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M)
    (r₀ c₀ : ℝ) : Prop where
  radius_pos : 0 < r₀
  pairing_ne_zero : c₀ ≠ 0
  ext_compatible : g_ext.toPseudoRiemannianMetric.Compatible D_ext
  ext_torsion_free : D_ext.torsion = 0
  smooth_section : ContMDiff 𝓘(ℝ, Euc2) (𝓡∂ (2 + 1)) ∞ σ
  maps_to_boundary : ∀ θ : RoundSphere2, (𝓡∂ (2 + 1)).IsBoundaryPoint (σ θ)
  round_induced_metric : ∀ (θ : RoundSphere2) (u w : TangentSpace 𝓘(ℝ, Euc2) θ),
    g_ext.sliceFlat 𝓘(ℝ, Euc2) (ι ∘ σ) θ u w = r₀ ^ 2 * roundSphereMetric θ u w
  metric_c0_match : ∀ θ : RoundSphere2, g_ext.form (ι (σ θ)) = g.form (ι (σ θ))
  metric_c1_match : ∀ (θ : RoundSphere2)
    (Y Z : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M),
    MDiffAt (T% Y) (ι (σ θ)) → MDiffAt (T% Z) (ι (σ θ)) →
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g_ext.toPseudoRiemannianMetric.pairField Y Z) (ι (σ θ)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (g.toPseudoRiemannianMetric.pairField Y Z) (ι (σ θ))
  open_transverse_nbhd : IsOpen V_ext
  section_subset_nbhd : Set.range (ι ∘ σ) ⊆ V_ext
  smooth_transverse : CMDiff[V_ext] ∞ (T% L)
  transverse_null : ∀ θ : RoundSphere2,
    g_ext.form (ι (σ θ)) (L (ι (σ θ))) (L (ι (σ θ))) = 0
  transverse_orth : ∀ (θ : RoundSphere2) (u : TangentSpace 𝓘(ℝ, Euc2) θ),
    g_ext.form (ι (σ θ)) (L (ι (σ θ))) (mfderiv 𝓘(ℝ, Euc2) 𝓘(ℝ, E) (ι ∘ σ) θ u) = 0
  transverse_pairing : ∀ θ : RoundSphere2,
    g_ext.form (ι (σ θ)) (K (ι (σ θ))) (L (ι (σ θ))) = c₀

end FillInAndMatching

namespace Claim

/-- **One-Sided Slice Straightness, Curvature Vanishing, and `C¹`-Matched Round-Section Shear
Rigidity for Causal Untwisted 4D Einstein Vacuum Self-Similar Fill-Ins**:
For every smooth 4-dimensional Lorentzian manifold `(M, g)` (`Module.finrank ℝ E = 4`, signature
`(-, +, +, +)`), every smooth metric-compatible torsion-free connection `D`, every vector field `K`,
every pair of open sets `U, W ⊆ M` such that `Ric(g) = 0` holds on the one-sided interior region `W`
(with no field or symmetry equation assumed on or beyond the null cone `ι(∂S)`), and every compact
Hausdorff smooth spacelike 3-manifold with boundary `(S, 𝓡∂ 3)` immersed via `(ι, N)` as a
one-sided causal untwisted homothetic fill-in (`IsCausalUntwistedHomotheticFillIn g K U W ι N`):
1. `K` is strictly timelike everywhere in the interior `(𝓡∂ 3).interior S`;
2. `K` is straight (`ω = 0` and `D K = id`) everywhere along `ι(S)` (up to and including `ι(∂S)`),
   replacing Fefferman–Graham's bulk straightness hypothesis with slice causality `g(K, K) ≤ 0`;
3. the spacetime Riemann curvature tensor vanishes (`curvatureTensor D hs ht = 0`) everywhere along
   `ι(S)` (up to and including `ι(∂S)`); and
4. for any exterior Lorentzian metric `g_ext` and its Levi-Civita connection `D_ext` whose metric
   0-jet and 1-jet match `g` (`C¹` metric matching) along a smooth round-`S²` cross-section
   `σ : S² → S` of `∂S` of radius `r₀ > 0` with transverse null normal `L` (`g_ext(K, L) = c₀ ≠ 0`),
   the exterior transverse null second fundamental form along `(ι ∘ σ)(S²)` is pure trace
   (`(c₀ / (2 r₀²)) (ι ∘ σ)* g_ext`), forcing its trace-free outgoing null shear `χ̂_L` to vanish
   identically on that matched round cross-section. -/
def untwistedFillInRigidity.{uE, uM, uS} : Prop :=
  ∀ {E : Type uE} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (_hdim : Module.finrank ℝ E = 4)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, E) M)
    (D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
    (_hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (hs : ∀ V : Set M, IsOpen V → ContMDiffCovariantDerivativeOn E ∞ D.toFun V)
    (K : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M) (U W : Set M)
    (_hvac : ∀ p ∈ W, ricciTensor D hs ht p = 0)
    {S : Type uS} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) S] [IsManifold (𝓡∂ (2 + 1)) ∞ S]
    (ι : S → M) (N : (x : S) → TangentSpace 𝓘(ℝ, E) (ι x))
    (_hF : IsCausalUntwistedHomotheticFillIn g K U W ι N),
    (∀ x ∈ (𝓡∂ (2 + 1)).interior S, g.form (ι x) (K (ι x)) (K (ι x)) < 0) ∧
    (∀ x : S, homotheticBivector g.toPseudoRiemannianMetric D K (ι x) = 0) ∧
    (∀ x : S, D K (ι x) = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (ι x))) ∧
    (∀ x : S, curvatureTensor D hs ht (ι x) = 0) ∧
    (∀ (g_ext : LorentzianMetric 𝓘(ℝ, E) M)
       (D_ext : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type _))
       (σ : RoundSphere2 → S) (V_ext : Set M)
       (L : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M) (r₀ c₀ : ℝ),
       IsC1MatchedRoundSphereNullSection g K ι g_ext D_ext σ V_ext L r₀ c₀ →
       ∀ (θ : RoundSphere2) (u w : TangentSpace 𝓘(ℝ, Euc2) θ),
         g_ext.form (ι (σ θ))
           (D_ext L (ι (σ θ)) (mfderiv 𝓘(ℝ, Euc2) 𝓘(ℝ, E) (ι ∘ σ) θ u))
           (mfderiv 𝓘(ℝ, Euc2) 𝓘(ℝ, E) (ι ∘ σ) θ w) =
           (c₀ / (2 * r₀ ^ 2)) * g_ext.sliceFlat 𝓘(ℝ, Euc2) (ι ∘ σ) θ u w)

end Claim

end TruthMines.Results.UntwistedSelfSimilarFillIn
end
