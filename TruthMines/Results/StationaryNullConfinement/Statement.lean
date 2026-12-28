module

public import TruthMines.Results.ErgoregionNullLifetime.Statement

/-!
# Uniform exclusion of stationary null leaves near the stationary limit

We treat the positive-Λ vacuum case of the null orbit-plane obstruction
in Alexakis, arXiv:2612.32747, Lemma 3.14 and Remark 4.1. The broader
rigidity problem is Fang, arXiv:2509.05789, Conjecture 1.3.

The confinement set is compact
inside the open stationary domain. Only strict spacelikeness on the
original hypersurface is required. Its closure can be singular, and no
regularity or nondegeneracy of the stationary limit is assumed.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.StationaryNullConfinement

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- Invariance of the tangent hyperplanes N⊥ on the given leaf.
This spells out tangency of transported velocities, including spacelike
velocities, under ambient geodesic flow and stationary translations.
No regularity of the chosen scale of N is needed. -/
def TangentPlanes (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (N : Field) (S : Set M) (Φ : ℝ → M ≃ₜ M) : Prop :=
  ∀ p ∈ S, ∀ v : TangentSpace I₀ p, g.form p (N p) v = 0 →
    (∀ t ∈ geodesicTimeDomain D hs (TotalSpace.mk' E p v),
      let z := (maximalGeodesicFlow D hs).flow t (TotalSpace.mk' E p v)
      g.form z.1 (N z.1) z.2 = 0) ∧
    ∀ r, g.form (Φ r p) (N (Φ r p)) (mfderiv I₀ I₀ (Φ r) p v) = 0

/-- A common gap for all the invariant totally geodesic null leaves in
the strict ergoregion confined to a given compact spatial set. Each such
leaf has a minimum on the leaf itself and an incomplete null generator.
The excluded parameter bounds the negative affine reach with velocity
∇_T T. Neither equality with the endpoint nor a time orientation is claimed. -/
def Claim.confinement : Prop :=
  ∀ {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (G : LorentzianMetric 𝓘(ℝ,E) M)
    (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M)
    (τ : M → ℝ) (Φ : ℝ → M ≃ₜ M) (K : Set M) (Λ : ℝ),
    Module.finrank ℝ E = 4 → G.toPseudoRiemannianMetric.Compatible D →
    0 < Λ → (∀ x, ricciTensor D hs ht x = Λ • G.form x) →
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)) →
    G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ →
    Stationary G T τ Φ →
    IsCompact K → ∃ ε : ℝ, 0 < ε ∧
      ∀ (N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M) (S : Set M),
      S.Nonempty → (∀ r, MapsTo (Φ r) S S) → {p ∈ S | τ p = 0} ⊆ K →
      NullLeaf G.toPseudoRiemannianMetric D hs T N S →
      TangentPlanes G.toPseudoRiemannianMetric D hs N S Φ →
      (∀ x ∈ S, 0 < G.form x (T x) (T x)) →
      ∃ p ∈ S, τ p = 0 ∧
        let m := G.form p (T p) (T p)
        ε ≤ m ∧ (∀ x ∈ closure S, m ≤ G.form x (T x) (T x)) ∧
        (∃ r : ℝ, r ≠ 0 ∧ D T p (T p) = r • N p) ∧
        -(2 / (Λ * m)) ∉ geodesicTimeDomain D hs (launch D T p)

end TruthMines.Results.StationaryNullConfinement
