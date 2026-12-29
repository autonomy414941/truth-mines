module

public import TruthMines.Results.ErgoregionNullLifetime.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Affine length obstruction to accumulating Killing prehorizons

The parent problem is Fang, arXiv:2509.05789, Conjecture 1.3.
See Chruściel–Galloway, arXiv:1004.0513, Definitions 2.2–2.3,
and the null-hypersurface obstruction for positive Λ in Alexakis,
arXiv:2612.32747, Remark 4.1. This concerns sheets on which the stationary
field is itself null. No regularity of its zero-norm locus is assumed. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
open TruthMines.Results.ErgoregionNullLifetime
namespace TruthMines.Results.KillingHorizonAccumulation

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- A set in the null locus of the Killing field, saturated by all ambient
maximal geodesics initially orthogonal to it. There is no prescribed
hypersurface, closedness, generator completeness or size of a local chart. -/
def Saturated (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (T : Field) (S : Set M) : Prop :=
  ∀ p ∈ S, g.form p (T p) (T p) = 0 ∧
    ∀ v : TangentSpace I₀ p, g.form p (T p) v = 0 →
      ∀ s ∈ geodesicTimeDomain D hs (TotalSpace.mk' E p v),
        maximalGeodesic D hs (TotalSpace.mk' E p v) s ∈ S

/-- Near p the original set is exactly one smooth hypersurface. The
differential is required to be nonzero even if d(g(T,T)) vanishes. -/
def Single (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (S : Set M) (p : M) : Prop :=
  p ∈ S ∧ ∃ f : M → ℝ, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f p ∧
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p ≠ 0 ∧ ∀ᶠ x in 𝓝 p, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f x ∧
      (x ∈ S ↔ f x = 0)

/-- At any failure of embeddedness or closedness all unit spacelike
orthogonal geodesics have bounded total affine length. Such a failure
cannot occur under compact spatial confinement in a stationary splitting. -/
def Claim.accumulation : Prop :=
  ∀ {E M : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (G : LorentzianMetric 𝓘(ℝ,E) M)
    (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0)
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M) (S : Set M) (Λ : ℝ),
    Module.finrank ℝ E = 4 → G.toPseudoRiemannianMetric.Compatible D →
    0 < Λ → (∀ x, ricciTensor D hs ht x = Λ • G.form x) →
    ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (T p)) →
    G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ →
    (∀ x, T x ≠ 0) → Saturated G.toPseudoRiemannianMetric D hs T S →
    ∀ p ∈ closure S, Single E S p ∨
      ((∀ v : TangentSpace 𝓘(ℝ,E) p, G.form p (T p) v = 0 → G.form p v v = 1 →
          let I := geodesicTimeDomain D hs (TotalSpace.mk' E p v)
          ∀ a ∈ I, ∀ b ∈ I, (b - a) * Real.sqrt (3*Λ) < 2 * Real.pi) ∧
       ∀ (τ : M → ℝ) (Φ : ℝ → M ≃ₜ M), Stationary G T τ Φ →
         (∀ r, MapsTo (Φ r) S S) → ∀ K : Set M, IsCompact K → ¬ {q ∈ S | τ q = 0} ⊆ K)

end TruthMines.Results.KillingHorizonAccumulation
