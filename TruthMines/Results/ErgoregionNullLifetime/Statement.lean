module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.Prolongation
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Rescaling
public import Mathlib.Data.Fin.VecNotation

/-!
# An affine lifetime bound in a stationary ergoregion

Compare Alexakis, arXiv:2612.32747, Lemma 3.14 and Remark 4.1. A spatially
compact stationary sheet can be studied after taking a discrete time quotient.
The estimate below is intrinsic on the quotient, with no causality requirement.
The field T itself fixes the affine scale via its covariant acceleration.

Here the actual maximal affine flow is tested at one specified parameter.
No global geodesic hypothesis is imposed. The normal N merely chooses a
representative of the null line. The endpoint is independent of N.
The frame encodes dimension four and tangency of T simultaneously.

The constant can be attained in planar Kottler. In ingoing coordinates
with periodic v, x and y, take g = 2 dv dr - F dv² + r² (dx² + dy²)
and F = Λ (h³/r - r²)/3, h > 0. At r = h take T = ∂x. Then m = h²,
∇_T T = -h ∂v and the geodesic has v' = -h / (1 + Λ h² s / 2).
This example is motivation only. The proof uses no model computation.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian CurvatureOperator GeodesicExponential GeodesicFlow
namespace TruthMines.Results.ErgoregionNullLifetime

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "TM" => TangentBundle I₀ M
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

/-- The initial phase with velocity ∇_T T. -/
def launch (D : Conn) (T : Field) (p : M) : TM :=
  TotalSpace.mk' E p (D T p (T p))

/-- A null frame adapted to the generator k and the spacelike symmetry t.
The screen basis is (t,e), with e unit. Only a pointwise basis is required. -/
def Adapted (g : PseudoRiemannianMetric I₀ M) (p : M)
    (k t : TangentSpace I₀ p) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)) : Prop :=
  b 0 = k ∧ b 2 = t ∧ 0 < g.form p t t ∧
    (fun i j => g.form p (b i) (b j)) =
      ![![0,1,0,0], ![1,0,0,0], ![0,0,g.form p t t,0], ![0,0,0,1]]

/-- Local totally geodesic null sheet data. The tangent hyperplane is
N-perp. Its null normal line is parallel in every tangent direction.
Tangent geodesics stay in the sheet locally and generators stay normal.
All intervals here are germs, with no uniform size or completeness built in.
The formulation also allows a union of leaves with these properties. -/
def NullSheet (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (T N : Field) (S : Set M) : Prop :=
  ∀ p ∈ S,
    CMDiffAt ∞ (T% N) p ∧
    (∃ b, Adapted g p (N p) (T p) b) ∧
    (∀ v : TangentSpace I₀ p, g.form p (N p) v = 0 →
      (∃ r : ℝ, D N p v = r • N p) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), maximalGeodesic D hs (TotalSpace.mk' E p v) s ∈ S) ∧
    ∀ r : ℝ, let u := TotalSpace.mk' E p (r • N p)
             ∀ᶠ s in 𝓝 (0 : ℝ), ∃ a : ℝ,
               ((maximalGeodesicFlow D hs).flow s u).2 = a • N (maximalGeodesic D hs u s)

/-- The compact set on which the stationary norm attains its positive minimum. -/
def minima (g : PseudoRiemannianMetric I₀ M) (T : Field) (S : Set M) (m : ℝ) :=
  {x ∈ S | g.form x (T x) (T x) = m}

/-- At some minimum the nonzero null acceleration launches a geodesic
whose negative affine domain omits -2/(Λm). In particular not all generators
can be complete. Compactness is needed only for the minimum set. -/
def Claim.lifetime : Prop :=
  ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (G : LorentzianMetric 𝓘(ℝ,E) M)
    (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type))
    (hs : ∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W)
    (ht : D.torsion = 0)
    (T N : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M)
    (S : Set M) (Λ m : ℝ),
    G.toPseudoRiemannianMetric.Compatible D →
    0 < Λ → (∀ x, ricciTensor D hs ht x = Λ • G.form x) →
    CMDiff ∞ (T% T) → G.toPseudoRiemannianMetric.IsIntrinsicKillingOn T univ →
    NullSheet G.toPseudoRiemannianMetric D hs T N S →
    0 < m → (∀ p ∈ S, m ≤ G.form p (T p) (T p)) →
    (minima G.toPseudoRiemannianMetric T S m).Nonempty →
    IsCompact (minima G.toPseudoRiemannianMetric T S m) →
    ∃ p ∈ minima G.toPseudoRiemannianMetric T S m,
      (∃ r : ℝ, r ≠ 0 ∧ D T p (T p) = r • N p) ∧
      -(2 / (Λ * m)) ∉ geodesicTimeDomain D hs (launch D T p)

end TruthMines.Results.ErgoregionNullLifetime
