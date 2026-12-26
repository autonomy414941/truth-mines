module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.GlobalRigidity
public import Mathlib.Data.Fin.VecNotation

/-!
# Infinity-free matching at a rotating bifurcation pole

Compare Alexakis, arXiv:2612.32747, Observation 1 and Lemma 3.15, and Fang,
arXiv:2509.05789, Conjecture 1.3. The comparison is local at the stationary
zero and global on the overlap. It makes no claim that a rotation extends.

## Geometric interpretation

At either rotating bifurcation pole the stationary field vanishes.
Its derivative preserves the normal Lorentz plane and the tangent
two-plane of the bifurcation sphere. The two nonzero rates refer to
the boost on the first plane and the rotation on the second.
The stationary field can be spacelike in parts of the overlap.

The theorem compares fields only on that overlap. It requires no
regularity of the candidates at a pole and no global group action.
In a chronological spacetime circle generators are non-timelike.
If a candidate has an axis point where the stationary field is
timelike, the formula in `Transfer` therefore compares it with
any other commuting circle generator.

The scalar depends on the sampled frames. The same nonzero
conversion factor works simultaneously for every commuting field,
even when the two samples approach different horizon components.
This is a statement about the space of local symmetries. It does
not require a choice of normalization at infinity.
-/
@[expose] public noncomputable section

open Set Bundle FiberBundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian KillingTransport
namespace TruthMines.Results.RotatingPoleMatching
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- The linearized stationary action at a rotating pole in a smooth chart.
The frame need only be orthonormal at the pole. -/
def RotatingZero (g : PseudoRiemannianMetric I₀ M) (D : Conn) (T : Field) (p : M)
    (c : OpenPartialHomeomorph M E) (b : Module.Basis (Fin 4) ℝ E) : Prop :=
  T p = 0 ∧ ∃ k w : ℝ, c ∈ IsManifold.maximalAtlas I₀ ∞ M ∧ p ∈ c.source ∧ k ≠ 0 ∧ w ≠ 0 ∧
    (fun i j => g.form p (frame c b i p) (frame c b j p)) =
      ![![(-1:ℝ),0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]] ∧
    (fun i j => firstJetCoeff c b D T i j p) =
      ![![0,k,0,0], ![k,0,0,0], ![0,0,0,-w], ![0,0,w,0]]

/-- The last equality is the vanishing Lie bracket for a torsion-free connection. -/
def CentralizesOn (g : PseudoRiemannianMetric I₀ M) (D : Conn) (T Z : Field) (U : Set M) : Prop :=
  CMDiff[U] ∞ (T% Z) ∧ g.IsIntrinsicKillingOn Z U ∧
    ∀ x ∈ U, D T x (Z x) = D Z x (T x)

/-- Determinant of the boost and rotation entries of DT and DK.
It is unchanged on adding any constant multiple of T to K. -/
def weight (D : Conn) (T : Field) (c : OpenPartialHomeomorph M E)
    (b : Module.Basis (Fin 4) ℝ E) (q : M) (K : Field) : ℝ :=
  firstJetCoeff c b D T 1 0 q * firstJetCoeff c b D K 3 2 q -
    firstJetCoeff c b D T 3 2 q * firstJetCoeff c b D K 1 0 q

/-- One scale factor works for the entire stationary centralizer on the
overlap. For a rotation with a timelike stationary axis point, the ratio
of either pair of readings recovers the matching coefficient. -/
def Transfer (g : PseudoRiemannianMetric I₀ M) (D : Conn) (T : Field)
    (U : Set M) (m n : Field → ℝ) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ Z : Field, CentralizesOn g D T Z U →
    n Z = s * m Z ∧
    (m Z = 0 ↔ ∃ a : ℝ, ∀ x ∈ U, Z x = a • T x) ∧
    ∀ Y : Field, CentralizesOn g D T Y U →
    (∃ x ∈ U, Z x = 0 ∧ g.form x (T x) (T x) < 0 ∧ 0 ≤ g.form x (Y x) (Y x)) →
    (∃ y ∈ U, Z y ≠ 0) → m Z ≠ 0 ∧ EqOn Y ((n Y / n Z) • Z) U

/-- Two independently chosen pole frames, two arbitrary nearby sampling
points and a connected open domain containing the samples. The poles may
be outside that domain. No second symmetry, field equation, causal
character of T between the samples or analyticity is assumed. The points
may also coincide, giving the one-pole matching result. -/
def Claim.matching : Prop :=
  ∀ {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (g : PseudoRiemannianMetric 𝓘(ℝ,E) M)
    (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type))
    (T : PseudoRiemannianMetric.TangentField 𝓘(ℝ,E) M) (p r : M)
    (c d : OpenPartialHomeomorph M E) (b e : Module.Basis (Fin 4) ℝ E),
    (∀ W : Set M, IsOpen W → ContMDiffCovariantDerivativeOn E ∞ D.toFun W) →
    g.Compatible D → D.torsion = 0 →
    CMDiff ∞ (T% T) → g.IsIntrinsicKillingOn T univ →
    RotatingZero g D T p c b → RotatingZero g D T r d e →
    ∃ V ∈ 𝓝 p, ∃ W ∈ 𝓝 r, ∀ U : Set M, IsOpen U → IsPreconnected U →
    ∀ q ∈ U ∩ V, ∀ z ∈ U ∩ W,
      Transfer g D T U (weight D T c b q) (weight D T d e z)

end TruthMines.Results.RotatingPoleMatching
