module

public import TruthMines.Results.MorreyFlatRowSupport.Statement.TaggedTree
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Real

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

namespace Claim

/-- Exact completion of an atomic determinant measure by a tagged finite splitting tree.
There is precisely one original leaf per original support point. At most twice the original
support size minus one correcting leaves are added, all on the prescribed mean-row plane. -/
def finiteLaminateCompletion : Prop :=
  ∀ (P K : Set Row) (A₀ : Mat₂) (μ : AtomicMass),
    IsOpen P → Convex ℝ P → IsOpen K → Convex ℝ K → A₀ ∈ rowCylinder P K →
    (∀ A, 0 ≤ μ A) → 0 < μ.mass → (∀ A ∈ μ.support, A ∈ rowCylinder P K) →
    μ.moment = μ.mass • A₀ →
    (μ.detMoment = μ.mass * A₀.det ↔
      ∃ ν : AtomicMass, ∃ k : ℕ, k ≤ 2*μ.support.card-1 ∧
        ν.moment = ν.mass • A₀ ∧
        CompletedTree (rowCylinder P K) (A₀ 0) (μ.mass+ν.mass) A₀ μ ν μ.support.card k)


/-- One polyaffine minorant simultaneously touches the entire affine slice;
the row domains may be arbitrary nonempty open convex sets. -/
def flatRowPolyaffineSupport : Prop :=
  ∀ (P K : Set Row) (F : Mat₂ → ℝ) (p₀ : Row) (c : ℝ) (b : Row →ₗ[ℝ] ℝ),
    IsOpen P → Convex ℝ P → p₀ ∈ P → IsOpen K → Convex ℝ K → K.Nonempty →
    RankOneConvexOn (rowCylinder P K) F →
    (∀ q ∈ K, F (rows p₀ q) = c + b q) →
    ∃ (a : Row →ₗ[ℝ] ℝ) (d : ℝ), ∀ p ∈ P, ∀ q ∈ K,
      c + b q + a (p - p₀) + d * (rows (p - p₀) q).det ≤ F (rows p q)

end Claim
end TruthMines.Results.MorreyFlatRowSupport
end
