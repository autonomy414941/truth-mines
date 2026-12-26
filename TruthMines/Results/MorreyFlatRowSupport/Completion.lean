module

public import TruthMines.Results.MorreyFlatRowSupport.Statement
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Exact planar finite laminate completion

The coefficients below are unnormalised masses. Every split is a genuine
rank-at-most-one split of real 2×2 matrices inside the given domain. This is
not weak convergence or a Jensen-only encoding of laminates.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

abbrev AtomicMass := Mat₂ →₀ ℝ

/-- Total mass of a finite signed atomic measure. -/
def AtomicMass.mass (μ : AtomicMass) : ℝ := μ.sum fun _ w => w

/-- First (matrix-valued) unnormalised moment. -/
def AtomicMass.moment (μ : AtomicMass) : Mat₂ := μ.sum fun A w => w • A

/-- Unnormalised determinant moment. -/
def AtomicMass.detMoment (μ : AtomicMass) : ℝ := μ.sum fun A w => w * A.det

/-- A finite binary rank-one splitting tree, recording its leaf measure,
root mass and root matrix. A branch with equal end matrices is allowed. -/
inductive FiniteLaminate (S : Set Mat₂) : ℝ → Mat₂ → AtomicMass → Prop where
  | leaf (A : Mat₂) (hA : A ∈ S) (w : ℝ) (hw : 0 < w) :
      FiniteLaminate S w A (Finsupp.single A w)
  | join {A B C : Mat₂} {u v : ℝ} {μ ν : AtomicMass}
      (left : FiniteLaminate S u A μ) (right : FiniteLaminate S v B ν)
      (singular : (A - B).det = 0) (hC : C ∈ S)
      (barycentre : (u + v) • C = u • A + v • B) :
      FiniteLaminate S (u + v) C (μ + ν)

namespace Claim

/-- A finite nonnegative measure centred at `A₀` commutes with the determinant
iff it admits exact finite laminate completion by changing only the masses
on its mean-first-row plane. The rooted tree contains the unaltered original
measure, the correction has the same barycentre, and its support has linear
size in the original support. -/
def finiteLaminateCompletion : Prop :=
  ∀ (P K : Set Row) (A₀ : Mat₂) (μ : AtomicMass),
    IsOpen P → Convex ℝ P → IsOpen K → Convex ℝ K → A₀ ∈ rowCylinder P K →
    (∀ A, 0 ≤ μ A) → 0 < μ.mass → (∀ A ∈ μ.support, A ∈ rowCylinder P K) →
    μ.moment = μ.mass • A₀ →
    (μ.detMoment = μ.mass * A₀.det ↔
      ∃ ν : AtomicMass, (∀ A, 0 ≤ ν A) ∧
        (∀ A ∈ ν.support, A ∈ rowCylinder P K ∧ A 0 = A₀ 0) ∧
        ν.moment = ν.mass • A₀ ∧ ν.support.card ≤ 2 * μ.support.card - 1 ∧
        FiniteLaminate (rowCylinder P K) (μ.mass + ν.mass) A₀ (μ + ν))

end Claim
end TruthMines.Results.MorreyFlatRowSupport
end
