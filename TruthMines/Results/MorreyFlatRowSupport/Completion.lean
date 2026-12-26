module

public import TruthMines.Results.MorreyFlatRowSupport.Domain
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

end TruthMines.Results.MorreyFlatRowSupport
end
