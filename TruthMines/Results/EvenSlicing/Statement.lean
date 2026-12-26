module

public import TruthMines.Core.Analysis.TransportDual
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Statement: A dimension-free sliced transport endpoint in even codimension

Specification for `endpoint` and the shared Euclidean rotation, disk, and
sliced transport definitions.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.OrthogonalHaar TruthMines.Core.TransportDual
open scoped InnerProductSpace

variable {d : ℕ}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Disk (d : ℕ) := ↥(closedBall (0 : Space d) 1)

abbrev turn (g : Orth d) := orthToLinearIsometryEquiv g⁻¹
abbrev back (g : Orth d) := orthToLinearIsometryEquiv g

/-- Rotate to fixed coordinates and discard the components in the fiber space. -/
def project (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :=
  Vᗮ.starProjection (back g x)

def orbit [NeZero d] (f : Space d → ℝ) (s : ℝ) :=
  ∫ g, f (√s • turn g (e0 d)) ∂orthHaar d

def proj (V : Submodule ℝ (Space d)) (g : Orth d) (x : Disk d) : Disk d :=
  ⟨project V g x.val, mem_closedBall.mpr (by
    rw [dist_zero_right]
    have h1 : ‖Vᗮ.starProjection (back g x.val)‖ ≤ ‖back g x.val‖ := by
      simpa only [one_mul] using
        (Vᗮ.starProjection.le_of_opNorm_le Vᗮ.starProjection_norm_le (back g x.val))
    have h2 : ‖(x : Space d)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property
    exact (h1.trans_eq ((back g).norm_map _)).trans h2)⟩

def power (p : ℕ) : Charge where
  fee r := r^p
  continuous := by fun_prop
  nonneg _ h := pow_nonneg h _
  bound := 2^p
  le _ h h' := pow_le_pow_left₀ h h' _

section Measures

variable (μ ν : Measure (Disk d))

/-- Full transport cost, in the continuous Kantorovich dual formulation. -/
def full (p : ℕ) := cost μ ν id (power p)

/-- W₁ between the two images on a fixed rotated projection. -/
def projected (V : Submodule ℝ (Space d)) (g : Orth d) := cost μ ν (proj V g) (power 1)

/-- The average uses Haar probability, with no rescaling of the projections. -/
def sliced (V : Submodule ℝ (Space d)) := ∫ g, projected μ ν V g ∂orthHaar d

end Measures

end TruthMines.EvenSlicing

namespace TruthMines.Results.EvenSlicing

open MeasureTheory TruthMines.EvenSlicing

def Claim.endpoint : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d m : ℕ), 0 < m → m < d → Even m →
    ∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = m →
    ∀ (μ ν : Measure (Disk d)), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      full μ ν (m+1) ≤ C^(m+1) * sliced μ ν V

end TruthMines.Results.EvenSlicing
