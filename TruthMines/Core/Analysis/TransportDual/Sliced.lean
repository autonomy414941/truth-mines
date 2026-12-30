/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.TransportDual
public import TruthMines.Core.MeasureTheory.OrthogonalHaar
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Shared Euclidean sliced transport

Haar rotations, orthogonal projection onto the unit disk, natural
power-cost charges and their full and sliced Kantorovich dual costs.
The result-specific endpoint is not part of this shared interface.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.Core.Analysis.SlicedTransport

open TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.Core.Analysis.TransportDual
open scoped InnerProductSpace

variable {d : ℕ}

/-- Cartesian Euclidean space in finite dimension. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The closed Euclidean unit ball in dimension d. -/
abbrev Disk (d : ℕ) := ↥(closedBall (0 : Space d) 1)

/-- Apply the inverse orthogonal matrix in Euclidean coordinates. -/
abbrev turn (g : Orth d) := orthToLinearIsometryEquiv g⁻¹
/-- Apply the orthogonal matrix in Euclidean coordinates. -/
abbrev back (g : Orth d) := orthToLinearIsometryEquiv g

/-- Rotate to fixed coordinates and discard the components in the fiber space. -/
def project (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :=
  Vᗮ.starProjection (back g x)

/-- Haar average over rotations of the radius-sqrt-s reference vector. -/
def orbit [NeZero d] (f : Space d → ℝ) (s : ℝ) :=
  ∫ g, f (√s • turn g (e0 d)) ∂orthHaar d

lemma project_bound (V : Submodule ℝ (Space d)) (g : Orth d) (x : Space d) :
    ‖project V g x‖ ≤ ‖x‖ :=
  (Submodule.norm_starProjection_apply_le Vᗮ (back g x)).trans_eq ((back g).norm_map _)

/-- The rotated orthogonal projection restricts to a map of the unit ball. -/
def proj (V : Submodule ℝ (Space d)) (g : Orth d) (x : Disk d) : Disk d :=
  ⟨project V g x.val, mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (project_bound V g x.val).trans (by
      simpa only [mem_closedBall, dist_zero_right] using x.property))⟩

/-- The natural power charge on distances in the interval [0,2]. -/
def power (p : ℕ) : Charge where
  fee r := r^p
  continuous := by fun_prop
  nonneg _ h := pow_nonneg h _
  bound := 2^p
  le _ h h' := pow_le_pow_left₀ h h' _

section Measures

variable (μ ν : Measure (Disk d))

/-- Full continuous dual transport cost for distance to power p, with no root taken.
For probability measures, the usual identification with the infimum over couplings
uses compact-space Kantorovich duality externally. -/
def full (p : ℕ) := cost μ ν id (power p)

/-- Continuous distance-cost dual value for two images on a fixed rotated projection.
For probability measures this represents W₁ by compact-space Kantorovich duality. -/
def projected (V : Submodule ℝ (Space d)) (g : Orth d) := cost μ ν (proj V g) (power 1)

/-- The average uses Haar probability, with no rescaling of the projections. -/
def sliced (V : Submodule ℝ (Space d)) := ∫ g, projected μ ν V g ∂orthHaar d

end Measures

end TruthMines.Core.Analysis.SlicedTransport
