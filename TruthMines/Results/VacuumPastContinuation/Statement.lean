module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Finite integrated metric variation on past sets in a vacuum development -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

/-- A global orthogonal splitting by spacelike slices. Time increases to zero,
with the marked Cauchy surface at minus one. There is no gauge equation. -/
structure Splitting {X : Type*} [TopologicalSpace X] (P : Presentation X)
    (S₀ : Set X) (c : Chart X) : Prop where
  ok : compatible P c
  whole : c.source = univ
  range : c.target = {q : V | q 0 < 0}
  initial : ∀ p, p ∈ S₀ ↔ c p 0 = -1
  zero : ∀ q ∈ c.target, ∀ i : Fin 3, form P c.symm q 0 i.succ = 0
  spatial_pos : ∀ q ∈ c.target, (spatial (form P c.symm q)).PosDef
  future : ∀ q ∈ c.target, pairing P c.symm q (normal (form P c.symm q)) < 0

/-- Saturation under causal predecessors. In particular every open
chronological past has this property. -/
def past {X : Type*} [TopologicalSpace X] (P : Presentation X) (D : Set X) : Prop :=
  ∀ p q, reaches P p q → q ∈ D → p ∈ D

def quad (h : Mat) (v : V) : ℝ := dotProduct (fun i => v i) (h.mulVec fun i => v i)

/-- Squared length for the positive metric obtained by reversing the sign
in the normal direction, in zero shift coordinates. -/
def sizeSq (h : Mat) (v : V) : ℝ :=
  quad h v - 2 * h 0 0 * (v 0)^2

/-- Operator inequality for the first derivative of the metric relative to
the flat connection of the splitting. All slots use the normal observer.
The lapse multiplies the norm. -/
def variationLe (m : Tensor) (q : V) (A : ℝ) : Prop :=
  ∀ w v : V,
    Real.sqrt (-m q 0 0) * |fderiv ℝ (fun y => quad (m y) v) q w| ≤
      A * Real.sqrt (sizeSq (m q) w) * sizeSq (m q) v

/-- A single integrable slice majorant, tested only in the given past
set at and above the initial surface. The variable of integration is
minus the splitting time. -/
def finiteVariation {X : Type*} [TopologicalSpace X] (P : Presentation X)
    (c : Chart X) (D : Set X) : Prop :=
  ∃ A : ℝ → ℝ, ContinuousOn A (Ioc 0 1) ∧ IntegrableOn A (Ioc 0 1) ∧
    ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ A s ∧
      ∀ x : Space, c.symm (event (-s) x) ∈ D →
        variationLe (form P c.symm) (event (-s) x) (A s)

namespace Claim

/-- A past set of relatively compact initial trace has finite integrated
metric variation in an arbitrary global orthogonal splitting if and
only if its future portion is relatively compact in the development. -/
def pastContinuation.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
  ∀ c : Chart X, Splitting P S₀ c →
  ∀ D : Set X, past P D → IsCompact (closure (D ∩ S₀)) →
    (finiteVariation P c D ↔ IsCompact (closure {p ∈ D | -1 ≤ c p 0}))

end Claim

end TruthMines.Results.VacuumPastContinuation
