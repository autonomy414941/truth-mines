module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement.Window
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.List.TFAE

/-! # Finite integrated metric variation on past sets in a vacuum development -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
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

/-- Weighted norm ratio with constant test slots. The derivative is
taken relative to the flat connection of the chosen splitting. -/
def directional (g : Tensor) (q w v : V) :=
  Real.sqrt (-g q 0 0) * |fderiv ℝ (fun y => quad (g y) v) q w| /
    (Real.sqrt (sizeSq (g q) w) * sizeSq (g q) v)

section

variable {X : Type*} [TopologicalSpace X] (P : Presentation X)

/-- Slice supremum of the lapse-weighted observer norm. Only points in the given past set are tested. -/
def density (c : Chart X) (D : Set X) (s : ℝ) : ℝ≥0∞ :=
  ⨆ x : Space, ⨆ _ : c.symm (event (-s) x) ∈ D,
    ⨆ w : V, ⨆ _ : ‖w‖ = 1, ⨆ v : V, ⨆ _ : ‖v‖ = 1,
      ENNReal.ofReal (directional (form P c.symm) (event (-s) x) w v)

/-- Integrated variation in one splitting. Time is minus the variable of integration. -/
def integrated (c : Chart X) (D : Set X) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) 1, density P c D s

/-- The infimum of these dimensionless costs over all global orthogonal
splittings takes no choice of splitting as an argument. -/
def variation (S₀ D : Set X) : ℝ≥0∞ :=
  ⨅ c : Chart X, ⨅ _ : Splitting P S₀ c, integrated P c D

/-- Portion of the past set in the causal future of the marked slice, inclusive. -/
def futurePart (S₀ D : Set X) : Set X :=
  {p ∈ D | p ∈ S₀ ∨ ∃ q ∈ S₀, reaches P q p}

/-- Every future chain in this portion has an endpoint in the development.
This includes tails of all future timelike curves contained in it. -/
def chainsClose (S₀ D : Set X) : Prop :=
  ∀ γ : ℝ → X, (∀ t : ℝ, 0 ≤ t → γ t ∈ futurePart P S₀ D) →
    (∀ a b : ℝ, 0 ≤ a → a < b → reaches P (γ a) (γ b)) →
    ∃ x : X, Tendsto γ atTop (𝓝 x)

end

namespace Claim

/-- For a past set with relatively compact initial trace, finite integrated
variation in any one splitting, finite infimal cost, compact future closure
and the future endpoint property are equivalent. -/
def pastContinuation.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] (P : Presentation X) (S₀ : Set X), maximal P S₀ →
  ∀ c : Chart X, Splitting P S₀ c →
  ∀ D : Set X, past P D → IsCompact (closure (D ∩ S₀)) →
    List.TFAE [integrated P c D < ⊤, variation P S₀ D < ⊤,
      IsCompact (closure (futurePart P S₀ D)), chainsClose P S₀ D]

end Claim

end TruthMines.Results.VacuumPastContinuation
