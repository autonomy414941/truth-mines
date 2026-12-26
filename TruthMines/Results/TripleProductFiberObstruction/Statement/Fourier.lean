/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Chart

/-!
# The ordinary rank-four vector-space transform in a local row frame

In the four coordinates of (3.4.6) of arXiv:2503.21648v3 use an
alternating form to identify the vector space with its dual in this
frame. With our additive character the lattice O² × 𝔭² is self-dual.
The global bundle need not be self-dual (see §11.2.1 there).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory
open scoped Classical

abbrev V := (K × K) × (K × K)

def pairing (x y : V) : K :=
  x.1.1 * y.2.1 + x.1.2 * y.2.2 - (x.2.1 * y.1.1 + x.2.2 * y.1.2)

def lattice (b : Kˣ) : Set V :=
  (Metric.closedBall 0 ‖b.val‖ ×ˢ Metric.closedBall 0 ‖b.val‖) ×ˢ
    (Metric.ball 0 ‖b.val‖ ×ˢ Metric.ball 0 ‖b.val‖)

theorem lattice_compact (b : Kˣ) : IsCompact (lattice b) := by
  have hc : IsCompact (Metric.ball (0 : K) ‖b.val‖) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (IsUltrametricDist.isClosed_ball _ _) Metric.ball_subset_closedBall
  exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod (hc.prod hc)

theorem lattice_open (b : Kˣ) : IsOpen (lattice b) := by
  have ho := IsUltrametricDist.isOpen_closedBall (0 : K) (norm_pos_iff.mpr b.ne_zero).ne'
  exact (ho.prod ho).prod (Metric.isOpen_ball.prod Metric.isOpen_ball)

theorem zero_mem_lattice (b : Kˣ) : 0 ∈ lattice b := by
  simp [lattice]

def vectorMass : Measure V :=
  Measure.addHaarMeasure ⟨⟨lattice 1,lattice_compact 1⟩,
    ⟨0,(lattice_open 1).interior_eq.symm ▸ zero_mem_lattice 1⟩⟩

scoped instance : Measure.IsAddHaarMeasure vectorMass := by unfold vectorMass; infer_instance

def integralTransform (D : InducingData) (f : V → ℂ) (y : V) : ℂ :=
  ∫ x, D.ψ (pairing x y) * f x ∂vectorMass

abbrev Fiber := Multiplicity vectorMass

/-- Unitarity and agreement on the entire Bruhat–Schwartz space. -/
def IsFourier (D : InducingData) (F : Fiber ≃ₗᵢ[ℂ] Fiber) : Prop :=
  ∀ (f : V → ℂ), IsLocallyConstant f → HasCompactSupport f →
    ∀ v : Fiber, (∀ᵐ x ∂vectorMass, v x = f x) →
      ∀ᵐ y ∂vectorMass, F v y = integralTransform D f y

end TruthMines.Results.TripleProductFiberObstruction.Chart
