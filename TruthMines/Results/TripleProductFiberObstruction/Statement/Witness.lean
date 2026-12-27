/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Assembly
public import TruthMines.Results.TripleProductFiberObstruction.Statement.Fourier

/-!
# Nonvacuity with both transformations

Take the ordinary integral Fourier transform in a single frame and
the contracted Hankel operation. Require an actual nonzero geometric
output along a word in the operations, separately from any question
of matching the target Euler ratio. The model uses smooth Whittaker
functions with prescribed unipotent character, without membership
in a specified irreducible representation.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory

def vectorFourier (F : Fiber ≃ₗᵢ[ℂ] Fiber) : BundleMap vectorMass where
  act _ _ := F.toLinearIsometry.toContinuousLinearMap
  equivariant _ _ _ _ := rfl

/-- An input, scalar channel projection, contracted Hankel step and
ordinary Fourier step with nonvanishing restriction. -/
def Active (D : InducingData) (W : Probes D) (T : Test) : Prop :=
  ∃ (F : Fiber ≃ₗᵢ[ℂ] Fiber) (a : Fiber) (v h k w : Table reference vectorMass)
    (d : Data D V) (s : Slice V V),
    IsFourier D F ∧ Input D W T a v ∧ v ≠ 0 ∧ FrameStep D v h ∧
    HankelStep D h k ∧ VectorStepBy D (vectorFourier F) k w ∧
    Delivered d w ∧ (∀ p, zeta d s p ≠ 0)

end TruthMines.Results.TripleProductFiberObstruction.Chart
