-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Adapt imports and proofs to Lean and Mathlib v4.35.0.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Convexity
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Copy.Cost
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Entropy
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.FlatLaw
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Triangle
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.StrictComparison

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open TruthMines.Core.NumberTheory.Transcendence.TensorRate

attribute [local instance] PriceHull.of_prerequisites LabelCopyBound.of_prerequisites

theorem spectralPrice : SpectralPrice where
  canon := PriceCorrespondence.of_prerequisites
  world := PriceHull.of_prerequisites
  placements := Placements.of_prerequisites
  flat := FlatLaw.of_prerequisites JointConvexity.of_prerequisites
    TriangleWidthLaw.of_prerequisites
  copy := entropyCopyLaw
  joint := JointConvexity.of_prerequisites
  triangle := TriangleWidthLaw.of_prerequisites
  cloning := LabelCopyBound.of_prerequisites
  widthScale := WidthScale.of_prerequisites
  spectral := spectralComparison

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
