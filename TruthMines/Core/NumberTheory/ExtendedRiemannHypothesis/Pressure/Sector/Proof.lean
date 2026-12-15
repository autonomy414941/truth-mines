-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law

import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire

/-!
# Proof of the sector calculus
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Graded

private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h

public theorem law : Law := ⟨laws⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Graded
