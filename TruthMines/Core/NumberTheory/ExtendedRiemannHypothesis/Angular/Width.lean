-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic
public import TruthMines.Core.NumberTheory.Transcendence.Tensor.Flat.Defs
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Angular.Gaussian
import TruthMines.Core.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Width formula and normalization
-/

public section

open MeasureTheory TruthMines.Core.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

/-- Spherical formula for the Gaussian width. -/
lemma width_eq_angular {s : Finset Plane} (hs : s.Nonempty) :
    Flat.width s = ∫ x, s.sup' hs (fun v => ⟪v, x⟫) ∂angular := by
  rw [Flat.Cap.width_eq]
  simp only [Flat.Cap.support, dite_eq_left hs]
  refine gaussian_mul_integral_eq_angular
    (Continuous.finset_sup'_apply hs (fun _ _ => continuous_const.inner continuous_id)).measurable
    fun t ht x => ?_
  simp only [real_inner_smul_right]
  exact (Finset.apply_sup'_eq_sup'_comp hs (t * ·) (fun a b => mul_max_of_nonneg _ _ ht.le)
    (f := fun v => ⟪v, x⟫)).symm

lemma integral_posPart_inner_angular (v : Plane) :
    ∫ x, max ⟪v, x⟫ 0 ∂angular = ‖v‖ := by
  classical
  have h := width_eq_angular (s := {v, 0}) (Finset.insert_nonempty _ _)
  rw [Flat.Cap.width_pair] at h
  simpa [Finset.sup'_insert (Finset.singleton_nonempty _)] using h.symm

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
