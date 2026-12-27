/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Slice

/-!
# Integrability on the product measure

Smoothness and compact support at fixed orders give joint
integrability. Fubini then transfers the uniform L¹ estimates
through the three integrations.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open IsUltrametricDist
open scoped Classical

variable (A : Weights) (x : Base)

public lemma norm_estimate :
    fiberNorm v (basic v A) x ≤ ∑ a ∈ pool x, a.val.expense v A := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have hi := (slice_integrable x (basic_support v A) (basic_smooth v A)).norm
  unfold volume at hi
  rw [fiberNorm,volume,integral_prod _ hi]
  let C := ∑ a ∈ pool x, a.val.expense v A
  have he : (∫ _ : Angles v, C ∂angularHaar v) = C := by simp
  refine le_trans ?_ he.le
  apply integral_mono_of_nonneg _ (integrable_const _)
  · filter_upwards [hi.prod_right_ae] with w hw
    rw [integral_prod _ hw]
    have hj (a : Atom) (_ha : a ∈ pool x) := a.val.row_bound_int v A
    apply (integral_mono_of_nonneg _ (integrable_finsetSum _ hj)
      (Filter.Eventually.of_forall (bound_last_norm v A x w))).trans
    · rw [integral_finsetSum _ hj]
      exact le_of_eq (Finset.sum_congr rfl fun a _ => a.val.row_bound_eq v A)
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _
  · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _

end TruthMines.Results.TripleProductBasic
