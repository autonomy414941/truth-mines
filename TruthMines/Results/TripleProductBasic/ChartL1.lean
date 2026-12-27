/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ProfilesL1
public import TruthMines.Results.TripleProductBasic.Statement.Convergence
public import TruthMines.Results.TripleProductBasic.LocallyConstant
public import TruthMines.Results.TripleProductBasic.Support
public import TruthMines.Results.TripleProductBasic.Orbital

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

public lemma chart_compact : HasCompactSupport (onChart v (basic v A) x) := by
  have hc : IsCompact (box v x.b) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply HasCompactSupport.intro
    ((isCompact_univ (X := Angles v)).prod (hc.prod
      (isCompact_closedBall (0 : LocalField v) 1)))
  rintro ⟨w,y,d⟩ hn
  by_contra h
  obtain ⟨_,hd,hy⟩ := basic_support v A x w y d h
  apply hn
  refine ⟨Set.mem_univ _,(mem_box v _ y).mpr ?_,?_⟩
  · intro i
    have hi := hy i
    rw [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hi
    exact hi
  · simpa using hd

public lemma chart_integrable :
    Integrable (onChart v (basic v A) x) (volume v) := by
  have hc : Continuous (onChart v (basic v A) x) := (basic_smooth v A x).continuous
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold volume tensorHaar angularHaar angles
  exact hc.integrable_of_hasCompactSupport (chart_compact v A x)

public lemma norm_estimate :
    fiberNorm v (basic v A) x ≤ ∑ a ∈ pool x, a.val.expense v A := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  have hi := (chart_integrable v A x).norm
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
