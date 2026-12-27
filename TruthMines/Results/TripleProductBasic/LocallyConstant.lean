/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.LocalSum

/-!
# Smoothness in the chart

The compact ambiguity may couple the last coordinate to the other
variables, so local constancy is checked jointly.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical

private lemma smooth_cut {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsClopen s)
    {f : X → ℂ} (hf : IsLocallyConstant f) : IsLocallyConstant (s.indicator f) := by
  rw [IsLocallyConstant.iff_exists_open] at *
  intro x
  by_cases ht : x ∈ s
  · obtain ⟨U,hu,hx,he⟩ := hf x
    refine ⟨s ∩ U,hs.2.inter hu,⟨ht,hx⟩,?_⟩
    intro y hy
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem hy.1,he y hy.2]
  · refine ⟨sᶜ,hs.1.isOpen_compl,ht,?_⟩
    intro y hy
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem hy]

private lemma smooth_disk (n : ℤ) : IsLocallyConstant (disk v n) :=
  smooth_cut (IsUltrametricDist.isClopen_closedBall (0 : LocalField v)
    (zpow_pos v.step_pos n).ne') (IsLocallyConstant.const 1)

private lemma smooth_band (n : ℤ) : IsLocallyConstant (band v n) :=
  ((IsLocallyConstant.const _).mul (smooth_disk v n)).sub
    ((IsLocallyConstant.const _).mul (smooth_disk v (n+1)))

public lemma joint_continuous (x : Base) :
    Continuous (fun z : Domain v => joint v x z.1 z.2.1 z.2.2) := by
  apply continuous_snd.snd.add
  apply continuous_finsetSum
  intro i _
  have hw : Continuous (fun z : Domain v => (z.1 i).val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_fst))
  exact (continuous_const.mul hw).mul ((continuous_apply i).comp continuous_snd.fst)

private lemma smooth_shape (r : Raw) :
    IsLocallyConstant (fun z : Domain v => r.shapeFunction v z.1 z.2.1 z.2.2) := by
  by_cases he : r.early
  · simp only [Raw.shapeFunction,ite_eq_left he]
    exact (smooth_band v _).comp_continuous (joint_continuous v r.point)
  · simp only [Raw.shapeFunction,ite_eq_right he]
    exact (smooth_disk v _).comp_continuous continuous_snd.snd

private lemma smooth_box (J : Orders) : IsClopen (box v J) := by
  constructor
  · exact isClosed_set_pi (fun _ _ => Metric.isClosed_closedBall)
  · apply isOpen_set_pi (Set.finite_univ)
    intro i _
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos v.step_pos (J i : ℤ)).ne'

private lemma smooth_profile (A : Weights) (r : Raw) :
    IsLocallyConstant (fun z : Domain v => r.profile v A z.1 z.2.1 z.2.2) := by
  let f : Domain v → Triple v := fun z => z.2.1
  have hf : Continuous f := continuous_snd.fst
  have hs := smooth_cut ((smooth_box v r.J).preimage hf)
    ((IsLocallyConstant.const (r.amplitude v A)).mul (smooth_shape v r))
  convert hs using 1
  funext z
  by_cases hy : z.2.1 ∈ box v r.J <;> simp [Raw.profile,Set.indicator,f,hy]

public lemma basic_smooth (A : Weights) : smooth v (basic v A) := by
  intro x
  unfold basic
  induction pool x using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (smooth_profile v A a.val).add ih

end TruthMines.Results.TripleProductBasic
