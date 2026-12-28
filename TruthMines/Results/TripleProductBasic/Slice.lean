/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ProfilesL1
public import TruthMines.Results.TripleProductBasic.Statement.Quotient
public import TruthMines.Results.TripleProductBasic.LocallyConstant
public import TruthMines.Results.TripleProductBasic.Support
public import TruthMines.Results.TripleProductBasic.Orbital

/-!
# Compact slices and Fubini on the product measure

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

variable {v} (x : Base) {f : Section v}

public lemma slice_compact (hs : supported v f) : HasCompactSupport (onChart v f x) := by
  have hc : IsCompact (box v x.b) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply HasCompactSupport.intro
    ((isCompact_univ (X := Angles v)).prod (hc.prod
      (isCompact_closedBall (0 : LocalField v) 1)))
  rintro ⟨w,y,d⟩ hn
  by_contra h
  obtain ⟨_,hd,hy⟩ := hs x w y d h
  apply hn
  refine ⟨Set.mem_univ _,(mem_box v _ y).mpr ?_,?_⟩
  · intro i
    have hi := hy i
    rw [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at hi
    exact hi
  · simpa using hd

public lemma slice_integrable (hs : supported v f) (hm : smooth v f) :
    Integrable (onChart v f x) (volume v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold volume tensorHaar angularHaar angles
  exact hc.integrable_of_hasCompactSupport (slice_compact x hs)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma split_domain {f : Domain v → E} (hf : Integrable f (volume v)) :
    (∫ a, f a ∂volume v) =
      ∫ w, ∫ y, ∫ d, f (w,y,d) ∂unitAdditiveHaar v ∂tensorHaar v ∂angularHaar v := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  unfold volume at *
  rw [integral_prod _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with w hw
  exact integral_prod _ hw

public lemma shift_integral (f : Angular v → Angles v → Triple v → LocalField v → E)
    (c : Triple v) {g : Variables v → E} (hg : Integrable g (localMeasures v))
    (he : ∀ a, g a = f a.1 a.2.1 (a.2.2.1 + c) a.2.2.2) :
    (∫ a, g a ∂localMeasures v) =
      ∫ z, ∫ w, ∫ y, ∫ d, f z w y d ∂unitAdditiveHaar v ∂tensorHaar v
        ∂angularHaar v ∂angles v := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
  let : SFinite (volume v) := by unfold volume; infer_instance
  let : (tensorHaar v).IsAddRightInvariant := by unfold tensorHaar; infer_instance
  unfold localMeasures at *
  rw [integral_prod _ hg]
  apply integral_congr_ae
  filter_upwards [hg.prod_right_ae] with z hz
  rw [split_domain hz]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by
    simp only [he]
    exact integral_add_right_eq_self (fun y => ∫ d, f z w y d ∂unitAdditiveHaar v) c

end TruthMines.Results.TripleProductBasic
