/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodScaling
public import TruthMines.Results.TripleProductBasic.AverageIntegral

/-!
# Removing both compact angular integrations
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

attribute [local instance] free_sigma

variable {v} {f : Section v} (x : Base) (z : Angular v) (w : Angles v)

public lemma unit_section (hs : spherical v f) (c : Free v) :
    f x 1 (unitChange v z w c).1 (unitChange v z w c).2 = f x w c.1 c.2 := by
  refine hs x w 1 _ _ _ _ z.val.val (fun i => ((z * w i)⁻¹ : Angular v).val.val) 0 0
    ((Place.mem_subgroup_fin v z.val).mp z.property) (fun i => ?_) ?_
  · refine ⟨(Place.mem_subgroup_fin v _).mp (show ((z * w i)⁻¹ : Angular v).val ∈
      Place.subgroup (Place.fin v) from Subtype.property _),by simp,by simp,?_,?_⟩
    · simp only [fiber,entry,Pi.one_apply,Subgroup.coe_one,Units.val_one,mul_one,
        Subgroup.coe_inv,Subgroup.coe_mul,Units.val_inv_eq_inv_val,Units.val_mul]
      field_simp
    · simp [unitChange,Units.val_inv_eq_inv_val]
  · simp [unitChange]

public lemma unit_phase (ξ : Scale v) (p : ℤ) (c : Free v) :
    oscillator v ξ x p 1 1 (unitChange v z w c).1 (unitChange v z w c).2 =
      oscillator v ξ x p z w c.1 c.2 := by
  simp only [oscillator,joint,unitChange,fiber,entry,Pi.one_apply,Subgroup.coe_one,
    Units.val_one,mul_one]
  congr 1
  rw [mul_assoc (power v p),mul_add z.val.val,mul_sum]
  congr 2
  apply sum_congr rfl
  intro i _
  ring

public lemma free_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (fun c : Free v => f x w c.1 c.2) (freeMeasure v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  have ht := slice_compact x hu
  unfold freeMeasure tensorHaar
  apply (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (ht.isCompact.image continuous_snd)
  intro c h
  change onChart v f x (w,c) = 0
  exact image_eq_zero_of_notMem_tsupport (fun ha => h ⟨(w,c),ha,rfl⟩)

@[expose] public def localWave (ξ : Scale v) (f : Section v) (x : Base) (p : ℤ)
    (z : Angular v) (w : Angles v) (c : Free v) : ℂ :=
  f x w c.1 c.2 * oscillator v ξ x p z w c.1 c.2

variable (ξ : Scale v) (p : ℤ)

public lemma local_integrable (hu : supported v f) (hm : smooth v f) :
    Integrable (localWave ξ f x p z w) (freeMeasure v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  have hp : Continuous (fun c : Free v => oscillator v ξ x p z w c.1 c.2) :=
    (phase_continuous v ξ).comp (continuous_const.mul
      ((joint_continuous v x).comp (continuous_const.prodMk continuous_id)))
  have hf : Continuous (fun c : Free v => f x w c.1 c.2) :=
    hc.comp (continuous_const.prodMk continuous_id)
  apply (free_integrable x w hu hm).norm.mono' (hf.mul hp).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun c => by simp [oscillator,phase_norm]

public lemma orbital_free (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    orbital v ξ f x p = ∫ c, localWave ξ f x p 1 1 c ∂freeMeasure v := by
  have he (z : Angular v) (w : Angles v) :
      (∫ y, ∫ d, f x w y d * oscillator v ξ x p z w y d
        ∂unitAdditiveHaar v ∂tensorHaar v) =
      ∫ c, localWave ξ f x p 1 1 c ∂freeMeasure v := by
    let : SigmaFinite (tensorHaar v) := by unfold tensorHaar; infer_instance
    have hi := local_integrable x z w ξ p hu hm
    unfold freeMeasure at hi
    rw [← (unit_change v z w).integral_comp (unit_embedding v z w)]
    refine (integral_prod _ hi).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
      simp only [localWave,unit_phase,unit_section x z w hs])
  simp only [orbital,he,integral_const,Measure.real,angular_univ,angle_univ,
    ENNReal.toReal_one,one_smul]

public lemma fiber_free (hu : supported v f) (hm : smooth v f) (hs : spherical v f) :
    fiberNorm v f x = ∫ c : Free v, ‖f x 1 c.1 c.2‖ ∂freeMeasure v := by
  let : IsProbabilityMeasure (angularHaar v) := isProbabilityMeasure_iff.mpr (angular_univ v)
  have h := (slice_integrable x hu hm).norm
  have he (w : Angles v) :
      (∫ c : Free v, ‖f x w c.1 c.2‖ ∂freeMeasure v) =
      ∫ c : Free v, ‖f x 1 c.1 c.2‖ ∂freeMeasure v := by
    conv_rhs => rw [← (unit_change v 1 w).integral_comp (unit_embedding v 1 w)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => by
      simp only [unit_section x 1 w hs])
  change Integrable _ ((angularHaar v).prod (freeMeasure v)) at h
  rw [fiberNorm]
  change (∫ a, ‖onChart v f x a‖ ∂(angularHaar v).prod (freeMeasure v)) = _
  rw [integral_prod _ h]
  simp only [onChart,he,integral_const,probReal_univ,one_smul]

end Fourier

end TruthMines.Results.TripleProductBasic
