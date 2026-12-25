module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# The standard coupling of Bernoulli random sets

Give the points of the index type independent labels which are uniformly distributed on `[0, 1]`. The
set `levelSet u U p` of all `i ∈ u` with label `U i < p` has the law `setBer(u, p)`
(`measure_levelSet_mem`). This realizes the Bernoulli random sets for all parameters on one
probability space, and they increase with `p`.

* `measureReal_mono_of_isUpperSet`: the probability of a measurable increasing event is monotone in
  `p`. For events which depend on finitely many coordinates this is `measureReal_mono_parameter`.

Reference: G. Grimmett, *Percolation*, 2nd ed., Section 1.3 and Theorem 2.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {ι : Type*} {u : Set ι} {A : Set (Set ι)}

variable (ι) in
/-- The law of independent uniform labels. -/
noncomputable def uniformLabels : Measure (ι → I) := infinitePi fun _ ↦ volume

instance : IsProbabilityMeasure (uniformLabels ι) := by
  unfold uniformLabels
  infer_instance

/-- The points of `u` with a label less than `p`. -/
def levelSet (u : Set ι) (U : ι → I) (p : I) : Set ι := {i | i ∈ u ∧ U i < p}

theorem levelSet_mono (u : Set ι) (U : ι → I) : Monotone (levelSet u U) :=
  fun _ _ hpq _ hi ↦ ⟨hi.1, hi.2.trans_le hpq⟩

private theorem map_lt_eq_bernoulli (P : Prop) (p : I) :
    (volume : Measure I).map (fun t ↦ (P ∧ t < p : Prop)) = Ber(P, False, p) := by
  classical
  have hm : Measurable fun t : I ↦ (P ∧ t < p : Prop) :=
    measurable_const.and (measurableSet_setOfPred.1 measurableSet_Iio)
  have hc (q : I) : ((toNNReal q : NNReal) : ENNReal) = ENNReal.ofReal q := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg q.2.1]
    rfl
  have hp1 : ENNReal.ofReal p + ENNReal.ofReal (σ p) = 1 := by
    rw [← ENNReal.ofReal_add p.2.1 (σ p).2.1, coe_symm_eq, add_sub_cancel, ENNReal.ofReal_one]
  have hσ : volume (Set.Ici p) = ENNReal.ofReal (σ p) := by
    rw [← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, volume_Iio, ← hp1,
      ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  ext s hs
  have hB : Ber(P, False, p) s = ENNReal.ofReal p * s.indicator 1 P +
      ENNReal.ofReal (σ p) * s.indicator 1 False := by
    rw [bernoulliMeasure_def, coe_add, Pi.add_apply, ← hc, ← hc, ← dirac_apply' _ hs,
      ← dirac_apply' _ hs]
    rfl
  rw [map_apply hm hs, hB]
  rcases Classical.propComplete P with rfl | rfl
  · by_cases h₁ : True ∈ s <;> by_cases h₀ : False ∈ s <;>
      simp only [Set.indicator_of_mem, Set.indicator_of_notMem, h₁, h₀, not_false_eq_true,
        Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    · rw [hp1, ← measure_univ (μ := (volume : Measure I))]
      congr 1
      ext t
      by_cases ht : t < p <;> simp [ht, h₁, h₀]
    · rw [← volume_Iio]
      congr 1
      ext t
      by_cases ht : t < p <;> simp [ht, h₁, h₀]
    · rw [← hσ]
      congr 1
      ext t
      by_cases ht : t < p
      · simp [ht, h₁]
      · simp [ht, h₀, not_lt.1 ht]
    · rw [← measure_empty (μ := (volume : Measure I))]
      congr 1
      ext t
      by_cases ht : t < p <;> simp [ht, h₁, h₀]
  · rw [← add_mul, hp1, one_mul]
    by_cases h₀ : False ∈ s <;> simp [h₀]

theorem measurable_levelSet (u : Set ι) (p : I) : Measurable fun U : ι → I ↦ levelSet u U p :=
  measurable_set_iff.2 fun i ↦ measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt (measurable_pi_apply i) measurable_const))

/-- **The standard coupling.** The set of points with a label less than `p` is a Bernoulli random
set with parameter `p`. -/
theorem map_levelSet (u : Set ι) (p : I) :
    (uniformLabels ι).map (fun U ↦ levelSet u U p) = setBer(u, p) := by
  have hf (i : ι) : Measurable fun t : I ↦ (i ∈ u ∧ t < p : Prop) :=
    measurable_const.and (measurableSet_setOfPred.1 measurableSet_Iio)
  have h := infinitePi_map_pi (μ := fun _ : ι ↦ (volume : Measure I)) hf
  simp only [map_lt_eq_bernoulli] at h
  have hm : Measurable fun (U : ι → I) i ↦ (i ∈ u ∧ U i < p : Prop) :=
    measurable_pi_iff.2 fun i ↦ (hf i).comp (measurable_pi_apply i)
  rw [setBernoulli_eq_map, ← h]
  exact (map_map MeasurableEquiv.setOfPred.measurable hm).symm

theorem measure_levelSet_mem (hA : MeasurableSet A) (p : I) :
    uniformLabels ι {U | levelSet u U p ∈ A} = setBer(u, p) A := by
  rw [← map_levelSet u p, map_apply (measurable_levelSet u p) hA]
  rfl

/-- The probability of a measurable increasing event is monotone in the parameter. -/
theorem measureReal_mono_of_isUpperSet (hA : MeasurableSet A) (hA' : IsUpperSet A) :
    Monotone fun p : I ↦ setBer(u, p).real A := fun p q hpq ↦ by
  simp only [measureReal_def, ← measure_levelSet_mem hA]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun U hU ↦ hA' (levelSet_mono u U hpq) hU)

end TruthMines.Core.Probability.StatMech
