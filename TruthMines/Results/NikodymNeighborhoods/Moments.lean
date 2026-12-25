module

public import TruthMines.Results.NikodymNeighborhoods.Tubes

/-!
# Counting tube incidences and pairs by Tonelli
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods

namespace Family

variable {z : Plane → ℝ} (F : Family z) (ε δ : ℝ)

def incidence (p : Plane) := (tube F.v ε δ p).indicator (fun _ => (1:ℝ≥0∞))

lemma incidence_joint : Measurable (Function.uncurry (F.incidence ε δ)) := by
  convert (measurable_const (a := (1:ℝ≥0∞))).indicator (tube_joint F.measurable ε δ) using 1
  ext ⟨p,u⟩
  simp [Function.uncurry,incidence,indicator]

lemma incidence_measurable (p : Plane) : Measurable (F.incidence ε δ p) :=
  measurable_const.indicator (tube_measurable ..)

lemma incidence_left (u : Plane) : Measurable (fun p => F.incidence ε δ p u) :=
  (F.incidence_joint ε δ).comp (measurable_id.prodMk measurable_const)

def count (u : Plane) := ∫⁻ p, F.incidence ε δ p u ∂F.μ

lemma count_measurable : Measurable (F.count ε δ) :=
  (F.incidence_joint ε δ).lintegral_prod_left

lemma count_zero {u : Plane} (hu : u ∉ thickening δ (truncated z ε)) :
    F.count ε δ u = 0 := by
  unfold count
  apply nonpos_iff_eq_zero.mp
  rw [← lintegral_zero (μ := F.μ)]
  apply lintegral_mono_ae
  filter_upwards [F.supported] with p hp
  have hh : u ∉ tube F.v ε δ p := fun h =>
    hu (tube_subset (F.sub hp) (F.agrees p hp) h)
  simp [incidence,hh]

def coefficient : ℝ := 2 * (1-ε) * (F.μ univ).toReal

lemma coefficient_pos (he : ε < 1) : 0 < F.coefficient ε :=
  mul_pos (mul_pos (by norm_num) (sub_pos.mpr he))
    (ENNReal.toReal_pos F.mass.ne' (measure_ne_top _ _))

theorem first_moment (he : ε ≤ 1) :
    (∫⁻ u, F.count ε δ u) = ENNReal.ofReal (F.coefficient ε * δ) := by
  unfold count
  rw [← lintegral_lintegral_swap (F.incidence_joint ε δ).aemeasurable]
  simp only [incidence, lintegral_indicator_const (tube_measurable ..),one_mul,
    tube_area _ _ he,lintegral_const]
  rw [coefficient,show 2 * (1-ε) * (F.μ univ).toReal * δ =
      2*δ*(1-ε)*(F.μ univ).toReal by ring,
    ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma pair (p q : Plane) :
    (∫⁻ u, F.incidence ε δ p u * F.incidence ε δ q u) =
      volume (tube F.v ε δ p ∩ tube F.v ε δ q) := by
  have hm := (tube_measurable F.v ε δ p).inter (tube_measurable F.v ε δ q)
  rw [← one_mul (volume _), ← lintegral_indicator_const hm 1]
  apply lintegral_congr
  intro u
  by_cases hp : u ∈ tube F.v ε δ p <;> by_cases hq : u ∈ tube F.v ε δ q <;>
    simp [incidence,hp,hq]

lemma marginal (p : Plane) :
    (∫⁻ u, F.incidence ε δ p u * F.count ε δ u) =
    ∫⁻ q, volume (tube F.v ε δ p ∩ tube F.v ε δ q) ∂F.μ := by
  have hm : Measurable (Function.uncurry
      (fun q u => F.incidence ε δ p u * F.incidence ε δ q u)) :=
    ((F.incidence_measurable ε δ p).comp measurable_snd).mul (F.incidence_joint ε δ)
  simp_rw [← F.pair ε δ p]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro u
  rw [count,lintegral_const_mul _ (F.incidence_left ε δ u)]

theorem second_moment :
    (∫⁻ u, F.count ε δ u * F.count ε δ u) =
    ∫⁻ p, ∫⁻ q, volume (tube F.v ε δ p ∩ tube F.v ε δ q) ∂F.μ ∂F.μ := by
  have hm : Measurable (Function.uncurry
      (fun p u => F.incidence ε δ p u * F.count ε δ u)) :=
    (F.incidence_joint ε δ).mul ((F.count_measurable ε δ).comp measurable_snd)
  simp_rw [← F.marginal ε δ]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro u
  rw [lintegral_mul_const _ (F.incidence_left ε δ u)]
  rfl

end Family

end TruthMines.Results.NikodymNeighborhoods
