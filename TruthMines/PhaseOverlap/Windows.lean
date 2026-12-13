module

public import TruthMines.PhaseOverlap.Triangle

/-!
# Window estimates for projected measures

Test the two measures on the same closed interval. Tonelli and the
length of the intersection of two intervals turn the product estimate
for their unpaid mass into a bound using the distance between images.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

def excess (α β σ : Measure ℝ) (b t : ℝ) : ℝ≥0∞ :=
  min (α (closedBall t b)) (β (closedBall t b)) - σ (closedBall t b)

def window (α β σ : Measure ℝ) (b t : ℝ) : ℝ≥0∞ :=
  excess α β σ b t / width b

lemma measurable_mass (α : Measure ℝ) [SFinite α] (b : ℝ) :
    Measurable (fun t => α (closedBall t b)) :=
  measurable_measure_prodMk_left (s := {p : ℝ × ℝ | dist p.2 p.1 ≤ b})
    (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const)

lemma measurable_excess (α β σ : Measure ℝ) [SFinite α] [SFinite β] [SFinite σ] (b : ℝ) :
    Measurable (excess α β σ b) :=
  ((measurable_mass α b).min (measurable_mass β b)).sub (measurable_mass σ b)

lemma measurable_window (α β σ : Measure ℝ) [SFinite α] [SFinite β] [SFinite σ] (b : ℝ) :
    Measurable (window α β σ b) :=
  (measurable_excess α β σ b).div_const _

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (l : Label X) (r : Label Y)

def charge (P : X → ℝ) (Q : Y → ℝ) :=
  (μ.withDensity l).map P + (ν.withDensity r).map Q

instance (P : X → ℝ) (Q : Y → ℝ) : IsFiniteMeasure (charge μ ν l r P Q) := by
  unfold charge
  infer_instance

variable {P : X → ℝ} {Q : Y → ℝ}

private def pairs (P : X → ℝ) (Q : Y → ℝ) (b t : ℝ) :=
  (P ⁻¹' closedBall t b) ×ˢ (Q ⁻¹' closedBall t b)

private lemma pair_bound (hP : Measurable P) (hQ : Measurable Q) (b t : ℝ) :
    excess (μ.map P) (ν.map Q) (charge μ ν l r P Q) b t ^ 2 ≤
      ∫⁻ p, (pairs P Q b t).indicator (fun z => shortfall l r z ^ 2) p ∂μ.prod ν := by
  have ha : MeasurableSet (P ⁻¹' closedBall t b) := hP measurableSet_closedBall
  have hc : MeasurableSet (Q ⁻¹' closedBall t b) := hQ measurableSet_closedBall
  have h := label_inequality l r (μ.restrict (P ⁻¹' closedBall t b))
    (ν.restrict (Q ⁻¹' closedBall t b))
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, Measure.prod_restrict] at h
  rw [excess, charge, Measure.add_apply, Measure.map_apply hP measurableSet_closedBall,
    Measure.map_apply hQ measurableSet_closedBall, Measure.map_apply hP measurableSet_closedBall,
    Measure.map_apply hQ measurableSet_closedBall, withDensity_apply _ ha, withDensity_apply _ hc,
    lintegral_indicator (show MeasurableSet (pairs P Q b t) from ha.prod hc)]
  exact h

private lemma joint_pairs (hP : Measurable P) (hQ : Measurable Q) (b : ℝ) :
    Measurable (Function.uncurry (fun t p =>
      (pairs P Q b t).indicator (fun z => shortfall l r z ^ 2) p)) := by
  let S := {v : ℝ × (X × Y) | v.2 ∈ pairs P Q b v.1}
  have hs : MeasurableSet S :=
    (measurableSet_le ((hP.comp measurable_snd.fst).dist measurable_fst)
      measurable_const).inter
    (measurableSet_le ((hQ.comp measurable_snd.snd).dist measurable_fst)
      measurable_const)
  exact (((measurable_shortfall l r).comp measurable_snd).pow_const (2 : ℕ)).indicator hs

lemma excess_sq_le (hP : Measurable P) (hQ : Measurable Q) (b : ℝ) :
    (∫⁻ t, excess (μ.map P) (ν.map Q) (charge μ ν l r P Q) b t ^ 2) ≤
      ∫⁻ p, shortfall l r p ^ 2 * triangle b (dist (P p.1) (Q p.2)) ∂μ.prod ν := by
  refine (lintegral_mono (pair_bound μ ν l r hP hQ b)).trans ?_
  rw [lintegral_lintegral_swap (joint_pairs l r hP hQ b).aemeasurable]
  apply lintegral_mono
  intro p
  let T := closedBall (P p.1) b ∩ closedBall (Q p.2) b
  have he (t : ℝ) : (pairs P Q b t).indicator (fun z => shortfall l r z ^ 2) p =
      T.indicator (fun _ => shortfall l r p ^ 2) t := by
    have h : p ∈ pairs P Q b t ↔ t ∈ T := by
      simp only [pairs, T, mem_prod, mem_preimage, mem_closedBall, mem_inter_iff,
        dist_comm t]
    by_cases ht : t ∈ T
    · rw [indicator_of_mem (h.mpr ht), indicator_of_mem ht]
    rw [indicator_of_notMem (mt h.mp ht), indicator_of_notMem ht]
  simp_rw [he]
  rw [lintegral_indicator (show MeasurableSet T from
    measurableSet_closedBall.inter measurableSet_closedBall), setLIntegral_const,
    show volume T = _ from intersection_length _ _ _]

end TruthMines.PhaseOverlap
