module

public import TruthMines.Results.ReciprocalCapacity.Collars

/-!
# Removing balls of low relative density

From a measurable set E construct a closed set F, losing at most
a constant times the volume already lost. Every dyadic ball meeting F
then sees a substantial amount of E. This is the direction which turns
a finite average of the potential into a bound on neighbourhood costs.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.ReciprocalCapacity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {σ : Measure X} {d : ℕ} {c C : ℝ≥0∞}

omit [BorelSpace X] [SecondCountableTopology X] in
private lemma enlargement (h : Regular d σ c C) {E : Set X} (hE : MeasurableSet E)
    {x : X} {n : ℕ} (hsmall : factor d n * σ (ball x (radius n) ∩ E) < c) :
    c * σ (ball x (4 * radius n)) ≤ C * σ (ball x (radius n) \ E) := by
  have hbig : c ≤ factor d n * σ (ball x (radius n) \ E) := by
    by_contra! hlt
    have H := ENNReal.add_lt_add hsmall hlt
    rw [← mul_add, measure_inter_add_sdiff _ hE] at H
    exact H.not_ge (h.lower x n)
  calc
    _ ≤ (factor d n * σ (ball x (radius n) \ E)) * σ (ball x (4 * radius n)) :=
      mul_le_mul_left hbig _
    _ = (factor d n * σ (ball x (4 * radius n))) * σ (ball x (radius n) \ E) :=
      mul_right_comm _ _ _
    _ ≤ _ := mul_le_mul_left (h.upper _ _) _

private theorem density_set (h : Regular d σ c C) {E : Set X} (hE : MeasurableSet E) :
    ∃ F : Set X, IsClosed F ∧ c * σ Fᶜ ≤ C * σ Eᶜ ∧
      ∀ n, ∀ x ∈ thickening (radius n) F, c ≤ factor d n * σ (ball x (radius n) ∩ E) := by
  let t := {p : X × ℕ | factor d p.2 * σ (ball p.1 (radius p.2) ∩ E) < c}
  obtain ⟨u, hu, hd, hc⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball t Prod.fst
      (fun p => radius p.2) 1 (fun _ _ => radius_le_one _) 4 (by norm_num)
  let B (p : X × ℕ) := ball p.1 (radius p.2)
  let B' (p : X × ℕ) := ball p.1 (4 * radius p.2)
  let G := ⋃ p ∈ u, B' p
  have hu' : u.Countable := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun p _ => ⟨p.1, mem_ball_self (radius_pos _)⟩)
  have hopen : IsOpen G := isOpen_biUnion (fun _ _ => isOpen_ball)
  refine ⟨Gᶜ, hopen.isClosed_compl, ?_, ?_⟩
  · rw [compl_compl]
    have hdis : u.PairwiseDisjoint (fun p => B p \ E) :=
      hd.mono_on (fun _ _ => sdiff_subset)
    calc
      _ ≤ c * ∑' p : u, σ (B' p) := mul_le_mul_right (measure_biUnion_le σ hu' B') _
      _ ≤ C * ∑' p : u, σ (B p \ E) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_le_tsum (fun p => enlargement h hE (hu p.prop))
      _ ≤ _ := by
        rw [← measure_biUnion hu' hdis (fun _ _ => measurableSet_ball.diff hE)]
        exact mul_le_mul_right (measure_mono <| iUnion₂_subset fun _ _ => sdiff_subset_compl _ _) _
  · intro n x hx
    by_contra! hlt
    obtain ⟨p, hp, hsub⟩ := hc (x,n) hlt
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    exact hy (mem_iUnion₂.mpr ⟨p,hp,hsub (show y ∈ ball x (radius n) from by
      rw [mem_ball, dist_comm]; exact hxy)⟩)

/-- Quantitative comparison in the reverse direction to `integral_le_cost`.
The same closed set works for all finite source measures. -/
theorem cost_le_integral (h : Regular d σ c C) [SFinite σ] {E : Set X}
    (hE : MeasurableSet E) :
    ∃ F : Set X, IsClosed F ∧ c * σ Fᶜ ≤ C * σ Eᶜ ∧
      ∀ (μ : Measure X) [SFinite μ], c * cost μ F ≤ ∫⁻ x in E, potential d μ x ∂σ := by
  obtain ⟨F, hF, hs, hd⟩ := density_set h hE
  refine ⟨F, hF, hs, ?_⟩
  intro μ _
  rw [integral_potential, cost, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← lintegral_indicator_one (μ := μ) isOpen_thickening.measurableSet,
    ← lintegral_const_mul _ (measurable_one.indicator isOpen_thickening.measurableSet)]
  refine lintegral_mono fun x => ?_
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hx : x ∈ thickening (radius n) F
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    exact hd n x hx
  · rw [indicator_of_notMem hx, mul_zero]; exact bot_le

end TruthMines.ReciprocalCapacity
