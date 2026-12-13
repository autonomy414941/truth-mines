module

public import TruthMines.PhaseOverlap.Windows

/-!
# An averaged estimate uniform in the window size

Only the cross-pairs with positive shortfall are charged for collisions.
We do not need a self-interaction estimate for either measure.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable {P : Ω × X → ℝ} {Q : Ω × Y → ℝ}

def slice (P : Ω × X → ℝ) (g : Ω) (x : X) := P (g, x)

lemma measurable_slice (hP : Measurable P) (g : Ω) :
    Measurable (slice P g) := hP.comp measurable_prodMk_left

def gap (P : Ω × X → ℝ) (Q : Ω × Y → ℝ) (p : X × Y) (g : Ω) :=
  dist (P (g, p.1)) (Q (g, p.2))

lemma measurable_gap (hP : Measurable P) (hQ : Measurable Q) (p : X × Y) :
    Measurable (gap P Q p) :=
  (hP.comp measurable_prodMk_right).dist (hQ.comp measurable_prodMk_right)

lemma measurable_triangle (b : ℝ) : Measurable (triangle b) :=
  (measurable_const.sub measurable_id).ennreal_ofReal

variable (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
variable (l : Label X) (r : Label Y)

private lemma mapped_mass (hP : Measurable P) (b : ℝ) :
    Measurable fun z : Ω × ℝ => (μ.map (slice P z.1)) (closedBall z.2 b) := by
  let T := {v : (Ω × ℝ) × X | dist (P (v.1.1, v.2)) v.1.2 ≤ b}
  have ht : MeasurableSet T :=
    measurableSet_le ((hP.comp (measurable_fst.fst.prodMk measurable_snd)).dist
      measurable_fst.snd) measurable_const
  simp_rw [Measure.map_apply (measurable_slice hP _) measurableSet_closedBall]
  exact measurable_measure_prodMk_left ht

lemma joint_window (hP : Measurable P) (hQ : Measurable Q) (b : ℝ) :
    Measurable fun z : Ω × ℝ => window (μ.map (slice P z.1)) (ν.map (slice Q z.1))
      (charge μ ν l r (slice P z.1) (slice Q z.1)) b z.2 := by
  simp only [window, excess, charge, Measure.add_apply]
  exact (((mapped_mass μ hP b).min (mapped_mass ν hQ b)).sub
    ((mapped_mass (μ.withDensity l) hP b).add
      (mapped_mass (ν.withDensity r) hQ b))).div_const _

/-- An upper bound for the cost of the part of the overlap not paid for by the labels. -/
def energy (K : X × Y → ℝ≥0∞) := ∫⁻ p, shortfall l r p ^ 2 * K p ∂μ.prod ν

variable {γ : Measure Ω} [SFinite γ] {K : X × Y → ℝ≥0∞}

private lemma joint_triangle (hP : Measurable P) (hQ : Measurable Q) (b : ℝ) :
    Measurable (Function.uncurry (fun g p =>
      shortfall l r p ^ 2 * triangle b (gap P Q p g))) :=
  (((measurable_shortfall l r).comp measurable_snd).pow_const (2 : ℕ)).mul
    ((measurable_triangle b).comp
      ((hP.comp (measurable_fst.prodMk measurable_snd.fst)).dist
        (hQ.comp (measurable_fst.prodMk measurable_snd.snd))))

private lemma average_excess (hP : Measurable P) (hQ : Measurable Q)
    (ht : ∀ᵐ p ∂μ.prod ν, Transverse γ (gap P Q p) (K p))
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ g, ∫⁻ t, excess (μ.map (slice P g)) (ν.map (slice Q g))
      (charge μ ν l r (slice P g) (slice Q g)) b t ^ 2 ∂volume ∂γ) ≤
      energy μ ν l r K * width b ^ 2 := by
  refine le_trans (b := ∫⁻ g, ∫⁻ p, shortfall l r p ^ 2 * triangle b (gap P Q p g)
      ∂μ.prod ν ∂γ)
    (lintegral_mono fun g => excess_sq_le μ ν l r
      (measurable_slice hP g) (measurable_slice hQ g) b) ?_
  rw [lintegral_lintegral_swap (joint_triangle l r hP hQ b).aemeasurable, energy,
    ← lintegral_mul_const' _ _ (ENNReal.pow_ne_top (width_ne_top b))]
  apply lintegral_mono_ae
  filter_upwards [ht] with p hp
  have hm := measurable_gap hP hQ p
  rw [lintegral_const_mul _ (show Measurable (fun g => triangle b (gap P Q p g)) from
    (measurable_triangle b).comp hm), mul_assoc]
  exact mul_le_mul_right (triangle_average hm (fun _ => dist_nonneg) hp hb) _

/-- The factor from averaging the triangle cancels both window normalizations. -/
theorem window_bound (hP : Measurable P) (hQ : Measurable Q)
    (ht : ∀ᵐ p ∂μ.prod ν, Transverse γ (gap P Q p) (K p))
    {b : ℝ} (hb : 0 < b) :
    (∫⁻ g, ∫⁻ t, window (μ.map (slice P g)) (ν.map (slice Q g))
      (charge μ ν l r (slice P g) (slice Q g)) b t ^ 2 ∂volume ∂γ) ≤
      energy μ ν l r K := by
  have h₀ := pow_ne_zero 2 (width_pos hb).ne'
  have h₁ : width b ^ 2 ≠ ∞ := ENNReal.pow_ne_top (width_ne_top b)
  have hc : (width b ^ 2)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h₀
  simp_rw [window, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow,
    lintegral_mul_const' _ _ hc]
  rw [← div_eq_mul_inv, ENNReal.div_le_iff h₀ h₁]
  exact average_excess μ ν l r hP hQ ht hb

end TruthMines.PhaseOverlap
