module

public import TruthMines.Results.NeumannCount.Lens

/-!
# Hilbert tensor square of the frequency kernel

The mixed energy kernel follows Ji, arXiv:2612.21744, Lemma 2.1. Instead of the
surface measure used there for low indices, integrate against volume. The shear
`(p,z) ↦ (p,z+p)` separates the lens cost from the squared Fourier overlap.
-/

open MeasureTheory Metric Set
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d : ℕ} {R : ℝ} {Ω : Set (Space d)}

/-- Mixed shifted energy of plane waves, divided by `(2π)²`. -/
def energy (Ω : Set (Space d)) (R : ℝ) (p q : Space d) : ℂ :=
  (↑(R^2 - inner ℝ p q) : ℂ) * overlap Ω (q-p)

theorem diag_eq (hΩ : MeasurableSet Ω) (R : ℝ) (p : Space d) :
    (energy Ω R p p).re = (R^2 - ‖p‖^2) * volume.real Ω := by
  simp only [energy, sub_self, overlap_zero hΩ, ← Complex.ofReal_mul,
    Complex.ofReal_re, real_inner_self_eq_norm_sq]

theorem energy_cont (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) (R : ℝ) :
    Continuous (fun a : Space d × Space d => energy Ω R a.1 a.2) := by
  have hc := overlap_continuous hΩ hv
  unfold energy
  fun_prop

theorem measure_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → ℝ}
    (hm : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  have h := hg.aestronglyMeasurable
  rw [← hm.map_eq] at h
  exact (integral_map hm.measurable.aemeasurable h).symm.trans (by rw [hm.map_eq])

theorem square_int (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) (R : ℝ) :
    IntegrableOn (fun a : Space d × Space d => ‖energy Ω R a.1 a.2‖^2)
      (ball 0 R ×ˢ ball 0 R) (volume.prod volume) :=
  (((energy_cont hΩ hv R).norm.pow 2).continuousOn.integrableOn_compact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

theorem square_bound [NeZero d] (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) (hR : 0 < R) :
    (∫ a : Space d × Space d in ball 0 R ×ˢ ball 0 R,
      ‖energy Ω R a.1 a.2‖^2 ∂volume.prod volume) ≤
      ballMass d R * (4 * meanGap d R ^ 2) * volume.real Ω := by
  let B := ball (0 : Space d) R
  let g := (B ×ˢ B).indicator (fun a => ‖energy Ω R a.1 a.2‖^2)
  let μ : Measure (Space d) := volume
  have hb : MeasurableSet (B ×ˢ B) := measurableSet_ball.prod measurableSet_ball
  have hg : Integrable g (μ.prod μ) := (integrable_indicator_iff hb).mpr (square_int hΩ hv R)
  have hm := measurePreserving_prod_add_right μ μ
  have hi := hm.integrable_comp_of_integrable hg
  let C := ballMass d R * (4 * meanGap d R ^ 2)
  calc
    _ = ∫ a, g (a.1,a.2+a.1) ∂μ.prod μ := by
      rw [← integral_indicator hb]
      exact (measure_integral hm hg).symm
    _ = ∫ z, ∫ p, g (p,z+p) := integral_prod_symm _ hi
    _ ≤ ∫ z, C * ‖overlap Ω z‖^2 := by
      refine integral_mono hi.integral_prod_right
        ((overlap_integrable hΩ hv).const_mul C) fun z => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (lens_price hR z)
        (sq_nonneg ‖overlap Ω z‖))
      rw [← integral_mul_const]
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards with p
      change g (p,z+p) = (B ×ˢ B).indicator (fun a => (R^2 - inner ℝ a.1 a.2)^2)
        (p,z+p) * ‖overlap Ω z‖^2
      by_cases h : (p,z+p) ∈ B ×ˢ B
      · simp only [g, indicator_of_mem h, energy, add_sub_cancel_right,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      · simp only [g, indicator_of_notMem h, zero_mul]
    _ = _ := by rw [integral_const_mul, overlap_plancherel hΩ hv]

end TruthMines.Results.NeumannCount
