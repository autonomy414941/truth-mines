module
public import WCCResearch.Reception

/-!
# Small-radius volume density, common to the two families

The radial function is an area divided by the flat area. It may be
extended by zero beyond a varying lifespan. The proofs apply to a
general finite measure of labels and arbitrary natural exponent.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open MeasureTheory

/-- Average of a radial ratio with probability weight (n+1)b^n on the unit interval. -/
def radialMean (n : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ b in (0 : ℝ)..1, ((n : ℝ) + 1) * f (r*b) * b^n

theorem radial_const (n : ℕ) (c r : ℝ) :
    radialMean n (fun _ => c) r = c := by
  unfold radialMean
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero n)]
  field_simp
  ring

/-- The mean is ordered even when values at zero are arbitrary. -/
theorem radial_mono {n : ℕ} {f g : ℝ → ℝ} {r s : ℝ}
    (hf : IntervalIntegrable (fun b : ℝ => ((n : ℝ) + 1)*f (r*b)*b^n) volume 0 1)
    (hg : IntervalIntegrable (fun b : ℝ => ((n : ℝ) + 1)*g (s*b)*b^n) volume 0 1)
    (h : ∀ b ∈ Ioo (0 : ℝ) 1, f (r*b) ≤ g (s*b)) :
    radialMean n f r ≤ radialMean n g s := by
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hf hg
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h x hx) (by positivity))
    (pow_nonneg hx.1.le _)

/-- A cone profile on a single geodesic. -/
structure ConeProfile (n : ℕ) (f : ℝ → ℝ) : Prop where
  range : ∀ r : ℝ, 0 < r → f r ∈ Icc (0 : ℝ) 1
  decrease : AntitoneOn f (Ioi 0)
  endValue : Tendsto f (𝓝[>] 0) (𝓝 1)
  integral : ∀ r : ℝ, 0 < r →
    IntervalIntegrable (fun b : ℝ => ((n : ℝ) + 1)*f (r*b)*b^n) volume 0 1

variable {n : ℕ} {f : ℝ → ℝ}

theorem ConeProfile.bounds (hf : ConeProfile n f) (r : ℝ) (hr : 0 < r) :
    f r ≤ radialMean n f r ∧ radialMean n f r ≤ 1 := by
  have hconst (c : ℝ) : IntervalIntegrable
      (fun b : ℝ => ((n : ℝ)+1)*c*b^n) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  constructor
  · nth_rw 1 [← radial_const n (f r) r]
    exact radial_mono (hconst _) (hf.integral _ hr) fun b hb =>
      hf.decrease (mul_pos hr hb.1) hr (mul_le_of_le_one_right hr.le hb.2.le)
  · rw [← radial_const n 1 r]
    exact radial_mono (hf.integral _ hr) (hconst _) fun b hb =>
      (hf.range _ (mul_pos hr hb.1)).2

theorem ConeProfile.mean_decreases (hf : ConeProfile n f) :
    AntitoneOn (radialMean n f) (Ioi 0) := by
  intro r hr s hs hrs
  exact radial_mono (hf.integral s hs) (hf.integral r hr) fun b hb =>
    hf.decrease (mul_pos hr hb.1) (mul_pos hs hb.1)
      (mul_le_mul_of_nonneg_right hrs hb.1.le)

theorem ConeProfile.mean_tends (hf : ConeProfile n f) :
    Tendsto (radialMean n f) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.endValue tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using (hf.bounds r hr).1
  · filter_upwards [self_mem_nhdsWithin] with r hr using (hf.bounds r hr).2

theorem density_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {F : X → ℝ → ℝ}
    (hm : ∀ r : ℝ, 0 < r → AEStronglyMeasurable (fun x => radialMean n (F x) r) μ)
    (h : ∀ᵐ x ∂μ, ConeProfile n (F x)) :
    Tendsto (fun r => ∫ x, radialMean n (F x) r ∂μ) (𝓝[>] 0) (𝓝 (μ.real univ)) := by
  have ha : (∫ _ : X, (1 : ℝ) ∂μ) = μ.real univ := by
    rw [integral_const, smul_eq_mul, mul_one]
  rw [← ha]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r x => radialMean n (F x) r) (f := fun _ => (1 : ℝ))
    (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr using hm r hr
  · filter_upwards [self_mem_nhdsWithin] with r hr
    filter_upwards [h] with x hx
    have hb := hx.bounds r hr
    rw [Real.norm_eq_abs, abs_of_nonneg ((hx.range _ hr).1.trans hb.1)]
    exact hb.2
  · filter_upwards [h] with x hx using hx.mean_tends

end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
