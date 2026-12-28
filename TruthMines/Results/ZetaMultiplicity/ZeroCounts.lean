module

public import TruthMines.Results.ZetaMultiplicity.Strip
public import TruthMines.Results.ZetaMultiplicity.Tauberian
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# An asymptotic formula for the number of zeros

Truncate the zero product at a radius `2R` which can be arbitrarily
large for each fixed test scale `x`. We take the limit with respect to
the curried filter. The step function count does not depend on the
truncation as soon as `2R ≥ x`.
-/

@[expose] public noncomputable section

open Set Metric Filter Topology Real

namespace TruthMines.ZetaMultiplicity

open Tauberian

/-- Count a divisor in the closed disk of radius `x` about `-1`. -/
def diskCount (m : ℂ → ℤ) (x : ℝ) : ℝ :=
  ∑ᶠ z, if ‖-1 - z‖ ≤ x then (m z : ℝ) else 0

namespace StripFunction

variable {f : ℂ → ℂ} {d : ℝ} (h : StripFunction f d)

private def averages (p : ℝ × ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (scale p.1)⁻¹ • ∑ z ∈ h.zeros p.2, (vanish f z : ℝ) •
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ℝ) (‖-1 - z‖ / p.1))

private theorem averages_apply (x R : ℝ) (g : ℝ → ℝ) :
    h.averages (x, R) g =
      (∑ z ∈ h.zeros R, (vanish f z : ℝ) * g (‖-1 - z‖ / x)) / scale x := by
  simp only [averages, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    smul_eq_mul, div_eq_inv_mul]

private abbrev limits := (atTop : Filter ℝ).curry (atTop : Filter ℝ)

private theorem averages_mono :
    ∀ᶠ p in limits, ∀ g k : ℝ → ℝ, (∀ t, 0 < t → g t ≤ k t) →
      h.averages p g ≤ h.averages p k := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  refine Eventually.of_forall fun R g k hg => ?_
  rw [averages_apply, averages_apply]
  apply div_le_div_of_nonneg_right _ (scale_pos hx).le
  apply Finset.sum_le_sum
  intro z hz
  have hn := (h.strip _ ((h.mem_zeros R z).mp hz).2).1
  apply mul_le_mul_of_nonneg_left (hg _ (div_pos (zero_lt_one.trans_le (dist_base hn))
    (zero_lt_one.trans hx)))
  exact_mod_cast vanish_nonneg (h.analytic z)

private theorem averages_potential {b : ℝ} (hb : 0 < b) (x R : ℝ) :
    h.averages (x, R) (potential b) =
      (∑ z ∈ h.zeros R, (vanish f z : ℝ) * Real.log (1 + (√b * x) ^ 2 / ‖-1 - z‖ ^ 2)) /
        scale x := by
  rw [averages_apply]
  simp only [potential, div_pow, div_div_eq_mul_div, mul_pow, sq_sqrt hb.le]

private theorem averages_limit (b : ℝ) (hb : 0 < b) :
    Tendsto (fun p => h.averages p (potential b)) limits (𝓝 (d * √b)) := by
  have ha := Real.sqrt_pos.mpr hb
  have h₀ := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop scale_top
  have ht := affine_limit (f := test f) h.test_limit ha 0
  simp only [add_zero] at ht
  have hc := linear_small (√b * (test f 4 + 1))
  have hl := (((ht.sub h₀).const_mul 2).sub hc)
  have hu := ((affine_limit (f := test f) h.test_limit ha 4).add h₀).const_mul 2
  rw [sub_zero, sub_zero, show 2 * (d / 2 * √b) = d * √b by ring] at hl
  rw [add_zero, show 2 * (d / 2 * √b) = d * √b by ring] at hu
  have hlim : Tendsto Prod.fst limits atTop := tendsto_fst.mono_left curry_le_prod
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl.comp hlim) (hu.comp hlim)
  · rw [eventually_curry_iff]
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 4)] with x hx hy
    filter_upwards [h.squeeze hy] with R hr
    rw [averages_potential h hb]
    apply le_trans _ (div_le_div_of_nonneg_right hr.1 (scale_pos hx).le)
    simp only [Function.comp_apply, id_eq, sub_div, mul_div_assoc]
    exact le_of_eq (by ring)
  · rw [eventually_curry_iff]
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop 4)] with x hx hy
    filter_upwards [h.squeeze hy] with R hr
    rw [averages_potential h hb]
    apply le_trans (div_le_div_of_nonneg_right hr.2 (scale_pos hx).le)
    simp only [Function.comp_apply, id_eq, add_div, mul_div_assoc]
    exact le_of_eq (by ring)

private theorem averages_count {x R : ℝ} (hx : 0 < x) (hR : x ≤ 2 * R) :
    h.averages (x, R) (step 1) = diskCount (vanish f) x / scale x := by
  rw [averages_apply, diskCount, finsum_eq_sum_of_support_subset _ (s := h.zeros R)]
  · simp only [step_apply, div_le_iff₀ hx, one_mul, mul_ite, mul_one, mul_zero]
  · intro z hz
    rw [Finset.mem_coe, h.mem_zeros]
    have hn : ‖-1 - z‖ ≤ x := by
      by_contra ht
      exact hz (ite_eq_right ht)
    refine ⟨hn.trans hR, ?_⟩
    by_contra ht
    apply hz
    simp [hn, (h.vanish_iff z).mpr ht]

include h

/-- The number of zeros of `f` in the disk about `-1` of radius `x`,
counted with multiplicities, is asymptotic on the `x log x` scale to
`d / π`. This includes the case of zero leading coefficient. -/
theorem count :
    Tendsto (fun x => diskCount (vanish f) x / scale x) atTop (𝓝 (d / π)) := by
  have law : LogLaw limits h.averages d :=
    ⟨h.nonneg, h.averages_mono, h.averages_limit⟩
  apply tendsto_iff_forall_eventually_mem.mpr
  intro U hU
  have hu := eventually_curry_iff.mp (law.count.eventually (eventually_mem_set.mpr hU))
  filter_upwards [hu, eventually_gt_atTop (0 : ℝ)] with x hux hx
  obtain ⟨R, hr, hm⟩ := ((eventually_ge_atTop x).and hux).exists
  rwa [← h.averages_count (R := R) hx (by linarith)]

end StripFunction
end TruthMines.ZetaMultiplicity
