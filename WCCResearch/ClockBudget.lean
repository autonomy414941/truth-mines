module
public import WCCResearch.Reception

/-!
# Inverse-cube and small-slack estimates

Apply to a probability measure on the moving parameter interval (0,b).
The derivative control and angular volume bound are geometric inputs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter Topology
namespace TruthMines.Results.WeakCosmicCensorship.Weighted.Flow

open MeasureTheory

theorem inverse_cube_tangent {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    4*c ≤ c^4*(1/t^3)+3*t := by
  have h : 0 ≤ (c-t)^2*(c^2+2*c*t+3*t^2) := by positivity
  field_simp
  linarith

/-- A singular increasing part in the squared distance is permitted. -/
theorem inverse_cube_budget {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {c : ℝ} {t : S → ℝ} (hc : 0 < c)
    (ht : ∀ᵐ s ∂μ, 0 < t s) (hi : Integrable t μ)
    (hj : Integrable (fun s => 1 / t s ^ 3) μ)
    (ha : (∫ s, t s ∂μ) ≤ c) :
    1/c^3 ≤ ∫ s, 1 / t s ^ 3 ∂μ := by
  have hp : (fun _ : S => 4*c) ≤ᵐ[μ] fun s => c^4*(1/t s^3)+3*t s := by
    filter_upwards [ht] with s hs using inverse_cube_tangent hc hs
  have hb := integral_mono_ae (integrable_const _) ((hj.const_mul (c^4)).add
    (hi.const_mul 3)) hp
  simp only [Pi.add_apply] at hb
  rw [integral_const, probReal_univ, one_smul,
    integral_add (hj.const_mul (c^4)) (hi.const_mul 3), integral_const_mul,
    integral_const_mul] at hb
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hc
  linarith

theorem clock_denominator {u h b : ℝ} (hu : 0 ≤ u) (hh : u ≤ h) (hb : 0 < b) :
    0 < (h+b)^2-u^2 := by
  have h1 : 0 < h + b - u := by linarith
  have h2 : 0 < h + b + u := by linarith
  linarith [mul_pos h1 h2]

theorem clock_inverse_cube {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {u h b : ℝ} {t : S → ℝ}
    (hu : 0 ≤ u) (hh : u ≤ h) (hb : 0 < b)
    (ht : ∀ᵐ s ∂μ, 0 < t s) (hi : Integrable t μ)
    (hj : Integrable (fun s => 1 / t s ^ 3) μ)
    (ha : 2*b*(∫ s, t s ∂μ) ≤ (h+b)^2-u^2) :
    (2*b/((h+b)^2-u^2))^3 ≤ ∫ s, 1 / t s ^ 3 ∂μ := by
  have hden := clock_denominator hu hh hb
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 2*b)] at ha
  refine le_trans (le_of_eq ?_) (inverse_cube_budget (by positivity) ht hi hj ha)
  rw [div_pow, div_pow, one_div_div]

theorem small_clock_bound {u h b : ℝ} (hu : 0 ≤ u) (hh : u ≤ h) (hb : 0 < b)
    (hs : h ≤ b) : 1/(8*b^3) ≤ (2*b/((h+b)^2-u^2))^3 := by
  have hden := clock_denominator hu hh hb
  have hp : 0 ≤ h+b := by linarith
  have hm := pow_le_pow_left₀ hp (show h+b ≤ 2*b by linarith) 2
  calc
    _ = (1/(2*b))^3 := by rw [div_pow]; ring
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ (by positivity) hden]
      linarith [sq_nonneg u]

/-- Scalar form of the angular rearrangement at small slack. -/
theorem slack_budget {v w r L d K η : ℝ} (hv : 0 < v) (hr : 0 < r)
    (hL : r ≤ L) (hK : 0 < K) (he : 0 ≤ η)
    (hl : 3*v*d^2*L ≤ 5*K*r*(r+L)*w) (hu : w ≤ η*r*v) :
    3*d^2 ≤ 10*K*η*r^2 := by
  have hp : 0 < L := hr.trans_le hL
  apply le_of_mul_le_mul_right _ (mul_pos hv hp)
  calc
    _ = 3*v*d^2*L := by ring
    _ ≤ 5*K*r*(r+L)*w := hl
    _ ≤ 5*K*r*(r+L)*(η*r*v) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ 5*K*r*(2*L)*(η*r*v) := by gcongr; linarith
    _ = _ := by ring


end TruthMines.Results.WeakCosmicCensorship.Weighted.Flow
