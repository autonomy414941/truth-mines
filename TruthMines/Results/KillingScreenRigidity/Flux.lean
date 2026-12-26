module

public import TruthMines.Results.KillingScreenRigidity.Means
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Flux from the angular transport and the Killing norm -/

open MeasureTheory intervalIntegral

def flux (L h X : Field) (q : Plane) := L q ^ 2 / (2 * h q) - h q * X q
def transport (L h : Field) (q : Plane) := L q ^ 2 / h q
def excess (L h X : Field) (q : Plane) := 2 * h q * max (X q) 0 - transport L h q
def loss (L h X : Field) (q : Plane) := transport L h q + |flux L h X q|

variable {L h X : Field} {q : Plane}

theorem smooth_flux (hl : ContDiffAt ℝ ∞ L q) (hh : ContDiffAt ℝ ∞ h q)
    (hx : ContDiffAt ℝ ∞ X q) (hp : 0 < h q) : ContDiffAt ℝ ∞ (flux L h X) q :=
  ((hl.pow 2).div (contDiffAt_const.mul hh) (mul_pos two_pos hp).ne').sub (hh.mul hx)

theorem excess_cont (hl : ContDiffAt ℝ ∞ L q) (hh : ContDiffAt ℝ ∞ h q)
    (hx : ContDiffAt ℝ ∞ X q) (hp : 0 < h q) :
    ContinuousAt (excess L h X) q :=
  ((continuousAt_const.mul hh.continuousAt).mul
    (hx.continuousAt.max continuousAt_const)).sub
      ((hl.continuousAt.pow 2).div hh.continuousAt hp.ne')

theorem loss_cont (hl : ContDiffAt ℝ ∞ L q) (hh : ContDiffAt ℝ ∞ h q)
    (hx : ContDiffAt ℝ ∞ X q) (hp : 0 < h q) :
    ContinuousAt (loss L h X) q :=
  ((hl.continuousAt.pow 2).div hh.continuousAt hp.ne').add
    (smooth_flux hl hh hx hp).continuousAt.abs

theorem loss_nonneg (L X : Field) (hp : 0 < h q) : 0 ≤ loss L h X q :=
  add_nonneg (div_nonneg (sq_nonneg _) hp.le) (abs_nonneg _)

theorem loss_zero (hp : 0 < h q) (hz : loss L h X q = 0) :
    L q = 0 ∧ X q = 0 := by
  unfold loss transport at hz
  have hd := div_nonneg (sq_nonneg (L q)) hp.le
  have he : L q ^ 2 / h q = 0 := by linarith only [hd, hz, abs_nonneg (flux L h X q)]
  have hl := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right hp.ne')
  have hf : flux L h X q = 0 := abs_eq_zero.mp (by linarith only [hz, he])
  rw [flux, hl] at hf
  simp only [ne_of_gt hp, ne_eq, not_false_eq_true, zero_pow, OfNat.ofNat_ne_zero,
    zero_div, zero_sub, neg_eq_zero, mul_eq_zero, false_or] at hf
  exact ⟨hl,hf⟩

theorem excess_lower (L X : Field) (hp : 0 < h q) :
    0 ≤ 2 * flux L h X q + excess L h X q := by
  unfold flux excess transport
  rw [div_mul_eq_div_div_swap]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (X q) 0) hp.le]

theorem flux_abs_bound (L X : Field) (hp : 0 < h q) :
    |flux L h X q| ≤ flux L h X q + excess L h X q + transport L h q := by
  apply abs_le.mpr
  constructor
  · have ht : 0 ≤ transport L h q := div_nonneg (sq_nonneg _) hp.le
    linarith only [ht, excess_lower L X hp]
  · unfold excess
    linarith only [mul_nonneg hp.le (le_max_right (X q) 0)]

/-- Retain a full nonnegative error term, so equality forces pointwise
vanishing of both unknowns. -/
theorem local_bound {K a b σ ξ : ℝ} (hp : 0 < h q) (hk : 1 ≤ K)
    (ha : |a| + 1 ≤ K) (hb : |b| ≤ K) (hr : 2 * K + 1 ≤ 1 / q.1)
    (he : along ex (flux L h X) q = -σ * ξ + a * flux L h X q +
      (b - 1 / q.1) * transport L h q) :
    along ex (flux L h X) q ≤ -σ * ξ + K * flux L h X q +
      K * excess L h X q - loss L h X q := by
  have ht : 0 ≤ transport L h q := div_nonneg (sq_nonneg _) hp.le
  have h₁ := le_abs_self (a * flux L h X q)
  rw [abs_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_right ha (abs_nonneg (flux L h X q))
  have h₃ := mul_le_mul_of_nonneg_left (flux_abs_bound L X hp) (show 0 ≤ K by linarith)
  have h₄ := mul_le_mul_of_nonneg_right ((le_abs_self b).trans hb) ht
  have h₅ := mul_le_mul_of_nonneg_right hr ht
  rw [he, loss]
  linarith only [h₁,h₂,h₃,h₄,h₅]

variable {F E D w : Field} {r K : ℝ}

theorem mean_flux_nonneg (hf : SmoothLine F r)
    (he : Continuous (fun θ => E (r,θ))) (hm : mean E r ≤ 0)
    (hp : ∀ θ, 0 ≤ 2 * F (r,θ) + E (r,θ)) : 0 ≤ mean F r := by
  have hn : 0 ≤ ∫ θ in (0:ℝ)..period, (2 * F (r,θ) + E (r,θ)) :=
    intervalIntegral.integral_nonneg period_pos.le (fun θ _ => hp θ)
  have hi := hf.cont.intervalIntegrable (μ := volume) 0 period
  rw [intervalIntegral.integral_add (hi.const_mul 2) (he.intervalIntegrable 0 period),
    intervalIntegral.integral_const_mul] at hn
  unfold mean at *
  linarith only [hn, hm]

theorem avg_bound (hf : SmoothLine F r) (hw : SmoothLine w r)
    (he : Continuous (fun θ => E (r,θ))) (hd : Continuous (fun θ => D (r,θ)))
    (hz : mean w r = 0) (hm : mean E r ≤ 0) (hk : 1 ≤ K)
    (hB : ∃ σ : ℝ, ∀ θ ∈ angles,
      along ex F (r,θ) ≤ -σ * w (r,θ) + K * F (r,θ) + K * E (r,θ) - D (r,θ)) :
    mean (along ex F) r ≤ K * mean F r - mean D r := by
  obtain ⟨σ,hB⟩ := hB
  have hi := hf.cont.intervalIntegrable (μ := volume) 0 period
  have hj := hw.cont.intervalIntegrable (μ := volume) 0 period
  have hl := he.intervalIntegrable (μ := volume) 0 period
  have hs := hd.intervalIntegrable (μ := volume) 0 period
  have hc := (hj.const_mul (-σ)).add (hi.const_mul K)
  have hq := hc.add (hl.const_mul K)
  have hb : mean (along ex F) r ≤ -σ * mean w r + K * mean F r + K * mean E r - mean D r := by
    unfold mean
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hj.const_mul _)
      (hi.const_mul _), ← intervalIntegral.integral_add hc (hl.const_mul _),
      ← intervalIntegral.integral_sub hq hs]
    exact intervalIntegral.integral_mono_on period_pos.le
      ((hf.dir ex).cont.intervalIntegrable _ _) (hq.sub hs) hB
  rw [hz, mul_zero, zero_add] at hb
  linarith only [hb, mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hk) hm]

theorem vanish (hl : SmoothNear L) (hh : SmoothNear h) (hx : SmoothNear X)
    (hp : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ, 0 < h (r,θ))
    (hw : SmoothNear w) (hz : ∀ᶠ r in 𝓝[>] (0 : ℝ), mean w r = 0)
    (h0 : ∀ θ, L (0,θ) = 0 ∧ X (0,θ) = 0)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), mean (excess L h X) r ≤ 0) (hk : 1 ≤ K)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ σ : ℝ, ∀ θ ∈ angles,
      along ex (flux L h X) (r,θ) ≤ -σ * w (r,θ) + K * flux L h X (r,θ) +
        K * excess L h X (r,θ) - loss L h X (r,θ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ ∈ angles, L (r,θ) = 0 ∧ X (r,θ) = 0 := by
  have hf : SmoothNear (flux L h X) := by
    filter_upwards [hl,hh,hx,hp] with r hr hu hv ht θ using
      smooth_flux (hr θ) (hu θ) (hv θ) (ht θ)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), Continuous (fun θ => excess L h X (r,θ)) := by
    filter_upwards [hl,hh,hx,hp] with r hr hu hv ht using
      line_cont fun θ => excess_cont (hr θ) (hu θ) (hv θ) (ht θ)
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), Continuous (fun θ => loss L h X (r,θ)) := by
    filter_upwards [hl,hh,hx,hp] with r hr hu hv ht using
      line_cont fun θ => loss_cont (hr θ) (hu θ) (hv θ) (ht θ)
  have hz₀ : mean (flux L h X) 0 = 0 := by
    simp [mean, flux, fun θ => (h0 θ).1, fun θ => (h0 θ).2]
  have hz' : ∀ᶠ r in 𝓝[>] (0 : ℝ), mean (flux L h X) r = 0 ∧ mean (loss L h X) r = 0 := by
    refine eventual_zeros (K := K) (G := mean (along ex (flux L h X))) hz₀
      hf.diff.self_of_nhds.continuousAt ?_
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, hw.filter_mono nhdsWithin_le_nhds,
      he.filter_mono nhdsWithin_le_nhds, hd.filter_mono nhdsWithin_le_nhds,
      hp.filter_mono nhdsWithin_le_nhds, hf.diff.filter_mono nhdsWithin_le_nhds, hz,hm,hb]
      with r fr wr er dr pr fr' zr mr br
    exact ⟨fr', mean_flux_nonneg fr er mr (fun θ => excess_lower L X (pr θ)),
      intervalIntegral.integral_nonneg period_pos.le (fun θ _ => loss_nonneg L X (pr θ)),
      avg_bound fr wr er dr zr mr hk br⟩
  filter_upwards [hz', hd.filter_mono nhdsWithin_le_nhds, hp.filter_mono nhdsWithin_le_nhds]
    with r hr er pr θ hθ
  exact loss_zero (pr θ) (zero_from_mean er (fun x _ => loss_nonneg L X (pr x)) hr.2.le θ hθ)

end TruthMines.Results.KillingScreenRigidity
end
