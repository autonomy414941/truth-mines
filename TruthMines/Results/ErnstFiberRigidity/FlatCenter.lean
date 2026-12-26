module

public import TruthMines.Results.ErnstFiberRigidity.FluxDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.ErnstFiberRigidity

/-! # A weighted uniqueness theorem at a flat disk center -/

open HorizontalDisk HorizontalDisk.Cylinder MeasureTheory
open scoped RealInnerProductSpace

variable {D : Disk} {x : Base} {T C B τ t : ℝ}

lemma weight_limit (τ B K : ℝ) {n : ℕ} (hn : 2*τ < n) :
    Tendsto (fun t => weight τ B t * (K * exp t ^ n)) atBot (𝓝 0) := by
  have he : Tendsto (fun t => exp ((n-2*τ)*t)) atBot (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (sub_pos.mpr hn))
  have hh : Tendsto (fun t => exp ((2*τ*B)*exp t)) atBot (𝓝 1) := by
    simpa using (tendsto_exp_atBot.const_mul (2*τ*B)).rexp
  have ho : Tendsto (fun t => K * (exp ((2*τ*B)*exp t) * exp ((n-2*τ)*t)))
      atBot (𝓝 0) := by simpa using (hh.mul he).const_mul K
  apply ho.congr
  intro t
  rw [weight, ← exp_nat_mul, mul_left_comm (exp _) K, ← exp_add, ← exp_add]
  congr 2
  ring

lemma flat_nonpos (h : D.Smooth) (hu : Flat (slice D.u x)) (hz : Flat (slice D.z x))
    (H : (D.cylinder x).Controls rot (2*π) T C B)
    (hτ : 2*C ≤ τ) (ht : t ≤ T) :
    (D.cylinder x).meanFlux rot (2*π) τ B t ≤ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2*τ)
  obtain ⟨K, hk⟩ := mean_decay h hu hz τ B n
  have hm := weighted_flux_antitone (h.regular x) rot_skew H (by positivity) hτ
  apply nonpos_of_mul_nonpos_right _ (show 0 < weight τ B t from exp_pos _)
  apply ge_of_tendsto (weight_limit τ B K hn)
  filter_upwards [hk, eventually_le_atBot t] with s hs ha
  exact (hm (ha.trans ht) ht ha).trans (mul_le_mul_of_nonneg_left hs (exp_pos _).le)

/-- For a fixed circle the current is affine in the weight parameter.
The linear coefficient is positive wherever the solution is nonzero. -/
lemma affine_circle {r s : ℝ → ℝ} {b : ℝ} (h : 0 < b) (hr : Continuous r)
    (hs : Continuous s) (hn : ∀ θ ∈ Icc 0 b, 0 ≤ s θ)
    (hi : ∀ τ : ℝ, 2*C ≤ τ → (∫ θ in (0:ℝ)..b, r θ + τ * s θ) ≤ 0) :
    ∀ θ ∈ Icc 0 b, s θ = 0 := by
  intro θ hθ
  by_contra he
  have hp : 0 < (∫ θ in (0:ℝ)..b, s θ) :=
    intervalIntegral.integral_pos h hs.continuousOn
      (fun t ht => hn t (Ioc_subset_Icc_self ht)) ⟨θ,hθ,lt_of_le_of_ne (hn θ hθ) (Ne.symm he)⟩
  obtain ⟨τ,hτ⟩ := exists_gt (max (2*C)
    (-(∫ θ in (0:ℝ)..b, r θ) / (∫ θ in (0:ℝ)..b, s θ)))
  have hu := hi τ ((le_max_left _ _).trans hτ.le)
  rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _)
    ((hs.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul] at hu
  linarith only [hu, (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hτ)]

theorem circle_of_nonpos {w : Cylinder DataSpace ℂ}
    (hw : w.Regular (2*π)) (H : w.Controls rot (2*π) T C B) (ht : t ≤ T)
    (hnon : ∀ τ : ℝ, 2*C ≤ τ → w.meanFlux rot (2*π) τ B t ≤ 0) :
    ∀ θ ∈ Icc 0 (2*π), w.u t θ = 0 ∧ w.z t θ = 0 := by
  have hc : Continuous (w.u t) := hw.cu.comp (continuous_const.prodMk continuous_id)
  have hd : Continuous (w.uθ t) := hw.cuθ.comp (continuous_const.prodMk continuous_id)
  have he : Continuous (w.z t) := hw.cz.comp (continuous_const.prodMk continuous_id)
  have ha : Continuous (w.a t) := hw.ca.comp (continuous_const.prodMk continuous_id)
  have hb : 0 ≤ B := by linarith [H.const, H.convexity]
  have hp : 0 < 1 - B * exp t := by
    have hh := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ht) hb).trans H.small
    linarith
  let r := fun θ => ⟪w.u t θ, rot (w.uθ t θ)⟫ + ‖w.z t θ‖ ^ 2
  let s := fun θ => (1 - B * exp t) * w.a t θ * ‖w.u t θ‖ ^ 2
  have h₁ : Continuous r := by unfold r; fun_prop
  have h₂ : Continuous s := by unfold s; fun_prop
  have ha' (θ) (hθ : θ ∈ Icc 0 (2*π)) : 0 < w.a t θ :=
    lt_of_lt_of_le (by norm_num) (H.coeff t ht θ hθ).1
  have h₃ (θ) (hθ : θ ∈ Icc 0 (2*π)) : 0 ≤ s θ :=
    mul_nonneg (mul_pos hp (ha' θ hθ)).le (sq_nonneg _)
  have hi (τ) (hτ : 2*C ≤ τ) : (∫ θ in (0:ℝ)..2*π, r θ + τ*s θ) ≤ 0 := by
    refine le_trans (le_of_eq ?_) (hnon τ hτ)
    apply intervalIntegral.integral_congr
    intro θ _
    unfold flux Cylinder.slope r s
    ring
  have hu' (θ) (hθ : θ ∈ Icc 0 (2*π)) : w.u t θ = 0 := by
    have hy := affine_circle (by positivity) h₁ h₂ h₃ hi θ hθ
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp hy).resolve_left (mul_pos hp (ha' θ hθ)).ne'))
  intro θ hθ
  refine ⟨hu' θ hθ, ?_⟩
  by_contra hn
  have hy (y) (hy : y ∈ Icc 0 (2*π)) : r y + (2*C) * s y = ‖w.z t y‖ ^ 2 := by
    simp [r, s, hu' y hy]
  have hx : 0 < (∫ y in (0:ℝ)..2*π, r y + (2*C)*s y) := by
    apply intervalIntegral.integral_pos (by positivity)
      (show Continuous (fun y => r y + (2*C)*s y) from h₁.add (continuous_const.mul h₂)).continuousOn
    · intro y hh
      rw [hy y (Ioc_subset_Icc_self hh)]
      exact sq_nonneg _
    · exact ⟨θ, hθ, by rw [hy θ hθ]; exact pow_pos (norm_pos_iff.mpr hn) _⟩
  exact hx.not_ge (hi _ le_rfl)

end TruthMines.Results.ErnstFiberRigidity
end
