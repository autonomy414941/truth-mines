module

public import TruthMines.Results.AbcDensity.Scales

/-!
# Fitting the sieve into the height limit

For fixed positive exponents and positive D, the congruence lattice
has a fixed power of slack in all three directions and in its area.
This pays for a growing pool and the losses in the spacing estimate.
-/

@[expose] public section

open Filter Real TruthMines.Core.NumberTheory.AbcCounting

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {a b c σ C B : ℝ}

lemma choose_slack (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 1 < a+b+c) :
    ∃ σ : ℝ, 0 < σ ∧ 2*σ < a ∧ 2*σ < b ∧ 2*σ < c ∧ 9*σ < a+b+c-1 := by
  obtain ⟨σ,hσ,h⟩ := exists_between (lt_min (half_pos ha)
    (lt_min (half_pos hb) (lt_min (half_pos hc)
      (div_pos (sub_pos.mpr hd) (by norm_num : (0:ℝ) < 9)))))
  simp only [lt_min_iff] at h
  exact ⟨σ,hσ,by linarith,by linarith,by linarith,by linarith⟩

private lemma entry_margin (ha : 2*σ < a) :
    ∀ᶠ X : ℝ in atTop, 16 * X^σ * (107^2 * X^(1-a) * X^σ) ≤ X := by
  filter_upwards [power_gap (by linarith : σ+(1-a)+σ < (1:ℝ)) (16*107^2),
    eventually_gt_atTop (0:ℝ)] with X hh hx
  rw [rpow_one,rpow_add hx,rpow_add hx] at hh
  exact le_of_eq_of_le (by ring) hh.le

private lemma area_margin (hd : 3*σ < a+b+c-1) :
    ∀ᶠ X : ℝ in atTop, 8 * (factor * X^(3-(a+b+c)) * (X^σ)^3) ≤ X^2 := by
  filter_upwards [power_gap (by linarith : (3-(a+b+c))+(σ+σ+σ) < (2:ℝ))
    (8*factor),eventually_gt_atTop (0:ℝ)] with X hh hx
  rw [rpow_two,rpow_add hx,rpow_add hx (σ+σ) σ,rpow_add hx] at hh
  exact le_of_eq_of_le (by ring) hh.le

private lemma cost_margin (hd : 9*σ < a+b+c-1) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      1024 * C * (X^σ)^2 * X^σ * (107^3 * (X^σ)^3) *
        (factor * X^(3-(a+b+c)) * (X^σ)^3) ≤ X^2 := by
  filter_upwards [power_gap (by linarith : (3-(a+b+c))+(σ*9) < (2:ℝ))
    (1024*C*107^3*factor),eventually_gt_atTop (0:ℝ)] with X hh hx
  rw [rpow_two,rpow_add hx,show X^(σ*9) = (X^σ)^9 by
    rw [rpow_mul hx.le,rpow_ofNat]] at hh
  exact le_of_eq_of_le (by ring) hh.le

theorem capacity_limit (hσ : 0 < σ) (ha : 2*σ < a) (hb : 2*σ < b) (hc : 2*σ < c)
    (hd : 9*σ < a+b+c-1) (hC : 0 < C) (hl : Lower σ C) (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop, Capacity a b c X (X^σ) ((log X)^B*log X) σ C := by
  have hf := factor_pos
  filter_upwards [entry_margin ha,entry_margin hb,entry_margin hc,
    area_margin (by linarith : 3*σ < a+b+c-1),cost_margin hd C,
    log_power_small (B+1) hσ zero_lt_one,eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 1] with X h₁ h₂ h₃ h₄ h₅ hz hx ht
  have hx' := zero_lt_one.trans hx
  have hl' := zero_lt_one.trans_le ht
  rw [rpow_add hl',rpow_one,one_mul] at hz
  have hz' := one_le_rpow ht hB.le
  exact ⟨hx.le,one_le_mul_of_one_le_of_one_le hz' ht,by positivity,hC,hl,
    le_trans (by gcongr) h₁,le_trans (by gcongr) h₂,le_trans (by gcongr) h₃,h₄,
    le_trans (by gcongr) h₅⟩

end TruthMines.Results.AbcDensity
