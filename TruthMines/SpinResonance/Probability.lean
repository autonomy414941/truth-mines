module

public import TruthMines.SpinResonance.Bands

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open Set MeasureTheory
open scoped ENNReal

variable {K n : ℕ} {W : ℝ}

theorem shield_mass (hW : 512 ≤ W) (m : ℕ) :
    (lineLaw W m).real (shield W m) = (1/4)^m := by
  have hp : 0 < W := by linarith
  have h : (siteLaw W).real (Icc (W/2) W) = 1/4 := by
    rw [siteLaw_interval hp (by linarith) le_rfl (by linarith)]
    field_simp
    ring
  rw [shield, lineLaw, real_pi]
  simp [h]

theorem box_mass (hW : 512 ≤ W) (hs : 512*4^K ≤ W) (k : Fin n → Fin K) :
    (otherLaw W n).real (box W k) =
      (∏ i, scale (k i).val / (2*W)) *
        ((1/4)^buffer n * ((1/4)^buffer n * (1/(2*W)))) := by
  have hp : 0 < W := by linarith
  have h (i : Fin K) : (siteLaw W).real (band i.val) = scale i.val / (2*W) := by
    rw [band, siteLaw_interval hp (by linarith [scale_pos i.val]) (scale_max hs i)
      (by linarith [scale_pos i.val])]
    ring
  rw [box, otherLaw, measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
    shield_mass hW, lineLaw, real_pi, siteLaw_interval hp (by linarith) (by linarith) (by norm_num)]
  simp [h]

/-- Every box makes the same guaranteed contribution. The width lost in
tuning is canceled by the measure gained by widening the middle bands. -/
theorem box_weight (hW : 512 ≤ W) (hs : 512*4^K ≤ W) (k : Fin n → Fin K) :
    (otherLaw W n).real (box W k) * (width k / W) =
      1 / (65536 * W^2) * (1 / (2048*W))^n := by
  have hp : 0 < W := by linarith
  have h : (∏ i, scale (k i).val / (2*W)) * (∏ i, (4 * scale (k i).val)⁻¹) =
      (1 / (8*W))^n := by
    rw [← Finset.prod_mul_distrib]
    have he (i : Fin n) : scale (k i).val / (2*W) * (4 * scale (k i).val)⁻¹ = 1/(8*W) := by
      have hz := scale_pos (k i).val
      field_simp
      norm_num
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h' : (1/(2048*W))^n = (1/(8*W))^n * ((1/4)^2)^n * ((1/4)^2)^n := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  rw [box_mass hW hs, width, buffer, pow_add, pow_mul, h', ← h]
  ring

theorem trial_mass (hW : 512 ≤ W) (hs : 512*4^K ≤ W) (k : Fin n → Fin K) :
    1 / (65536 * W^2) * (1 / (2048*W))^n ≤ (fieldLaw W n).real (trial W k) := by
  have hp : 0 < W := by linarith
  obtain ⟨hl,hu⟩ := width_bounds k
  rw [← box_weight hW hs k]
  apply fiber_lower (box_measurable W k) (trial_measurable W k) (by positivity)
  intro p h
  obtain ⟨c,hc,he⟩ := strip_fiber p h.2.2.2 (width k)
  have he' : Icc (c-width k) (c+width k) ⊆ Prod.mk p ⁻¹' trial W k :=
    fun _ hy => ⟨h,he hy⟩
  apply le_trans _ (measureReal_mono he')
  rw [siteLaw_interval hp (by linarith [hc.1]) (by linarith [hc.2]) (by linarith)]
  exact le_of_eq (by ring)

/-- A fixed pair at distance n+1 works with probability at least this much. -/
def rate (W : ℝ) (K n : ℕ) : ℝ :=
  1 / (65536 * W^2) * ((K : ℝ) / (2048*W))^n

theorem scale_admissible (hs : 512*4^K ≤ W) : 512 ≤ W := by
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := K)]

theorem probability_lower (hs : 512*4^K ≤ W) (n : ℕ) :
    rate W K n ≤ (fieldLaw W n).real (success W K n) := by
  rw [success, measureReal_iUnion_fintype (trial_disjoint W) (trial_measurable W)]
  apply le_trans _ (Finset.sum_le_sum (fun k _ => trial_mass (scale_admissible hs) hs k))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, rate]
  rw [show (K : ℝ) / (2048*W) = K * (1 / (2048*W)) by ring, mul_pow]
  exact le_of_eq (by ring)

end TruthMines.SpinResonance
