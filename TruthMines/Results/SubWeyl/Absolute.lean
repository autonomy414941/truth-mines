module

public import TruthMines.Results.SubWeyl.Units

/-!
# Absolute summability before analytic continuation

For real part greater than one the uncentered double series converges
absolutely by a direct count on the real quadratic lattice.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SubWeyl

open Filter Topology Real Set MeasureTheory

variable (A : Angle) {u : ℝ} (hu : 1 < u) (j : ℤ) (s : ℂ)

def rawTerm (n : ℕ) (z : Points) :=
  absPower (second u j s) (u^n) * weight A (unitFrame u n)
    (mellinWindow (band hu) (first u j s)) (mellinWindow (band hu) (second u j s)) z

private theorem raw_zero (n : ℕ) (z : Points) (hz : z ∉ nodes A hu n) :
    ‖rawTerm A hu j s n z‖ = 0 := by
  rw [rawTerm,weight_vanish A hu _ _ n z hz,mul_zero,norm_zero]

theorem raw_summable (hs : 1 < s.re) :
    Summable (Function.uncurry (rawTerm A hu j s)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  constructor
  · exact fun n => summable_of_ne_finset_zero (raw_zero A hu j s n)
  have hf := (band_shape hu).window (first u j s)
  have hg := (band_shape hu).window (second u j s)
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨D,hD⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  have hc := (norm_nonneg _).trans (hC 0)
  have hd := (norm_nonneg _).trans (hD 0)
  have hM := (geom_summable hu (sub_neg.mpr hs)).mul_left (6*C*D)
  refine hM.of_nonneg_of_le (fun n => tsum_nonneg fun z => norm_nonneg _) ?_
  intro n
  change (∑' z, ‖rawTerm A hu j s n z‖) ≤ _
  rw [tsum_eq_sum (raw_zero A hu j s n)]
  have hp := pow_pos (zero_lt_one.trans hu) n
  have hv := (nodes A hu n).sum_le_card_nsmul (fun z => ‖rawTerm A hu j s n z‖)
    ((u^n)^(-s.re)*(C*D)) (fun z _ => by
      rw [rawTerm,norm_mul,scalar_norm hu,weight,norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hC _) (hD _) (norm_nonneg _) hc)
        (Real.rpow_nonneg hp.le _))
  rw [nsmul_eq_mul] at hv
  refine (hv.trans (mul_le_mul_of_nonneg_right (nodes_count A hu n) (by positivity))).trans_eq ?_
  rw [← geom_power hu,sub_eq_add_neg,Real.rpow_add hp,Real.rpow_one]
  ring

/-- Full phase and Dirichlet weight at the unscaled point. -/
def unitWeight (d u : ℝ) (j : ℤ) (s : ℂ) (z : Points) :=
  absPower (first u j s) (line d z) * absPower (second u j s) (line (-d) z)

def withBand (z : Points) := (band hu (line A.d z):ℂ) * unitWeight A.d u j s z

theorem raw_split (n : ℕ) (z : Points) :
    rawTerm A hu j s n z = ↑(band hu (line (-A.d) z/u^n))*withBand A hu j s z := by
  have hy : (unitFrame u n).y A z = line (-A.d) z/u^n := rfl
  have hx : (unitFrame u n).x A z = line A.d z := div_one _
  rw [rawTerm,weight,hx,hy,mellinWindow,mellinWindow,withBand,unitWeight]
  by_cases ht : line (-A.d) z = 0
  · simp [ht,band]
  rw [absPower_div _ ht (pow_pos (zero_lt_one.trans hu) n).ne']
  have h := absPower_ne (second u j s) (u^n)
  field_simp

theorem raw_fiber (z : Points) :
    HasSum (fun n => rawTerm A hu j s n z) (withBand A hu j s z) := by
  simp only [raw_split]
  by_cases hb : band hu (line A.d z) = 0
  · simp [withBand,hb,hasSum_zero]
  have hx : |line A.d z| ≤ 1 := le_of_not_gt fun h => hb (band_out hu h.le)
  have hn : z ≠ 0 := by
    rintro rfl
    exact hb (by simp [band])
  have hy : 1 ≤ |line (-A.d) z| :=
    (A.sep z hn).trans (mul_le_of_le_one_left (abs_nonneg _) hx)
  simpa only [Complex.ofReal_one,one_mul] using
    (Complex.hasSum_ofReal.mpr (band_telescope hu hy)).mul_right (withBand A hu j s z)


end TruthMines.Results.SubWeyl
