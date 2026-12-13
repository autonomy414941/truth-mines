import TruthMines.AbcDensity.Summation
import TruthMines.AbcDensity.Tilt
import TruthMines.AbcCounting.Results

/-!
# Discarding excessively large repeated factors

At fixed main exponent D > 1, all tuples of repetitions of product
at most X have negligible total cardinality. A uniform estimate for
the ratio of the radical to the height takes care of the other points.
-/

open Filter Real Finset AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace AbcDensity

variable {a b c D X K r s : ℝ} {t : RawTriple}

def estimate (D r X : ℝ) := X^D * exp (r * scale (log X))

lemma estimate_pos (D r : ℝ) (hx : 0 < X) : 0 < estimate D r X := by
  unfold estimate
  positivity

lemma estimate_mono (D : ℝ) (hr : r ≤ s) (hx' : 0 < X) (hx : 1 < log X) :
    estimate D r X ≤ estimate D s X := by
  unfold estimate
  have hp := scale_pos hx
  gcongr

lemma area_le (ht : Admissible t) (hx : (t.2.2:ℝ) ≤ X) :
    area t ≤ X^2 := by
  have hh := ht.2.2.1
  have ha := (Nat.cast_le.mpr (show t.1 ≤ t.2.2 by omega)).trans hx
  have hb := (Nat.cast_le.mpr (show t.2.1 ≤ t.2.2 by omega)).trans hx
  rw [sq]
  exact mul_le_mul ha hb (by positivity) ((Nat.cast_nonneg _).trans ha)

lemma discarded_ratio {A : ℝ} (ht : Admissible t) (hx : (t.2.2:ℝ) ≤ X)
    (hv : X^2 ≤ A * (volume (repeats t):ℝ)) :
    (rad t:ℝ) ≤ A * t.2.2 := by
  have hv₀ := (cube_pos (in_cube ht hx))
  have hm : (0:ℝ) < volume (repeats t) :=
    Nat.cast_pos.mpr (mul_pos (mul_pos hv₀.1 hv₀.2.1) hv₀.2.2)
  apply le_of_mul_le_mul_left _ hm
  rw [← area_volume ht,← mul_assoc,mul_comm (volume (repeats t):ℝ)]
  exact mul_le_mul_of_nonneg_right ((area_le ht hx).trans hv) (Nat.cast_nonneg _)

/-- A set of possible repetition vectors with a bound for the points
outside it. This separates the arithmetic cutoff from the tilt. -/
def Coverage (D : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ X : ℝ in atTop, ∃ S : Finset RawTriple,
    S ⊆ cube ⌊X⌋₊ ∧ (#S:ℝ) ≤ estimate D r X ∧
    ∀ s : Finset RawTriple, (∀ t ∈ s, Admissible t ∧ (t.2.2:ℝ) ≤ X ∧ repeats t ∉ S) →
      (#s:ℝ) ≤ estimate D r X

theorem coverage_above (hD : 1 < D) : Coverage D := by
  intro r hr
  let ε := (D-1)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hC,hu⟩ := ratio_count he
  filter_upwards [eventually_gt_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    log_power_small 3 (sub_pos.mpr hD) (by norm_num : (0:ℝ) < 1/8),
    power_gap (show ε + 1 < D by unfold ε; linarith) C] with X hx hl hm hc
  have hp := zero_lt_one.trans hx
  have hh : X^D ≤ estimate D r X :=
    le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (mul_pos hr (scale_pos hl)).le)
  refine ⟨modest X,filter_subset _ _,(modest_card hx.le).trans (le_trans ?_ hh),?_⟩
  · rw [rpow_ofNat,rpow_sub hp,rpow_one,← mul_div_assoc,le_div_iff₀ hp] at hm
    have hu' := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + log X)
      (by linarith : 1 + log X ≤ 2*log X) 3
    linarith only [hm,mul_le_mul_of_nonneg_left hu' hp.le]
  · intro s hs
    refine (hu X X hx.le hp s ?_).trans (le_trans ?_ hh)
    · intro t ht
      obtain ⟨ha,hb,hc'⟩ := hs t ht
      refine ⟨ha,hb,discarded_ratio ha hb ?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun h =>
        hc' (mem_filter.mpr ⟨in_cube ha hb,h⟩))) hp.le
    · rw [rpow_add hp,rpow_one,← mul_assoc] at hc
      exact hc.le

end AbcDensity
