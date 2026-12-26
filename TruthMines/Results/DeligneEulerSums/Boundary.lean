module

public import TruthMines.Results.DeligneEulerSums.PowerSeries

/-!
# Ordinary convergence at the circle

The coefficients have summable successive differences, including at a
leading index one. Multiplying partial sums by `1-z` gives a uniformly
convergent series and a vanishing remainder. Thus the usual ordered
partial sums and the radial limit agree at every boundary point except 1.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.DeligneEulerSums.Expansion

open TruthMines.Core.NumberTheory.Transcendence.MixedTate.Hoffman Confluence
open Filter Topology Finset

variable {w : List Bool} {z : ℂ}

theorem summable_div (w : List Bool) :
    Summable fun n : ℕ => coeff w n / ((n:ℂ)+1) := by
  apply Summable.of_norm_bounded_eventually (summable_major w.length)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  exact (div_le_div_of_nonneg_right (bound w n) (by positivity)).trans
    (div_le_div_of_nonneg_left (major_pos _ _).le (by positivity) (by linarith))

theorem variation (hw : w.getLast? ≠ some false) :
    Summable fun n : ℕ => coeff w (n+1) - coeff w n := by
  cases w with
  | nil =>
    rw [← summable_nat_add_iff 1]; simp [coeff]
  | cons b w =>
    cases b
    · have h : Summable (coeff (false::w)) := by
        apply Summable.of_norm_bounded (summable_major w.length)
        intro n
        have eq : coeff (false::w) n = coeff w n / (n:ℂ) := by simp [coeff,aux]
        rw [eq, norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (bound _ _) (by positivity)
      exact ((summable_nat_add_iff 1).mpr h).sub h
    · apply ((summable_div (true::w)).add (summable_div w)).neg.congr
      intro n
      have e := step hw n
      simp only [↓reduceIte, one_mul, grad] at e
      have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      field_simp
      linear_combination e

def delta (w : List Bool) (n : ℕ) (z : ℂ) :=
  (coeff w (n+1) - coeff w n) * z^(n+1)

theorem delta_bound (w : List Bool) (n : ℕ) (hz : ‖z‖ ≤ 1) :
    ‖delta w n z‖ ≤ ‖coeff w (n+1) - coeff w n‖ := by
  rw [delta, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

def boundary (w : List Bool) (z : ℂ) :=
  (coeff w 0 + ∑' n, delta w n z) / (1-z)

theorem continuous_boundary (hw : w.getLast? ≠ some false) (hz : ‖z‖ ≤ 1)
    (hne : z ≠ 1) :
    ContinuousWithinAt (boundary w) {u | ‖u‖ ≤ 1} z := by
  have hc : ContinuousOn (fun u => ∑' n, delta w n u) {u | ‖u‖ ≤ 1} :=
    continuousOn_tsum (fun n => by unfold delta; fun_prop) (variation hw).norm
      (fun n _ h => delta_bound w n h)
  exact (continuousWithinAt_const.add (hc z hz)).div
    (continuousWithinAt_const.sub continuousWithinAt_id) (sub_ne_zero.mpr hne.symm)

theorem parts (w : List Bool) (z : ℂ) (N : ℕ) :
    (∑ n ∈ range N, coeff w n * z^n) * (1-z) =
      coeff w 0 + ∑ n ∈ range N, delta w n z - coeff w N * z^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, add_mul, ih, delta, pow_succ]
    ring

theorem tendsto_partial (hw : w.getLast? ≠ some false) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    Tendsto (fun N => ∑ n ∈ range N, coeff w n * z^n) atTop (𝓝 (boundary w z)) := by
  have hv : Summable fun n => delta w n z :=
    Summable.of_norm_bounded (variation hw).norm fun n => delta_bound w n hz
  have he : Tendsto (fun n : ℕ => coeff w n * z^n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_major w.length)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (bound w n)
  have hh := (((hv.hasSum.tendsto_sum_nat.const_add (coeff w 0)).sub he).div_const (1-z))
  rw [sub_zero] at hh
  exact hh.congr fun N => by rw [← parts, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne.symm)]

theorem value_eq (hw : w.getLast? ≠ some false) (hz : ‖z‖ < 1) :
    value w z = boundary w z := by
  have ne : z ≠ 1 := by rintro rfl; simp at hz
  exact tendsto_nhds_unique (summable w hz).hasSum.tendsto_sum_nat
    (tendsto_partial hw hz.le ne)

theorem radial_lt (hz : ‖z‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ‖z * (t : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  exact (mul_le_of_le_one_left ht.1.le hz).trans_lt ht.2

theorem radial (hw : w.getLast? ≠ some false) (hz : ‖z‖ ≤ 1)
    (hne : z ≠ 1) :
    Tendsto (fun t : ℝ => value w (z*t)) (𝓝[<] 1) (𝓝 (boundary w z)) := by
  have h : Tendsto (fun t : ℝ => z * t) (𝓝[<] 1) (𝓝 z) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Iio 1) (x := (1:ℝ))).tendsto.const_mul z
  have ht : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have ht' : Tendsto (fun t : ℝ => z * t) (𝓝[<] 1) (𝓝[{u | ‖u‖ ≤ 1}] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, ht.mono fun _ h => (radial_lt hz h).le⟩
  exact ((continuous_boundary hw hz hne).tendsto.comp ht').congr'
    (ht.mono fun _ h => (value_eq hw (radial_lt hz h)).symm)

end TruthMines.Results.DeligneEulerSums.Expansion
