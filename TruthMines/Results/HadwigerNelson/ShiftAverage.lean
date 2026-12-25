module

public import TruthMines.Results.HadwigerNelson.ConsecutiveTargets
public import TruthMines.Results.HadwigerNelson.CircularEstimate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Averaging over row heights

The start-to-start separation has nearly constant derivative. Change
variables from height to separation before estimating the angular
coverage, so the estimate applies even to highly clustered directions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Function

namespace TruthMines.Results.HadwigerNelson

def separation (t : ℝ) : ℝ := π + arcsin t - arcsin (3 / 4 - t)

def speed (t : ℝ) : ℝ := 1 / run t + 1 / run (3 / 4 - t)

@[fun_prop] theorem continuous_separation : Continuous separation := by
  unfold separation
  fun_prop

theorem separation_deriv {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) :
    HasDerivAt separation (speed t) t := by
  have hf := (hasDerivAt_arcsin (x := t) (by linarith) (by linarith)).const_add π
  have hg := (hasDerivAt_arcsin (x := 3 / 4 - t) (by linarith) (by linarith)).comp t
    ((hasDerivAt_id' t).const_sub (3 / 4))
  have h := hf.sub hg
  rw [mul_neg, mul_one, sub_neg_eq_add] at h
  exact h

private theorem inv_run_upper {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) :
    1 / run t ≤ 10331 / 10000 + 487 / 1000 * (t - 1 / 4) := by
  have ht₀ := run_pos (by linarith : 0 ≤ t) (by linarith)
  have he : 968 / 1000 - 408 / 1000 * (t - 1 / 4) ≤ run t := by
    have hu : 4 * (t - 1 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hl : 968 / 1000 ≤ run (1 / 4) := by
      nlinarith [run_nonneg (1 / 4), run_sq (show (1/4:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num)]
    have hr := run_half (by norm_num : (0:ℝ) ≤ 1 / 2) le_rfl
    have h := (mix_mono hu hl hr).trans (mix_run_le hu (by constructor <;> norm_num)
      (by constructor <;> norm_num))
    rw [show mix (1/4) (1/2) (4*(t-1/4)) = t by unfold mix; ring] at h
    unfold mix at h
    linarith
  rw [div_le_iff₀ ht₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')]

theorem speed_bounds {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 1 / 2) :
    2157 / 1000 ≤ speed t ∧ speed t ≤ 2188 / 1000 := by
  unfold speed
  refine ⟨?_, by linarith [inv_run_upper ht ht',
    inv_run_upper (by linarith : 1 / 4 ≤ 3 / 4 - t) (by linarith)]⟩
  let z := 3 / 4 - t
  have hz : t + z = 3 / 4 := by unfold z; ring
  have ha := run_pos (by linarith : 0 ≤ t) (by linarith)
  have hb := run_pos (by linarith : 0 ≤ z) (by linarith)
  have hsum : run t + run z ≤ 18541 / 10000 := by
    nlinarith [run_sq (show t ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩),
      run_sq (show z ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩),
      sq_nonneg (run t - run z), sq_nonneg (t - z), congrArg (fun x => x ^ 2) hz]
  change _ ≤ 1 / run t + 1 / run z
  rw [div_add_div _ _ ha.ne' hb.ne', le_div_iff₀ (mul_pos ha hb)]
  nlinarith [sq_nonneg (run t - run z), mul_le_mul_of_nonneg_left hsum (add_pos ha hb).le]

/-- Rotate from one local coordinate convention to the other. -/
def sideCoord (rev : Bool) (w t : ℝ) : ℝ := if rev then w - t else t

@[fun_prop] theorem continuous_sideCoord (rev : Bool) (w : ℝ) : Continuous (sideCoord rev w) := by
  unfold sideCoord
  cases rev <;> simp <;> fun_prop

theorem sideCoord_mem (rev : Bool) {t : ℝ} (ht : 1/4 ≤ t) (ht' : t ≤ 3/8) :
    sideCoord rev (3/4) t ∈ Icc (1/4 : ℝ) (1/2) := by
  unfold sideCoord
  split <;> constructor <;> linarith

private theorem integrate_misses (S : Finset ℝ) {a b h B L : ℝ} (v : ℝ)
    (n : ℕ) (hB : 0 ≤ B) (hl : 0 ≤ L) (hfit : n = 0 ∨ B + (n+1:ℝ)*L ≤ h)
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a)) :
    (S.card * (h-B) - overlap S h + (n+1:ℝ)*overlap S B +
      (overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L - n*overlap S (2*B)) / 2) / (2188 / 1000) ≤
      ∫ t in a..b, misses S B (v - separation t) := by
  have hd : h ≤ separation b - separation a := by
    rcases hab.eq_or_lt with he | he
    · subst b; simpa using hs
    obtain ⟨c, ⟨hc, hc'⟩, h⟩ := exists_hasDerivAt_eq_slope separation speed he
      continuous_separation.continuousOn (fun t ht =>
        separation_deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
    rw [eq_div_iff (sub_pos.mpr he).ne'] at h
    rw [← h]
    exact hs.trans (mul_le_mul_of_nonneg_right
      (speed_bounds (ha.trans hc.le) (hc'.le.trans hb)).1 (sub_nonneg.mpr hab))
  have hi : IntervalIntegrable (misses S B) volume (v-separation b) (v-separation a) :=
    ii_of_bound (measurable_misses S measurable_const measurable_id) (abs_misses S B) _ _
  have hx := intervalIntegral.integral_mono_interval le_rfl (le_add_of_nonneg_right hh)
    (by linarith : v - separation b + h ≤ v - separation a)
    (Filter.Eventually.of_forall fun _ => misses_nonneg S B _) hi
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2188 / 1000)]
  refine ((misses_interval S _ n hh ht hB hl hfit).trans hx).trans ?_
  have hi' : IntervalIntegrable (fun t => misses S B (v - separation t)) volume a b :=
    ii_of_bound (by fun_prop) (fun _ => abs_misses ..) _ _
  have hk : ContinuousOn speed (uIcc a b) := by
    rw [uIcc_of_le hab]
    unfold speed
    apply ContinuousOn.add
    · exact continuousOn_const.div (by unfold run; fun_prop)
        (fun t ⟨hl, hr⟩ => (run_pos (by linarith) (by linarith)).ne')
    · exact continuousOn_const.div (by unfold run; fun_prop)
        (fun t ⟨hl, hr⟩ => (run_pos (by linarith) (by linarith)).ne')
  have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := separation) (f' := speed) (g := fun u => misses S B (v - u)) (a := a) (b := b)
    continuous_separation.continuousOn
    (by rw [min_eq_left hab, max_eq_right hab]
        exact fun t ht => separation_deriv (ha.trans ht.1.le) (ht.2.le.trans hb))
    (by rw [min_eq_left hab, max_eq_right hab]
        exact fun t ht => le_trans (by norm_num)
          (speed_bounds (ha.trans ht.1.le) (ht.2.le.trans hb)).1)
  rw [intervalIntegral.integral_comp_sub_left] at hc
  rw [← hc, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on hab (hi'.mul_continuousOn hk) (hi'.mul_const _)
    (fun t ht => mul_le_mul_of_nonneg_left
      (speed_bounds (ha.trans ht.1) (ht.2.trans hb)).2 (misses_nonneg ..))

theorem average_misses (S : Finset ℝ) (rev : Bool) {a b h B L : ℝ} (v : ℝ)
    (n : ℕ) (hB : 0 ≤ B) (hl : 0 ≤ L) (hfit : n = 0 ∨ B + (n+1:ℝ)*L ≤ h)
    (ha : 1 / 4 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 8)
    (hh : 0 ≤ h) (ht : h ≤ turn)
    (hs : h ≤ 2157 / 1000 * (b-a)) :
    (S.card * (h-B) - overlap S h + (n+1:ℝ)*overlap S B +
      (overlap S ((n+1:ℝ)*L) - (n+1:ℝ)*overlap S L - n*overlap S (2*B)) / 2) / (2188 / 1000) ≤
      ∫ t in a..b, misses S B (v - separation (sideCoord rev (3/4) t)) := by
  cases rev
  · exact integrate_misses S v n hB hl hfit ha hab (by linarith) hh ht hs
  · simp only [sideCoord, ite_true]
    rw [intervalIntegral.integral_comp_sub_left (fun t => misses S B (v - separation t))]
    exact integrate_misses S v n hB hl hfit (by linarith) (by linarith) (by linarith) hh ht
      (by linarith)

end TruthMines.Results.HadwigerNelson
