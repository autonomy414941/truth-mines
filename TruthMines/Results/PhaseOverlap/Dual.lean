module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Recovering a density from quadratic tests

Work with a single dominating measure. Test by truncations of the ratio
of the positive excess to the reference density. This also detects any
excess on the zero set of the reference density.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace TruthMines.PhaseOverlap

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
    {a b u : X → ℝ≥0∞} {B : ℝ≥0∞}

private lemma ratio_le (d u : ℝ≥0∞) : u * (d / u) ≤ d := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases ht : u = ∞
  · simp [ht]
  exact (ENNReal.mul_div_cancel hu ht).le

private lemma finite_test {f : X → ℝ≥0∞} {n : ℕ} (h : ∀ x, f x ≤ n)
    (ha : (∫⁻ x, a x ∂m) ≠ ∞) : (∫⁻ x, a x * f x ∂m) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun x => a x * n) fun x =>
    mul_le_mul_right (h x) (a x))
  rw [lintegral_mul_const' _ _ (by finiteness)]
  exact ENNReal.mul_ne_top ha (by finiteness)

private lemma cancel_test {p q r : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hr : r ≤ q) (h : 2 * (p + q) ≤ 2 * p + r + B) : q ≤ B := by
  rw [mul_add, add_assoc] at h
  have h' := ENNReal.le_of_add_le_add_left (by finiteness) h
  rw [two_mul] at h'
  exact ENNReal.le_of_add_le_add_left hq (h'.trans (add_le_add_left hr B))

lemma density_of_tests (ha : Measurable a) (hb : Measurable b) (hu : Measurable u)
    (ha' : (∫⁻ x, a x ∂m) ≠ ∞) (hb' : (∫⁻ x, b x ∂m) ≠ ∞) (hu' : (∫⁻ x, u x ∂m) ≠ ∞)
    (ht : ∀ f : X → ℝ≥0∞, Measurable f → 2 * (∫⁻ x, a x * f x ∂m) ≤
      2 * (∫⁻ x, b x * f x ∂m) + (∫⁻ x, u x * f x ^ 2 ∂m) + B)
    (hB : B < ∞) :
    ∃ H : X → ℝ≥0∞, Measurable H ∧ (∫⁻ x, u x * H x ^ 2 ∂m) ≤ B ∧
      ∀ᵐ x ∂m, a x = min (a x) (b x) + u x * H x := by
  let d x := a x - b x
  let H x := d x / u x
  have hd : Measurable d := ha.sub hb
  have hh : Measurable H := hd.div hu
  let f (n : ℕ) (x : X) := min (n : ℝ≥0∞) (H x)
  have hf (n : ℕ) : Measurable (f n) := measurable_const.min hh
  have hsq (x : X) {t : ℝ≥0∞} (h : t ≤ H x) : u x * t ^ 2 ≤ d x * t := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_left ((mul_le_mul_right h (u x)).trans (ratio_le _ _)) t
  have hd' : (∫⁻ x, d x ∂m) ≠ ∞ :=
    ne_top_of_le_ne_top ha' (lintegral_mono fun _ => tsub_le_self)
  have htest (n : ℕ) : (∫⁻ x, d x * f n x ∂m) ≤ B := by
    have hc (x : X) : f n x ≤ n := min_le_left _ _
    have he (x : X) : a x * f n x = b x * f n x + d x * f n x := by
      by_cases h : b x ≤ a x
      · rw [← add_mul, add_comm, tsub_add_cancel_of_le h]
      have hzero : d x = 0 := tsub_eq_zero_of_le (le_of_not_ge h)
      have hz : f n x = 0 := by simp [f, H, hzero]
      simp [hz]
    have ht' := ht (f n) (hf n)
    simp_rw [he] at ht'
    rw [lintegral_add_left (show Measurable fun x => b x * f n x from hb.mul (hf n))] at ht'
    exact cancel_test (finite_test hc hb') (finite_test hc hd')
      (lintegral_mono fun x => hsq x (min_le_right _ _)) ht'
  have hcost : (∫⁻ x, d x * H x ∂m) ≤ B := by
    have hi (x : X) : d x * H x = ⨆ n, d x * f n x := by
      rw [← ENNReal.mul_iSup]
      have hs : (⨆ n, f n x) = H x := by
        change (⨆ n : ℕ, (n : ℝ≥0∞) ⊓ H x) = H x
        rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
      rw [hs]
    simp_rw [hi]
    rw [lintegral_iSup (f := fun n x => d x * f n x) (fun n => hd.mul (hf n)) (fun i j hij x =>
      mul_le_mul_right (min_le_min (Nat.cast_le.mpr hij) le_rfl) (d x))]
    exact iSup_le htest
  refine ⟨H, hh, (lintegral_mono fun x => hsq x (le_refl _)).trans hcost, ?_⟩
  have hdH : Measurable fun x => d x * H x := hd.mul hh
  filter_upwards [ae_lt_top hu hu', ae_lt_top hdH (hcost.trans_lt hB).ne] with x hx hx'
  have he : u x * H x = d x := by
    by_cases hz : u x = 0
    · by_cases h : d x = 0
      · simp [hz, h]
      simp [H, hz, ENNReal.div_zero h, ENNReal.mul_top h] at hx'
    exact ENNReal.mul_div_cancel hz hx.ne
  rw [he]
  rcases le_total (a x) (b x) with h|h
  · rw [min_eq_left h, show d x = 0 from tsub_eq_zero_of_le h, add_zero]
  rw [min_eq_right h, add_comm, tsub_add_cancel_of_le h]

end TruthMines.PhaseOverlap
