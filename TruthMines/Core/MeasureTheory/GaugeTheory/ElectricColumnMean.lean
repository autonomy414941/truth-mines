module

public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# A moment inequality for spectral column weights

For integer times at least two, use Jensen at half the time and
Cauchy on the resulting sum. Only a second moment of the column
weights is required, including at odd time.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

variable {ι : Type*} {t : ℕ}

private theorem half_time {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x^((n:ℝ)/2))^2 = x^n := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem mean_power (s : Finset ι) {w r : ι → ℝ} (ht : 2 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i ∈ s, w i * r i)^t ≤ (∑ i ∈ s, w i)^(t-2) *
      (∑ i ∈ s, w i^2) * (∑ i ∈ s, r i^t) := by
  let D := ∑ i ∈ s, w i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => hw i)
  rcases hD.eq_or_lt with h|h
  · have hw₀ := (Finset.sum_eq_zero_iff_of_nonneg (s := s) (fun i _ => hw i)).mp h.symm
    have h₀ : (∑ i ∈ s, w i * r i) = 0 := Finset.sum_eq_zero
      (fun i hi => by rw [hw₀ i hi,zero_mul])
    rw [h₀,zero_pow (by omega)]
    exact mul_nonneg (mul_nonneg (pow_nonneg hD _)
      (Finset.sum_nonneg (fun i _ => sq_nonneg _))) (Finset.sum_nonneg
        (fun i _ => pow_nonneg (hr i) _))
  let y (i : ι) := r i ^ ((t:ℝ)/2)
  have hJ : ((∑ i ∈ s, w i * r i) / D)^((t:ℝ)/2) ≤ (∑ i ∈ s, w i * y i) / D := by
    have h₁ : ∑ i ∈ s, w i / D = 1 := by
      rw [show (1:ℝ) = D/D from (div_self h.ne').symm]
      simp only [D, div_eq_mul_inv, Finset.sum_mul]
    have h₂ : 1 ≤ (t:ℝ)/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
      exact_mod_cast ht
    have H := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / D) r
      (fun i _ => div_nonneg (hw i) h.le) h₁ (fun i _ => hr i) h₂
    simp only [div_mul_eq_mul_div] at H
    simpa only [y, div_eq_mul_inv, Finset.sum_mul] using H
  have hA := div_nonneg (Finset.sum_nonneg (s := s) (fun i _ => mul_nonneg (hw i) (hr i))) h.le
  have hm := pow_le_pow_left₀ (Real.rpow_nonneg hA _) hJ 2
  rw [half_time hA, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hm
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s w y
  have hy (i : ι) : y i^2 = r i^t := half_time (hr i) t
  simp only [hy] at hc
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  refine hm.trans ((mul_le_mul_of_nonneg_right hc (pow_nonneg h.le t)).trans ?_)
  change _ ≤ D^(t-2) * _ * _ * D^2
  rw [show D^t = D^(t-2)*D^2 from by rw [← pow_add,Nat.sub_add_cancel ht]]
  exact le_of_eq (by ring)

theorem sum_power {w r : ι → ℝ} {W B S A : ℝ} (ht : 2 ≤ t)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hw₁ : ∀ s : Finset ι, (∑ i ∈ s, w i) ≤ W)
    (hw₂ : ∀ s : Finset ι, (∑ i ∈ s, w i^2) ≤ B)
    (hr₁ : ∀ s : Finset ι, (∑ i ∈ s, r i^t) ≤ S)
    (ha : HasSum (fun i => w i * r i) A) :
    A^t ≤ W^(t-2) * B * S := by
  have hW : 0 ≤ W := by simpa using hw₁ ∅
  have hB : 0 ≤ B := by simpa using hw₂ ∅
  apply le_of_tendsto (ha.pow t)
  refine Filter.Eventually.of_forall fun s => (mean_power s ht hw hr).trans ?_
  exact mul_le_mul (mul_le_mul
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i) (hw₁ s) _)
    (hw₂ s) (Finset.sum_nonneg fun i _ => sq_nonneg _) (pow_nonneg hW _))
    (hr₁ s) (Finset.sum_nonneg fun i _ => pow_nonneg (hr i) _) (by positivity)

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
