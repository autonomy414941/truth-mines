module

public import TruthMines.Results.CuspidalDensity.Jensen
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Summing poles over ordinates with their analytic orders -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

open scoped Classical

variable {ι : Type} {B : Family ι} {T p e δ H σ A K : ℝ} {M : ℕ} {S : Finset (ι × ℂ)}

def windowFactor : ℝ := 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

private theorem summable_weights : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
  simpa using (summable_nat_add_iff 1).mpr hs

theorem windowFactor_nonneg : 0 ≤ windowFactor :=
  mul_nonneg (by norm_num) (tsum_nonneg (fun n => by positivity))

theorem weighted_rows (B : Family ι) (hK : 0 ≤ K)
    (h : ∀ i v, ∑ z ∈ windowSet S i v, B.order z ≤ K) (i : ι) (t : ℝ) :
    ∑ z ∈ S.filter (fun z => z.1 = i), B.order z / (1 + |t - z.2.im|) ^ 2 ≤
      windowFactor * K := by
  let d (z : ι × ℂ) := ⌊|t - z.2.im|⌋₊
  let U := S.filter (fun z => z.1 = i)
  let J (n : ℕ) := U.filter (fun z => d z = n)
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hcard (n : ℕ) : ∑ z ∈ J n, B.order z ≤ 2 * K := by
    have hsub : J n ⊆ windowSet S i (t - n) ∪ windowSet S i (t + n) := by
      intro z hz
      obtain ⟨hzU, hdn⟩ := mem_filter.mp hz
      obtain ⟨hzS, hzi⟩ := mem_filter.mp hzU
      have hu : |t - z.2.im| < (n : ℝ) + 1 := hdn ▸ Nat.lt_floor_add_one _
      have hv : (n : ℝ) ≤ |t - z.2.im| := hdn ▸ Nat.floor_le (abs_nonneg _)
      apply mem_union.mpr
      rcases le_total z.2.im t with ht | ht
      · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hu hv
        exact .inl (mem_filter.mpr ⟨hzS, hzi, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hu hv
        exact .inr (mem_filter.mpr ⟨hzS, hzi, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => B.order_nonneg z)).trans
    have hu := sum_union_inter (s₁ := windowSet S i (t - n)) (s₂ := windowSet S i (t + n))
      (f := B.order)
    have hi : 0 ≤ ∑ z ∈ windowSet S i (t - n) ∩ windowSet S i (t + n), B.order z :=
      sum_nonneg fun z _ => B.order_nonneg z
    linarith [h i (t - n), h i (t + n)]
  have hblock (n : ℕ) : (∑ z ∈ J n, B.order z / (1 + |t - z.2.im|) ^ 2) ≤ 2 * K * f n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard n) (by unfold f; positivity))
    rw [sum_mul]
    refine sum_le_sum fun z hz => ?_
    have he := (mem_filter.mp hz).2
    have hle : (n : ℝ) ≤ |t - z.2.im| := he ▸ Nat.floor_le (abs_nonneg _)
    have := B.order_nonneg z
    rw [show f n = 1 / (1 + (n : ℝ)) ^ 2 by unfold f; rw [add_comm (n : ℝ)],
      ← mul_div_assoc, mul_one]
    gcongr
  change (∑ z ∈ U, _) ≤ _
  rw [← sum_fiberwise_of_maps_to (t := U.image d) (g := d) (fun z hz => mem_image_of_mem d hz)]
  refine (sum_le_sum fun n _ => hblock n).trans ?_
  rw [← mul_sum]
  have hl := summable_weights.sum_le_tsum (U.image d) (fun n _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * K by positivity)).trans
    (le_of_eq (by unfold windowFactor; ring))

def crowdFactor (A δ : ℝ) (M : ℕ) : ℝ := windowFactor *
  ((Real.log (4 ^ M * 2) + (A/2 + 2 * δ) / δ) / Real.log (30 / 29))

theorem crowdFactor_nonneg (hA : 0 ≤ A) (hδ : 0 < δ) (M : ℕ) : 0 ≤ crowdFactor A δ M := by
  have hh : 1 ≤ (4:ℝ) ^ M * 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  exact mul_nonneg windowFactor_nonneg
    (div_nonneg (add_nonneg (Real.log_nonneg hh) (by positivity)) (Real.log_nonneg (by norm_num)))

theorem crowd_factor (hT : 1 ≤ T) (hA : 0 ≤ A) (hδ : 0 < δ) (M : ℕ) :
    windowFactor * localBound A δ T M ≤ crowdFactor A δ M * T ^ δ := by
  have hT' : 0 < T := by linarith
  have hh : 1 ≤ (4:ℝ) ^ M * 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  rw [crowdFactor, localBound, mul_assoc windowFactor, div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ windowFactor_nonneg
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  rw [show T ^ (A/2+δ) * 4 ^ M * (2 * T ^ δ) = 4 ^ M * 2 * T ^ (A/2+2*δ) by
        rw [show A/2+2*δ = (A/2+δ)+δ by ring, Real.rpow_add hT' (A/2+δ) δ]; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hT', add_mul (Real.log _)]
  refine add_le_add (le_mul_of_one_le_right (Real.log_nonneg hh) (Real.one_le_rpow hT hδ.le)) ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hT'.le hδ) (by positivity)

theorem sum_residues (h : B.Valid T p e δ H M) (hT : 1 ≤ T) (he : 0 ≤ e)
    (hA : e ≤ A) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hσ : 1 / 2 ≤ σ)
    (hs : Box S H σ) (i : ι) (t : ℝ) :
    ∑ z ∈ S, B.order z * ‖B.g i z.1 1‖ / (1 + |t - z.2.im|) ^ 2 ≤
      T ^ δ * (crowdFactor A δ M * T ^ δ) := by
  have h0 := he.trans hA
  have hw := weighted_rows B (localBound_nonneg hT h0 hδ M)
    (jensen_window h hT he hA hδ hδ' hσ hs) i t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.trans (crowd_factor hT h0 hδ M)) (by positivity))
  rw [mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : z.1 = i
  · have := B.order_nonneg z
    rw [ite_eq_left hz, hz, ← mul_div_assoc, mul_comm (T^δ)]
    gcongr
    exact h.residue i
  simp [h.off i z.1 (Ne.symm hz),hz]

end TruthMines.Results.CuspidalDensity
