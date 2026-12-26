module

public import TruthMines.Results.HybridDensity.Gram
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# From local counts to row sums

Two unit windows suffice in each annulus of ordinates. Both windows are
taken for a single character, even in the hybrid sum.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open Finset
open scoped Classical

def windowMass {ι : Type*} (J : Finset ι) (x : ι → Twist) (t : ι → ℝ) (a : Twist) (v : ℝ) : ℝ :=
  ((J.filter fun j => x j = a ∧ |t j - v| ≤ 1).card : ℝ)

def rowConstant : ℝ := 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

private theorem summable_rows : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have hs := Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide)
  simpa using (summable_nat_add_iff 1).mpr hs

theorem rowConstant_nonneg : 0 ≤ rowConstant := by
  unfold rowConstant
  exact mul_nonneg (by norm_num) (tsum_nonneg (fun n => by positivity))

theorem crowd_le {ι : Type*} (J : Finset ι) (x : ι → Twist) (t : ι → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a v, windowMass J x t a v ≤ M) (j : ι) :
    crowd J x t j ≤ rowConstant * M := by
  let d (l : ι) := ⌊|t j - t l|⌋₊
  let S := J.filter (fun l => x j = x l)
  let W (v : ℝ) := J.filter (fun l => x l = x j ∧ |t l - v| ≤ 1)
  let WN (n : ℕ) := S.filter (fun l => d l = n)
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
  have hcard (n : ℕ) : ((WN n).card : ℝ) ≤ 2 * M := by
    have hsub : WN n ⊆ W (t j - n) ∪ W (t j + n) := by
      intro l hl
      obtain ⟨hlS, hdn⟩ := mem_filter.mp hl
      obtain ⟨hlJ, hxl⟩ := mem_filter.mp hlS
      have hu : |t j - t l| < (n : ℝ) + 1 := hdn ▸ Nat.lt_floor_add_one _
      have hv : (n : ℝ) ≤ |t j - t l| := hdn ▸ Nat.floor_le (abs_nonneg _)
      apply mem_union.mpr
      rcases le_total (t l) (t j) with ht | ht
      · rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hu hv
        exact .inl (mem_filter.mpr ⟨hlJ, hxl.symm, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · rw [abs_of_nonpos (sub_nonpos.mpr ht)] at hu hv
        exact .inr (mem_filter.mpr ⟨hlJ, hxl.symm, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [two_mul]
    exact (show ((WN n).card : ℝ) ≤ ((W (t j - n)).card : ℝ) + (W (t j + n)).card by
      exact_mod_cast hc).trans (add_le_add (h _ _) (h _ _))
  have hblock (n : ℕ) : (∑ l ∈ WN n, 1 / (1 + |t j - t l|) ^ 2) ≤ 2 * M * f n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcard n) (by unfold f; positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun l hl => ?_
    have he := (mem_filter.mp hl).2
    have hle : (n : ℝ) ≤ |t j - t l| := he ▸ Nat.floor_le (abs_nonneg _)
    unfold f
    rw [add_comm (n : ℝ)]
    gcongr
  unfold crowd
  rw [← sum_filter]
  change (∑ l ∈ S, _) ≤ _
  rw [← sum_fiberwise_of_maps_to (t := S.image d) (g := d) (fun l hl => mem_image_of_mem d hl)]
  refine (sum_le_sum fun n _ => hblock n).trans ?_
  rw [← mul_sum]
  have hle := summable_rows.sum_le_tsum (S.image d) (fun n _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * M by positivity)).trans
    (le_of_eq (by unfold rowConstant; ring))

end TruthMines.Results.HybridDensity

