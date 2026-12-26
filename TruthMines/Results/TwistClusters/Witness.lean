module

public import TruthMines.Results.TwistClusters.Solution
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Checking the central-order specialization of the cluster theorem

Take the singleton containing 1/2, then sum the resulting tail.
The order is that of the completed function, including multiple zeros.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistClusters.Witness

open HybridDensity Finset
open scoped Classical

private theorem sum_tail {ι : Type*} {S : Finset ι} {B c : ℝ} (hc : 0 < c) (hb : 0 ≤ B)
    (m : ι → ℕ) (h : ∀ k : ℕ, 1 ≤ k →
      ((S.filter fun i => m i = k).card : ℝ) ≤ B * Real.exp (-c*k)) :
    (∑ i ∈ S, (Real.exp (c/2 * m i) - 1)) ≤ B * (1-Real.exp (-(c/2)))⁻¹ := by
  have hh : Real.exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_lt_one (Real.exp_pos _).le hh
  rw [← sum_fiberwise_of_maps_to (t := S.image m) (g := m) (fun i hi => mem_image_of_mem m hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hg.summable.sum_le_tsum (S.image m) (fun _ _ => by positivity) |>.trans_eq hg.tsum_eq) hb)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  let U := S.filter fun i => m i = k
  have he : (∑ i ∈ U, (Real.exp (c/2 * m i) - 1)) =
      U.card * (Real.exp (c/2 * k) - 1) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [he]
  rcases eq_or_ne k 0 with rfl|hk
  · simpa using hb
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg U.card)).trans ?_
  refine (mul_le_mul_of_nonneg_right (h k (Nat.one_le_iff_ne_zero.mpr hk)) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,← Real.exp_nat_mul]
  exact le_of_eq (by ring_nf)

/-- In degrees two and three the exponential moment of central orders,
with the zero-order term subtracted, is bounded on the full family scale. -/
theorem centralOrders {d : ℕ} (hd : 2 ≤ d) (hd' : d ≤ 3) (F : Family d)
    (hf : F.Admissible) (hA : ∃ A : ℝ, 1 ≤ A ∧ PrimeBound F A) :
    ∃ c C Q₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ Q₀ ∧
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ S : Finset Twist,
      (∀ x ∈ S, x ∈ F.twists ∧ (x.q : ℝ) ≤ Q) →
      (∑ x ∈ S, (Real.exp (c * analyticOrderNatAt (F.Λ x) (1/2 : ℂ)) - 1)) ≤ C * Q^2 := by
  obtain ⟨c,C,Q₀,hc,hC,hQ₀,h⟩ :=
    exponentialTail d hd F hf hA 0 (1/4) le_rfl (by norm_num)
      (by have : (d:ℝ) ≤ 3 := by exact_mod_cast hd'
          linarith)
  have he : Real.exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp := sub_pos.mpr he
  refine ⟨c/2,C*(1-Real.exp (-(c/2)))⁻¹,Q₀,by positivity,by positivity,hQ₀,?_⟩
  intro Q hQ S hS
  have hL := Real.log_pos (by linarith : 1 < Q)
  rw [mul_right_comm C]
  refine sum_tail hc (by positivity) (fun x => analyticOrderNatAt (F.Λ x) (1/2 : ℂ)) ?_
  intro k hk
  have h' := h Q hQ 0 (1/2) (by simp) le_rfl (by norm_num) k hk
  simp only [sub_self,mul_zero,zero_mul,zero_sub,← neg_mul] at h'
  apply h'
  intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  have hn : analyticOrderNatAt (F.Λ x) (1/2 : ℂ) ≠ 0 := by rw [hm];omega
  refine ⟨(hS x hx).1,(hS x hx).2,{(1/2 : ℂ)},?_,by rw [sum_singleton,hm]⟩
  intro z hz
  obtain rfl := mem_singleton.mp hz
  refine ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero hn,?_,?_,?_⟩
  · simp
  · norm_num
  simp only [Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero,abs_zero]
  exact le_min zero_le_one (by positivity)

end TruthMines.Results.TwistClusters.Witness
