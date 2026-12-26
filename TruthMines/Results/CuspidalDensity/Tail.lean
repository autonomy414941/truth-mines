module

public import TruthMines.Results.CuspidalDensity.Joint

/-! # Uniform tail on the outer line of the functional equation -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open Finset Complex
open scoped ComplexConjugate

variable {q : Scale} {u v : ℕ → ℂ} {T δ N R : ℝ} {s : ℂ}

theorem term_tail (hδ : δ ≤ 1/4) (hN : 1 ≤ N) (hR : 2 ≤ R)
    (hs : R + 1/2 ≤ s.re) {a : Mode} (ha : a ∉ q.box N) :
    ‖pairTerm q u v s a‖ ≤
      N ^ (1-R) * (diagonalTerm q u δ a + diagonalTerm q v δ a) := by
  have hn : N ≤ (q.size a : ℝ) := le_of_not_ge (mt (q.mem_box _ _).mpr ha)
  have hb := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < N) hn (show 1-R ≤ 0 by linarith)
  have hw := Real.rpow_le_rpow_of_exponent_le (q.one_le a)
    (show -s.re ≤ 1-R + -(1+δ) by linarith)
  rw [Real.rpow_add (q.size_cast a)] at hw
  have hm := mass_pos a
  have hn0 : 0 ≤ N := by linarith
  rw [pair_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_basic _ _ _ _ _) (by positivity))
  rw [mul_left_comm (N ^ (1-R))]
  exact mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (by positivity)

theorem outer_tail (hu : Small q u δ T) (hv : Small q v δ T)
    (hδ : δ ≤ 1/4) (hN : 1 ≤ N) (hR : 2 ≤ R) (hs : R + 1/2 ≤ s.re)
    {z : ℂ} (hz : HasSum (pairTerm q u v s) z) :
    ‖z - initial q u v N s‖ ≤ N ^ (1-R) * (2 * T ^ δ) := by
  let f := fun a => if a ∈ q.box N then pairTerm q u v s a else 0
  have hf : HasSum f (initial q u v N s) := by
    have he : initial q u v N s = ∑ a ∈ q.box N, f a :=
      sum_congr rfl fun a ha => by simp only [f,ite_eq_left ha]
    rw [he]
    exact hasSum_sum_of_ne_finset_zero (fun a ha => by simp only [f,ite_eq_right ha])
  have h := hz.sub hf
  have hn : 0 ≤ N := by linarith
  have hg := (hu.1.add hv.1).mul_left (N ^ (1-R))
  have hb (a : Mode) : ‖pairTerm q u v s a - f a‖ ≤
      N ^ (1-R) * (diagonalTerm q u δ a + diagonalTerm q v δ a) := by
    by_cases ha : a ∈ q.box N
    · have hm := mass_pos a
      simp only [f, ite_eq_left ha, sub_self, norm_zero, diagonalTerm]
      positivity
    · simpa only [f,ite_eq_right ha,sub_zero] using term_tail (q := q) (u := u) (v := v) hδ hN hR hs ha
  have ha : Summable fun a => ‖pairTerm q u v s a - f a‖ :=
    Summable.of_nonneg_of_le (fun a => norm_nonneg _) hb hg
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum hb hg).trans ?_)
  simp only [tsum_mul_left, hu.1.tsum_add hv.1]
  exact mul_le_mul_of_nonneg_left (by linarith [hu.2,hv.2]) (by positivity)

/-- The width R is chosen once, uniformly for the family. The saving
pays for the entire factor on the far line, not just a bounded part. -/
theorem tail_cost {e : ℝ} (hT : 1 ≤ T)
    (hR : e / 2 + 3 * δ ≤ δ * R) :
    T ^ (e/2*R+δ) * ((T ^ (e/2+δ)) ^ (1-R) * (2 * T ^ δ)) ≤ 2 := by
  have ht : 0 < T := by linarith
  rw [← Real.rpow_mul ht.le]
  calc
    _ = 2 * T ^ ((e/2*R+δ) + (e/2+δ)*(1-R) + δ) := by
      conv_rhs => rw [Real.rpow_add ht, Real.rpow_add ht]
      ring
    _ ≤ 2 := mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith))

end TruthMines.Results.CuspidalDensity
