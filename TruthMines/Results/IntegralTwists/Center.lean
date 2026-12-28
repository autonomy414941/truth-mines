module

public import TruthMines.Core.NumberTheory.PowerFree.EulerSieve

/-!
# The centred coordinate

After cancelling the subleading coefficient, the discrepancy between
the absolute centred coordinate and the scaled n-th root of the
absolute polynomial value is O(1/root). This extra factor of a root
is what makes integral determinants useful.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

private lemma shifted_coeff {p : ℝ[X]} (hn : 2 ≤ p.natDegree) (b : ℝ) :
    (taylor (-b) p).coeff (p.natDegree-1) =
      p.coeff (p.natDegree-1) - p.natDegree*p.leadingCoeff*b := by
  have hd : (hasseDeriv (p.natDegree-1) p).natDegree < 2 := by
    have := natDegree_hasseDeriv_le p (p.natDegree-1); omega
  rw [taylor_coeff, eval_eq_sum_range' hd, sum_range_succ, sum_range_one,
    hasseDeriv_coeff,hasseDeriv_coeff,zero_add,show 1+(p.natDegree-1) = p.natDegree by omega,
    Nat.choose_symm (by omega : 1 ≤ p.natDegree), Nat.choose_one_right, Nat.choose_self,
    coeff_natDegree]
  push_cast
  ring

private lemma remainder {p : ℝ[X]} (hn : 2 ≤ p.natDegree) {b : ℝ}
    (hc : p.coeff (p.natDegree-1) = p.natDegree*p.leadingCoeff*b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x w : ℝ, 1 ≤ w → |x+b| ≤ w →
      |p.eval x - p.leadingCoeff*(x+b)^p.natDegree| ≤ B*w^(p.natDegree-2) := by
  let q := taylor (-b) p
  have hz : q.coeff (p.natDegree-1) = 0 := by unfold q; rw [shifted_coeff hn, hc, sub_self]
  refine ⟨∑ i ∈ range (p.natDegree-1), |q.coeff i|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x w hw h
  have he : q.eval (x+b) = p.eval x := by rw [taylor_eval]; ring_nf
  have hd : q.natDegree < p.natDegree+1 := by rw [natDegree_taylor]; omega
  have ht : q.coeff p.natDegree = p.leadingCoeff := coeff_taylor_natDegree ..
  have heq : p.eval x - p.leadingCoeff*(x+b)^p.natDegree =
      ∑ i ∈ range (p.natDegree-1), q.coeff i * (x+b)^i := by
    rw [← he, eval_eq_sum_range' hd, sum_range_succ, ht, add_sub_cancel_right]
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p.natDegree)]
    rw [sum_range_succ,hz,zero_mul,add_zero]
  rw [heq,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) h i).trans
    (pow_le_pow_right₀ hw (by have := mem_range.mp hi; omega))) (abs_nonneg _)

private lemma power_gap_left {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) {n : ℕ} (hn : 2 ≤ n) :
    |u-v| * u * u^(n-2) ≤ |u^n-v^n| := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu), mul_assoc, ← pow_succ',
    show n-2+1 = n-1 by omega, sub_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  refine le_trans (sub_le_sub_left ?_ _) (le_abs_self _)
  have he : v^n = v * v^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hu _) hv

private lemma root_gap {u v D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {n : ℕ} (hn : 2 ≤ n) (h : |u^n-v^n| ≤ D*(max 1 (max u v))^(n-2)) :
    |u-v| * max 1 (max u v) ≤ max 1 D := by
  rcases le_total (max u v) 1 with hm | hm
  · rw [max_eq_left hm, mul_one]
    obtain ⟨hu',hv'⟩ := max_le_iff.mp hm
    exact le_trans (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (le_max_left ..)
  rw [max_eq_right hm] at *
  apply le_trans _ (le_max_right ..)
  have hm' : 0 < max u v := zero_lt_one.trans_le hm
  apply le_of_mul_le_mul_right _ (pow_pos hm' (n-2))
  apply le_trans _ h
  rcases le_total u v with h' | h'
  · rw [max_eq_right h',abs_sub_comm u v,abs_sub_comm (u^n)]
    exact power_gap_left hu h' hn
  · rw [max_eq_left h']
    exact power_gap_left hv h' hn

theorem centred_estimate {p : ℝ[X]} (hn : 2 ≤ p.natDegree) {b : ℝ}
    (hc : p.coeff (p.natDegree-1) = p.natDegree*p.leadingCoeff*b) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x v : ℝ, 0 ≤ v → |p.eval x| = |p.leadingCoeff| * v^p.natDegree →
      abs (|x+b| - v) ≤ D ∧ abs (|x+b| - v) * v ≤ D := by
  obtain ⟨B,hB,h⟩ := remainder hn hc
  have hl := abs_pos.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
    (by omega : 0 < p.natDegree)))
  refine ⟨max 1 (B / |p.leadingCoeff|),le_max_left ..,?_⟩
  intro x v hv he
  let w := max 1 (max |x+b| v)
  have h₁ : 1 ≤ w := le_max_left ..
  have h₂ : |x+b| ≤ w := le_max_of_le_right (le_max_left ..)
  have h₃ : v ≤ w := le_max_of_le_right (le_max_right ..)
  have hu : abs (|x+b|^p.natDegree-v^p.natDegree) ≤ B / |p.leadingCoeff| * w^(p.natDegree-2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm, ← abs_of_pos hl, ← abs_mul,
      mul_sub, ← he, ← abs_pow, ← abs_mul]
    exact (abs_abs_sub_abs_le_abs_sub ..).trans (by rw [abs_sub_comm]; exact h x w h₁ h₂)
  have hd := root_gap (abs_nonneg _) hv hn hu
  exact ⟨(le_mul_of_one_le_right (abs_nonneg _) h₁).trans hd,
    (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)).trans hd⟩

end IntegralTwists
