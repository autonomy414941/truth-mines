module

public import TruthMines.Results.TwistDisks.Orthogonality
public import Mathlib.Analysis.PSeries

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Many primitive characters

If a nonnegative counting function is at most quadratic and its
divisor sum has quadratic mass, the function itself has quadratic
mass. Apply this twice, first to the totient and then to the number
of primitive characters.
-/

open Filter

private def large (a : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c * (N:ℝ)^2 ≤ ∑ d ∈ Icc 1 N, (a d:ℝ)

private theorem divisor_lower {a b : ℕ → ℕ} (ha : ∀ n, a n ≤ n)
    (hab : ∀ n, (∑ d ∈ n.divisors, a d) = b n) (hb : large b) : large a := by
  obtain ⟨c,hc,hb⟩ := hb
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2)) _ (ge_mem_nhds (by positivity : 0 < c/2))
  let A (N : ℕ) := ∑ d ∈ Icc 1 N, (a d:ℝ)
  have hu (N : ℕ) : A N ≤ (N:ℝ)^2 := by
    refine (sum_le_card_nsmul (Icc 1 N) (fun d => (a d:ℝ)) (N:ℝ)
      (fun d hd => Nat.cast_le.mpr ((ha d).trans (mem_Icc.mp hd).2))).trans ?_
    simp [Nat.card_Icc,nsmul_eq_mul,sq]
  have hM : Monotone A := fun _ _ h => sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right h) (fun _ _ _ => by positivity)
  refine ⟨(c/2)/(S.card+1),by positivity,fun N => ?_⟩
  have he : c*(N:ℝ)^2 ≤ ∑ r ∈ Icc 1 N, A (N/r) := by
    refine (hb N).trans (le_of_eq ?_)
    unfold A
    rw [← sum_pairs N (fun _ d => (a d:ℝ))]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.sum_divisorsAntidiagonal' (fun _ y => (a y:ℝ)),← hab]
    simp
  rw [← sum_filter_add_sum_filter_not _ (fun r => r ∈ S)] at he
  have hs : (∑ r ∈ Icc 1 N with r ∈ S, A (N/r)) ≤ (S.card+1:ℝ) * A N := by
    refine (sum_le_card_nsmul _ _ (A N) (fun r _ => hM (Nat.div_le_self _ _))).trans ?_
    rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold A; positivity)
    exact (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))).trans
      (le_add_of_nonneg_right zero_le_one)
  let U := (Icc 1 N).filter (fun r => r ∉ S)
  have ht : (∑ r ∈ U, 1/(r:ℝ)^2) ≤ c/2 :=
    hS U (disjoint_left.mpr fun _ h => (mem_filter.mp h).2)
  have ht' : (∑ r ∈ U, A (N/r)) ≤ (N:ℝ)^2 * (c/2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun r _ => (hu (N/r)).trans ?_
    rw [mul_one_div,← div_pow]
    exact pow_le_pow_left₀ (by positivity) Nat.cast_div_le _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change _ ≤ A N * _
  linarith

private theorem id_large : large (fun n => n) := by
  refine ⟨1/2,by norm_num,fun N => ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1)]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem cardinality :
    ∃ c : ℝ, 0 < c ∧ ∀ Q : ℝ, 2 ≤ Q → c * Q^2 ≤ ((family Q).card : ℝ) := by
  have ht := divisor_lower Nat.totient_le Nat.sum_totient id_large
  have hq (n : ℕ) : (level n).card ≤ n := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [level]
    exact (single_le_sum (f := fun d => (level d).card) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ hn)).trans ((level_card_sum n).le.trans (Nat.totient_le _))
  obtain ⟨c,hc,h⟩ := divisor_lower hq level_card_sum ht
  refine ⟨c/4,by positivity,fun Q hQ => ?_⟩
  have he := sum_family Q (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  refine le_trans ?_ (h ⌊Q⌋₊)
  have hf : Q/2 ≤ (⌊Q⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one Q]
  calc
    _ = c * (Q/2)^2 := by ring
    _ ≤ _ := by gcongr

end TruthMines.Results.TwistDisks
