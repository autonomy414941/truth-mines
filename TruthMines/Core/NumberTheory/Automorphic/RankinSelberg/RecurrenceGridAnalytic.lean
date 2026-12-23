/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceAnalytic
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceGrids
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.Polynomial

/-!
# Absolutely convergent separated recurrence sums

A finite family of coordinate recurrences supplies one denominator
depending only on the recurrence polynomials, even when the beginning
of a tail depends on the data.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Finset Polynomial

variable {k : Type*} [NormedField k] [CompleteSpace k]

/-- Absolute Fubini for a finite product of countable coordinates. -/
theorem summable_norm_prod_and_tsum {n : ℕ} (f : Fin n → ℕ → k)
    (h : ∀ i, Summable fun m => ‖f i m‖) :
    (Summable fun a : Fin n → ℕ => ‖∏ i, f i (a i)‖) ∧
      (∑' a : Fin n → ℕ, ∏ i, f i (a i)) = ∏ i, ∑' m, f i m := by
  induction n with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · rw [tsum_fintype]
      simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
    obtain ⟨hs, ht⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    have hp (a : ℕ × (Fin n → ℕ)) :
        (∏ i, f i (e a i)) = f 0 a.1 * ∏ i : Fin n, f i.succ (a.2 i) := by
      rw [Fin.prod_univ_succ]
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    constructor
    · apply e.summable_iff.mp
      convert (h 0).mul_norm hs using 1
      funext a
      exact congrArg norm (hp a)
    · rw [← e.tsum_eq (fun a : Fin (n + 1) → ℕ => ∏ i, f i (a i)),
        Fin.prod_univ_succ, ← ht, tsum_mul_tsum_of_summable_norm (h 0) hs]
      exact tsum_congr hp


/-- A common Laurent-series denominator, after any polynomial
specialization with zero constant term, for the full finite-dimensional
grid of paired recurrence tails. The convergence disk is independent of
the tail cutoffs and initial data. -/
theorem exists_grid_common_denominator {n : ℕ}
    (P W : Fin n → Polynomial k) (hP : ∀ i, (P i).Monic)
    (hW : ∀ i, (W i).eval 0 = 0) :
    ∃ r : ℝ, 0 < r ∧
      (∏ i, ((P i).reverse.comp (W i))).eval 0 = 1 ∧
      ∀ (f : (Fin n → ℕ) → k) (N : Fin n → ℕ),
        (∀ i a m, N i ≤ m →
          (Polynomial.aeval (sequenceShiftAlg k).toLinearMap (P i)
            (fun j => f (Function.update a i j))) m = 0) →
        ∃ Q : Polynomial k, ∀ x : k, ‖x‖ < r →
          Summable (fun a : Fin n → ℕ => ‖f a * ∏ i, ((W i).eval x) ^ (a i)‖) ∧
          (∏ i, ((P i).reverse.comp (W i))).eval x *
            (∑' a : Fin n → ℕ, f a * ∏ i, ((W i).eval x) ^ (a i)) = Q.eval x := by
  classical
  choose r hr hR using fun i => exists_disk_sequence_tail_rational (P i) (hP i)
  let S : Set k := ⋂ i : Fin n, {x : k | ‖(W i).eval x‖ < r i}
  have hS : IsOpen S := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((W i).continuous.norm) continuous_const
  have h0 : (0 : k) ∈ S := Set.mem_iInter.2 fun i => by simpa [hW] using hr i
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 (hS.mem_nhds h0)
  refine ⟨δ, hδ, ?_, fun f N hf => ?_⟩
  · rw [Polynomial.eval_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Polynomial.eval_comp, hW, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse, hP i]
  let A : Fin n → Polynomial k := fun i => X ^ (N i) * P i
  have hA (i : Fin n) : (A i).Monic := (Polynomial.monic_X_pow _).mul (hP i)
  let E : Fin n → LinearRecurrence k := fun i => recurrenceOfShiftPolynomial (A i)
  have hE (i : Fin n) (a : Fin n → ℕ) :
      (E i).IsSolution (fun m => f (Function.update a i m)) := by
    have ha := aeval_zero_shifted_of_tail (P i) (fun m => f (Function.update a i m))
      (N i) (hf i a)
    simpa only [Nat.zero_add] using recurrenceOfShiftPolynomial_tail (A i) (hA i)
      (fun m => f (Function.update a i m)) 0 (fun m _ => congrFun ha m)
  let B (i : Fin n) := Fin (E i).order
  let u (i : Fin n) (b : B i) : ℕ → k := ((E i).basis b).val
  have hu (i : Fin n) (b : B i) : ∀ m, N i ≤ m →
      (Polynomial.aeval (sequenceShiftAlg k).toLinearMap (P i) (u i b)) m = 0 := by
    exact tail_aeval_zero_of_aeval_shifted (P i) (u i b) (N i)
      (aeval_zero_of_recurrenceOfShiftPolynomial (A i) (hA i) _ ((E i).basis b).property)
  choose Q hQ hQsum using fun i (b : B i) => hR i (u i b) (N i) (hu i b)
  let init (b : (i : Fin n) → B i) := f (fun i => (b i).val)
  refine ⟨∑ b : (i : Fin n) → B i, C (init b) * ∏ i, (Q i (b i)).comp (W i),
    fun x hx => ?_⟩
  have hxs : x ∈ S := hδS (by simpa [Metric.mem_ball, dist_zero_right] using hx)
  let z (i : Fin n) := (W i).eval x
  have hz (i : Fin n) : ‖z i‖ < r i := Set.mem_iInter.mp hxs i
  let seq (i : Fin n) (b : B i) (m : ℕ) := u i b m * z i ^ m
  have hs (i : Fin n) (b : B i) : Summable fun m => ‖seq i b m‖ :=
    (hQsum i b (z i) (hz i)).1
  have hnum (i : Fin n) (b : B i) :
      (P i).reverse.eval (z i) * (∑' m, seq i b m) = (Q i b).eval (z i) :=
    (hQsum i b (z i) (hz i)).2
  let term (b : (i : Fin n) → B i) (a : Fin n → ℕ) :=
    init b * ∏ i, seq i (b i) (a i)
  have hsprod (b : (i : Fin n) → B i) :=
    summable_norm_prod_and_tsum (fun i => seq i (b i)) (fun i => hs i (b i))
  have hterm (b : (i : Fin n) → B i) :
      Summable fun a : Fin n → ℕ => ‖term b a‖ := by
    simpa only [term, norm_mul] using ((hsprod b).1.mul_left ‖init b‖)
  have hsplit (a : Fin n → ℕ) :
      f a * (∏ i, z i ^ (a i)) = ∑ b : (i : Fin n) → B i, term b a := by
    rw [eq_sum_recurrence_grid E f hE a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [term, seq, init, u, Finset.prod_mul_distrib, mul_assoc]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (f := fun a => ∑ b, ‖term b a‖)
      (fun _ => norm_nonneg _) (fun a => ?_) ?_
    · change ‖f a * ∏ i, z i ^ (a i)‖ ≤ ∑ b, ‖term b a‖
      rw [hsplit]
      exact norm_sum_le _ _
    · exact summable_sum fun b _ => hterm b
  · change (∏ i, ((P i).reverse.comp (W i))).eval x *
      (∑' a : Fin n → ℕ, f a * ∏ i, z i ^ (a i)) = _
    simp_rw [hsplit]
    rw [Summable.tsum_finsetSum (fun b _ => (hterm b).of_norm),
      Polynomial.eval_prod, Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (∑' a : Fin n → ℕ, term b a) =
        init b * ∏ i, ∑' m, seq i (b i) m from by
          dsimp only [term]
          rw [tsum_mul_left, (hsprod b).2]]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_comp]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    simp only [z] at hnum
    simp only [hnum]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
