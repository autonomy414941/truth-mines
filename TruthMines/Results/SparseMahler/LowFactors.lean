module

public import TruthMines.Results.SparseMahler.AngularGap

/-!
# Discarding the high binomial factors to a prescribed order

Each high binomial is congruent to a sign. After replacing them by their
constant terms, the product has small degree, has Mahler measure one, and
has only roots of unity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseMahler

open Polynomial Finset

variable {s : Finset ℕ} {c : ℕ → ℤ} {N B A : ℕ}

private lemma high_constant (c : ℕ → ℤ) (hs : ∀ n ∈ s, N ≤ n) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ X^N ∣ binomials s c - C a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,norm_one,by simp [binomials]⟩
  | @insert n s hn ih =>
    obtain ⟨a,ha,hd⟩ := ih (fun i hi ↦ hs i (mem_insert_of_mem hi))
    have hh := pow_dvd_pow (X : ℂ[X]) (hs n (mem_insert_self _ _))
    let m := (c n).toNat
    let T := (X : ℂ[X]) ^ n - C 1
    have hu : X ^ N ∣ T - C (-1 : ℂ) := by simpa [T] using hh
    have hv := hu.trans (sub_dvd_pow_sub_pow _ _ m)
    refine ⟨(-1)^m * a, by simp [norm_pow,ha], ?_⟩
    rw [show binomials (insert n s) c = T^m * binomials s c from prod_insert hn, map_mul, map_pow]
    have h := dvd_add (dvd_mul_of_dvd_right hd (T^m))
      (dvd_mul_of_dvd_left hv (C a))
    rw [show T^m * binomials s c - C (-1 : ℂ)^m * C a =
      T^m * (binomials s c - C a) + (T^m - C (-1 : ℂ)^m) * C a by ring]
    exact h

private lemma low_degree (hs : ∀ n ∈ s, 0 < n) (hB : ∑ n ∈ s, (c n).natAbs ≤ B)
    (hl : ∀ n ∈ s, n ≤ A) : (binomials s c).natDegree ≤ B*A := by
  rw [binomials_degree hs]
  apply le_trans _ (Nat.mul_le_mul_right A hB)
  rw [sum_mul]
  exact sum_le_sum fun n hn ↦ Nat.mul_le_mul (by omega) (hl n hn)

/-- Replace all exponents above a gap by the corresponding constant factors. -/
theorem low_factors (hs : ∀ n ∈ s, 0 < n) (hB : ∑ n ∈ s, (c n).natAbs ≤ B)
    (hgap : ∀ n ∈ s, n < A ∨ N ≤ n) :
    ∃ U : ℂ[X], U ≠ 0 ∧ U.natDegree ≤ B*A ∧ U.mahlerMeasure = 1 ∧
      freeRoots U = 0 ∧ X^N ∣ binomials s c - U := by
  let t := s.filter (· < A)
  let r := s.filter (fun n ↦ ¬n < A)
  have ht : t ⊆ s := filter_subset _ _
  have ht' (n : ℕ) (hn : n ∈ t) := hs n (ht hn)
  have hr (n : ℕ) (hn : n ∈ r) : N ≤ n :=
    (hgap n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2
  obtain ⟨a,ha,hd⟩ := high_constant c hr
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have he : binomials s c = binomials t c * binomials r c :=
    (prod_filter_mul_prod_filter_not s (· < A) _).symm
  refine ⟨C a * binomials t c, mul_ne_zero (C_ne_zero.mpr ha0) (binomials_monic ht' c).ne_zero,
    ?_, ?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (low_degree ht' ((sum_le_sum_of_subset ht).trans hB)
      (fun _ hn ↦ (mem_filter.mp hn).2.le))
  · rw [mahlerMeasure_mul, mahlerMeasure_const, ha, one_mul, binomials_mahler ht']
  · rw [freeRoots,roots_C_mul _ ha0]
    exact free_binomials ht' c
  · rw [he, mul_comm (C a), ← mul_sub]
    exact dvd_mul_of_dvd_right hd _

end TruthMines.Results.SparseMahler
