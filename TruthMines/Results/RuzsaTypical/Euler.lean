module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# An Euler product with forbidden primes

The harmonic series gives the full product lower bound. If a set of primes
has size `k`, deleting those primes costs at most `2 √(2k+1)` in the product.
The latter estimate uses only that the primes other than 2 are odd.
-/

open Finset

@[expose] public noncomputable section

namespace TruthMines.Results.RuzsaTypical

def factor (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)⁻¹

variable {P : Finset ℕ} {Y p : ℕ}

theorem factor_pos (hp : Nat.Prime p) : 0 < factor p :=
  inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))

private theorem harmonic_product (hy : 0 < Y) :
    Real.log Y ≤ ∏ p ∈ (Y + 1).primesBelow, factor p := by
  let f : ℕ →* ℝ := ⟨⟨fun n ↦ (n : ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have hf {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf
    (Y + 1)).2
  let F : ↥(Icc 1 Y) ↪ ↥((Y + 1).smoothNumbers) :=
    ⟨fun n ↦ ⟨n.1, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.2).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.2).2)⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun x : ↥((Y + 1).smoothNumbers) ↦ x.val) h)⟩
  have h := sum_le_hasSum ((Icc 1 Y).attach.map F) (fun n _ ↦
    (show 0 ≤ (n.val : ℝ)⁻¹ by positivity)) he
  rw [sum_map] at h
  have hh := log_add_one_le_harmonic Y
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  refine (Real.log_le_log (by positivity : 0 < (Y : ℝ)) (by linarith :
    (Y : ℝ) ≤ Y + 1)).trans (hh.trans ?_)
  rw [← sum_attach]
  exact h

private theorem next_odd (hP : ∀ q ∈ P, 3 ≤ q ∧ q % 2 = 1)
    (hp : 3 ≤ p) (hodd : p % 2 = 1) (hlt : ∀ q ∈ P, q < p) :
    2 * P.card + 3 ≤ p := by
  induction P using Finset.induction_on_max generalizing p with
  | empty => simpa
  | insert q P hq ih =>
    have hq' := hP q (mem_insert_self _ _)
    have h₁ := ih (fun r hr ↦ hP r (mem_insert_of_mem hr)) hq'.1 hq'.2 hq
    have h₂ := hlt q (mem_insert_self _ _)
    rw [card_insert_of_notMem (fun h ↦ (hq q h).false)]
    omega

private theorem odd_product (hP : ∀ q ∈ P, 3 ≤ q ∧ q % 2 = 1) :
    (∏ p ∈ P, factor p) ^ 2 ≤ 2 * (P.card : ℝ) + 1 := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert q P hq ih =>
    have hq' := hP q (mem_insert_self _ _)
    have hP' : ∀ r ∈ P, 3 ≤ r ∧ r % 2 = 1 := fun r hr ↦ hP r (mem_insert_of_mem hr)
    have hb : 2 * (P.card : ℝ) + 3 ≤ q := by
      exact_mod_cast next_odd hP' hq'.1 hq'.2 hq
    have hpos : 1 < (q : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) P.card]
    have hn : q ∉ P := fun h ↦ (hq q h).false
    rw [prod_insert hn, mul_pow, card_insert_of_notMem hn, Nat.cast_add, Nat.cast_one]
    refine le_trans (mul_le_mul_of_nonneg_left (ih hP') (sq_nonneg _)) ?_
    have he : factor q = (q : ℝ) / ((q : ℝ) - 1) := by
      unfold factor
      rw [← inv_div]
      congr 1
      field_simp
    rw [he, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ (q : ℝ) by positivity),
      Nat.cast_nonneg (α := ℝ) P.card]

private theorem deleted_product (hP : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, factor p) ^ 2 ≤ 4 * (2 * (P.card : ℝ) + 1) := by
  have hodd : ∀ q ∈ P.erase 2, 3 ≤ q ∧ q % 2 = 1 := by
    intro q hq
    obtain ⟨hn, hm⟩ := mem_erase.mp hq
    have hp := hP q hm
    exact ⟨by have := hp.two_le; omega, hp.eq_two_or_odd.resolve_left hn⟩
  have hle : (∏ p ∈ P.erase 2, factor p) ^ 2 ≤ 2 * (P.card : ℝ) + 1 := by
    refine le_trans (odd_product hodd) ?_
    gcongr
    exact erase_subset 2 P
  by_cases h : 2 ∈ P
  · rw [← mul_prod_erase P factor h, mul_pow, show factor 2 ^ 2 = 4 by norm_num [factor]]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  · rw [erase_eq_of_notMem h] at hle
    linarith [sq_nonneg (∏ p ∈ P, factor p)]

/-- The primes retained in the sieve. -/
def usable (s Y : ℕ) := (Y + 1).primesBelow.filter fun p ↦ 32768 ≤ p ∧ ¬p ∣ s

theorem mem_usable {s : ℕ} : p ∈ usable s Y ↔
    (p ≤ Y ∧ Nat.Prime p) ∧ 32768 ≤ p ∧ ¬p ∣ s := by
  simp only [usable, mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff]

private theorem factors_card {s : ℕ} (hs : 0 < s) :
    (s.primeFactors.card : ℝ) ≤ 2 * Real.log s := by
  have ht : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hi : 0 < ∏ p ∈ s.primeFactors, p :=
    prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have h := Real.log_le_log (by exact_mod_cast hi : 0 < ((∏ p ∈ s.primeFactors, p : ℕ) : ℝ))
    (show ((∏ p ∈ s.primeFactors, p : ℕ) : ℝ) ≤ s by
      exact_mod_cast Nat.le_of_dvd hs (Nat.prod_primeFactors_dvd s))
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦ by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero] at h
  have h' : (∑ _p ∈ s.primeFactors, (1 : ℝ) / 2) ≤ Real.log s := by
    refine le_trans (sum_le_sum fun p hp ↦ ht.trans ?_) h
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [sum_const, nsmul_eq_mul] at h'
  linarith

/-- A fixed power of `log s` survives deletion of all small primes and
all prime factors of `s`, uniformly in `s`. -/
theorem usable_product {s : ℕ} (hs : 0 < s) (hlarge : 32768 ≤ Real.log s)
    (hy : 0 < Y) (hc : Real.log s ≤ 64 * Real.log Y) :
    Real.log s ≤ 114688 * (∏ p ∈ usable s Y, factor p) ^ 2 := by
  let Q := (Y + 1).primesBelow \ usable s Y
  have hQ : ∀ p ∈ Q, Nat.Prime p :=
    fun p hp ↦ Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1
  have hsub : Q ⊆ range 32768 ∪ s.primeFactors := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    by_cases h : p < 32768
    · exact mem_union_left _ (mem_range.mpr h)
    · have hps : p ∣ s := by
        by_contra hn
        exact h₂ (mem_filter.mpr ⟨h₁, le_of_not_gt h, hn⟩)
      exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primesBelow h₁, hps, hs.ne'⟩)
  have hcQ : (Q.card : ℝ) ≤ 3 * Real.log s := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h
    have h' : (Q.card : ℝ) ≤ 32768 + s.primeFactors.card := by exact_mod_cast h
    linarith [factors_card hs]
  have hdel : (∏ p ∈ Q, factor p) ^ 2 ≤ 28 * Real.log s := by
    linarith [deleted_product hQ]
  have hmul : (∏ p ∈ Q, factor p) * (∏ p ∈ usable s Y, factor p) =
      ∏ p ∈ (Y + 1).primesBelow, factor p := prod_sdiff (filter_subset _ _)
  have hh := harmonic_product hy
  rw [← hmul] at hh
  have he := hc.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < Real.log s by linarith)
  calc
    _ ≤ (64 * ((∏ p ∈ Q, factor p) * (∏ p ∈ usable s Y, factor p))) ^ 2 := by
      rw [← sq]
      exact pow_le_pow_left₀ (by linarith) he 2
    _ = 4096 * (∏ p ∈ Q, factor p) ^ 2 * (∏ p ∈ usable s Y, factor p) ^ 2 := by ring
    _ ≤ 4096 * (28 * Real.log s) * (∏ p ∈ usable s Y, factor p) ^ 2 := by gcongr
    _ = _ := by ring

end TruthMines.Results.RuzsaTypical
