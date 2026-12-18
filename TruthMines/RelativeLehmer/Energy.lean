module

public import TruthMines.RelativeLehmer.Powers
public import TruthMines.Fili.Heights

/-!
# Adelic energy of the layers

Keep diagonal terms and use log(0) = 0 there. The diagonal is
nonnegative, and every term has mean equal to the sum of two heights.
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open Core.NumberTheory.Arith Emb TotallyPadic Fili Real Finset
open scoped Classical

variable {p : Nat.Primes} {x y : A}

def pair (x y : A) (v : Emb A) :=
  localHeight x v + localHeight y v - log (v.abv (x-y))

def block (p : Nat.Primes) (x : A) (i j : ℕ) (v : Emb A) :=
  ∑ y ∈ conjugates p x, ∑ z ∈ conjugates p x, pair (y^(p.val^i)) (z^(p.val^j)) v

def total (p : Nat.Primes) (x : A) (m : ℕ) (v : Emb A) :=
  ∑ i ∈ range m, ∑ j ∈ range m, block p x i j v

lemma local_eq (x : A) (v : Emb A) : localHeight x v = log (max 1 (v.abv x)) := by
  rcases le_total 1 (v.abv x) with h|h
  · rw [max_eq_right h,local_high h]
  · rw [max_eq_left h,log_one]
    exact le_antisymm (v.logsAff_le le_rfl (fun _ ↦ h.trans_eq exp_zero.symm))
      (v.logsAff_nonneg Set.finite_range_const)

lemma pair_diag (x : A) (v : Emb A) : 0 ≤ pair x x v := by
  have hh : 0 ≤ localHeight x v := v.logsAff_nonneg Set.finite_range_const
  rw [pair,sub_self,map_zero,log_zero,sub_zero]
  exact add_nonneg hh hh

lemma pair_finite (x y : A) {v : Emb A} (hv : v.base ≠ none) : 0 ≤ pair x y v := by
  by_cases h : x = y
  · subst y; exact pair_diag _ _
  rw [pair,local_eq,local_eq,sub_nonneg,← log_mul (by positivity) (by positivity)]
  apply log_le_log (v.abv.pos (sub_ne_zero.mpr h))
  have hi := v.isNonarchimedean hv x (-y)
  rw [← sub_eq_add_neg, v.abv.map_neg] at hi
  exact hi.trans (max_le
    ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
    ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))))

lemma block_symm (p : Nat.Primes) (x : A) (i j : ℕ) (v : Emb A) :
    block p x i j v = block p x j i v := by
  rw [block,block,sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  unfold pair
  rw [add_comm,← v.abv.map_neg (_ - _),neg_sub]

lemma block_finite (p : Nat.Primes) (x : A) (i j : ℕ) {v : Emb A} (hv : v.base ≠ none) :
    0 ≤ block p x i j v :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pair_finite _ _ hv

lemma total_light (p : Nat.Primes) (x : A) (m : ℕ) : light (total p x m) := by
  have h (z : A) : light (localHeight z) := light_logsAff Set.finite_range_const
  unfold total block pair
  exact light_sum fun _ _ ↦ light_sum fun _ _ ↦ light_sum fun _ _ ↦ light_sum fun _ _ ↦
    ((h _).add (h _)).sub (light_log _)

lemma mean_pair (x y : A) : mean A (pair x y) = height x + height y := by
  unfold pair
  rw [mean_sub,mean_add,mean_local,mean_local,product_formula,sub_zero]

lemma mean_block (p : Nat.Primes) (x : A) (i j : ℕ) :
    mean A (block p x i j) = (relativeDegree p x:ℝ)^2 *
      ((p.val:ℝ)^i + (p.val:ℝ)^j) * height x := by
  unfold block
  rw [mean_sum]
  have ht (y) (hy : y ∈ conjugates p x) :
      mean A (fun v ↦ ∑ z ∈ conjugates p x, pair (y^(p.val^i)) (z^(p.val^j)) v) =
      relativeDegree p x * ((p.val:ℝ)^i + (p.val:ℝ)^j) * height x := by
    rw [mean_sum]
    have H (z) (hz : z ∈ conjugates p x) :
        mean A (pair (y^(p.val^i)) (z^(p.val^j))) =
          ((p.val:ℝ)^i + (p.val:ℝ)^j) * height x := by
      rw [mean_pair,height_pow,height_pow,Nat.cast_pow,Nat.cast_pow,
        height_conjugate hy,height_conjugate hz,add_mul]
    rw [sum_congr rfl H,sum_const,card_conjugates,nsmul_eq_mul]
    ring
  rw [sum_congr rfl ht,sum_const,card_conjugates,nsmul_eq_mul]
  ring

end TruthMines.RelativeLehmer
