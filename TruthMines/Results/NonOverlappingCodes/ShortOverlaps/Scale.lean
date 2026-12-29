/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Profile

/-!
# A sharp bound by rescaling at a root

Both polynomials are truncated at degree k. At the first root
the product terms of degree greater than k have total scaled
mass qt−1. Every such term gains at least a factor (qt)^(k+1).
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

variable {l r : ℕ → ℕ} {t x : ℝ}

private lemma crossing_rows (q k n : ℕ) (l r : ℕ → ℕ) :
    crossing q k n l r = ∑ i ∈ Icc 1 k, ∑ j ∈ Icc (k-i+1) k,
      if i+j ≤ n then l i * r j * q^(n-i-j) else 0 := by
  refine sum_congr rfl fun i _ => ?_
  have h : Icc (k-i+1) k = {j ∈ Icc 1 k | k < i+j} := by
    ext j; simp only [mem_Icc,mem_filter]; omega
  rw [h,sum_filter]
  exact sum_congr rfl fun j _ => by simp [ite_and]

lemma scaled_bound (hq : 2 ≤ q) (hk : 1 ≤ k) (F : FeasibleProfile q (k+1)) :
    ∃ x : ℝ, 1 ≤ x ∧ (crossing q k n F.l F.r : ℝ)*x^(k+1) ≤ (q:ℝ)^n*(x-1) := by
  obtain ⟨t,ht,f,he⟩ := scale_at_cut F hq hk (by omega)
  have hx : 1 ≤ (q:ℝ)*t := sub_nonneg.mp f.positive
  have hb := f.toSegment.flip.beyond hk (by rw [mul_comm]; exact he)
  refine ⟨q*t,hx,?_⟩
  rw [crossing_rows,← hb,Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_sum,sum_mul,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have := mem_Icc.mp hj
  rw [scaled,scaled]
  split
  next hij =>
    push_cast
    calc
      _ ≤ (F.l i:ℝ) * F.r j * q^(n-i-j) * ((q:ℝ)*t)^(i+j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)
      _ = _ := by
        rw [mul_pow,pow_add t,← mul_assoc, mul_assoc ((F.l i:ℝ) * F.r j) ((q:ℝ)^(n-i-j)),
          ← pow_add,show n-i-j+(i+j) = n by omega]
        ring
  next =>
    rw [Nat.cast_zero,zero_mul]
    positivity

/-- Bernoulli's inequality at kx/(k+1) gives the optimal constant. -/
lemma optimize (hk : 1 ≤ k) (hx : 1 ≤ x) :
    (x-1)*((k:ℝ)+1)^(k+1) ≤ (k:ℝ)^k * x^(k+1) := by
  let y := (k:ℝ)*x/(k+1)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hy : 0 ≤ y := by
    have : 0 < x := by linarith
    unfold y
    positivity
  have he : ((k:ℝ)+1)*y = k*x := mul_div_cancel₀ _ (by positivity)
  have h : (k:ℝ)*(x-1) ≤ y^(k+1) := by
    have hu := one_add_mul_le_pow (by linarith : -2 ≤ y-1) (k+1)
    rw [Nat.cast_succ,add_sub_cancel] at hu
    linarith only [hu,he]
  have hv := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((k:ℝ)+1)^(k+1))
  rw [← mul_pow,he,mul_pow,pow_succ (k:ℝ)] at hv
  apply le_of_mul_le_mul_left _ hk'
  linarith only [hv]

theorem crossing_bound (hq : 2 ≤ q) (hk : 1 ≤ k) (F : FeasibleProfile q (k+1)) :
    crossing q k n F.l F.r * (k+1)^(k+1) ≤ q^n * k^k := by
  obtain ⟨x,hx,hb⟩ := scaled_bound (n := n) hq hk F
  have hx' : 0 < x := by linarith
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right _ (pow_pos hx' (k+1))
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((k:ℝ)+1)^(k+1)),
    mul_le_mul_of_nonneg_left (optimize hk hx) (by positivity : 0 ≤ (q:ℝ)^n)]

end

end TruthMines.NonOverlappingCodes.ShortOverlaps
