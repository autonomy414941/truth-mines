module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

/-!
# Orthogonality bound for strong powers

Give the vertices real vectors with a positive diagonal weighting.
Summing inner products over the code kills all off-diagonal terms.
Expanding in the tensor basis and keeping the constant component
gives the other side of the estimate.
-/

@[expose] public noncomputable section

open Finset SimpleGraph Real
open scoped Classical
open TruthMines.Core.Combinatorics
namespace TruthMines.Results.CycleSeparation

variable {X J : Type} [Fintype X] [Fintype J] {G : SimpleGraph X}

def kernel (w : J → ℝ) (v : J → X → ℝ) (x y : X) :=
  ∑ j, w j * v j x * v j y

omit [Fintype X] in
private theorem tensor_sum (w : J → ℝ) (v : J → X → ℝ)
    {k : ℕ} (s : Finset (Fin k → X)) :
    (∑ x ∈ s, ∑ y ∈ s, ∏ i, kernel w v (x i) (y i)) =
      ∑ a : Fin k → J, (∏ i, w (a i)) * (∑ x ∈ s, ∏ i, v (a i) (x i))^2 := by
  simp only [kernel, Fintype.prod_sum, prod_mul_distrib]
  calc
    _ = ∑ a : Fin k → J, ∑ x ∈ s, ∑ y ∈ s,
        (∏ i, w (a i)) * (∏ i, v (a i) (x i)) * ∏ i, v (a i) (y i) := by
      rw [sum_comm (s := univ) (t := s)]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    _ = _ := by simp only [sq, ← mul_assoc, ← mul_sum, ← sum_mul]

omit [Fintype X] in
private theorem tensor_diag {w : J → ℝ} {v : J → X → ℝ} {K : ℝ}
    (diag : ∀ x, kernel w v x x = K)
    (zero : ∀ x y, x ≠ y → ¬ G.Adj x y → kernel w v x y = 0)
    {k : ℕ} (s : Finset (Fin k → X)) (hs : (strongPower G k).IsIndepSet s) :
    (∑ x ∈ s, ∑ y ∈ s, ∏ i, kernel w v (x i) (y i)) = #s * K^k := by
  rw [isIndepSet_iff] at hs
  have f (x) (hx : x ∈ s) : (∑ y ∈ s, ∏ i, kernel w v (x i) (y i)) = K^k := by
    rw [sum_eq_single_of_mem x hx]
    · simp [diag]
    intro y hy ne
    have e : ¬ ∀ i, x i = y i ∨ G.Adj (x i) (y i) :=
      fun h => hs hx hy ne.symm ⟨ne.symm,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp e
    exact prod_eq_zero (mem_univ i) (zero _ _ (not_or.mp hi).1 (not_or.mp hi).2)
  rw [sum_congr rfl f, sum_const,nsmul_eq_mul]

theorem orthogonal_bound (w : J → ℝ) (v : J → X → ℝ) (base : J)
    (nw : ∀ j, 0 ≤ w j) (bw : 0 < w base) (bv : ∀ x, v base x = 1)
    {K : ℝ} (kk : 0 ≤ K) (diag : ∀ x, kernel w v x x = K)
    (zero : ∀ x y, x ≠ y → ¬ G.Adj x y → kernel w v x y = 0) :
    shannonCapacity G ≤ K / w base := by
  refine ciSup_le fun ⟨k,hk⟩ => ?_
  obtain ⟨s,hs,sz⟩ := (strongPower G k).exists_isNIndepSet_indepNum
  have ds := (tensor_sum w v s).symm.trans (tensor_diag diag zero s hs)
  have pay : (w base)^k * (#s : ℝ)^2 ≤ (#s : ℝ) * K^k := by
    rw [← ds]
    let a : Fin k → J := fun _ => base
    have lev := single_le_sum (f := fun u : Fin k → J =>
      (∏ i, w (u i)) * (∑ x ∈ s, ∏ i, v (u i) (x i))^2)
      (fun u _ => mul_nonneg (prod_nonneg fun _ _ => nw _) (sq_nonneg _)) (mem_univ a)
    simpa [a,bv] using lev
  have h : (#s : ℝ) ≤ (K / w base)^k := by
    by_cases h0 : #s = 0
    · rw [h0,Nat.cast_zero]; positivity
    rw [div_pow, le_div_iff₀ (pow_pos bw k)]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < #s by positivity)
    rw [← mul_assoc, ← sq, mul_comm]
    exact pay
  change ((strongPower G k).indepNum : ℝ) ^ (1 / (k : ℝ)) ≤ _
  rw [← sz,one_div]
  exact (Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ (k : ℝ)⁻¹)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hk.ne')

end TruthMines.Results.CycleSeparation
