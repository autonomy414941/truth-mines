module

public import TruthMines.Results.IntegralOrbits.Statement
public import TruthMines.Results.ThreeOrbits.Counting

/-!
# An odd number of roots in geometric progression

For the arguments x and 2x only one factor at either end of the
chain is unmatched. In odd degree the scalar from the shared
factors is a square.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralOrbits

open ThreeOrbits (K overQ valAt)

lemma chain_degree (n : ℕ) : (chain n).natDegree = n := by
  rw [chain,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,sum_const,card_range,smul_eq_mul,mul_one]

lemma chain_map (n : ℕ) :
    overQ (chain n) = ∏ j ∈ range n, (X-C (2^j:ℚ)) := by
  simp only [overQ,chain,Polynomial.map_prod,Polynomial.map_sub,map_X,Polynomial.map_C]
  simp only [map_pow,map_ofNat]

lemma chain_simple (n : ℕ) : (overQ (chain n)).Separable := by
  rw [chain_map]
  exact (separable_prod_X_sub_C_iff' (s := range n) (f := fun j => (2:ℚ)^j)).mpr fun _ _ _ _ h =>
    (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective h

lemma chain_root (n : ℕ) (x : K) :
    valAt (chain n) x = 0 ↔ ∃ j < n, x = 2^j := by
  simp only [valAt,chain_map,map_prod,map_sub,aeval_X,map_pow,map_ofNat,
    prod_eq_zero_iff,mem_range,sub_eq_zero]

lemma chain_eval (n : ℕ) (x : ℤ) :
    (chain n).eval x = ∏ j ∈ range n, (x-2^j) := by
  simp [chain,eval_prod]

lemma chain_step (n : ℕ) (x : ℤ) :
    (chain (n+1)).eval x = (chain n).eval x * (x-2^n) := by
  rw [chain_eval,chain_eval,prod_range_succ]

lemma chain_double (n : ℕ) (x : ℤ) :
    (chain (n+1)).eval (2*x) = 2^n*(chain n).eval x * (2*x-1) := by
  rw [chain_eval,chain_eval,prod_range_succ',pow_zero]
  simp_rw [pow_succ',← mul_sub]
  rw [prod_mul_distrib,prod_const,card_range]

lemma chain_size {n : ℕ} {x : ℤ} (hx : 2^n ≤ x) :
    0 < (chain n).eval x ∧ (chain n).eval x ≤ x^n := by
  rw [chain_eval]
  have h (j : ℕ) (hj : j ∈ range n) : 0 < x-2^j :=
    sub_pos.mpr (((pow_right_strictMono₀ (by decide : (1:ℤ) < 2)) (mem_range.mp hj)).trans_le hx)
  refine ⟨prod_pos h,?_⟩
  simpa using (prod_le_prod₀ (s := range n) (f := fun j => x-2^j) (g := fun _ => x)
    (fun j hj => (h j hj).le) (fun j _ => sub_le_self _ (by positivity)))

end IntegralOrbits
