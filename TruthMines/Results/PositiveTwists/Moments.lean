module

public import TruthMines.Results.PositiveTwists.TraceRecursion

/-! # The six fixed moments at the origin and the two moving moments -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex Polynomial
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

theorem trace_ext (V W : Multiset ℂ) (n : ℕ)
    (h : ∀ k ≤ n+1, (seriesPoly V).coeff k = (seriesPoly W).coeff k) :
    powerTrace V (n+1) = powerTrace W (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv := newton V n
    have hw := newton W n
    rw [moment, Finset.sum_range_succ, Nat.sub_self, constant_one, one_mul, h _ le_rfl] at hv
    rw [moment, Finset.sum_range_succ, Nat.sub_self, constant_one, one_mul] at hw
    have he :
        (∑ j ∈ Finset.range n, (seriesPoly V).coeff (n-j) * powerTrace V (j+1)) =
          ∑ j ∈ Finset.range n, (seriesPoly W).coeff (n-j) * powerTrace W (j+1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn := Finset.mem_range.mp hj
      rw [h (n-j) (by omega), ih j hjn (fun k hk => h k (by omega))]
    rw [he] at hv
    linear_combination hv - hw

theorem six (hb : 7 ≤ b) (c : Box b) (k : ℕ) (hk : k ≤ 6) :
    (seriesPoly (spectrum hb c)).coeff k =
      (if k = 0 then 1 else 0) - (1 + (x c:ℂ)) * (if 1 = k then 1 else 0) +
        ((x c:ℂ) - y c/2) * (if k = 2 then 1 else 0) := by
  rw [factor]
  simp only [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X,
    ite_eq_right (by omega : k ≠ 2*b), ite_eq_right (by omega : k ≠ 2*b-1),
    ite_eq_right (by omega : k ≠ 2*b-2), ite_eq_right (by omega : k ≠ b)]
  ring

theorem moments_agree (hb : 7 ≤ b) {c d : Box b} (h : x c = x d) (h' : y c = y d)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 6) :
    powerTrace (spectrum hb c) k = powerTrace (spectrum hb d) k := by
  obtain _|n := k
  · omega
  exact trace_ext _ _ n fun j hj => by
    rw [six hb _ _ (hj.trans hu), six hb d _ (hj.trans hu), h, h']

theorem at_zero (hb : 7 ≤ b) {c : Box b} (hx : x c = 0) (hy : y c = 0)
    (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 6) :
    powerTrace (spectrum hb c) k = 1 := by
  obtain _|n := k
  · omega
  have he := trace_ext (spectrum hb c) {1} n (by
    intro j hj
    rw [six hb _ _ (hj.trans hu), hx, hy]
    simp [seriesPoly, coeff_sub, coeff_one, coeff_X])
  simpa [show powerTrace {1} (n+1) = 1 by simp [powerTrace]] using he

theorem trace_one (hb : 7 ≤ b) (c : Box b) :
    powerTrace (spectrum hb c) 1 = 1 + x c := by
  have h := newton (spectrum hb c) 0
  norm_num [moment, constant_one, six hb c 1 (by decide)] at h
  linear_combination h

theorem trace_two (hb : 7 ≤ b) (c : Box b) :
    powerTrace (spectrum hb c) 2 = 1 + (x c:ℂ)^2 + y c := by
  have h := newton (spectrum hb c) 1
  norm_num [moment, Finset.sum_range_succ, constant_one, six hb c 1 (by decide),
    six hb c 2 (by decide), trace_one] at h
  linear_combination h

end Local

end TruthMines.Results.PositiveTwists
