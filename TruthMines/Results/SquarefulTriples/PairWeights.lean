module

public import TruthMines.Results.SquarefulTriples.PairEstimate

/-!
# A summable majorant for the pair estimates

The loss of uniformity in the one-dimensional estimate is paid only
once per common prime. The local exponent is 2/5 + 2/3 > 1.
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

open scoped Classical in
def pairWeight (d : ℕ) := if Squarefree d then weight mainWeight d * weight errorWeight d else 0

lemma pairWeight_nonneg (d : ℕ) : 0 ≤ pairWeight d := by
  unfold pairWeight
  split
  · exact (mul_pos (main_pos d) (error_pos d)).le
  · exact le_rfl

lemma weight_formula {d : ℕ} (hd : Squarefree d) (a r : ℝ) :
    weight (fun p => a * decay r p) d = a^(#d.primeFactors) / (d:ℝ)^r := by
  unfold weight decay
  rw [prod_mul_distrib,prod_const,prod_div_distrib,prod_const_one,finsetProd_rpow d.primeFactors
    (fun p => (p:ℝ)) (fun _ _ => by positivity),← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd,
    mul_one_div]

lemma pairWeight_eq {d : ℕ} (hd : Squarefree d) :
    pairWeight d = 20^(#d.primeFactors) / (d:ℝ)^((16:ℝ)/15) := by
  have hp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero
  rw [pairWeight,ite_eq_left hd,show mainWeight = fun p => 2 * decay (2/3) p from rfl,
    show errorWeight = fun p => 10 * decay (2/5) p from rfl,weight_formula hd,weight_formula hd,
    div_mul_div_comm,← mul_pow,← rpow_add hp]
  norm_num

lemma twenty_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → (20:ℝ)^(#m.primeFactors) ≤ C * m^ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 20))
  refine ⟨20^N,by positivity,?_⟩
  intro m hm
  let S := m.primeFactors
  have hcard : #(S.filter (· < N)) ≤ N := by
    simpa using card_le_card (show S.filter (· < N) ⊆ range N from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)
  calc
    _ = ∏ _p ∈ S, (20:ℝ) := by rw [prod_const]
    _ ≤ ∏ p ∈ S, ((if p < N then 20 else 1)*(p:ℝ)^ε) := by
      apply prod_le_prod₀ (by intros; norm_num)
      intro p hp
      split
      · have ht : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
        exact le_mul_of_one_le_right (by norm_num) (one_le_rpow ht hε.le)
      next hn => rw [one_mul]; exact hN p (le_of_not_gt hn)
    _ = 20^(#(S.filter (· < N))) * ((∏ p ∈ S, p : ℕ) : ℝ)^ε := by
      rw [prod_mul_distrib,← prod_filter,prod_const,finsetProd_rpow S (fun p => (p:ℝ))
        (fun _ _ => by positivity),Nat.cast_prod]
    _ ≤ _ := by
      have hh := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
      gcongr
      norm_num

lemma pairWeight_summable : Summable pairWeight := by
  obtain ⟨C,hC,h⟩ := twenty_count (by norm_num : (0:ℝ) < 1/30)
  have hs := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 31/30)
  refine Summable.of_norm_bounded (hs.mul_left C) fun d => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (pairWeight_nonneg d)]
  by_cases hd : Squarefree d
  · have hp := Nat.pos_of_ne_zero hd.ne_zero
    have hu : (0:ℝ) < d := by exact_mod_cast hp
    rw [pairWeight_eq hd]
    calc
      _ ≤ (C * (d:ℝ)^((1:ℝ)/30)) / (d:ℝ)^((16:ℝ)/15) := by
        gcongr; exact h d hp
      _ = _ := by
        rw [show (16:ℝ)/15 = 1/30 + 31/30 by norm_num,rpow_add hu]
        field_simp
  · rw [pairWeight,ite_eq_right hd]; positivity

lemma cap_product {d : ℕ} (hd : Squarefree d) :
    sizeCap d * errorCap d = (20*majorant)^2 * pairWeight d := by
  rw [pairWeight,ite_eq_left hd,sizeCap,errorCap]
  ring

end SquarefulTriples.Hyperbola
