module

public import TruthMines.Results.SquarefulTriples.ConicScale

/-!
# Discrepancy on an individual conic chart

Below the minimum there are no admissible points, even before removing
the gcd. This absorbs the constant in the lattice discrepancy.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Slope

variable {f : Form} {R X : ℝ} (h : f.Coprime) (s : Roots f.cube) (b : Bool)

lemma domain_empty (hX : 0 ≤ X) (hm : f.Minimum R) (hx : X < R) : domain h s b X = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨⟨hw,_⟩,he⟩ := (domain_iff h s b w).mp hw
  have hn : w ≠ 0 := by intro hh; simp [hh,mixedParity] at hw
  exact (pow_lt_pow_left₀ hx hX (by decide : 2 ≠ 0)).not_ge ((quad_short h s b hm w hn).trans he)

lemma rejected (hk : ¬(2 ∣ f.weight → b = kept (rowAt h s 2))) : domain h s b X = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  obtain ⟨⟨hp,hc⟩,_⟩ := (domain_iff h s b w).mp hw
  rw [clear_iff h s] at hc
  exact hk fun hd => ((row_good h s Nat.prime_two hd).at_two hp b).mp (hc 2 Nat.prime_two hd)

lemma domain_eq (hk : 2 ∣ f.weight → b = kept (rowAt h s 2)) :
    domain h s b X =
      (quad h s b).sieve ⊤ √(f.cube.c : ℝ) X (condition h s b) (insert 2 f.odds) := by
  ext w
  rw [domain_iff,allowed_conditions h s b hk]
  simp only [Grid.Quad.sieve,Grid.Quad.disk,Set.mem_ofPred,AddSubgroup.mem_top,true_and]
  exact and_comm

theorem domain_doubling (hR : 0 < R) (hX : 0 ≤ X) (hm : f.Minimum R) :
    |((domain h s b (2*X)).ncard : ℝ) - 4*(domain h s b X).ncard| ≤
      60 * 2^(#f.odds) * (X/R) := by
  by_cases hk : 2 ∣ f.weight → b = kept (rowAt h s 2)
  · by_cases hx : 2*X < R
    · rw [domain_empty h s b (by positivity) hm hx,domain_empty h s b hX hm (by linarith)]
      simp only [Set.ncard_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
      positivity
    rw [domain_eq h s b hk,domain_eq h s b hk]
    have ht : 0 < √(f.cube.c : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast f.cube.hc)
    refine (Grid.Quad.sieve_doubling Grid.Full.top ht hR hX (quad_short h s b hm)
      (exclusion h s b)).trans ?_
    have he : 1 ≤ 2*(X/R) := by rw [← mul_div_assoc,le_div_iff₀ hR]; linarith
    rw [card_insert_of_notMem (show 2 ∉ f.odds from notMem_erase _ _),pow_succ]
    linarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^(#f.odds))]
  · rw [rejected h s b hk,rejected h s b hk]
    simp only [Set.ncard_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    positivity

end SquarefulTriples.Form.Slope
