module

public import TruthMines.Results.SquarefulTriples.RegionCoefficients

/-!
# Secondary term in the primitive pair counts
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def pairRemainder (e : Bool) (t : ℝ) (d : ℕ) :=
  regionTerm e t d - primaryAt e d * t - secondaryAt e d * t^((5:ℝ)/6)

def pairCost := (∑' d, pairWeight d) * (4*(20*majorant)^2)

variable {t : ℝ}

lemma pairCost_nonneg : 0 ≤ pairCost :=
  mul_nonneg (tsum_nonneg pairWeight_nonneg) (by positivity)

lemma pairRemainder_le (e : Bool) (ht : 1 ≤ t) (d : ℕ) :
    ‖pairRemainder e t d‖ ≤ pairWeight d * (4*(20*majorant)^2*t^((7:ℝ)/10)) := by
  have hp := zero_lt_one.trans_le ht
  have ha := pairWeight_nonneg d
  by_cases hu : oddMu d = 0
  · simp only [pairRemainder,regionTerm,primaryAt,secondaryAt,hu,zero_mul,sub_zero,norm_zero]
    positivity
  have ho : ¬2 ∣ d := fun h => hu (by simp [oddMu,h])
  have hd : Squarefree d := by
    by_contra hn
    exact hu (by simp [oddMu,moebius_eq_zero_of_not_squarefree hn])
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr ho
  have he := pair_estimate (side_expansion e hd hc) (side_expansion false hd hc) ht
  rw [pairRemainder,regionTerm,primaryAt,secondaryAt,mul_assoc (oddMu _),mul_assoc (oddMu _)
    (secondary ..),← mul_sub,← mul_sub,norm_eq_abs,abs_mul,oddMu,ite_eq_right ho]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans (he.trans_eq ?_)
  rw [mul_assoc (4:ℝ) (sizeCap _),cap_product hd]
  ring

theorem primitive_estimate (e : Bool) (ht : 1 ≤ t) :
    |(#(primitivePairs e t):ℝ) - slope e * t - correction e * t^((5:ℝ)/6)| ≤
      pairCost * t^((7:ℝ)/10) := by
  have he := pairWeight_summable.mul_right (4*(20*majorant)^2*t^((7:ℝ)/10))
  have hr : Summable (pairRemainder e t) :=
    Summable.of_norm_bounded he (pairRemainder_le e ht)
  have hu : ‖∑' d, pairRemainder e t d‖ ≤ pairCost*t^((7:ℝ)/10) := by
    refine (norm_tsum_le_tsum_norm hr.norm).trans
      ((hr.norm.tsum_le_tsum (pairRemainder_le e ht) he).trans_eq ?_)
    rw [tsum_mul_right,pairCost]
    ring
  have ha := (primaryAt_summable e).mul_right t
  have hb := (secondaryAt_summable e).mul_right (t^((5:ℝ)/6))
  unfold pairRemainder at hu
  rw [((regionTerm_summable e t).sub ha).tsum_sub hb,(regionTerm_summable e t).tsum_sub ha,
    ← pair_sieve,tsum_mul_right,tsum_mul_right,norm_eq_abs] at hu
  exact hu

end SquarefulTriples.Hyperbola
