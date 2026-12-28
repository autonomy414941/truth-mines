module

public import TruthMines.Results.SquarefulTriples.RootSlices

/-!
# Comparing the two evaluations of the slope count

In each fiber the surviving parity mass is the same. Comparing with the
gcd decomposition recovers the leading term before evaluating the Euler
factors of the series.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} (h : f.Coprime)

def rootMass (f : Form) :=
  f.parityFactor * f.oddDensity * (π / √((f.weight : ℝ)^3))

namespace Slope

lemma root_limit (s : Roots f.cube) :
    Tendsto (fun n : ℕ => ((domain h s false n).ncard : ℝ)/(n:ℝ)^2 +
      ((domain h s true n).ncard : ℝ)/(n:ℝ)^2) atTop (𝓝 f.rootMass) := by
  have hm : 0 < 2 * ∏ p ∈ f.odds, p := by
    exact Nat.mul_pos (by decide)
      (Finset.prod_pos fun _ hp => (mem_odds.mp hp).2.1.pos)
  have ht (b) := domain_limit h s b hm (density h s b)
  have ha := (ht false).add (ht true)
  rw [← add_mul,← add_mul,sum_two] at ha
  exact ha

lemma full_limit : Tendsto (fun n : ℕ => ((all h n).ncard : ℝ)/(n:ℝ)^2) atTop
    (𝓝 ((Nat.card (Roots f.cube) : ℝ) * f.rootMass)) := by
  let _ := Fintype.ofFinite (Roots f.cube)
  have ht := tendsto_finsetSum (univ : Finset (Roots f.cube))
    (fun s _ => root_limit h s)
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at ht
  exact ht.congr' (Eventually.of_forall fun n => (all_sum h n).symm)

include h in
theorem mass_identity (hf : f.Reduced) :
    8*f.coefficient*series (2*f.weight) = (Nat.card (Roots f.cube) : ℝ)*f.rootMass :=
  tendsto_nhds_unique (limit h hf) (full_limit h)

end Slope
end SquarefulTriples.Form
