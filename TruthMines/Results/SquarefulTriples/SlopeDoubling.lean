module

public import TruthMines.Results.SquarefulTriples.ChartDoubling

/-!
# Summing the discrepancies of the charts
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Slope

variable {f : Form} {R X : ℝ} (h : f.Coprime)

lemma sum_charts [Fintype (Roots f.cube)] (hX : 0 ≤ X) :
    ((all h X).ncard : ℝ) = ∑ s : Roots f.cube, ∑ b : Bool, ((domain h s b X).ncard : ℝ) := by
  have hf := (all_count h hX).1
  have he := (sum_slices (S := all h X) (g := chartIndex)
    (fun a _ => mem_univ (chartIndex a)) (fun _ _ => hf.subset (fun _ ha => ha.1))).2
  rw [he,Fintype.sum_prod_type,Nat.cast_sum]
  exact sum_congr rfl fun s _ => by simp [slice_domain]

def factor (f : Form) := (Nat.card (Roots f.cube) : ℝ) * (120 * 2^(#f.odds))

lemma factor_nonneg (f : Form) : 0 ≤ factor f := by unfold factor; positivity

theorem doubling (hR : 0 < R) (hX : 0 ≤ X) (hm : f.Minimum R) :
    |((all h (2*X)).ncard : ℝ) - 4*(all h X).ncard| ≤ factor f * (X/R) := by
  let := Fintype.ofFinite (Roots f.cube)
  rw [sum_charts h (by positivity),sum_charts h hX,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ _s : Roots f.cube, ∑ _b : Bool, 60 * (2:ℝ)^(#f.odds) * (X/R) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      rw [mul_sum,← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun b _ => domain_doubling h s b hR hX hm)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,factor,
        Nat.card_eq_fintype_card]
      ring

end SquarefulTriples.Form.Slope
