import TruthMines.TruncatedRank.Exchange

/-! Sufficiency of the explicit inequalities on the candidate rank. -/

open Finset Module

namespace TruthMines.TruncatedRank
noncomputable section

variable {I : Type} [Fintype I]

def Threshold (D : ℕ) (α : I → ℝ) (t : ℝ) : Prop :=
  (∀ i, t ≤ α i * (D+1 : ℝ)) ∧
  ∀ l : I → ℕ, (∀ i, l i ≤ D+1) →
    2*t*((∑ i, (l i : ℝ)) - D) ≤ ∑ i, α i * l i * (l i + 1 : ℝ)

private theorem local_cost {q D : ℕ} {a c p t : ℝ}
    (hq : q ≤ D) (ht : t ≤ a * (D+1 : ℝ))
    (hl : p * q * (q+1 : ℝ) ≤ c)
    (hu : q < D → c ≤ p * (q+1 : ℝ) * (q+2 : ℝ)) :
    ∃ l : ℕ, l ≤ D+1 ∧ t * (c / (q+1 : ℝ)) ≤ a*c +
      p * (2*t*l - t*q - a*l*(l+1 : ℝ)) := by
  by_cases h : t ≤ a * (q+1 : ℝ)
  · refine ⟨q,by omega,?_⟩
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h)]
  · have hs : q < D := lt_of_le_of_ne hq (by rintro rfl; contradiction)
    refine ⟨q+1,by omega,?_⟩
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right (hu hs) (sub_nonneg.mpr (le_of_not_ge h))]

theorem threshold_lower {D : ℕ} {α : I → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hm : 2 ≤ Fintype.card I) (h : Threshold D α t) {w : I → ℕ → ℝ}
    (hn : ∀ i j, 0 ≤ w i j) (hc : Covers D w) :
    t ≤ ∑ i, α i * prefixSum (w i) D := by
  let C (i : I) := prefixSum (w i) D
  have hp (i : I) : 0 ≤ C i := sum_nonneg fun j _ => hn i j
  obtain ⟨g,p,hg,hp0,hl,hu⟩ := priced_widths hm hp D
  choose l hcap hcost using fun i => local_cost (hg.1 i) (h.1 i) (hl i) (hu i)
  have he : ∑ i, (g i : ℝ) = 2 * D := by exact_mod_cast hg.2
  have hs : ∑ i, (2*t*(l i : ℝ) - t*g i - α i*l i*(l i+1 : ℝ)) ≤ 0 := by
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he]
    linarith only [h.2 l hcap]
  have hi := sum_le_sum (s := univ) (fun i _ => hcost i)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hi
  have hb : 1 ≤ objective C g := objective_bound hm hg hn hc
  refine (le_mul_of_one_le_right ht hb).trans (hi.trans ?_)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp0 hs)

end
end TruthMines.TruncatedRank
