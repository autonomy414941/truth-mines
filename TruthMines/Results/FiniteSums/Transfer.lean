module

public import TruthMines.Results.FiniteSums.Power
public import TruthMines.Results.FiniteSums.Joint

/-!
# Power sums of the original law from the two coupled marginals
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

theorem diff_M (p : Law G) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) : p.M a ≤ p.diff.M a := by
  have hh (t : G) : p.E (fun y ↦ p.p (t+y)^a) ≤ p.diff.p t ^ a := by
    rw [diff_p]
    exact power_mean p ha hu _ fun _ ↦ p.nn _
  refine le_trans ?_ (sum_le_sum (s := p.diff.s) (fun t _ ↦ hh t))
  have he : (∑ t ∈ p.diff.s, p.E (fun y ↦ p.p (t+y)^a)) =
      p.E fun y ↦ ∑ t ∈ p.diff.s, p.p (t+y)^a := by
    simp only [E,mul_sum]
    rw [sum_comm]
  rw [he, ← p.const (p.M a)]
  apply p.mono
  intro y hy
  rw [← sum_image (f := fun x ↦ p.p x ^ a)
    (show Injective (fun t ↦ t+y) from add_left_injective y).injOn]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_image.mpr ⟨x-y,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sub_add_cancel _ _⟩
  · exact fun _ _ _ ↦ rpow_nonneg (p.nn _) _

theorem Cover.power {p q : Law G} (hc : p.Cover q) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    p.M a ≤ (q.M (a/2))^2 := by
  have hh (t : G) : p.diff.p t ^ a ≤ ∑ x ∈ q.s, q.p x ^ (a/2) * q.p (x-t) ^ (a/2) := by
    refine le_trans (rpow_le_rpow (p.diff.nn _) (hc.point t) ha.le) ?_
    exact (power_sum _ ha hu _ (fun x ↦ le_min (q.nn _) (q.nn _))).trans
      (sum_le_sum fun _ _ ↦ min_power (q.nn _) (q.nn _) ha)
  refine (p.diff_M ha hu).trans ((sum_le_sum (s := p.diff.s) (fun t _ ↦ hh t)).trans ?_)
  rw [sum_comm, sq, M, sum_mul]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (q.M_sum (by positivity) p.diff.s
    (fun t ↦ x-t) sub_right_injective) (rpow_nonneg (q.nn _) _)

end Law

end TruthMines.Results.FiniteSums
