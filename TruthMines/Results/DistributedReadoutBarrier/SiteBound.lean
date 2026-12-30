module
public import TruthMines.Results.DistributedReadoutBarrier.SiteNorm
public import TruthMines.Results.DistributedReadoutBarrier.SiteSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! From weighted incidence to the commutator norm of the complete, normalized layers. -/

open scoped Matrix InnerProductSpace
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier.Layer
noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

variable {α σ : Type} [Fintype α] [DecidableEq α] [DecidableEq σ]
  {G F : Tests α σ} {η : ℝ} {k : ℕ}

private theorem single_test (h : ∀ s, G.load s ≤ η)
    (hc : ∀ i j, Disjoint (G.sites i) (F.sites j) → Commute (G.g i) (F.g j))
    (j : Fin F.n) :
    ‖(∑ i, (G.p i:ℂ) • G.g i) * F.g j - F.g j * (∑ i, (G.p i:ℂ) • G.g i)‖ ≤
      (F.sites j).card * η / 2 := by
  rw [sum_mul, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_right (intersecting G h (F.sites j)) (by norm_num))
  rw [Finset.sum_div]
  apply sum_le_sum
  intro i _
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (G.prob i)]
  split
  · rename_i hd
    simp [(hc i j hd).eq]
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (comm_effect (G.valid i) (F.valid j)) (G.prob i)

public theorem load_bound (hη : 0 ≤ η) (h : ∀ s, G.load s ≤ η)
    (hk : ∀ j, (F.sites j).card ≤ k)
    (hc : ∀ i j, Disjoint (G.sites i) (F.sites j) → Commute (G.g i) (F.g j)) :
    ‖G.half * F.half - F.half * G.half‖ ≤ k * η / 8 := by
  let D := ∑ i, (G.p i:ℂ) • G.g i
  let J := ∑ j, (F.p j:ℂ) • F.g j
  have hb : ‖D * J - J * D‖ ≤ k * η / 2 := by
    unfold J
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j, F.p j * (k*η / 2) := by
        refine sum_le_sum fun j _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (F.prob j)]
        apply mul_le_mul_of_nonneg_left _ (F.prob _)
        refine (single_test h hc j).trans ?_
        gcongr
        exact hk j
      _ = _ := by rw [← sum_mul, F.mass, one_mul]
  have he : G.half * F.half - F.half * G.half =
      (1/2:ℂ) • (1/2:ℂ) • (D * J - J * D) := by
    simp only [Tests.half, D, J, smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [he, norm_smul, norm_smul]
  norm_num
  linarith only [hb]

end
end TruthMines.Results.DistributedReadoutBarrier.Layer
