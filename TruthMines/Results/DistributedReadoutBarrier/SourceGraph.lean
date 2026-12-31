module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.SourceProof
public import TruthMines.Results.DistributedReadoutBarrier.MeterGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Only the endpoints of each test contribute to its spectral cost. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


variable {α : Type} [Fintype α] [DecidableEq α]
  {q r m : ℕ} {H : ℕ → Fin m → Op α} {ends : Fin m → Finset ℕ}

private def payment (q j : ℕ) (s : Finset ℕ) := if j ∈ s then localError q else 0

private theorem step_cost (hq : 0 < q) (hg : privateGraph q r H ends) (j : ℕ) (hj : j < r) :
    ∃ U : Op α, U.IsHermitian ∧ U * U = 1 ∧
      ∀ i v, |energy (H (j+1) i) (U *ᵥ v) - energy (H j i) v| ≤
        payment q j (ends i) * vectorNormSq v := by
  obtain ⟨β,fb,db,M,E,hM,ht⟩ := hg.2 j hj
  obtain ⟨U,hu,hs,_,ha,hb⟩ := private_change_verified α β q M E hq hM
  refine ⟨U,hu,hs,?_⟩
  intro i v
  rcases ht i with ⟨he,hp⟩|⟨he,hp⟩
  · rw [payment,ite_eq_left he]
    exact hb _ _ hp v
  · have he' : energy (H j i) (U *ᵥ v) = energy (H j i) v := by
      unfold energy overlap
      rw [Matrix.mulVec_mulVec,ha _ hp,← Matrix.mulVec_mulVec,
        Matrix.star_mulVec,hu.eq,← Matrix.dotProduct_mulVec, SharpAngle.twice hs]
    rw [← he, he', sub_self, abs_zero]
    apply mul_nonneg _ (vnorm_nonneg _)
    unfold payment
    split
    · exact localError_nonneg q
    · exact le_rfl

private theorem bound (hq : 0 < q) :
    2 * localError q ≤ Real.sqrt 2 * Real.pi / q := by
  have hc := mul_le_mul_of_nonneg_left (Interlace.chord_bound q) (Real.sqrt_nonneg 2)
  unfold localError
  apply (mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
  field_simp

public theorem private_programs_verified : Claim.private_programs := by
  intro α _ _ q r m H ends hq hg
  obtain ⟨U,hl,hr,hw⟩ := accumulate (cost := fun j i => payment q j (ends i)) (H := H)
    (r := r) (step_cost hq hg)
  have hv (i : Fin m) (v : α → ℂ) :
      |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (ends i).card * localError q * vectorNormSq v := by
    apply (hw i v).trans
    apply mul_le_mul_of_nonneg_right _ (vnorm_nonneg _)
    simp only [payment, ← sum_filter, sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (localError_nonneg q)
    have he : (range r).filter (fun j => j ∈ ends i) ⊆ ends i := fun _ h => (mem_filter.mp h).2
    exact_mod_cast card_le_card he
  refine ⟨bound hq, U,hl,hr,hv,?_⟩
  intro p hp hm v
  unfold program
  rw [energy_weighted, energy_weighted, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, p i * (2 * localError q * vectorNormSq v) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
      apply mul_le_mul_of_nonneg_left _ (hp i)
      apply (hv i v).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hg.1 i) (localError_nonneg q)) (vnorm_nonneg _)
    _ = _ := by rw [← sum_mul,hm,one_mul]

end
end TruthMines.Results.DistributedReadoutBarrier
