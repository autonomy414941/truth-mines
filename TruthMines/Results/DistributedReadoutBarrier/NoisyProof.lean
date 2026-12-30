module
public import TruthMines.Results.DistributedReadoutBarrier.Trajectory

/-! The full logical space with zero visible reports has small scalar compression. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


public theorem run_scalar (hR : R.valid) {ε : ℝ} (ht : R.test H ε) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ ε ∧ ∀ u, energy H (R.embed u) = e * vectorNormSq u := by
  rcases ht with ⟨he,hε,⟨V,a,hs,hc,ha,hk,hp⟩|ho⟩
  · have hne : Nonempty ι := by
      by_contra! hf
      have h := hR.2.2.2.1
      simp [vectorNormSq] at h
    obtain ⟨i⟩ := hne
    let j : ι × Data c := (i,0)
    refine ⟨energy H (pin b d (0 : Data c) (R.code j)),(he.2 _).1,?_,embed_energy hs hc j⟩
    apply le_trans _ hp
    apply (le_div_iff₀ (pow_pos (lt_min hR.1 (sub_pos.mpr hR.2.1)) V.reads.card)).mpr
    rw [mul_comm]
    exact (run_lower hR he hs hc a j).trans (run_upper hR he hs ha hk)
  · refine ⟨0,le_rfl,hε,?_⟩
    intro u
    have hz := ho (R.embed u) (fun p h => ite_eq_right (fun e => h e.2))
    rw [energy, overlap, hz, dotProduct_zero, Complex.zero_re, zero_mul]

public theorem noisy_verified : Claim.noisy_subspace := by
  intro ι inst b d c q R hR
  refine ⟨embed_norm hR,?_⟩
  intro m H w ε hw _ ht
  choose e hn hl he using (fun i => run_scalar hR (ht i))
  refine ⟨∑ i, w i * e i, sum_nonneg (fun i _ => mul_nonneg (hw i) (hn i)),
    sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hw i)), ?_⟩
  intro u
  rw [energy_weighted, sum_mul]
  exact sum_congr rfl fun i _ => by rw [he i, mul_assoc]

end
end TruthMines.Results.DistributedReadoutBarrier
