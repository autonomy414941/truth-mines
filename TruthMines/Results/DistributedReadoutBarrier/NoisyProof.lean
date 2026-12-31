module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.RunOdds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full logical space with zero visible reports has small scalar compression. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ} {R : Run ι b d c q}
  {V : View b c q} {H : Op (Space b d c q)}


public theorem run_scalar (hR : R.valid) {ε : ℝ} (ht : R.test H ε) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ ε / (1 + ε) ∧ ∀ u, energy H (R.embed u) = e * vectorNormSq u := by
  rcases ht with ⟨he,hε,⟨V,a,hs,hc,ha,hk,hp⟩|ho⟩
  · obtain ⟨_,_,e,hn,hbound,hid⟩ := odds_verified ι b d c q R hR V a H he hs hc ha hk
    refine ⟨e,hn,hbound.trans ?_,hid⟩
    have hp' : 0 ≤ R.price V a :=
      div_nonneg (R.budget_nonneg V a) (pow_nonneg (le_min hR.1.le (sub_nonneg.mpr hR.2.1.le)) _)
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  · refine ⟨0,le_rfl,by positivity,?_⟩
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
