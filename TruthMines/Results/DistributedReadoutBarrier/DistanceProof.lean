module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Distance
public import TruthMines.Results.DistributedReadoutBarrier.CodedProof
public import TruthMines.Results.DistributedReadoutBarrier.CycleProof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! A checked neighbor at each of at most two endpoints gives an inverse-distance bound. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
  {d r m : ℕ}

private theorem parent_cost {M : CodedMeter α β} {G H : Op α}
    (hd : 1 < d) (hM : d ≤ M.d) (hp : M.localParent G H) :
    M.system.active G H (Real.sqrt 2 * (Real.pi / d)) := by
  obtain ⟨h1,h2,h3,h4,F,K,ρ,z,hF,hρ,hz,hK,hg,hh⟩ := hp
  refine ⟨h1,h2,h3,h4,F,K,ρ,z,hF.trans_lt (hd.trans_le hM),?_,hρ,hz,hK,hg,hh⟩
  change Real.sqrt 2 * (Real.pi * F.card / M.d) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  calc
    _ ≤ Real.pi / M.d := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right Real.pi_pos.le (by exact_mod_cast hF)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left Real.pi_pos.le hp (by exact_mod_cast hM)

private def fee (d j : ℕ) (s : Finset ℕ) : ℝ :=
  if j ∈ s then Real.sqrt 2 * (Real.pi / d) else 0

private theorem fee_bound (d r : ℕ) {s : Finset ℕ} (hc : s.card ≤ 2) :
    (∑ j ∈ range r, fee d j s) ≤ decay d := by
  unfold fee decay
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (range r).filter (fun j => j ∈ s) ⊆ s := fun _ h => (mem_filter.mp h).2
  exact_mod_cast (card_le_card he).trans hc

public theorem distance_verified : Claim.distance_barrier := by
  intro α _ _ d r m H ends hd hg
  apply coded_returns_verified α r m H (fun j a => fee d j (ends a)) _ _
    (fun i => fee_bound _ _ (hg.1 i))
  intro j hj
  obtain ⟨β,fb,db,M,hm,hM,ht⟩ := hg.2 j hj
  refine ⟨β,fb,db,M,hM,?_⟩
  intro a
  change M.system.relates (H j a) (H (j+1) a) (fee d j (ends a))
  refine ⟨by unfold fee; split <;> positivity,?_⟩
  rcases ht a with ⟨hj',hp⟩|ht'
  · left
    rw [fee,ite_eq_left hj']
    exact parent_cost hd hm hp
  · exact Or.inr ht'

open ParityCycle

public theorem coded_cycle_verified : Claim.coded_cycle := by
  intro n l _ hl hn
  have he : l ≤ n := by omega
  refine ⟨executed he,zero_input l n,all_inputs he,?_⟩
  intro α _ _ d m F ends hd hf
  have hg : codedGraph d n (fun j => F (stage n l j)) ends := by
    refine ⟨hf.1,?_⟩
    intro j hj
    obtain ⟨b,h1,h2,h3⟩ := stage_change he hj
    exact hf.2 _ _ ⟨j,hj⟩ b h1 h2 h3
  have hp := distance_verified α d n m (fun j => F (stage n l j)) ends hd hg
  simp only [ParityCycle.first, ParityCycle.last] at hp
  exact hp

end
end TruthMines.Results.DistributedReadoutBarrier
