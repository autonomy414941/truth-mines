module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.BoundaryAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The total mass of local probes times the squared chord controls the energy cost. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


open BoundaryAction

public theorem boundary_verified : Claim.boundary := by
  intro α _ _ m C Y N checks h hv p hp hm
  obtain ⟨U,hu,hg⟩ := Interlace.pair h
  let c i := if i ∈ checks then chord C.q ^ 2 else 0
  have ht (i : Fin m) : twoPhases U Uᴴ (Y i) (N i) (c i) ∧
      twoPhases U Uᴴ (N i) (Y i) (c i) := by
    have hi := hv i
    by_cases hmem : i ∈ checks
    · rw [ite_eq_left hmem] at hi
      obtain ⟨he,hE,F,hF,ha⟩ := hi
      obtain ⟨V,hV,hc,hd⟩ := hg F hF
      have hb := probe_pair hE hu.1 hV.1 hc (hV.2.2.2.2 _ ha) hd
      rw [← he]
      simp only [c,ite_eq_left hmem]
      exact ⟨hb,hb⟩
    · rw [ite_eq_right hmem] at hi
      simp only [c,ite_eq_right hmem]
      exact pin_pair hi hu
  have he : (∑ i,p i * c i) = (∑ i ∈ checks, p i) * chord C.q ^ 2 := by
    simp only [c,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,sum_mul]
  have hu' := Interlace.conjugate hu
  have hf := from_unitaries hp hu.1 hu.2.1 hu'.1 hu'.2.1 (fun i => (ht i).1)
  have hr := from_unitaries hp hu.1 hu.2.1 hu'.1 hu'.2.1 (fun i => (ht i).2)
  rw [he] at hf hr
  refine ⟨?_,hf,hr⟩
  have hw := sum_le_sum_of_subset_of_nonneg (subset_univ checks)
    (fun i _ _ => hp i)
  rw [hm] at hw
  exact (mul_le_of_le_one_left (sq_nonneg _) hw).trans
    (pow_le_pow_left₀ (Interlace.chord_pos _) (Interlace.chord_bound _) _)

end
end TruthMines.Results.DistributedReadoutBarrier
