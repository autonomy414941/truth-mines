module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.Privacy
public import TruthMines.Results.DistributedReadoutBarrier.Expansion
public import TruthMines.Results.DistributedReadoutBarrier.SparseRows
public import TruthMines.Results.DistributedReadoutBarrier.FarSigns

/-!
# Distributed readout barrier

For each term only its own inspected rows need to be satisfiable. The auxiliary
input x witnessing that property may change from one term to the next. The
physical vector tested by the Hamiltonian remains fixed throughout.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

variable {A : Instance n} {W : Network n b d c q}

public theorem test_bound (hW : W.realizes A)
    (hs : ∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0)
    {H : Op (Space b d c q)} {ε : ℝ} (ht : W.test H ε) :
    energy H W.candidate ≤ ε := by
  rcases ht with ⟨he,hε,⟨V,a,hV,hp,hcard,ha,hker,hprice⟩ | hout⟩
  · obtain ⟨x,hx⟩ := hs _ hcard
    have hx' (i : Fin c) (hi : i ∈ V.reads) : W.sent A x i = 0 := by
      unfold Network.sent
      split
      · next h => exact hx _ (mem_image_of_mem W.row (mem_inter.mpr ⟨hi,h⟩))
      · rfl
    apply le_trans _ hprice
    apply (le_div_iff₀ (pow_pos (sub_pos.mpr hW.2.1) V.reads.card)).mpr
    rw [mul_comm]
    exact (clean_lower hW he hV hp a x hx').trans (clean_upper hW he hV ha x (hker x))
  · have h0 := hout W.candidate (fun p hp => ite_eq_right (fun h => hp h.2))
    rw [energy, overlap, h0, dotProduct_zero, Complex.zero_re]
    exact hε

public theorem verified : Claim.distributed_readout_barrier := by
  intro n hn
  obtain ⟨f,hf⟩ := expanding_table hn
  obtain ⟨p,hp⟩ := sparse_ports f hf
  obtain ⟨rhs,hr⟩ := far_signs hn p
  obtain ⟨hsp,hs⟩ := hp rhs
  refine ⟨⟨p,rhs⟩, hsp, source_lower hn _ hr, hs, ?_⟩
  intro b d c q W hW
  refine ⟨unit_candidate hW, ?_⟩
  intro m H w ε hw _ htests
  rw [energy_weighted]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (test_bound hW hs (htests i)) (hw i))

end
end TruthMines.Results.DistributedReadoutBarrier
