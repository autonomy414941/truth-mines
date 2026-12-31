module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.MainProof
public import TruthMines.Results.DistributedReadoutBarrier.PortJoint

/-!
# Spectral obstruction at constant grouped fault weight

An unchecked bundle carrying one qubit through k physical qubits has occupied
fraction 2^(1-k). With no readout cost and group odds at most one, the bound
is 16 times this fraction. The same physical state works across all terms.
-/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {W : Network n b d c q} {A : Instance n} {J : Finset (Fin b)}

private theorem fault_union (W : Network n b d c q) (x : Input n)
    (J : Finset (Fin b)) (v : Vec b d c q) :
    ({W with branch := fun _ f z => v (f,z)} : Network n b d c q).faultMass J x ≤
    ∑ i ∈ J, W.loss J i v := by
  classical
  unfold Network.faultMass Network.loss
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro f _
  have nneg (i : Fin b) (_ : i ∈ J) :
      0 ≤ if f i = 0 then (0 : ℝ) else W.weight J f * massAt v f := by
    split
    · exact le_rfl
    · exact mul_nonneg (weight_nonneg _ _ _) (massAt_nonneg _ _)
  split
  · next h =>
      have hex : ∃ i ∈ J, f i ≠ 0 := by
        by_contra! bad
        apply h.2
        funext i
        by_cases hi : i ∈ J
        · exact bad i hi
        · exact h.1 i hi
      obtain ⟨i,hi,hne⟩ := hex
      apply le_trans _ (single_le_sum nneg hi)
      rw [ite_eq_right hne, Network.weight, ite_eq_left h.1]
      exact le_rfl
  · exact sum_nonneg nneg

public theorem port_test_bound (hW : W.realizes A)
    (hs : ∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0)
    {H : Op (Space b d c q)} {ε : ℝ} (htest : W.portTest H ε) :
    energy H W.candidate ≤ ε := by
  obtain ⟨he,V,a,ρ,B,τ,hd,hB,ht,hcard,hV,hp,hsize,ha,hg,ho,hprice⟩ := htest
  obtain ⟨x,hx⟩ := hs _ hsize
  have hx' (i : Fin c) (hi : i ∈ V.reads) : W.sent A x i = 0 := by
    unfold Network.sent
    split
    · next h => exact hx _ (mem_image_of_mem W.row (mem_inter.mpr ⟨hi,h⟩))
    · rfl
  obtain ⟨u,hu,h0,hl⟩ := restrict_ports hW x hd hB ht hg ho
  let W' : Network n b d c q := {W with branch := fun _ f z => u (f,z)}
  have hclean : W'.clean V a x = W.clean V a x := by
    funext p
    simp only [Network.clean, W', h0]
    rfl
  have hu' : H *ᵥ W'.history a x = 0 := hu
  apply le_trans _ hprice
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hW.2.1) V.reads.card)).mpr
  rw [mul_comm]
  apply (clean_lower hW he hV hp a x hx').trans
  rw [← hclean]
  apply (clean_upper_general (W := W') hW.2.2.1 he hV ha x hu').trans
  exact mul_le_mul_of_nonneg_left
    ((fault_union W x V.groups u).trans (loss_total hcard hB ht hl))
    (prod_nonneg (fun _ _ => le_trans (sq_nonneg _) (le_max_right _ _)))

public theorem ports_verified : Claim.open_port_barrier := by
  intro n hn
  obtain ⟨A,hsp,hr,hs,h⟩ := verified n hn
  refine ⟨A,hsp,hr,hs,?_⟩
  intro b d c q W hW
  refine ⟨(h b d c q W hW).1,?_⟩
  intro m H w ε hw _ htests
  rw [energy_weighted]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  exact (htests i).elim (test_bound hW hs) (port_test_bound hW hs)

end
end TruthMines.Results.DistributedReadoutBarrier
