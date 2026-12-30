module
public import TruthMines.Results.DistributedReadoutBarrier.PairFault
public import TruthMines.Results.DistributedReadoutBarrier.MainProof
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Upper bound for the one fixed NO witness at arbitrary injection scale. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {A : Instance n} {W : Network n b d c q} {H G : Op (Space b d c q)}
  {ρ τ : ℝ}

private theorem two_ports (hW : W.realizes A) (x : Input n)
    (hij : i ≠ j) (ht : 0 ≤ τ) (hG : G *ᵥ W.raw x = 0)
    (hp : P.freeAt i W G τ) (hq : Q.freeAt j W G τ)
    (hf : P.flatAfter Q i j (W.raw x))
    (hg : W.grouped {i,j} (fun _ => ρ) (d * ρ^2)) :
    ∃ u : Vec b d c q, G *ᵥ u = 0 ∧ (∀ z, u (0,z) = W.raw x (0,z)) ∧
      ({W with branch := fun _ f z => u (f,z)} : Network n b d c q).faultMass {i,j} x ≤
        2 * ((d+1 : ℝ) * τ * ρ^2) + ((d+1 : ℝ) * τ * ρ^2)^2 := by
  have hpi := hp.2.2 x
  have hqj := hq.2.2 x
  have fp := Port.fixed hpi
  have fq := Port.fixed hqj
  have hv (f) : massAt (W.raw x) f = 1 := hW.2.2.2.1 x f
  let u := P.retain i (Q.retain j (W.raw x))
  refine ⟨u,?_,?_,?_⟩
  · unfold u
    rw [hp.2.1, hq.2.1, hG, Port.retain_zero, Port.retain_zero]
  · intro z
    exact (Port.fixed_after hij fp Q 0 rfl z).trans (fq 0 rfl z)
  · have h1 : ∑ a : Letter d, massAt u (update 0 i a) ≤ τ * (d+1 : ℝ) := by
      unfold u
      rw [P.commute Q hij]
      simp_rw [fixed_slice hij.symm fq P]
      exact mass_single hpi hp.1 hv 0
    have h2 : ∑ t : Letter d, massAt u (update 0 j t) ≤ τ * (d+1 : ℝ) := by
      unfold u
      simp_rw [fixed_slice hij fp Q]
      exact mass_single hqj hq.1 hv 0
    have h3 := mass_pair hij ht hp.1 hqj hq.1 hf hv
    apply le_trans (pair_fault hij hW.2.2.1 hg u x)
    apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ))
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg ρ)))
        (mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ ρ^4 by positivity)))
    exact le_of_eq (by ring)

public theorem scale_witness (hW : W.realizes A) (hz : W.noise = 0)
    (hs : ∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0)
    (ht : 0 ≤ τ) (h : W.scaleTest H ρ τ) :
    energy H W.candidate ≤ 3 * (d+1 : ℝ) * τ * ρ^2 := by
  let z := (d+1 : ℝ) * τ * ρ^2
  have hn : 0 ≤ z := by unfold z; positivity
  have he := h.1
  rw [show 3 * (d+1 : ℝ) * τ * ρ^2 = 3*z by unfold z; ring]
  by_cases hsmall : z ≤ 1
  · rcases h.2 with ho | ⟨V,i,j,P,Q,G,hij,hJ,hV,hp,hc,hg,_,_,hG,hker,hp',hq',hf⟩
    · have e := ho W.candidate (fun p h => ite_eq_right (fun he => h he.2))
      rw [energy, overlap, e, dotProduct_zero, Complex.zero_re]
      exact mul_nonneg (by norm_num) hn
    · obtain ⟨x,hx⟩ := hs _ hc
      have hx' (i : Fin c) (hi : i ∈ V.reads) : W.sent A x i = 0 := by
        unfold Network.sent
        split
        · next h => exact hx _ (mem_image_of_mem W.row (mem_inter.mpr ⟨hi,h⟩))
        · rfl
      rw [hJ] at hg
      obtain ⟨u,hu,h0,hm⟩ := two_ports hW x hij ht (hG x) hp' hq' (hf x) hg
      let W' : Network n b d c q := {W with branch := fun _ f y => u (f,y)}
      have hclean : W'.clean V 1 x = W.clean V 1 x := by
        funext p
        simp only [Network.clean, W', h0]
        rfl
      have hu' : H *ᵥ W'.history 1 x = 0 := (hker u).mpr hu
      have hlo := clean_lower hW he hV hp 1 x hx'
      have hhi := clean_upper_general (W := W') hW.2.2.1 he hV (a := 1)
        (fun _ => one_ne_zero) x hu'
      rw [hz, sub_zero, one_pow, one_mul] at hlo
      rw [hclean, hJ] at hhi
      simp only [Pi.one_apply, norm_one, one_pow, max_self, prod_const_one, one_mul] at hhi
      apply (hlo.trans hhi).trans
      apply hm.trans
      change 2*z + z^2 ≤ 3*z
      nlinarith
  · have hy := (he.2 W.candidate).2
    rw [unit_candidate hW] at hy
    linarith

end
end TruthMines.Results.DistributedReadoutBarrier
