module
public import TruthMines.Results.DistributedReadoutBarrier.Completeness
public import TruthMines.Results.DistributedReadoutBarrier.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Distance between the two kernels controls differences of *physical*
energies, with no assumption on the vector under test. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α : Type} [Fintype α] {G H : Op α} {ε μ ρ : ℝ}


public theorem vnorm_nonneg (v : α → ℂ) : 0 ≤ vectorNormSq v :=
  sum_nonneg fun _ _ => sq_nonneg _

public theorem projection_effect (hh : G.IsHermitian) (hp : G * G = G) : effect G := by
  refine ⟨hh,fun v => ?_⟩
  obtain ⟨e,f⟩ := energy_proj hh hp v
  exact ⟨(vnorm_nonneg _).trans_eq e.symm, sub_nonneg.mp ((vnorm_nonneg _).trans_eq f)⟩

public theorem two_vector (u v : α → ℂ) (t : ℝ) (ht : 0 < t) :
    t * vectorNormSq (u+v) ≤
      (t+t^2) * vectorNormSq u + (1+t) * vectorNormSq v := by
  unfold vectorNormSq
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Pi.add_apply]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) ht.le)
  nlinarith [sq_nonneg (t*‖u i‖-‖v i‖)]

public theorem reverse_distance {u v : α → ℂ} (he : 0 < ε) (he' : 6*ε ≤ 1)
    (h : vectorNormSq (u-v) ≤ (3*ε)^2 * vectorNormSq u) :
    vectorNormSq (v-u) ≤ (6*ε)^2 * vectorNormSq v := by
  have hn := two_vector (u-v) v 1 (by norm_num)
  rw [sub_add_cancel] at hn
  have hle : (3*ε)^2 ≤ (1:ℝ)/4 := by nlinarith
  have h1 : vectorNormSq u ≤ 4 * vectorNormSq v := by
    linarith [mul_le_mul_of_nonneg_right hle (vnorm_nonneg u)]
  have h2 : vectorNormSq (v-u) = vectorNormSq (u-v) := by
    unfold vectorNormSq
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  rw [h2]
  exact h.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg (3*ε))).trans_eq (by ring))

public theorem projector_compare (hg : G.IsHermitian) (gp : G * G = G)
    (hh : H.IsHermitian) (h2 : H * H = H)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (close : ∀ u, G *ᵥ u = 0 → ∃ v, H *ᵥ v = 0 ∧
      vectorNormSq (u-v) ≤ t^2 * vectorNormSq u) (w : α → ℂ) :
    energy H w ≤ energy G w + 2*t * vectorNormSq w := by
  have e : G *ᵥ (w - G *ᵥ w) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, gp, sub_self]
  obtain ⟨v,hv,hd⟩ := close _ e
  have hval : energy H w = energy H (w-v) := by
    have hsub : H *ᵥ (w + (v-w)) = 0 := by rw [add_sub_cancel, hv]
    rw [kernel_transfer hh hsub]
    have hneg : v - w = -(w - v) := (neg_sub _ _).symm
    rw [hneg, energy, energy, overlap, overlap, Matrix.mulVec_neg, star_neg, neg_dotProduct,
      dotProduct_neg, neg_neg]
  have hsplit := two_vector (G *ᵥ w) (w - G *ᵥ w - v) t ht
  rw [← add_sub_assoc, add_sub_cancel] at hsplit
  have h0 := (projection_effect hh h2).2 (w-v) |>.2
  have hn := (projection_effect hg gp).2 w |>.1
  obtain ⟨e1,e2⟩ := energy_proj hg gp w
  have step := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+t by positivity)
  have hs : (1+t)*vectorNormSq (w - G *ᵥ w - v) ≤
      2 * t^2 * vectorNormSq (w - G *ᵥ w) := by
    apply step.trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (vnorm_nonneg _)
  rw [hval]
  apply h0.trans
  apply le_of_mul_le_mul_left _ ht
  rw [← e1] at hsplit
  rw [e2] at hs
  linarith [mul_nonneg (sq_nonneg t) hn]

end
end TruthMines.Results.DistributedReadoutBarrier
