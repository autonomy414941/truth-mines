module

public import TruthMines.Results.BlackwellFeedback.Scalar
public import TruthMines.Core.InformationTheory.BinaryEntropy
public import TruthMines.Results.Sandglass.Aggregate

/-!
# The nonadaptive baseline

Specialize the noisy-union argument of Fang and Huang
(arXiv:2609.01483) to odds two. Fixing either message, the
other set is determined by the coordinates outside the fixed
set. The entropy cost of revealing the mask cancels against
its conditional entropy and the remaining hidden information.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Feedback

open Finset Filter Real
open scoped Classical
open TruthMines.Sandglass TruthMines.Core.InformationTheory

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y 2)

private theorem tangent_third {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    binEntropy z ≤ log (3/2) + log 2 * z := by
  have hh := binEntropy_tangent hz hz' (y := 1/3) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/3 = 2/3 by norm_num,log_div (by norm_num) (by norm_num),
    log_div (by norm_num) (by norm_num),log_one] at hh
  rw [log_div (by norm_num) (by norm_num)]
  linarith only [hh,sq_nonneg (z-1/3)]

private theorem side_bound (hy : ∀ a, Function.Injective (fun b ↦ cut Y X b a)) :
    h.mask.entropy + h.hidden ≤ Fintype.card I * log (3/2) + h.noise := by
  have hu (i : I) := tangent_third (h.masked_nonneg i) (h.masked_le i)
  have hc : h.mask.entropy ≤ Fintype.card I * log (3/2) + ∑ i, log 2 * h.masked i := by
    refine h.mask_upper.trans ?_
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ ↦ hu i)
  have hd : h.hidden + ∑ i, log 2 * h.masked i ≤ h.noise := by
    refine (add_le_add_left (h.direct_injective hy) _).trans (le_trans ?_ h.noise_bound)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [h.masked_eq,← h.slice_mul,← h.slice_add]
    apply h.slice_le
    intro a b ha _ hb hb'
    linarith only [mul_le_mul_of_nonneg_left (local_inequality hb hb') ha]
  linarith only [hc,hd]

/-- Cancellativity in each argument gives the sharp sum-rate bound. -/
theorem cancellative_bound (u : A → Finset I) (v : B → Finset I)
    (hu : ∀ b, Function.Injective (fun a ↦ u a \ v b))
    (hv : ∀ a, Function.Injective (fun b ↦ v b \ u a)) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 2 * Fintype.card I * log (3/2) := by
  obtain ⟨X,Y,hx,hy,h⟩ := scale_at 2 (by norm_num) u v
  subst u v
  have h₁ := side_bound h hv
  have h₂ := side_bound h.flip hu
  have hm := h.flip.mask_identity
  rw [h.mask_flip] at h₂ hm
  linarith only [h₁,h₂,hm,h.mask_identity]


end TruthMines.BMC.Feedback
