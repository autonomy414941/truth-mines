module

public import TruthMines.Results.SandglassCoupling.Anticorrelation
public import TruthMines.Results.Sandglass.Projection

/-!
# Applying the coupling to recovering pairs

Fix B₀ and expose the bits of A outside it. The first recovery
condition makes this projection injective. For a dependent copy A′,
the second condition makes the bits of B outside A′ sufficient.
Taking expectations over B₀ gives a bound in the two marginal bit
probabilities, valid for arbitrary laws on the two families.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

def combined (a b : ℝ) :=
  b * credit a (binEntropy b) + 0.203 * baseline a * binEntropy b

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  {X : Side I A} {Y : Side I B}
  (hx : Recovers X Y) (hy : Recovers Y X) (p : Law A) (q : Law B)

include hx hy in
theorem one_projection (b : B) :
    0.594*p.entropy + 0.203*(q.entropy - p.mean (fun a ↦ q.info (cut X Y a))) ≤
      ∑ i, (off i (Y.set b) * credit (p.absent X.set i) (binEntropy (q.absent Y.set i)) +
        0.203 * baseline (p.absent X.set i) * binEntropy (q.absent Y.set i)) := by
  let w := fun i ↦ binEntropy (q.absent Y.set i)
  have hw (i : I) : 0 ≤ w i := binEntropy_nonneg (q.absent_nonneg ..) (q.absent_le ..)
  have hw' (i : I) : w i ≤ 1 :=
    binEntropy_le_log_two.trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have he : Function.Injective (Law.proj X.set (Y.set b)ᶜ) := by
    intro a a' ha
    apply hx a b a' b
    ext i
    simpa [Law.proj] using Finset.ext_iff.mp ha i
  obtain ⟨c,hc⟩ := coupled p X.set w hw hw' (Y.set b) he
  refine le_trans (add_le_add le_rfl ?_) hc
  have hh := c.joint.mono (fun z _ ↦ residual_code hy q z.1 z.2)
  rw [Law.sub,Law.const,c.left (fun a ↦ q.info (cut X Y a)),Law.sum_mean] at hh
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.203)).trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Law.rmul,← mul_assoc]
  rfl

include hx hy in
theorem two_draws :
    0.594*p.entropy + 0.203*(q.entropy - p.mean (fun a ↦ q.info (cut X Y a))) ≤
      ∑ i, combined (p.absent X.set i) (q.absent Y.set i) := by
  refine (q.le_mean (fun b _ ↦ one_projection hx hy p q b)).trans_eq ?_
  rw [q.sum_mean]
  apply sum_congr rfl
  intro i _
  rw [q.add,q.rmul,q.const]
  rfl

variable [Nonempty A] [Nonempty B]

include hx hy in
theorem conditioned (h : Scaled X Y) :
    0.594*h.flip.hidden + 0.203*(h.hidden-h.shown) ≤ ∑ i, h.slice i combined := by
  rw [Scaled.hidden,h.mask_flip,Scaled.hidden,Scaled.shown,← Law.sub,← Law.mul,← Law.mul,
    ← Law.add]
  refine (h.mask.mono (fun c _ ↦ two_draws hx hy (X.given c) (Y.given c))).trans_eq ?_
  rw [Law.sum_mean]
  exact sum_congr rfl fun i _ ↦ (h.slice_of_zero i combined (by norm_num [combined,credit])).symm


end TruthMines.Sandglass.Antithetic
