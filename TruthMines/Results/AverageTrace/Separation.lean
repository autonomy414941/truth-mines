module

public import TruthMines.Results.AverageTrace.Statement
public import TruthMines.Results.AverageTrace.Stopping

/-!
# Excluding the short-pair obstruction
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

open Filter

namespace Horizon

variable (h : Horizon p s R S)
include h

lemma finish (ht : 20*log S ≤ X) (hx : 21*S ≤ X) (hy : X ≤ 38*S) :
    ∃ l : ℕ, Finish p (localLength s) (s^40) (s^19) l (s^66) (depth s*s^15)
      (depth s) R (exp (-X)) (angular S) (capacity S) (loss S X) := by
  have he := h.loss_lower ht
  have hl := h.loss_upper ht (by linarith [h.pos])
  have hg : 10 ≤ loss S X := by linarith [h.loss_large]
  obtain ⟨l,h₁,h₂,h₃,h₄⟩ := h.start_at hx hy hl hg
  have H := h.room (exp_pos _) ((h.small ht).trans (by norm_num))
  refine ⟨l,H,hg,?_,h.angular_ok ht le_rfl (by linarith [h.pos]),?_,h₁,h₂,h.phase_near hx,
    h₃,h₄,h.late_output,h.short_read hl,h.distant hy hl,h.precision_le hl⟩
  · have hb := H.base
    refine le_trans ?_ (h.size.trans (exp_le_exp.mpr he))
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  exact (Nat.pow_le_pow_right h.spos (show 66 ≤ 68 by decide)).trans
    (Nat.le_add_left _ _)

lemma exclude : ¬ obstruction p s (depth s) := by
  rintro ⟨x,y,hx,hy,hs,hh⟩
  have hp : Pairing x y (localLength s) (s^40) :=
    ⟨hx,hy,Nat.lt_add_of_pos_right (pow_pos h.spos _),hs⟩
  obtain ⟨X,⟨ht,hu,r,hr,hg⟩,hl⟩ := h.reach hp
  obtain ⟨l,H⟩ := h.finish ht hl hu
  exact H.separate hp (h.rank_le ht (by linarith [h.pos]) hr) hg
    (hh _ (Nat.sub_le _ _))

end Horizon

/-- The budget is explicit on any sufficiently large logarithmic scale s. -/
theorem reconstruction (p : Parameter) :
    ∀ᶠ s : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ exp s →
      ∃ decode : List Bits → Bits, risk p n (budget s (depth s)) decode ≤ exp (-(s:ℝ)) := by
  filter_upwards [horizon_eventually p,reconstruction_or_pair p] with s h ht
  obtain ⟨R,H⟩ := h
  exact fun n hn => (ht n (depth s) hn H.depth_le).resolve_right H.exclude

end

end TruthMines.Results.AverageTrace
