module

public import TruthMines.Results.AverageTrace.Actions

/-!
# The latest-letter step with a bandlimited mask
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {σ : Type} [Inhabited σ] [Marks σ]
variable {x y w : List σ} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : List σ → ℂ} {α β γ : ℂ}
variable {P Q : MarkOn σ}
variable {W : ℕ → ℝ}
variable {S U : List (Tone σ)} {T : Tone σ}
variable {G : List (Gate σ)} {g₀ : Gate σ}
variable {A C D : Curve σ} {ν : ℂ}
variable {M : ℝ}
variable {K : Row} {J : Row → Curve σ}

lemma Bridge.earlier (H : Bridge p a b δ r R N B M)
    (hg : ∀ g ∈ G, Tone.Valid a δ r g.tone)
    (hm : Band N b M (tilt W (-b) d)) :
    Cover N b δ (G.length*(r+1)) G.length M (histories W b d G) := by
  induction G with
  | nil => rw [List.length_nil,zero_mul]; exact Cover.one N b δ M
  | cons g G ih =>
    have hh := hm.cover H.large (H.history_action (hg g (by simp)))
    have hu := ih (fun u hu => hg _ (List.mem_cons_of_mem _ hu))
    rw [List.length_cons,add_mul,one_mul,add_comm _ (r+1),add_comm G.length]
    exact hh.mul hu H.positive.le H.nonneg

lemma Bridge.landed (H : Bridge p a b δ r R N B M)
    (hg : ValidGroup a b δ r T G)
    (hm : ∀ t : ℝ, |t| ≤ 4*b → Band N b M (tilt W t d)) :
    Cover N b δ ((G.length+1)*(r+1)) (G.length+1) M (landed W b d T G) := by
  have hb := H.positive
  have hl : (G.length:ℝ)+1 ≤ 4 := by exact_mod_cast hg.short
  have ht := (hm ((G.length+1:ℝ)*b)
    (by rw [abs_of_pos (by positivity)]; gcongr)).cover H.large (H.top_action hg.anchor.1)
  have he := H.earlier hg.earlier (hm (-b) (by rw [abs_neg,abs_of_pos hb]; linarith))
  rw [add_mul,one_mul,add_comm _ (r+1),add_comm G.length]
  exact ht.mul he hb.le H.nonneg

lemma Bridge.advance (H : Bridge p a b δ r R N B M) (h : Pairing x y N d)
    (hd : Detect W x y N a b δ r L) (hL : 10 ≤ L) (hl : 201*L ≤ M)
    (hm : ∀ t : ℝ, |t| ≤ 4*b → Band N b M (tilt W t d)) :
    Pivot x y N d b δ (4*(r+1)) (6*M) := by
  obtain ⟨T,G,hg,he⟩ := hd.latest_gap hL
  rw [← land hg h W] at he
  refine (H.landed hg hm).pivot h H.positive.le H.nonneg hg.short
    (Nat.mul_le_mul_right _ hg.short) hg.unit hg.freq H.large ?_
    ((exp_le_exp.mpr (neg_le_neg hl)).trans_lt he)
  have hn : (N:ℝ) ≤ exp (M/4) := by
    refine le_trans ?_ H.size
    exact (show (N:ℝ) ≤ N+1 by linarith).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ H.toRoom.one))
  exact (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans
    (times_exp (by linarith [H.large]))

end

end TruthMines.Results.AverageTrace
