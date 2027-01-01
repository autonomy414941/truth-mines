module

public import TruthMines.Results.CircularTrace.Anchor

/-!
# Shrinking the frequency disks for joint observation of many factors
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

/-- M is the number of linear statistics that may be multiplied.
Scale both the aperture and the damping by 1/M. -/
structure Plan (p : Parameter) (n R M : ℕ) (S : ℝ) : Prop extends Horizon p n R S where
  positive : 1 ≤ M

namespace Plan

variable (h : Plan p n R M S)
include h

lemma one_count : (1:ℝ) ≤ M := by exact_mod_cast h.positive

lemma count_pos : 0 < (M:ℝ) := zero_lt_one.trans_le h.one_count

lemma aperture : 0 ≤ angular S/M := by
  have hs := h.pos
  have hm := h.count_pos
  unfold angular
  positivity

omit h in
lemma short (hN : N ≤ n) : N ≤ localLength n :=
  hN.trans ((Nat.le_self_pow (by decide : 40 ≠ 0) n).trans (Nat.le_add_right _ _))

lemma room_small (hN : N ≤ n) (ha : 0 < a) (ha' : a ≤ 1) :
    Room p (a/M) (angular S/M) R N (capacity S) := by
  have H := h.room ha ha'
  have hm := h.count_pos
  have hp := rate_pos p
  refine ⟨by positivity, (div_le_self ha.le h.one_count).trans ha', h.aperture,?_,H.base,?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_self (mul_nonneg (by positivity) H.nonneg) h.one_count).trans H.width
  refine le_trans ?_ H.cost
  have hn := short hN
  gcongr

lemma room_many (hN : N ≤ n) :
    Room p 1 (angular S/M) (R*M) N (capacity S^M) := by
  have H := h.room (by norm_num : (0:ℝ) < 1) le_rfl
  have hp := rate_pos p
  have hc := H.one
  have hm := h.count_pos
  have he := le_self_pow₀ hc (show M ≠ 0 by have := h.positive; omega)
  refine ⟨zero_lt_one,le_rfl,h.aperture,?_,H.base.trans he,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ hm,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right H.width hm.le,
      mul_le_mul_of_nonneg_right h.one_count H.nonneg]
  have hh : 1 ≤ 6*((localLength n:ℝ)+1)/rate p := by
    rw [le_div_iff₀ hp]
    linarith [rate_lt p,Nat.cast_nonneg (α := ℝ) (localLength n)]
  have hs := pow_le_pow_left₀ (by positivity) H.cost M
  refine le_trans ?_ hs
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div (6*((localLength n:ℝ)+1)),
    mul_pow,← pow_mul]
  have hn := short hN
  exact mul_le_mul_of_nonneg_right ((by gcongr : 6*((N:ℝ)+1)/rate p ≤
    6*((localLength n:ℝ)+1)/rate p).trans
    (le_self_pow₀ hh (show M ≠ 0 by have := h.positive; omega))) (by positivity)

lemma size_small (hN : N ≤ n) (hr : r ≤ R) :
    2*((N:ℝ)+1)*capacity S^r ≤ exp (S^21) := by
  have hc := (h.room (by norm_num : (0:ℝ) < 1) le_rfl).one
  have hn := short hN
  refine le_trans ?_ h.size
  gcongr
  omega

lemma scale_angle (hX : 20*log S ≤ X) (hY : X ≤ Y) (hy : Y ≤ 9/5*X) :
    2*(exp (-Y)/M+10^7*(exp (-X)/M))^2 ≤ angular S/M*(exp (-Y)/M) := by
  have hm := h.count_pos
  rw [← mul_div_assoc,← add_div,div_pow,← mul_div_assoc,div_mul_div_comm,← sq (M:ℝ)]
  exact div_le_div_of_nonneg_right (h.angular_ok hX hY hy) (sq_nonneg _)

lemma scale_rank (ht : 20*log S ≤ X) (hu : X ≤ 38*S) (hr : (r:ℝ)+2 ≤ X^3) :
    r+2 ≤ R := by
  have he : X^3 ≤ (40*S)^3 := pow_le_pow_left₀ (by linarith [h.start]) (by linarith [h.pos]) _
  exact_mod_cast hr.trans (he.trans h.rank)

end Plan

end

end TruthMines.Results.CircularTrace
