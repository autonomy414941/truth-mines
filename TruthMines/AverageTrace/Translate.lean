module

public import TruthMines.AverageTrace.Packet

/-!
# Keeping a large discrepancy under a suitable translate
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {f g h : Bits → ℂ} {α β γ : ℂ}
variable {P Q : Mark}
variable {W : ℕ → ℝ}
variable {S U : List Tone} {T : Tone}
variable {G : List Gate} {g₀ : Gate}
variable {A C D : Curve} {ν : ℂ}
variable {M : ℝ}
variable {o h₀ D₀ J : ℕ}

variable {F : Row}

lemma packet_sum (N m l d : ℕ) (F : Row) (z : ℂ) :
    (∑ J ∈ range (2*(m*l)+1), series N d (mask (packet m l d J) F) z) =
      series N d (mask (partitions m l d) F) z := by
  simp only [series,mask,partitions,Complex.ofReal_sum,sum_mul,mul_sum]
  rw [sum_comm]

lemma packet_tail (hl : 0 < l) (hL : 0 ≤ L) (hf : ∀ i, ‖F i‖ ≤ L)
    (ha : 0 < a) (hz : ‖z‖ = exp (-a)) (N m d : ℕ) :
    ‖series N d F z - series N d (mask (partitions m l d) F) z‖ ≤
      N*L*exp (-a*(m*l:ℕ)) := by
  rw [series,series,← sum_sub_distrib,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N d))
    (mul_nonneg hL (exp_pos _).le))
  apply sum_norm_range
  intro i _
  rw [mask]
  by_cases hi : i ≤ m*l
  · rw [partitions_eq hl hi,Complex.ofReal_one,one_mul,sub_self,norm_zero]
    positivity
  have hp := partitions_le hl m d (d+i)
  have he : ‖1-(partitions m l d (d+i):ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hp.2],by linarith [hp.1]⟩
  rw [← mul_sub,show F (d+i)-(partitions m l d (d+i):ℂ)*F (d+i) =
    (1-(partitions m l d (d+i):ℂ))*F (d+i) by ring,norm_mul,norm_mul,norm_pow,hz,
    ← exp_nat_mul,mul_comm L]
  apply mul_le_mul _ ((mul_le_of_le_one_left (norm_nonneg _) he).trans (hf _))
    (by positivity) (exp_pos _).le
  rw [exp_le_exp,mul_comm (i:ℝ),neg_mul,neg_mul,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) ha.le

lemma choose_packet (hl : 0 < l) (hL : 0 ≤ L) (hf : ∀ i, ‖F i‖ ≤ L)
    (ha : 0 < a) (hz : ‖z‖ = exp (-a)) (hE : 1 ≤ E) (hs : N*L ≤ exp E)
    (hm : 4*E ≤ a*(m*l:ℕ)) (hc : ((2*(m*l)+1:ℕ):ℝ) ≤ exp E)
    (hg : exp (-E) ≤ ‖series N d F z‖) :
    ∃ J ≤ 2*(m*l), exp (-(4*E)) ≤ ‖series N d (mask (packet m l d J) F) z‖ := by
  by_contra! hh
  have he := packet_tail hl hL hf ha hz N m d
  have ht := he.trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
  rw [← exp_add] at ht
  have hu : ‖series N d (mask (partitions m l d) F) z‖ ≤ exp (-(3*E)) := by
    rw [← packet_sum]
    refine le_trans (sum_norm_range (fun i (hi : i < 2*(m*l)+1) => (hh i (by omega)).le)) ?_
    refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  have hv := ht.trans (exp_le_exp.mpr (show E + -a*(m*l:ℕ) ≤ -(3*E) by linarith))
  have hw := (norm_le_norm_sub_add _ _).trans (add_le_add hv hu)
  have hs' := times_exp_lt (show (2:ℝ) < -E - -(3*E) + 1 by linarith)
  linarith

end

end TruthMines.AverageTrace
