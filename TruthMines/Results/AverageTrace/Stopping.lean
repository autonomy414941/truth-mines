module

public import TruthMines.Results.AverageTrace.Iteration

/-!
# Quantitative margins at the stopping scale
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {x y w : Bits} {p : Parameter} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ E B L : ℝ} {z v q : ℂ}
variable {S X Y : ℝ}

namespace Horizon

variable (h : Horizon p s R S)
include h

lemma precision_le (hE : 100*E ≤ S^131) :
    precision (depth s) ≤ exp (-(20*E)) := by
  have hh : S^131 ≤ (depth s:ℝ) := by
    unfold depth
    conv_rhs => rw [← h.scale,log_exp]
    exact Nat.le_ceil _
  have hx : exp (1/2) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq,← exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
    linarith [exp_one_lt_three]
  rw [precision,exp_neg]
  apply inv_anti₀ (exp_pos _)
  exact (exp_le_exp.mpr (show 20*E ≤ (depth s:ℝ)*(1/2) by linarith)).trans
    (by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le hx _)

lemma late_output :
    (↑(depth s*s^15:ℕ):ℝ) ≤ rate p/2*(s^19:ℕ) := by
  have hs : (2:ℝ) ≤ s * rate p := by
    linarith [h.retain,mul_le_mul_of_nonneg_right h.self (rate_pos p).le]
  have hm : (depth s:ℝ) ≤ s := Nat.cast_le.mpr h.depth_le
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (s:ℝ)^15),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (s:ℝ)^18),
    h.power_s (show 16 ≤ 18 by decide)]

lemma short_read (hE : 100*E ≤ S^131) :
    20*E ≤ (rate p/2)^2*(s^19:ℕ)/8 := by
  have hs : (4:ℝ) ≤ s * rate p := by
    linarith [h.retain,mul_le_mul_of_nonneg_right h.self (rate_pos p).le]
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hs 2
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (s:ℝ)^17),
    h.power_s (show 1 ≤ 17 by decide),hE,h.samples,Nat.cast_nonneg (α := ℝ) s]

lemma distant (hy : X ≤ 38*S) (hE : 100*E ≤ S^131) :
    20*E ≤ exp (-X)/8*(s^66:ℕ) := by
  have he := h.exponent 38
  norm_num at he
  have hh : exp X ≤ (s:ℝ)^38 := (exp_le_exp.mpr hy).trans_eq he
  have ht := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (s:ℝ)^3)
  have hs : 2 ≤ s := by exact_mod_cast (show (2:ℝ) ≤ s by linarith [h.self,h.large])
  have hc : 160*E ≤ (s:ℝ)^3 := by
    have hu := h.power_s (show 2 ≤ 3 by decide)
    have h₃ : (2:ℝ) ≤ s := by exact_mod_cast hs
    nlinarith [h.samples]
  rw [Nat.cast_pow,exp_neg,div_mul_eq_mul_div,← div_eq_inv_mul,le_div_iff₀ (by norm_num),
    le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hc (exp_pos X).le,ht,h.power_s (show 41 ≤ 66 by decide)]

lemma phase_near (hx : 21*S ≤ X) :
    (↑(s^19:ℕ):ℝ)*(10^8*exp (-X)) ≤ 1/16 := by
  have he := h.exponent 21
  norm_num at he
  have hu := he.ge.trans (exp_le_exp.mpr hx)
  rw [Nat.cast_pow,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hs : (10:ℝ)^10 ≤ s := by linarith [h.large,h.self]
  linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (s:ℝ)^19),
    h.power_s (show 20 ≤ 21 by decide),hu,show (0:ℝ) ≤ s^19 by positivity]

lemma start_at (hx : 21*S ≤ X) (hy : X ≤ 38*S) (hE : 100*E ≤ S^131) (he : 10 ≤ E) :
    ∃ l : ℕ, l ≤ s^40 ∧ s^19 ≤ l ∧ 8*E ≤ exp (-X)*l ∧ exp (-X)*l ≤ 10*E := by
  let l := ⌈8*E/exp (-X)⌉₊
  have he' : (0:ℝ) ≤ E := by linarith
  have hl : 8*E/exp (-X) ≤ l := Nat.le_ceil _
  have hu : (l:ℝ) < 8*E/exp (-X)+1 := Nat.ceil_lt_add_one (by positivity)
  have hc : exp (-X) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.pos])
  have ht := mul_lt_mul_of_pos_left hu (exp_pos (-X))
  rw [mul_add,mul_div_cancel₀ _ (exp_pos _).ne',mul_one] at ht
  rw [div_le_iff₀ (exp_pos _),mul_comm (l:ℝ)] at hl
  refine ⟨l,?_,?_,hl,by linarith⟩
  · unfold l
    rw [Nat.ceil_le,Nat.cast_pow,exp_neg,div_inv_eq_mul]
    have hh := h.exponent 38
    norm_num at hh
    have hh' : 8*E ≤ (s:ℝ) := by linarith [h.samples]
    refine le_trans (mul_le_mul hh' ((exp_le_exp.mpr hy).trans_eq hh)
      (exp_pos _).le (Nat.cast_nonneg _)) ?_
    rw [← pow_succ']
    exact h.power_s (by decide)
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_left _ (exp_pos (-X))
  linarith [h.phase_near hx]

end Horizon

end

end TruthMines.Results.AverageTrace
