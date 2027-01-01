module

public import TruthMines.Results.SyncTrace.Source

/-!
# Uniform growth of lifted histories at a logarithmic rank
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}
variable {F G : Sym → Signal} {e u₀ : Sym → ℂ}
variable {S X Y : ℝ} {p : Parameter}

lemma fit_angle (h : Horizon p n R S) (hδ : 10^22 ≤ S*δ) :
    (↑R+1)*angular S ≤ δ := by
  have hS := h.pos
  unfold angular
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hδ (show 0 ≤ S^3 by positivity)
  have hc : 1 ≤ S^3 := one_le_pow₀ h.one
  linarith [h.cap]

lemma cost_gain (h : Horizon p n R S) (hH : 2 ≤ H) (hHS : H ≤ S) :
    gain H n (R+1) ≤ exp (S^6) := by
  have hS := h.pos
  have hH₀ : 0 ≤ H := by linarith
  have hl : (n:ℝ)+1 ≤ exp (2*S) := by
    rw [two_mul,exp_add,h.scale]
    nlinarith [h.self,h.large]
  have hs : 16*H^3 ≤ exp (4*S) := by
    have hu := h.exponent 4
    norm_num at hu
    rw [hu,show (n:ℝ)^4=(n:ℝ)*n^3 by ring]
    exact mul_le_mul (by linarith [h.large,h.self]) (pow_le_pow_left₀ hH₀
      (hHS.trans h.self) _) (by positivity) (by positivity)
  unfold gain
  refine (mul_le_mul hs (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have hu : S ≤ S^5 := by simpa using h.power (show 1 ≤ 5 by decide)
  linarith only [mul_le_mul_of_nonneg_right h.cost_rank hS.le,
    mul_le_mul_of_nonneg_right h.large (show 0 ≤ S^5 by positivity),hu,h.pos]

lemma cost_growth (h : Horizon p n R S) (hH : 2 ≤ H) (hHS : H ≤ S) :
    growth H n R ≤ exp (S^11) := by
  have hS := h.pos
  have hg := gain_low hH n (R+1)
  unfold growth
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (power_exp 4 (by norm_num) R)
    (by norm_num : (0:ℝ) ≤ 2)) (pow_le_pow_left₀ (by linarith) (cost_gain h hH hHS) _)
      (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,mul_assoc,← exp_add]
  apply times_exp
  push_cast
  have ht := h.power (show 4 ≤ 10 by decide)
  have hu := h.power (show 6 ≤ 10 by decide)
  linarith only [mul_le_mul_of_nonneg_right h.cost_rank (show 0 ≤ S^6 by positivity),
    mul_le_mul_of_nonneg_right h.large (show 0 ≤ S^10 by positivity),ht,hu,h.cost_rank]

lemma cost_test (h : Horizon p n R S) (hH : 2 ≤ H) (hHS : H ≤ S) (hr : r ≤ R) :
    growth H n R^(r+1)*((↑(localLength n*n:ℕ):ℝ)+1)^(r+2) ≤ exp (S^16) := by
  have hS := h.pos
  have hg := growth_low hH n R
  have hl : (↑(localLength n*n:ℕ):ℝ)+1 ≤ exp (101*S) := by
    rw [Nat.cast_mul,show 101*S = 100*S+S by ring,exp_add,h.scale]
    linarith only [mul_le_mul_of_nonneg_right h.length (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) (localLength n),h.large,h.self,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (localLength n)) (Nat.cast_nonneg (α := ℝ) n)]
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith) (cost_growth h hH hHS) _)
    (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have hu : S ≤ S^15 := by simpa using h.power (show 1 ≤ 15 by decide)
  have hr' : (r:ℝ)+1 ≤ S^4 := (by gcongr : (r:ℝ)+1 ≤ R+1).trans h.cost_rank
  linarith only [mul_le_mul_of_nonneg_right hr' (show 0 ≤ S^11 by positivity),
    mul_le_mul_of_nonneg_right hr' hS.le,hu,h.power (show 5 ≤ 15 by decide),
    mul_le_mul_of_nonneg_right h.large (show 0 ≤ S^15 by positivity),h.pos]

end

end TruthMines.Results.SyncTrace
