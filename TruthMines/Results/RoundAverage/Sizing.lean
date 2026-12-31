module

public import TruthMines.Results.RoundAverage.Regime

/-!
# Read windows and clutter probabilities at the chosen scales
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

namespace Regime

variable (h : Regime p k s R n)
include h

lemma retained (i j : ℕ) (hij : i+1 ≤ j) :
    4*(s:ℝ)^i ≤ rate p / 2 * (s:ℝ)^j := by
  have hh : 8 ≤ (s:ℝ)*rate p := by
    have hu := mul_le_of_le_one_right (rate_pos p).le p.lt.le
    linarith [h.coarse.noise,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) s)]
  have he := h.localTest.power_s hij
  rw [pow_succ] at he
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (s:ℝ)^i by positivity),
    mul_le_mul_of_nonneg_left he (rate_pos p).le]

lemma head :
    (↑(2*(h.choice.k*h.choice.b.C)):ℝ) ≤ rate p / 2 * h.choice.D := by
  have he : (↑(h.choice.k*h.choice.b.C):ℝ) ≤ (s:ℝ)^7 := by exact_mod_cast h.coarse.size_le
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change 2*↑(h.choice.k*h.choice.b.C) ≤ rate p / 2 * ↑(s^40:ℕ)
  rw [Nat.cast_pow]
  linarith [h.retained 7 40 (by decide),show 0 ≤ (s:ℝ)^7 by positivity]

lemma tail : exp (-(rate p / 2)^2*h.choice.D/8) ≤ h.choice.eta := by
  refine le_trans ?_ (precision_cost (by linarith [h.coarse.size]) h.localTest.depth_le)
  change exp (-(rate p / 2)^2*↑(s^40:ℕ)/8) ≤ _
  rw [exp_le_exp,Nat.cast_pow]
  linarith only [mul_le_mul_of_nonneg_right h.coarse.count (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_right (h.localTest.power_s (show 2 ≤ 40 by decide)) (sq_nonneg (rate p))]

lemma search : (↑(2*h.choice.D+2*(h.choice.k*h.choice.b.C)):ℝ) ≤ rate p / 2 * h.choice.B := by
  have he : 2*h.choice.D + 2*(h.choice.k*h.choice.b.C) ≤ 4*s^40 := by
    have hh := h.choice.enough
    change 2*h.choice.D + 2*(h.choice.k*h.choice.b.C) ≤ 4*h.choice.D
    omega
  change _ ≤ rate p / 2 * ↑(s^68:ℕ)
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_pow]
  exact h.retained 40 68 (by decide)

lemma blocks : s*blockSize h.choice ≤ n := by
  have ht : blockSize h.choice ≤ span h.choice := by
    unfold blockSize span
    have := h.context
    omega
  have hw : span h.choice ≤ 2*s^68 := by
    change 2*s^40+s^68 ≤ 2*s^68
    have := h.coarse.scale_room
    omega
  have hh : s^70 ≤ n := by exact_mod_cast h.layers
  refine (Nat.mul_le_mul_left s (ht.trans hw)).trans (le_trans ?_ hh)
  rw [mul_left_comm,← pow_succ']
  change 2*s^69 ≤ s^70
  rw [show (70:ℕ) = 69+1 by decide,pow_succ' s 69]
  exact Nat.mul_le_mul_right _ (by have := h.high; omega)

lemma few : (h.choice.B:ℝ)+2 ≤ exp ((depth s:ℝ)/10) := by
  refine le_trans ?_ h.polynomials
  change (↑(s^68:ℕ):ℝ)+2 ≤ _
  rw [Nat.cast_pow]
  have h₁ := h.localTest.power_s (show 1 ≤ 68 by decide)
  rw [pow_one] at h₁
  have h₂ := h.localTest.power_s (show 69 ≤ 70 by decide)
  nlinarith [h.coarse.size]

lemma collision : ((h.choice.B:ℝ)+2)^2 * precision h.choice.m ≤ exp (-12) := by
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h.few 2)
    (precision_small _) (by unfold precision; positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  change (↑(2:ℕ):ℝ)*(↑(depth s)/10) + -(↑(depth s):ℝ)/2 ≤ -12
  rw [Nat.cast_ofNat]
  linarith [h.size]

lemma reciprocal : (rate p)⁻¹ ≤ exp ((depth s:ℝ)/10) := by
  have hp := rate_pos p
  have hh : (rate p)⁻¹ ≤ log s := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith [h.localTest.retain]
  exact hh.trans (by linarith [h.big,h.size,add_one_le_exp ((depth s:ℝ)/10)])

end Regime

end

end TruthMines.Results.RoundAverage
