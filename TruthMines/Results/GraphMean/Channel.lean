module

public import TruthMines.Results.GraphMean.Transfer

/-!
# Contraction on the circle and the cost of inverting the channel
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

lemma channel_one (p : Parameter) : channel p 1 = 1 := by
  simp [channel,rate]

lemma channel_dist (p : Parameter) (z : ℂ) :
    ‖1-channel p z‖ = rate p * ‖1-z‖ := by
  have he : 1-channel p z = (rate p:ℂ)*(1-z) := by
    simp only [channel,rate,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rate_pos p)]

lemma channel_sq (p : Parameter) (z : ℂ) :
    ‖channel p z‖^2 = p.d + rate p*‖z‖^2 - p.d*rate p*‖1-z‖^2 := by
  simp only [channel,← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_sub,
    Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_one,one_mul,Complex.conj_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,rate]
  ring

lemma channel_unit (p : Parameter) (hz : ‖z‖ = 1) : ‖channel p z‖ ≤ 1 := by
  have h := channel_sq p z
  rw [hz,one_pow,mul_one,show p.d+rate p = 1 by unfold rate; ring] at h
  nlinarith [mul_nonneg (mul_pos p.pos (rate_pos p)).le (sq_nonneg ‖1-z‖)]

lemma channel_decay (p : Parameter) (hz : ‖z‖ = 1) :
    ‖channel p z‖ ≤ exp (-(p.d*rate p/2)*‖1-channel p z‖^2) := by
  have h := channel_sq p z
  rw [hz,one_pow,mul_one,show p.d+rate p = 1 by unfold rate; ring] at h
  have ht : ‖1-channel p z‖ ≤ ‖1-z‖ := by
    rw [channel_dist]
    exact mul_le_of_le_one_left (norm_nonneg _) (rate_lt p).le
  apply le_trans _ (add_one_le_exp _)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2)
    (mul_pos p.pos (rate_pos p)).le
  linarith [sq_nonneg (‖channel p z‖-1)]

def inverse (p : Parameter) (z : ℂ) := (z-p.d) / (rate p:ℂ)

lemma channel_inverse (p : Parameter) (z : ℂ) : channel p (inverse p z) = z := by
  rw [channel,inverse,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (rate_pos p).ne')]
  ring

lemma inverse_bound (p : Parameter) (hz : ‖z‖ ≤ 1) (ht : ‖1-z‖ ≤ δ) :
    ‖inverse p z‖ ≤ exp (δ^2/(rate p)^2) := by
  have hp := rate_pos p
  have hd := p.pos
  have he : ‖z-(p.d:ℂ)‖^2 =
      rate p*‖z‖^2 + p.d*‖1-z‖^2 - p.d*rate p := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_ofReal,
      Complex.normSq_one,one_mul,Complex.conj_re,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,rate]
    ring
  have hu : ‖z-(p.d:ℂ)‖^2 ≤ (rate p)^2+δ^2 := by
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz (n := 2)) hp.le
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hd.le
    have h₃ := mul_le_of_le_one_left (sq_nonneg δ) p.lt.le
    unfold rate at *
    linarith
  have hb : ‖inverse p z‖^2 ≤ δ^2/(rate p)^2+1 := by
    rw [inverse,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,
      div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  apply le_trans _ (add_one_le_exp _)
  nlinarith [show 0 ≤ δ^2/(rate p)^2 by positivity]

end

end TruthMines.Results.GraphMean
