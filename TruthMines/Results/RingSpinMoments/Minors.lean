module

public import TruthMines.Results.RingSpinMoments.Coefficients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Short linear combinations detecting the two nonzero augmented minors. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


lemma ordinary_minor {z l n a b c e : ℂ} (h : rows z l n a b c 0 e) :
    2*l^2*(n-1)^2*(2*l^2+(n+1)^2)*e = 0 := by
  obtain ⟨h₀,h₁,_,h₃,h₄⟩ := h
  linear_combination 2*(3*l^2*n-l^2+4*n^3+8*n^2+4*n)*h₀ -
    l*(l^2+4*n^2+4*n)*h₁ + l*(l^2+4*n+4)*h₃ +
    2*(l^2*n-3*l^2-4*n^2-8*n-4)*h₄

lemma double_minor {z a b c d e : ℂ} (h : rows z (2*z) (z^2) a b c d e) :
    9*z^2*(1-z)^3*(z+1)^3*e = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  linear_combination 3*z^2*(z^2+4)*h₀ - 3*z*(3*z^2+2)*h₁ +
    (2*z^4+11*z^2+2)*h₂ - 3*z*(2*z^2+3)*h₃ + 3*(4*z^2+1)*h₄

namespace RingData

variable (r : RingData)

lemma n_lt : r.nu < 1 := by unfold nu; nlinarith [r.z_nonneg,r.z_lt]

lemma scale_ne : r.scale ≠ 0 := by
  have he : (1:ℂ) - r.nu ≠ 0 := by exact_mod_cast (sub_ne_zero.mpr r.n_lt.ne')
  exact div_ne_zero (by norm_num) (pow_ne_zero 2 he)

lemma exclude {a b c : ℂ} (h : rows r.z r.l r.nu a b c 0 r.scale) : False := by
  have hn := r.n_lt.ne
  have hl := r.l_pos.ne'
  have hp : 2*r.l^2+(r.nu+1)^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hl]
  have ht : (2:ℂ)*r.l^2*((r.nu:ℂ)-1)^2*(2*r.l^2+((r.nu:ℂ)+1)^2) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hl))
      (pow_ne_zero 2 (sub_ne_zero.mpr hn))) hp)
  exact (mul_ne_zero ht r.scale_ne) (ordinary_minor h)

lemma exclude_pole {a b c d : ℂ} (h : rows r.z r.l r.nu a b c d r.scale)
    (he : r.l = 2*r.z) (hz : 0 < r.z) : False := by
  rw [he,nu,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow] at h
  have ht : (9:ℂ)*r.z^2*(1-(r.z:ℂ))^3*((r.z:ℂ)+1)^3 ≠ 0 := by
    exact_mod_cast (mul_ne_zero (mul_ne_zero (mul_ne_zero (show (9:ℝ) ≠ 0 by norm_num)
      (pow_ne_zero 2 hz.ne')) (pow_ne_zero 3 (sub_ne_zero.mpr r.z_lt.ne')))
      (pow_ne_zero 3 (show r.z+1 ≠ 0 by linarith)))
  exact (mul_ne_zero ht r.scale_ne) (double_minor h)

end RingData

end TruthMines.Results.RingSpinMoments
