module

public import TruthMines.Results.RingSpinMoments.Denominator
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Clear the possible simple pole in the extremal case. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


variable {g b p q : ℂ[X]} {k : ℂ}

lemma Solves.normalize (h : Solves g b p (C k*q)) (hk : k ≠ 0) :
    Solves g b (C k⁻¹ * p) q := by
  have e : C k * C k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hk, map_one]
  unfold Solves radial at *
  simp only [derivative_mul, derivative_C, zero_mul, zero_add] at h ⊢
  apply mul_left_cancel₀ (pow_ne_zero 2 (show C k ≠ 0 by simpa))
  linear_combination h + C k * (2*g*derivative p*q - derivative g*p*q -
    2*g*p*derivative q) * e

lemma Solves.polynomial (h : Solves g b p (C k)) (hk : k ≠ 0) :
    radial g (C k⁻¹ * p) = b := by
  have hu : Solves g b p (C k * 1) := by simpa using h
  simpa [Solves] using hu.normalize hk

namespace RingData

variable (r : RingData)

lemma split (p : ℂ[X]) (hz : 0 < r.z) :
    ∃ (w : ℂ[X]) (d : ℂ), p = w*r.repeated+C d := by
  let a : ℂ := -1/r.z
  have he : 1 + (r.z:ℂ)*a = 0 := by
    have hn := Complex.ofReal_ne_zero.mpr hz.ne'
    unfold a
    field_simp
    ring
  obtain ⟨w, hw⟩ := dvd_iff_isRoot.mpr
    (show IsRoot (p-C (p.eval a)) a by simp [IsRoot])
  refine ⟨w*C (r.z:ℂ)⁻¹, p.eval a,?_⟩
  rw [← sub_eq_iff_eq_add, hw, r.repeated_eq he, ← mul_assoc, mul_assoc w,
    ← map_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne'), map_one, mul_one, mul_comm]

def poleImage : ℂ[X] :=
  2*X*r.repeated - 4*(1-X^2)*C (r.z:ℂ)

lemma quartic (he : r.l = 2*r.z) : r.G = (1-X^2)*r.repeated^2 := by
  simp only [G,nu,repeated,he,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,map_ofNat,map_mul,map_pow]
  ring

lemma principal_part {w : ℂ[X]} {d : ℂ} (he : r.l = 2*r.z)
    (h : Solves r.G b (w*r.repeated+C d) r.repeated) :
    radial r.G w + C d*r.poleImage = b := by
  have hn : r.repeated ≠ 0 := by
    intro hx
    have hu := congrArg (eval 0) hx
    simp [repeated] at hu
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  have hd : derivative r.repeated = C (r.z:ℂ) := by simp [repeated,derivative_mul]
  unfold Solves radial at *
  rw [r.quartic he] at h ⊢
  simp only [derivative_mul, map_add, map_sub, derivative_pow, derivative_X,
    derivative_one, derivative_C, hd, Nat.cast_ofNat, map_ofNat] at h ⊢
  unfold poleImage
  linear_combination h

end RingData

end TruthMines.Results.RingSpinMoments
