module

public import TruthMines.Results.ProjectiveSplitting.Fiber

/-!
# An identity on the complex unit circle

In the equation (p z + c) z^p = c z + p e the two linear forms
have identical cross terms in their squared norms. Their comparison
places every root on the unit circle.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Core.NumberTheory.Arith Core.NumberTheory.TotallyPadic
open scoped ComplexConjugate
attribute [local instance] primes_fact

private lemma circle {p : ℕ} {e c z : ℂ} (he : ‖e‖ = 1) (hc : ‖c‖ < (p:ℝ))
    (hs : c * conj e = conj c) (hz : equation p 1 e c z) : ‖z‖ = 1 := by
  have heq : ((p:ℂ)*z+c)*z^p = c*z+p*e := by
    rw [equation, pow_succ] at hz
    linear_combination hz
  have hcross : c*z*conj (p*e) = p*z*conj c := by
    rw [map_mul,map_natCast,← hs]
    ring
  have hdiff : ‖(p:ℂ)*z+c‖^2 - ‖c*z+p*e‖^2 =
      ((p:ℝ)^2 - ‖c‖^2) * (‖z‖^2 - 1) := by
    rw [Complex.sq_norm, Complex.sq_norm (c*z+p*e), Complex.normSq_add,
      Complex.normSq_add, hcross]
    simp only [norm_mul, Complex.normSq_eq_norm_sq, Complex.norm_natCast, he]
    ring
  have hle : ‖(p:ℂ)*z+c‖^2 * (‖z‖^2)^p = ‖c*z+p*e‖^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow, ← norm_pow, ← norm_mul, heq]
  have hpos : 0 < (p:ℝ)^2 - ‖c‖^2 := sub_pos.mpr
    (pow_lt_pow_left₀ hc (norm_nonneg _) (by decide))
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hh : ‖z‖^2 < 1 := pow_lt_one₀ (norm_nonneg _) h (by decide)
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖(p:ℂ)*z+c‖)
      (sub_nonpos.mpr (pow_le_one₀ (sq_nonneg ‖z‖) hh.le (n := p)))
    have h2 := mul_neg_of_pos_of_neg hpos (sub_neg.mpr hh)
    linarith
  · exact h
  · have hh : 1 < ‖z‖^2 := one_lt_pow₀ h (by decide)
    have h1 := mul_nonneg (sq_nonneg ‖(p:ℂ)*z+c‖)
      (sub_nonneg.mpr (one_le_pow₀ hh.le (n := p)))
    have h2 := mul_pos hpos (sub_pos.mpr hh)
    linarith

variable {p : Nat.Primes} {e b x : A}

theorem Twist.arch (h : Twist p e) (hb : Input p b) {c : A} (hc : c^2 = e*b)
    (hx : x ∈ rootsIn p.val e c) (σ : A →+* ℂ) : ‖σ x‖ = 1 := by
  have he : ‖σ e‖ = 1 := h.size ⟨none,σ⟩
  have H := (mem_rootsIn.mp hx).map σ
  rw [map_one] at H
  obtain ⟨r,hr,hr0,hr1⟩ := hb.arch σ
  have hs : σ c ^ 2 = σ e * r := by rw [← map_pow,hc,map_mul,hr]
  have hnorm : ‖σ c‖^2 = r := by
    rw [← norm_pow,hs,norm_mul,he,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
  have hne : σ c ≠ 0 := by
    intro ht
    rw [ht,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hnorm
    exact hr0.ne hnorm
  refine circle he (by nlinarith [Nat.cast_nonneg (α := ℝ) p.val]) ?_ H
  have he' : σ e * conj (σ e) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
    norm_num
  apply mul_left_cancel₀ hne
  rw [← mul_assoc,← sq,hs,mul_right_comm,he',one_mul,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hnorm]

end TruthMines.Results.ProjectiveSplitting
