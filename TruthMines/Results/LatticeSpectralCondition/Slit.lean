module

public import TruthMines.Results.LatticeSpectralCondition.Descent

/-!
# Exact support constraint for a shortened slit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

variable {t q : ℝ} {z : ℂ}

private theorem PolynomialTest.interior (h : PolynomialTest z (t^2))
    (ht : 0 < t) (ht' : t < 1) :
    2*(1+t^2)*‖z‖ ≤ t*‖1+z‖^2 := by
  by_contra! hf
  let b : ℂ := 2*(1+(t : ℂ)^2)*z
  let a : ℂ := (t : ℂ)*(1+z)^2
  have hab : ‖a‖ < ‖b‖ := by
    dsimp only [a, b]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le, norm_mul, norm_mul,
      Complex.norm_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1+t^2), Complex.ofReal_one]
    exact hf
  have hb := lt_of_le_of_lt (norm_nonneg _) hab
  exact Violation.impossible (t := t) (z := z) (s := a/b)
    ⟨ht, ht', h, (div_mul_cancel₀ _ (norm_pos_iff.mp hb)).symm,
      by rw [norm_div, div_lt_iff₀ hb, one_mul]; exact hab⟩

/-- The slit [0,t²] and the unit circle map under z ↦ (1+z)²/z to two
positive real slits. The resulting bound is the circle of inversion
interchanging those slits. The proof uses only polynomial tests. -/
theorem PolynomialTest.slit (h : PolynomialTest z (t^2)) (ht : 0 < t) (ht' : t ≤ 1) :
    2*(1+t^2)*‖z‖ ≤ t*‖1+z‖^2 := by
  rcases ht'.eq_or_lt with rfl | hl
  · rw [one_pow] at h
    let S := {x : ℝ | 2*(1+x^2)*‖((x^2 : ℝ) : ℂ)*z‖ ≤ x*‖1+((x^2 : ℝ) : ℂ)*z‖^2}
    have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆ S := by
      intro x hx
      have ha := pow_le_one₀ hx.1.le hx.2.le (n := 2)
      exact (h.dilate (sq_nonneg _) ha).interior hx.1 hx.2
    have hu : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    simpa [S] using (closure_minimal hsub hs hu : (1 : ℝ) ∈ S)
  · exact h.interior ht hl

theorem PolynomialTest.cone (h : PolynomialTest z) : 2 * (‖z‖ - z.re) ≤ (1 - ‖z‖)^2 := by
  have he := (show PolynomialTest z (1^2) from by simpa using h).slit zero_lt_one le_rfl
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one, one_mul, one_mul,
    Complex.conj_re, Complex.normSq_eq_norm_sq] at he
  linarith

end TruthMines.LatticeSpectralCondition
