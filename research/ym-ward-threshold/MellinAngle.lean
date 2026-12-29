import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Two-frame rigidity

Finite coefficient and endpoint lemmas for mellin.tex.
The semigroup, angular extension and Mellin inversion
are analytic arguments on paper.
-/

set_option autoImplicit false
noncomputable section
namespace MellinAngle

/-- Fourth angle cosine in the time-one slice. -/
theorem rotated_slice (x : ℝ) :
    (1 - 6*x^2 + x^4)/(1+x^2)^2 = 1 - 8*x^2/(1+x^2)^2 := by
  have h : 0 < 1+x^2 := by positivity
  field_simp
  ring

/-- Ratio of successive rising-factorial products. Here z is
(p+2)...(p+n-1) after cancellation for n at least 2. -/
theorem coefficient_ratio {p n z : ℝ} (hp : 0 < p) (hz : 0 < z) :
    n*(z*(p+n))/(p*(p+1)*z) = n*(n+p)/(p*(p+1)) := by
  field_simp
  ring

/-- The two frames test opposite signs at every derivative order. -/
theorem two_signs {c A B : ℝ}
    (h₁ : 0 ≤ A+B*c) (h₂ : 0 ≤ A-B*c) : |B| * c ≤ A := by
  rcases le_total 0 B with h|h
  · rw [abs_of_nonneg h]
    linarith
  rw [abs_of_nonpos h]
  linarith

/-- After multiplying by p(p+1), the signed coefficient
conditions alone rule out any fourth angular harmonic. -/
theorem vanishing {p A B : ℝ} (hp : 0 < p)
    (h₁ : ∀ n : ℕ, 0 ≤ A*p*(p+1) + B*(p*(p+1)+8*n*(n+p)))
    (h₂ : ∀ n : ℕ, 0 ≤ A*p*(p+1) - B*(p*(p+1)+8*n*(n+p))) :
    B = 0 := by
  by_contra hne
  have hb := abs_pos.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (|A*p*(p+1)| / |B| + 1)
  have h0 : (1 : ℝ) < n := by
    have := div_nonneg (abs_nonneg (A*p*(p+1))) hb.le
    linarith
  have h3 : A*p*(p+1) < (n:ℝ)*|B| := by
    have h : |A*p*(p+1)| / |B| < n := by linarith
    exact lt_of_le_of_lt (le_abs_self _) ((div_lt_iff₀ hb).mp h)
  have h4 : (n:ℝ) ≤ p*(p+1)+8*n*(n+p) := by
    have h : 0 < (n:ℝ) := by linarith
    nlinarith
  have h5 := two_signs (h₁ n) (h₂ n)
  linarith [mul_le_mul_of_nonneg_left h4 hb.le]

/-- Evaluation of the axial-only Gaussian's diagonal residue. -/
theorem diagonal_residue {m : ℝ} (hm : 0 < m) :
    ((2*m^2)^2 - 6*(2*m^2)*m^2 + m^4)/2 < 0 := by
  rw [show ((2*m^2)^2 - 6*(2*m^2)*m^2 + m^4)/2 =
        -(7*m^4/2) by ring]
  exact neg_neg_of_pos (by positivity)

/-- Squaring the residual symbol repairs its sign. -/
theorem squared_residue (a b c d m : ℝ) :
    0 ≤ ((a^4-6*a^2*b^2+b^4)/2+c^4+d^4-m^4/2)^2 :=
  sq_nonneg _

end MellinAngle
