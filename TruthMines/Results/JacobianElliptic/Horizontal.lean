module

public import TruthMines.Results.JacobianElliptic.Unramified
public import TruthMines.Results.JacobianElliptic.Stable

/-!
# A stable nonvertical prime is impossible by repeated differentiation
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H : MvPolynomial (Fin 2) K}
variable {a b x y t u v : Plane K}

open Polynomial

/-- On the two target coordinates, bracketing by P is a nonzero
constant times the derivative in the second variable. -/
theorem target_diff (P Q : MvPolynomial (Fin 2) K) (A : Polynomial (Polynomial K)) :
    jacobianBracket P (aevalTower (aeval P) Q A) =
      aevalTower (aeval P) Q (derivative A)*jacobianBracket P Q := by
  induction A using Polynomial.induction_on with
  | C a =>
    rw [aevalTower_C,derivative_C,map_zero,zero_mul,bracket_base]
  | add p q hp hq =>
    rw [map_add,jacobianBracket_add_right,hp,hq,derivative_add,map_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,aevalTower_X,bracket_mul,derivative_mul,ih,
      derivative_X,mul_one,map_add,map_mul (aevalTower (aeval P) Q) _ X,aevalTower_X]
    ring

theorem stable_relation [CharZero K] (h : IsPlanarKellerPair P Q) (he : Prime E)
    (hs : E ∣ jacobianBracket P E) (hv : ¬Vertical P E) (A : Polynomial (Polynomial K))
    (h₀ : E ∣ aevalTower (aeval P) Q A) : A=0 := by
  by_cases ht : A.natDegree=0
  · obtain ⟨B,rfl⟩ := natDegree_eq_zero.mp ht
    rw [aevalTower_C] at h₀
    by_contra hn
    exact hv ⟨B,C_ne_zero.mp hn,h₀⟩
  have hm : E ∣ jacobianBracket P (aevalTower (aeval P) Q A) := by
    obtain ⟨G,hg⟩ := h₀
    rw [hg,bracket_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hs _)
  rw [target_diff] at hm
  have hd : ¬E ∣ jacobianBracket P Q := by
    obtain ⟨c,hc⟩ := h
    rw [hc]
    exact fun h' => he.not_dvd_one (h'.trans ((isUnit_iff_ne_zero.mpr c.ne_zero).map
      MvPolynomial.C).dvd)
  exact (ht (derivative_eq_zero.mp (stable_relation h he hs hv A.derivative
    ((he.dvd_or_dvd hm).resolve_right hd)))).elim
termination_by A.natDegree
decreasing_by rw [natDegree_derivative];omega

end
end TruthMines.JacobianElliptic
