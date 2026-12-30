module

public import TruthMines.Results.JacobianIntermediate.Vertical

/-!
# Homogeneous forms and cancellation of a common denominator
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive JacobianDoubleGap

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

/-- A binary form with coefficients on the base. -/
def form (P : MvPolynomial (Fin 2) K) (A : ℕ → Polynomial K) (d : ℕ)
    (F G : MvPolynomial (Fin 2) K) :=
  ∑ i ∈ Finset.range (d+1), Polynomial.aeval P (A i) * F^i * G^(d-i)

def moment (m : ℕ) (A : ℕ → Polynomial K) (i : ℕ) :=
  Polynomial.C ((i:K)-m) * A i

def derived (A : ℕ → Polynomial K) (i : ℕ) :=
  Polynomial.C (↑(i+1:ℕ):K) * A (i+1)

theorem form_scale (H : MvPolynomial (Fin 2) K) :
    form P A d (H*F) (H*G) = H^d * form P A d F G := by
  rw [form,form,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hl : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : H^d=H^i*H^(d-i) := by rw [← pow_add,Nat.add_sub_of_le hl]
  rw [mul_pow,mul_pow,ht]
  ring

/-- The cleared equation remains valid after reduction to coprime terms. -/
theorem reduce_form (hf : F≠0) (hg : G≠0)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    ∃ X Y, X≠0 ∧ Y≠0 ∧ IsRelPrime X Y ∧
      Polynomial.aeval P B * Q * X^m * Y^n = form P A (m+n) X Y := by
  obtain ⟨X,Y,D,hr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors F hf G
  refine ⟨X,Y,right_ne_zero_of_mul hf,right_ne_zero_of_mul hg,hr,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (m+n) (left_ne_zero_of_mul hf))
  rw [← form_scale,← he,mul_pow,mul_pow,pow_add]
  ring

theorem denominator_vertical (hn : 0<n) (ht : A (m+n)≠0) (hr : IsRelPrime F G)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    Vertical P G := by
  have hh : G ∣ form P A (m+n) F G := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_pow_self G hn.ne') _
  rw [form,Finset.sum_range_succ,Nat.sub_self,pow_zero,mul_one] at hh
  have hs : G ∣ ∑ i ∈ Finset.range (m+n), Polynomial.aeval P (A i) * F^i * G^(m+n-i) := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (dvd_pow_self G (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
  have h' := dvd_sub hh hs
  rw [add_sub_cancel_left] at h'
  exact ⟨_,ht,hr.symm.pow_right.dvd_of_dvd_mul_right h'⟩

theorem numerator_vertical (hm : 0<m) (ht : A 0≠0) (hr : IsRelPrime F G)
    (he : Polynomial.aeval P B * Q * F^m * G^n = form P A (m+n) F G) :
    Vertical P F := by
  have hh : F ∣ form P A (m+n) F G := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self F hm.ne') _) _
  rw [form,Finset.sum_range_succ',Nat.sub_zero,pow_zero,mul_one] at hh
  have hs : F ∣ ∑ i ∈ Finset.range (m+n),
      Polynomial.aeval P (A (i+1)) * F^(i+1) * G^(m+n-(i+1)) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self F (Nat.succ_ne_zero i)) _) _
  have h' := dvd_sub hh hs
  rw [add_sub_cancel_left] at h'
  exact ⟨_,ht,hr.pow_right.dvd_of_dvd_mul_right h'⟩

end
end TruthMines.JacobianIntermediate
