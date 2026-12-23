module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Reciprocal polynomial identities with separated roots
-/

@[expose] public section

open Set Polynomial
open scoped Polynomial

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

private theorem eval_reflect_eq (N : ℕ) (Q : ℂ[X]) (hN : Q.natDegree ≤ N)
    {t : ℂ} (ht : t ≠ 0) : (Q.reflect N).eval t = Q.eval t⁻¹ * t^N := by
  let : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ N Q hN
  simp only [invOf_eq_inv,inv_inv] at h
  change (Q.reflect N).eval t * (t⁻¹)^N = Q.eval t⁻¹ at h
  calc
    _ = (Q.reflect N).eval t * ((t⁻¹)^N * t^N) := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero N ht),mul_one]
    _ = _ := by rw [← mul_assoc,h]

/-- A positive polynomial is uniquely determined by a reflected functional
identity when the two Euler factors have their roots on opposite sides of the
unit circle. -/
theorem equality_of_reciprocal_relation (A B P Q : ℂ[X]) (D : ℕ)
    (hA : A.eval 0 = 1) (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (hdegA : A.natDegree = D) (hdegB : B.natDegree = D)
    (hAz : ∀ t : ℂ, ‖t‖ ≤ 1 → A.eval t ≠ 0)
    (hBz : ∀ t : ℂ, 1 ≤ ‖t‖ → B.eval t ≠ 0)
    {s : Set ℂ} (hs : s.Infinite)
    (hf : ∀ t ∈ s, t ≠ 0 ∧ A.eval t * Q.eval t⁻¹ * t^D = B.eval t * P.eval t) :
    P = A := by
  let N := max D Q.natDegree
  have hDN : D ≤ N := le_max_left _ _
  have hQN : Q.natDegree ≤ N := le_max_right _ _
  let C₀ : ℂ[X] := X^(N-D) * B
  have hE : A * Q.reflect N = C₀ * P := by
    apply eq_of_infinite_eval_eq
    apply hs.mono
    intro t hts
    obtain ⟨ht,h⟩ := hf t hts
    change (A * Q.reflect N).eval t = (X^(N-D) * B * P).eval t
    simp only [eval_mul,eval_pow,eval_X,eval_reflect_eq N Q hQN ht]
    have he : t^N = t^D * t^(N-D) := by
      rw [← pow_add,Nat.add_sub_of_le hDN]
    calc
      _ = (A.eval t * Q.eval t⁻¹ * t^D) * t^(N-D) := by rw [he]; ring
      _ = _ := by rw [h]; ring
  have hcop : IsCoprime A C₀ := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A C₀).mpr
    intro t
    by_cases ht : ‖t‖ ≤ 1
    · exact Or.inl (by simpa using hAz t ht)
    · have htn : 1 ≤ ‖t‖ := le_of_lt (lt_of_not_ge ht)
      have ht0 : t ≠ 0 := fun he =>
        (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa [he] using htn)
      have hz := mul_ne_zero (pow_ne_zero (N-D) ht0) (hBz t htn)
      exact Or.inr (by simpa [C₀,eval_mul,eval_X,eval_pow] using hz)
  have hA0 : A ≠ 0 := fun he => by simp [he] at hA
  have hP0 : P ≠ 0 := fun he => by simp [he] at hP
  have hB0 : B ≠ 0 := fun he => by simpa [he] using (hBz 1 (by simp))
  have hC0 : C₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hB0
  have hcoeff : (Q.reflect N).coeff N = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    rw [coeff_zero_eq_eval_zero,hQ]
  have hQ0 : Q.reflect N ≠ 0 := fun he => by simp [he] at hcoeff
  have hdegQ : (Q.reflect N).natDegree = N :=
    le_antisymm (by simpa only [max_eq_left hQN] using
      (natDegree_reflect_le (N := N) (p := Q)))
      (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hdegC : C₀.natDegree = N := by
    rw [show C₀ = X^(N-D) * B from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) hB0,
      natDegree_pow,natDegree_X,mul_one,hdegB,Nat.sub_add_cancel hDN]
  have hpdeg : P.natDegree = D := by
    have he := congrArg natDegree hE
    rw [natDegree_mul hA0 hQ0,natDegree_mul hC0 hP0,hdegA,hdegQ,hdegC] at he
    omega
  have hdiv : A ∣ C₀ * P := ⟨Q.reflect N,hE.symm⟩
  obtain ⟨R,hR⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hR0 : R ≠ 0 := fun he => hP0 (by simp [hR,he])
  rw [hR,natDegree_mul hA0 hR0,hdegA] at hpdeg
  have hb := eq_C_of_natDegree_eq_zero (p := R) (show R.natDegree = 0 by omega)
  rw [hR,hb,eval_mul,eval_C,hA,one_mul] at hP
  rw [hR,hb,hP,C_1,mul_one]

end CasselmanAlgebra
