/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Normalization of the principal local zeta ideal

With one common ordinary denominator, the Laurent ideal of cleared
numerators contains that denominator because the unit integral is
available. Its generator is obtained from the polynomial PID before
localization, and the remaining denominator can be normalized at zero.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Polynomial

variable {k : Type*} [Field k]

/-- The actual Laurent polynomial ring embedded in the rational
function field, using the invertible rational indeterminate. -/
noncomputable def laurentToRatFunc : LaurentPolynomial k →+* RatFunc k :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem laurentToRatFunc_toLaurent (P : Polynomial k) :
    laurentToRatFunc P.toLaurent = (P : RatFunc k) := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent]
  exact RatFunc.aeval_X_left_eq_algebraMap P

/-- A Laurent ideal containing a denominator with constant one has a
generator from the ordinary polynomial ring; the complementary factor
can be uniquely normalized at zero. -/
theorem exists_normalized_laurentIdeal_generator (D : Polynomial k) (hD : D.eval 0 = 1)
    (I : Ideal (LaurentPolynomial k)) (hDI : D.toLaurent ∈ I) :
    ∃ G P : Polynomial k, P.eval 0 = 1 ∧ D = G * P ∧
      I = Ideal.span {G.toLaurent} := by
  classical
  let J := I.comap (Polynomial.toLaurent : Polynomial k →+* LaurentPolynomial k)
  obtain ⟨A, hA⟩ := Submodule.IsPrincipal.principal J
  have hDJ : D ∈ J := hDI
  rw [hA] at hDJ
  obtain ⟨B, hAB⟩ := Ideal.mem_span_singleton.mp hDJ
  have hev : A.eval 0 * B.eval 0 = 1 := by rw [← Polynomial.eval_mul, ← hAB, hD]
  have hB : B.eval 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hev
    exact zero_ne_one hev
  let G := C (B.eval 0) * A
  let P := C ((B.eval 0)⁻¹) * B
  have hG : J = Ideal.span {G} := by
    rw [hA]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨C ((B.eval 0)⁻¹), ?_⟩
      calc
        A = 1 * A := (one_mul A).symm
        _ = (C (B.eval 0) * C ((B.eval 0)⁻¹)) * A := by
          rw [← map_mul, mul_inv_cancel₀ hB, map_one]
        _ = G * C ((B.eval 0)⁻¹) := by simp only [G]; ring
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨C (B.eval 0), by simp [G, mul_comm]⟩
  have hJ : J.map Polynomial.toLaurent = I :=
    IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial k))
      (LaurentPolynomial k) I
  refine ⟨G, P, ?_, ?_, ?_⟩
  · simp [P, inv_mul_cancel₀ hB]
  · calc
      D = A * B := hAB
      _ = G * P := by
        calc
          A * B = (C (B.eval 0) * C ((B.eval 0)⁻¹)) * (A * B) := by
            rw [← map_mul, mul_inv_cancel₀ hB, map_one, one_mul]
          _ = G * P := by simp only [G, P]; ring
  · rw [← hJ, hG, Ideal.map_span, Set.image_singleton]

/-- In the genuine field of rational functions, clearing the denominator
and then taking the ideal of Laurent numerators yields one inverse
polynomial generator of the fractional ideal. -/
theorem exists_normalized_laurentFraction_generator (D : Polynomial k) (hD : D.eval 0 = 1)
    (I : Ideal (LaurentPolynomial k)) (hDI : D.toLaurent ∈ I) :
    ∃ P : Polynomial k, P.eval 0 = 1 ∧
      ({z : RatFunc k | ∃ a ∈ I, z = laurentToRatFunc a / (D : RatFunc k)}) =
        {z : RatFunc k | ∃ a : LaurentPolynomial k, z = laurentToRatFunc a / (P : RatFunc k)} := by
  obtain ⟨G, P, hP, hGP, hI⟩ := exists_normalized_laurentIdeal_generator D hD I hDI
  have hG : G.eval 0 = 1 := by
    rw [hGP, Polynomial.eval_mul, hP, mul_one] at hD
    exact hD
  have hG0 : (G : RatFunc k) ≠ 0 := RatFunc.algebraMap_ne_zero (by
    intro h
    rw [h, Polynomial.eval_zero] at hG
    exact zero_ne_one hG)
  have hP0 : (P : RatFunc k) ≠ 0 := RatFunc.algebraMap_ne_zero (by
    intro h
    rw [h, Polynomial.eval_zero] at hP
    exact zero_ne_one hP)
  have hcalc (a : LaurentPolynomial k) :
      laurentToRatFunc (G.toLaurent * a) / (D : RatFunc k) =
        laurentToRatFunc a / (P : RatFunc k) := by
    rw [hGP, map_mul, laurentToRatFunc_toLaurent]
    simp only [RatFunc.coePolynomial_eq_algebraMap, map_mul] at hG0 hP0 ⊢
    field_simp
  refine ⟨P, hP, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [hI] at ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨b, hcalc b⟩
  · rintro ⟨a, rfl⟩
    refine ⟨G.toLaurent * a, ?_, (hcalc a).symm⟩
    rw [hI, Ideal.mem_span_singleton]
    exact ⟨a, rfl⟩


/-- A polynomial with nonzero constant coefficient divides a polynomial
in the ordinary ring whenever it divides it after Laurent localization. -/
private theorem polynomial_dvd_of_laurent_mul {P Q : Polynomial k}
    (hP : P.eval 0 ≠ 0) (a : LaurentPolynomial k)
    (h : (Q : RatFunc k) = (P : RatFunc k) * laurentToRatFunc a) : P ∣ Q := by
  obtain ⟨n, B, hB⟩ := LaurentPolynomial.exists_T_pow a
  have hB' := congrArg (laurentToRatFunc (k := k)) hB
  rw [laurentToRatFunc_toLaurent, map_mul, ← Polynomial.toLaurent_X_pow,
    laurentToRatFunc_toLaurent] at hB'
  have he : Q * X^n = P * B := by
    apply RatFunc.algebraMap_injective
    rw [map_mul, map_mul]
    change (Q : RatFunc k) * ((X^n : Polynomial k) : RatFunc k) =
      (P : RatFunc k) * (B : RatFunc k)
    rw [h, hB']
    ring
  have hcop : IsCoprime P (X : Polynomial k) := by
    rcases (Polynomial.irreducible_X (R := k)).isCoprime_or_dvd P with h | h
    · exact h.symm
    · rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero] at h
      exact (hP h).elim
  exact hcop.pow_right.dvd_of_dvd_mul_right ⟨B, he⟩

/-- Normalization at zero makes the inverse-polynomial generator
unique, not merely unique up to an arbitrary Laurent unit. -/
theorem normalized_laurentFraction_generator_unique {P Q : Polynomial k}
    (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (h : {z : RatFunc k | ∃ a : LaurentPolynomial k, z = laurentToRatFunc a / (P : RatFunc k)} =
      {z : RatFunc k | ∃ a : LaurentPolynomial k, z = laurentToRatFunc a / (Q : RatFunc k)}) :
    P = Q := by
  have hPne : P ≠ 0 := by intro he; rw [he, Polynomial.eval_zero] at hP; exact zero_ne_one hP
  have hQne : Q ≠ 0 := by intro he; rw [he, Polynomial.eval_zero] at hQ; exact zero_ne_one hQ
  have hp : (P : RatFunc k) ≠ 0 := RatFunc.algebraMap_ne_zero hPne
  have hq : (Q : RatFunc k) ≠ 0 := RatFunc.algebraMap_ne_zero hQne
  have ha : ∃ a : LaurentPolynomial k, (1 : RatFunc k) / P = laurentToRatFunc a / Q := by
    apply (Set.ext_iff.mp h _).1
    exact ⟨1, by simp⟩
  have hb : ∃ a : LaurentPolynomial k, (1 : RatFunc k) / Q = laurentToRatFunc a / P := by
    apply (Set.ext_iff.mp h _).2
    exact ⟨1, by simp⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have ha' : (Q : RatFunc k) = (P : RatFunc k) * laurentToRatFunc a := by
    field_simp at ha
    simpa [mul_comm] using ha
  have hb' : (P : RatFunc k) = (Q : RatFunc k) * laurentToRatFunc b := by
    field_simp at hb
    simpa [mul_comm] using hb
  have hpq := polynomial_dvd_of_laurent_mul (by simp [hP]) a ha'
  have hqp := polynomial_dvd_of_laurent_mul (by simp [hQ]) b hb'
  have hd := natDegree_le_of_dvd hqp hPne
  obtain ⟨B, rfl⟩ := hpq
  have hBn : B ≠ 0 := by intro he; rw [he, mul_zero] at hQne; exact hQne rfl
  rw [natDegree_mul hPne hBn] at hd
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show B.natDegree = 0 by omega)
  rw [← hc, Polynomial.eval_mul, hP, Polynomial.eval_C, one_mul] at hQ
  rw [← hc, hQ, map_one, mul_one]

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
