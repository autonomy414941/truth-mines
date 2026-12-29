-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticYunOrdinaryZeta4
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rational

/-! # The actual Möbius-reduced monogenic zeta series

Division by rational zeta acts on actual ideal-index counts by the
ordinary Dirichlet convolution, and produces precisely the frozen
integer coefficients (not an averaged series). -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial ArithmeticFunction
open scoped Classical BigOperators Polynomial Topology LSeries.notation Moebius
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem reducedCoeff_convolution4 (a : Fin 3 → ℤ) (c : ℤ) (m : ℕ) :
    ((fun n => (quarticIdealCountZ a c n : ℂ)) ⍟ (↗μ)) m =
        (quarticReducedCoeffZ a c m : ℂ) := by
  rw [LSeries.convolution_def]
  change (∑ p ∈ m.divisorsAntidiagonal,
    (quarticIdealCountZ a c p.1 : ℂ) * (μ p.2 : ℂ)) = _
  rw [Nat.sum_divisorsAntidiagonal (fun i j => (quarticIdealCountZ a c i : ℂ) * (μ j : ℂ))]
  unfold quarticReducedCoeffZ
  push_cast
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem moebius_hasSum_inv_zeta4 {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (↗μ) s ((riemannZeta s)⁻¹) := by
  have h := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hm := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hm
  have he : LSeries (↗μ) s = (riemannZeta s)⁻¹ := by
    rw [← mul_one ((riemannZeta s)⁻¹), ← hm, ← mul_assoc,
      inv_mul_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hs), one_mul]
  rw [he] at h
  exact h

private theorem ordinary4_LSeriesHasSum (a : Fin 3 → ℤ) (c : ℤ)
    [hI : Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
    [hN : NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => (quarticIdealCountZ a c n : ℂ)) s
      (@globalYunConductorCorrection4 (steinbergCharPoly 4 a c) hI hN
        (steinbergCharPoly_monic (n := 4) (by decide) a c) s *
        dedekindZeta (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c)) s) := by
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero]
  apply (@quarticYunOrdinary4_hasSum a c hI hN s hs).congr_fun
  intro m
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]

/-- The frozen reduced coefficients have an absolutely convergent
Dirichlet series in the correct half-plane, equal to the finite actual
conductor correction times the relative Dedekind zeta function. -/
theorem quarticYunReduced4_hasSum (a : Fin 3 → ℤ) (c : ℤ)
    [hI : Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
    [hN : NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => (quarticReducedCoeffZ a c (m+1) : ℂ)/
      ((m+1 : ℕ) : ℂ)^s)
      (@globalYunConductorCorrection4 (steinbergCharPoly 4 a c) hI hN
        (steinbergCharPoly_monic (n := 4) (by decide) a c) s *
        (dedekindZeta (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c)) s /
          riemannZeta s)) := by
  have h := (@ordinary4_LSeriesHasSum a c hI hN s hs).convolution
    (moebius_hasSum_inv_zeta4 hs)
  change HasSum (LSeries.term _ s) _ at h
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, LSeries.term_zero, sub_zero] at h
  rw [div_eq_mul_inv, ← mul_assoc]
  apply h.congr_fun
  intro m
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), reducedCoeff_convolution4]

end TruthMines.Results.GL4BeyondEndoscopy
