-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.YunEulerProduct4
public import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # Ordinary global zeta series of the frozen integer monogenic order -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial Filter
open scoped Classical BigOperators Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Positive integers, indexed starting at zero, correspond exactly to
the actual rational prime-exponent tuples. -/
def rationalPositiveIndexEquiv4 : ℕ ≃ (FinPlace ℚ →₀ ℕ) where
  toFun m := idealExponents (rationalIndexIdeal4 (m+1))
  invFun e := (idealFromExponents e).absNorm-1
  left_inv m := by
    change (idealFromExponents (idealExponents (rationalIndexIdeal4 (m+1)))).absNorm - 1 = m
    rw [idealFromExponents_exponents (rationalIndexIdeal4_ne_bot (Nat.succ_pos m)),
      rationalIndexIdeal4_absNorm]
    omega
  right_inv e := by
    change idealExponents (rationalIndexIdeal4 ((idealFromExponents e).absNorm-1+1)) = e
    have hn : (idealFromExponents e).absNorm ≠ 0 := by
      intro h
      exact idealFromExponents_ne_bot e ((Ideal.absNorm_eq_zero_iff).mp h)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn),
      rationalIdeal4_eq_span_absNorm,idealExponents_from]

theorem rationalPositiveIndexEquiv4_norm (m : ℕ) :
    ∏ v ∈ (rationalPositiveIndexEquiv4 m).support,
      v.asIdeal.absNorm^(rationalPositiveIndexEquiv4 m v) = m+1 := by
  rw [←idealFromExponents_norm]
  change (idealFromExponents (idealExponents (rationalIndexIdeal4 (m+1)))).absNorm = _
  rw [idealFromExponents_exponents (rationalIndexIdeal4_ne_bot (Nat.succ_pos m)),
      rationalIndexIdeal4_absNorm]

private theorem natProd_cpow_eq4 {ι : Type*} (S : Finset ι) (a : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ S,a i : ℕ) : ℂ)^z = ∏ i ∈ S,(a i : ℂ)^z := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow,ih]

/-- The genuine global product term is the original frozen integer ideal
count divided by its genuine positive integer index to the complex
power. This does not replace its coefficients by averaged coefficients. -/
theorem quarticYunOrdinaryTerm4_eq (a : Fin 3 → ℤ) (c : ℤ) (s : ℂ) (m : ℕ) :
    (rationalPositiveIndexEquiv4 m).prod
      (fun v k => localYunDirichletTerm4 (steinbergCharPoly 4 a c) v s k) =
      (quarticIdealCountZ a c (m+1) : ℂ)/((m+1 : ℕ) : ℂ)^s := by
  let e := rationalPositiveIndexEquiv4 m
  let P := steinbergCharPoly 4 a c
  have hc : ∏ v ∈ e.support, localOrderIdealIndexCount4 P v (e v) =
      quarticIdealCountZ a c (m+1) := by
    rw [quarticIdealCountZ_eq_prod_completed4 a c (Nat.succ_pos m)]
    apply Finset.prod_congr rfl
    intro v _
    exact quarticLocalOrderIdealCount4_eq v a c (e v)
  have hq (v : FinPlace ℚ) :
      ((v.asIdeal.absNorm^(e v) : ℕ) : ℂ)^(-s) = localYunVariable4 v s^(e v) := by
    rw [Nat.cast_pow,←Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]
    rfl
  have hw : ∏ v ∈ e.support, localYunVariable4 v s^(e v) =
      ((m+1 : ℕ) : ℂ)^(-s) := by
    calc
      _ = ∏ v ∈ e.support, ((v.asIdeal.absNorm^(e v) : ℕ) : ℂ)^(-s) :=
        Finset.prod_congr rfl (fun v _ => (hq v).symm)
      _ = ((∏ v ∈ e.support,v.asIdeal.absNorm^(e v) : ℕ) : ℂ)^(-s) :=
        (natProd_cpow_eq4 _ _ _).symm
      _ = _ := by rw [rationalPositiveIndexEquiv4_norm m]
  change (∏ v ∈ e.support,(localOrderIdealIndexCount4 P v (e v) : ℂ) *
      localYunVariable4 v s^(e v)) = _
  rw [Finset.prod_mul_distrib,←Nat.cast_prod,hc,hw,Complex.cpow_neg,div_eq_mul_inv]

/-- Absolute convergence and the exact fixed integer-order zeta-series
identity, before Möbius reduction. -/
theorem quarticYunOrdinary4_hasSum (a : Fin 3 → ℤ) (c : ℤ)
    [hI : Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ)))]
    [hN : NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c))]
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ => (quarticIdealCountZ a c (m+1) : ℂ)/((m+1 : ℕ) : ℂ)^s)
      (@globalYunConductorCorrection4 (steinbergCharPoly 4 a c) hI hN
        (steinbergCharPoly_monic (n := 4) (by decide) a c) s *
        dedekindZeta (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c)) s) := by
  have he := @globalYunExponentSeries4_hasSum (steinbergCharPoly 4 a c) hI hN
      (steinbergCharPoly_monic (n := 4) (by decide) a c) s hs
  have hh := rationalPositiveIndexEquiv4.hasSum_iff.mpr he
  apply hh.congr_fun
  intro m
  exact (quarticYunOrdinaryTerm4_eq a c s m).symm

end TruthMines.Results.GL4BeyondEndoscopy
