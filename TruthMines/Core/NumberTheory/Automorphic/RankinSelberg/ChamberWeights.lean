/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.ChamberRowTest
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.LocalZetaKernel
public import Mathlib.Order.Interval.Finset.Fin

/-! # Arithmetic modulus and determinant in root-difference coordinates -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset Polynomial

/-- The determinant order is the weighted sum of root differences and
the final common central coordinate. -/
theorem chamberExponent_sum {n : ℕ} (b : Fin (n+1) → ℤ) :
    (∑ j, chamberExponent b j) = ∑ i, (i.val+1 : ℕ) * b i := by
  classical
  simp only [chamberExponent]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have he : univ.filter (fun j : Fin (n+1) => j.val ≤ i.val) = Iic i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
  rw [he, sum_const, Fin.card_Iic, nsmul_eq_mul]

/-- The reciprocal Borel modulus exponent uses the same positive roots
as the existing half-modulus; a root difference at the i-th cut is
counted by exactly (i+1)(n-i) crossing pairs. -/
theorem positiveRootOrderSum_chamberExponent {n : ℕ} (b : Fin (n+1) → ℤ) :
    -positiveRootOrderSum (chamberExponent b) =
      ∑ i, ((i.val+1)*(n-i.val) : ℕ) * b i := by
  classical
  rw [positiveRootOrderSum, ← sum_neg_distrib]
  calc
    _ = ∑ p ∈ positiveRootPairs (n+1),
        ∑ i : Fin (n+1), if p.1.val ≤ i.val ∧ i.val < p.2.val then b i else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have hp' : p.1.val < p.2.val := (mem_filter.mp hp).2
      rw [neg_sub, chamberExponent, chamberExponent, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h₁ : p.1.val ≤ i.val <;> by_cases h₂ : p.2.val ≤ i.val
      · simp [h₁, h₂, not_lt_of_ge h₂]
      · simp [h₁, h₂, Nat.lt_of_not_ge h₂]
      · omega
      · simp [h₁, h₂]
    _ = ∑ i : Fin (n+1), ∑ p ∈ positiveRootPairs (n+1),
        if p.1.val ≤ i.val ∧ i.val < p.2.val then b i else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      have he : (positiveRootPairs (n+1)).filter
          (fun p => p.1.val ≤ i.val ∧ i.val < p.2.val) =
          (Iic i) ×ˢ (Ioi i) := by
        ext p
        simp only [mem_filter, positiveRootPairs, mem_univ, true_and, mem_product,
          mem_Iic, mem_Ioi, Fin.lt_def, Fin.le_def]
        omega
      rw [he, sum_const, card_product, Fin.card_Iic, Fin.card_Ioi, nsmul_eq_mul]
      simp

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}

local notation "Fv" => Place.Completion (Place.fin v)

private theorem zpow_sum_units {ι M : Type*} [CommGroup M] (s : Finset ι)
    (u : M) (f : ι → ℤ) : u ^ (∑ i ∈ s, f i) = ∏ i ∈ s, u ^ f i := by
  simpa only [zpowersHom_apply,toAdd_prod,toAdd_ofAdd] using
    (map_prod (zpowersHom M u) (fun i => Multiplicative.ofAdd (f i)) s)

/-- The full determinant module on the true chamber diagonal is
exactly the arithmetic residue-cardinality power (not a topology norm). -/
theorem finitePlaceDetModule_chamberCoordinates (b : Fin (n+1) → ℤ) :
    finitePlaceDetModule v (Gn.diag (chamberCoordinates v b)) =
      (v.asIdeal.absNorm : ℝ) ^ (-(∑ i, (i.val+1 : ℕ) * b i)) := by
  have hd : Matrix.GeneralLinearGroup.det (Gn.diag (chamberCoordinates v b)) =
      v.uniformizer ^ (∑ i, chamberExponent b i) := by
    change Gn.det (Gn.diag (chamberCoordinates v b)) = _
    rw [Gn.det_diag]
    exact (zpow_sum_units Finset.univ v.uniformizer (chamberExponent b)).symm
  change (Place.fin v).moduleCharacter
    (Matrix.GeneralLinearGroup.det (Gn.diag (chamberCoordinates v b)) : Fv) = _
  rw [hd, moduleCharacter_uniformizer_zpow, chamberExponent_sum]

/-- Polynomial specialization of each recurrence coordinate by its
arithmetic reciprocal Borel weight and positive determinant degree. -/
noncomputable def chamberWeightPolynomial (i : Fin (n+1)) : Polynomial ℂ :=
  C ((v.asIdeal.absNorm : ℂ) ^ ((i.val+1)*(n-i.val))) * X^(i.val+1)

theorem chamberWeightPolynomial_eval_zero (i : Fin (n+1)) :
    (chamberWeightPolynomial v i).eval 0 = 0 := by
  simp [chamberWeightPolynomial]


/-- Integer determinant and reciprocal modular weights of a chamber. -/
def chamberDetOrder (b : Fin (n+1) → ℤ) : ℤ :=
  ∑ i, (i.val+1 : ℕ) * b i

def chamberModulusOrder (b : Fin (n+1) → ℤ) : ℤ :=
  ∑ i, ((i.val+1)*(n-i.val) : ℕ) * b i

/-- Both factors here use the arithmetic residue cardinality. -/
noncomputable def chamberSpectralWeight (b : Fin (n+1) → ℤ) (s : ℂ) : ℂ :=
  (v.asIdeal.absNorm : ℂ) ^ chamberModulusOrder b *
    ((GodementJacquet.spectralUnit v s : ℂ)) ^ chamberDetOrder b

theorem chamberSpectralWeight_eq_det (b : Fin (n+1) → ℤ) (s : ℂ) :
    chamberSpectralWeight v b s =
      ((v.asIdeal.absNorm : ℝ) ^ (-positiveRootOrderSum (chamberExponent b)) : ℂ) *
        (finitePlaceDetModule v (Gn.diag (chamberCoordinates v b)) : ℂ) ^ s := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have harg : (v.asIdeal.absNorm : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.arg_ofReal_of_nonneg hq.le
  have hlo : -Real.pi < ((-chamberDetOrder b : ℤ) : ℝ) *
      (v.asIdeal.absNorm : ℂ).arg := by simpa [harg] using Real.pi_pos
  have hhi : ((-chamberDetOrder b : ℤ) : ℝ) *
      (v.asIdeal.absNorm : ℂ).arg ≤ Real.pi := by simpa [harg] using Real.pi_pos.le
  have hd := finitePlaceDetModule_chamberCoordinates v b
  change finitePlaceDetModule v (Gn.diag (chamberCoordinates v b)) =
    (v.asIdeal.absNorm : ℝ) ^ (-chamberDetOrder b) at hd
  rw [chamberSpectralWeight, positiveRootOrderSum_chamberExponent, hd]
  simp only [Complex.ofReal_zpow, Complex.ofReal_natCast]
  change (v.asIdeal.absNorm : ℂ) ^ chamberModulusOrder b *
      ((v.asIdeal.absNorm : ℂ) ^ (-s)) ^ chamberDetOrder b =
    (v.asIdeal.absNorm : ℂ) ^ chamberModulusOrder b *
      ((v.asIdeal.absNorm : ℂ) ^ (-chamberDetOrder b)) ^ s
  apply congrArg ((v.asIdeal.absNorm : ℂ) ^ chamberModulusOrder b * ·)
  rw [← Complex.cpow_int_mul, ← Complex.cpow_int_mul' hlo hhi]
  congr 1
  push_cast
  ring

/-- Shift the entire integer chamber to a nonnegative grid without
changing the common polynomial specializations. The integer origin
contributes a single (possibly negative) Laurent monomial. -/
theorem chamberSpectralWeight_shift (L : Fin (n+1) → ℤ) (a : Fin (n+1) → ℕ) (s : ℂ) :
    chamberSpectralWeight v (fun i => L i + a i) s =
      chamberSpectralWeight v L s *
        ∏ i, ((chamberWeightPolynomial v i).eval (GodementJacquet.spectralUnit v s : ℂ)) ^ (a i) := by
  have hq : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  let Q : ℂˣ := Units.mk0 (v.asIdeal.absNorm : ℂ) hq
  let t := GodementJacquet.spectralUnit v s
  have hD : chamberDetOrder (fun i => L i + a i) =
      chamberDetOrder L + ∑ i, (i.val+1 : ℕ) * (a i : ℤ) := by
    simp [chamberDetOrder, mul_add, sum_add_distrib]
  have hM : chamberModulusOrder (fun i => L i + a i) =
      chamberModulusOrder L + ∑ i, ((i.val+1)*(n-i.val) : ℕ) * (a i : ℤ) := by
    simp [chamberModulusOrder, mul_add, sum_add_distrib]
  have he : Q ^ chamberModulusOrder (fun i => L i + a i) *
      t ^ chamberDetOrder (fun i => L i + a i) =
      (Q ^ chamberModulusOrder L * t ^ chamberDetOrder L) *
      ∏ i, (Q ^ ((i.val+1)*(n-i.val)) * t ^ (i.val+1)) ^ (a i) := by
    rw [hM, hD, _root_.zpow_add, _root_.zpow_add, zpow_sum_units, zpow_sum_units,
      mul_mul_mul_comm, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    simp only [_root_.zpow_mul, zpow_natCast, mul_pow]
  have hh := congrArg Units.val he
  simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
    Units.coe_prod, Q, Units.val_mk0, t, chamberSpectralWeight,
    chamberWeightPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using hh

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
