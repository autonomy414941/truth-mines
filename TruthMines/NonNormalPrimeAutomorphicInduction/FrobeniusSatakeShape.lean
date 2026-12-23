-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.BaseChange
public import TruthMines.NonNormalPrimeAutomorphicInduction.AntipodalTraceDominance
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.SimpleModule.Basic
import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal
import TruthMines.Core.NumberTheory.Arith.Place.Unramified

/-!
# Galois/Frobenius Inert-Place `SatakeParameter` Shapes and Subextension Base Change

For any non-normal prime-degree extension `E / M` (`[E : M] = p`, `p` odd prime) inside a
metacyclic Galois closure `L / M` (`M ≤ K ≤ L`, `[L : K] = p`, `[K : M] = d`, `p ∤ d`, minimal
Galois closure `coreFree`), this module connects `SatakeParameter.induceUnramifiedHecke` of any
finite-order Hecke character `χ : Arith.CFT.Hecke E` directly to the explicit inert-place
`SatakeParameter` shapes of `AntipodalTraceDominance.lean` and proves subextension base-change
compatibility along intermediate subfields `M ≤ M' ≤ K`:

1. **Polynomial factorizations of the six `AntipodalTraceDominance` shapes**:
   Computes `.eulerPolynomial` for `dihedralQuadraticInertSatake`, `dihedralCubicInertSatake`,
   `metacyclicCubicQuadraticInertSatake`, `frobenius20QuadraticInertSatake`,
   `frobenius20CubicInertSatake`, and `agl1SevenQuadraticInertSatake`, as well as `f`-th power
   base change of `nthRootMultiset c (f * r)`.
2. **Metacyclic Galois-closure orbit decomposition (`MetacyclicTower`)**:
   Shows that faithfulness of `H = Gal(L/E)` on `N = Gal(L/K) ≅ C_p` follows from `coreFree`,
   every unramified place `v` of `M` whose extension `v_K ∣ v` in `K` has relative residue degree
   `r₀ = v_K.relF (inc eMK) ≥ 2` splits completely in `L / K`, fixes a unique place `u₀ ∣ v` of
   `E` with `u₀.relF (inc eME) = 1`, and partitions the remaining places of `E` above `v` into
   `(p - 1) / r₀` places of relative residue degree `r₀` whose `χ.euler` values differ from
   `(χ.euler u₀) ^ r₀` by `(χ_L^{σ - 1})`-roots of unity.
3. **Subextension base-change compatibility (`baseChange_induceUnramifiedHecke_compositum`)** and
   **inert-place dominance-and-rigidity theorems** across all four metacyclic families (`d = 2`
   with `m ∈ {2, 3}`, `d = 3` with `m = 2`, `p = 5, F_{20}` with `m ∈ {2, 3}`, and
   `p = 7, AGL_1(𝔽_7)` with `m = 2`).
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Polynomial NumberField
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open scoped Classical BigOperators

/-! ### Section 1: Unit-norm Hecke eigenvalues, roots of unity, and Euler-polynomial shapes -/

/-- At any unramified finite place `v`, `ψ.euler v` has complex norm `1`. -/
theorem norm_hecke_euler_eq_one {K : IntermediateField ℚ ℂ} [NumberField K]
    (ψ : CFT.Hecke K) {v : FinPlace K} (hv : ψ.Unramified v) :
    ‖(ψ.euler v : ℂ)‖ = 1 := by
  have hne : (ψ.euler v : ℂ) ≠ 0 := by exact_mod_cast (ψ.euler_ne_zero.mpr hv)
  have hpos : 0 < ‖(ψ.euler v : ℂ)‖ := norm_pos_iff.mpr hne
  have hle1 : ‖(ψ.euler v : ℂ)‖ ≤ 1 := by exact_mod_cast ψ.norm_euler_le v
  have hinv_le : ‖((ψ⁻¹).euler v : ℂ)‖ ≤ 1 := by exact_mod_cast (ψ⁻¹).norm_euler_le v
  rw [CFT.Hecke.euler_inv] at hinv_le
  have hinv_c : (((ψ.euler v)⁻¹ : Transcendence.qbar) : ℂ) = (ψ.euler v : ℂ)⁻¹ := by
    simp
  rw [hinv_c, norm_inv] at hinv_le
  have hge1 : 1 ≤ ‖(ψ.euler v : ℂ)‖ := by
    have := mul_le_mul_of_nonneg_right hinv_le hpos.le
    rwa [inv_mul_cancel₀ hpos.ne', one_mul] at this
  exact le_antisymm hle1 hge1

/-- Complex solutions of `z ^ 2 = 1` are `1` and `-1`. -/
theorem eq_one_or_neg_one_of_sq_eq_one {z : ℂ} (hz : z ^ 2 = 1) :
    z = 1 ∨ z = -1 := by
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Complex solutions of `z ^ 3 = 1` are `1`, `omegaComplex`, and `omegaComplex ^ 2`. -/
theorem eq_one_or_omega_of_cube_eq_one {z : ℂ} (hz : z ^ 3 = 1) :
    z = 1 ∨ z = omegaComplex ∨ z = omegaComplex ^ 2 := by
  have hfac : (z - 1) * (z - omegaComplex) * (z - omegaComplex ^ 2) = 0 := by
    have hω2 := omegaComplex_sq_add_omega_add_one
    have hω3 := omegaComplex_cube
    linear_combination hz + (-z ^ 2 + z) * hω2 + (z - 1) * hω3
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

private lemma coe_unitZeta8_val : ((unitZeta8 : ℂˣ) : ℂ) = zeta8Complex := rfl

private lemma zeta8Complex_sq_eq_I : zeta8Complex ^ 2 = Complex.I := by
  apply Complex.ext
  · dsimp [zeta8Complex]; simp [sq]
  · dsimp [zeta8Complex]
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith

/-- Euler polynomial of a twisted `SatakeParameter`: twisting by `u : ℂˣ` composes with `C u * X`. -/
theorem eulerPolynomial_twist {n : ℕ} (u : ℂˣ) (a : SatakeParameter n) :
    (a.twist u).eulerPolynomial = a.eulerPolynomial.comp (C (u : ℂ) * X) := by
  unfold SatakeParameter.eulerPolynomial SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  induction a.1 using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, ih]
    congr 1
    simp [Polynomial.sub_comp, Polynomial.mul_comp, mul_comm (u : ℂ) (α : ℂ), mul_assoc]

/-- Inverse local Euler polynomial of `dihedralQuadraticInertSatake u0 aPos aNeg`. -/
theorem eulerPolynomial_dihedralQuadraticInertSatake (u0 : ℂˣ) (aPos aNeg : ℕ) :
    (dihedralQuadraticInertSatake u0 aPos aNeg).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) *
        (1 - C ((u0 : ℂ) ^ 2) * X ^ 2) ^ aPos *
        (1 + C ((u0 : ℂ) ^ 2) * X ^ 2) ^ aNeg := by
  unfold dihedralQuadraticInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Units.val_mul, Units.val_neg, mul_one, mul_neg, coe_unitI]
  have hpos : (1 - C (u0 : ℂ) * X) * (1 - C (-(u0 : ℂ)) * X) = 1 - C ((u0 : ℂ) ^ 2) * X ^ 2 := by
    simp only [map_neg, map_pow]; ring
  have hneg :
      (1 - C ((u0 : ℂ) * Complex.I) * X) * (1 - C (-((u0 : ℂ) * Complex.I)) * X) =
        1 + C ((u0 : ℂ) ^ 2) * X ^ 2 := by
    have hI2 : C (Complex.I ^ 2) = (-1 : Polynomial ℂ) := by rw [Complex.I_sq]; simp
    calc (1 - C ((u0 : ℂ) * Complex.I) * X) * (1 - C (-((u0 : ℂ) * Complex.I)) * X)
        = 1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * X ^ 2 := by simp only [map_neg, map_mul, map_pow]; ring
      _ = 1 + C ((u0 : ℂ) ^ 2) * X ^ 2 := by rw [hI2]; ring
  rw [pow_succ', mul_assoc (1 - C (u0 : ℂ) * X), ← mul_pow, hpos, ← mul_pow, hneg]

/-- Inverse local Euler polynomial of `dihedralCubicInertSatake u0 n0 n1 n2`. -/
theorem eulerPolynomial_dihedralCubicInertSatake (u0 : ℂˣ) (n0 n1 n2 : ℕ) :
    (dihedralCubicInertSatake u0 n0 n1 n2).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) *
        (1 - C ((u0 : ℂ) ^ 2) * X ^ 2) ^ n0 *
        (1 - C (omegaComplex * (u0 : ℂ) ^ 2) * X ^ 2) ^ n1 *
        (1 - C (omegaComplex ^ 2 * (u0 : ℂ) ^ 2) * X ^ 2) ^ n2 := by
  unfold dihedralCubicInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, mul_one, mul_neg,
    coe_unitOmega]
  have h0 : (1 - C (u0 : ℂ) * X) * (1 - C (-(u0 : ℂ)) * X) = 1 - C ((u0 : ℂ) ^ 2) * X ^ 2 := by
    simp only [map_neg, map_pow]; ring
  have h1 :
      (1 - C ((u0 : ℂ) * omegaComplex ^ 2) * X) * (1 - C (-((u0 : ℂ) * omegaComplex ^ 2)) * X) =
        1 - C (omegaComplex * (u0 : ℂ) ^ 2) * X ^ 2 := by
    have hω4 : omegaComplex ^ 4 = omegaComplex := by
      calc omegaComplex ^ 4 = omegaComplex ^ 3 * omegaComplex := by ring
        _ = omegaComplex := by rw [omegaComplex_cube, one_mul]
    calc (1 - C ((u0 : ℂ) * omegaComplex ^ 2) * X) * (1 - C (-((u0 : ℂ) * omegaComplex ^ 2)) * X)
        = 1 - C (omegaComplex ^ 4 * (u0 : ℂ) ^ 2) * X ^ 2 := by
            simp only [map_neg, map_mul, map_pow]; ring
      _ = 1 - C (omegaComplex * (u0 : ℂ) ^ 2) * X ^ 2 := by rw [hω4]
  have h2 :
      (1 - C ((u0 : ℂ) * omegaComplex) * X) * (1 - C (-((u0 : ℂ) * omegaComplex)) * X) =
        1 - C (omegaComplex ^ 2 * (u0 : ℂ) ^ 2) * X ^ 2 := by
    simp only [map_neg, map_mul, map_pow]; ring
  rw [pow_succ', mul_assoc (1 - C (u0 : ℂ) * X), ← mul_pow, h0, ← mul_pow, h1, ← mul_pow, h2]

/-- Inverse local Euler polynomial of `metacyclicCubicQuadraticInertSatake u0 aPos aNeg`. -/
theorem eulerPolynomial_metacyclicCubicQuadraticInertSatake (u0 : ℂˣ) (aPos aNeg : ℕ) :
    (metacyclicCubicQuadraticInertSatake u0 aPos aNeg).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) *
        (1 - C ((u0 : ℂ) ^ 3) * X ^ 3) ^ aPos *
        (1 + C ((u0 : ℂ) ^ 3) * X ^ 3) ^ aNeg := by
  unfold metacyclicCubicQuadraticInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, mul_one, mul_neg,
    coe_unitOmega]
  have hcube_fac : ∀ z : ℂ,
      (1 - C z * X) * (1 - C (z * omegaComplex) * X) * (1 - C (z * omegaComplex ^ 2) * X) =
        1 - C (z ^ 3) * X ^ 3 := by
    intro z
    have hc1 : C (1 + omegaComplex + omegaComplex ^ 2) = (0 : Polynomial ℂ) := by
      have : (1 : ℂ) + omegaComplex + omegaComplex ^ 2 = 0 := by
        linear_combination omegaComplex_sq_add_omega_add_one
      rw [this, map_zero]
    have hc2 : C (omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3) = (0 : Polynomial ℂ) := by
      have : omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3 = 0 := by
        rw [omegaComplex_cube]; linear_combination omegaComplex_sq_add_omega_add_one
      rw [this, map_zero]
    have hc3 : C (omegaComplex ^ 3) = (1 : Polynomial ℂ) := by rw [omegaComplex_cube, map_one]
    calc (1 - C z * X) * (1 - C (z * omegaComplex) * X) * (1 - C (z * omegaComplex ^ 2) * X)
        = 1 - C z * C (1 + omegaComplex + omegaComplex ^ 2) * X +
            C (z ^ 2) * C (omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3) * X ^ 2 -
            C (z ^ 3) * C (omegaComplex ^ 3) * X ^ 3 := by
              simp only [map_add, map_mul, map_pow, map_one]; ring
      _ = 1 - C (z ^ 3) * X ^ 3 := by rw [hc1, hc2, hc3]; ring
  have hpos_rearrange :
      (1 - C (u0 : ℂ) * X) ^ (aPos + 1) * (1 - C ((u0 : ℂ) * omegaComplex) * X) ^ aPos *
        (1 - C ((u0 : ℂ) * omegaComplex ^ 2) * X) ^ aPos =
        (1 - C (u0 : ℂ) * X) * (1 - C ((u0 : ℂ) ^ 3) * X ^ 3) ^ aPos := by
    rw [pow_succ', mul_assoc (1 - C (u0 : ℂ) * X), mul_assoc (1 - C (u0 : ℂ) * X),
      ← mul_pow, ← mul_pow, hcube_fac (u0 : ℂ)]
  have hneg_rearrange :
      (1 - C (-(u0 : ℂ)) * X) ^ aNeg * (1 - C (-((u0 : ℂ) * omegaComplex)) * X) ^ aNeg *
        (1 - C (-((u0 : ℂ) * omegaComplex ^ 2)) * X) ^ aNeg =
        (1 + C ((u0 : ℂ) ^ 3) * X ^ 3) ^ aNeg := by
    have h1 : -((u0 : ℂ) * omegaComplex) = (-(u0 : ℂ)) * omegaComplex := by ring
    have h2 : -((u0 : ℂ) * omegaComplex ^ 2) = (-(u0 : ℂ)) * omegaComplex ^ 2 := by ring
    rw [h1, h2, ← mul_pow, ← mul_pow, hcube_fac (-(u0 : ℂ))]
    have h3 : (-(u0 : ℂ)) ^ 3 = -((u0 : ℂ) ^ 3) := by ring
    rw [h3, map_neg]; ring
  rw [hpos_rearrange, hneg_rearrange]

/-- Degree-4 `ξ = +1` Euler-polynomial specialization of `dihedralQuadraticInertSatake u0 1 1`. -/
theorem eulerPolynomial_dihedralQuadratic_one_one (u0 : ℂˣ) :
    (dihedralQuadraticInertSatake u0 1 1).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) * (1 - C ((u0 : ℂ) ^ 4) * X ^ 4) := by
  rw [eulerPolynomial_dihedralQuadraticInertSatake]
  have h4 : C ((u0 : ℂ) ^ 4) = C ((u0 : ℂ) ^ 2) ^ 2 := by
    rw [← map_pow]; congr 1; ring
  rw [pow_one, pow_one, h4]; ring

/-- Inverse local Euler polynomial of `frobenius20QuadraticInertSatake u0` (`p = 5, d = 4, m = 2,
ξ = -1`). -/
theorem eulerPolynomial_frobenius20QuadraticInertSatake (u0 : ℂˣ) :
    (frobenius20QuadraticInertSatake u0).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) * (1 + C ((u0 : ℂ) ^ 4) * X ^ 4) := by
  unfold frobenius20QuadraticInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    pow_one, Units.val_mul, Units.val_neg, mul_one, mul_neg, coe_unitI,
    coe_unitZeta8_val]
  have hz4 : C (zeta8Complex ^ 4) = (-1 : Polynomial ℂ) := by
    have : zeta8Complex ^ 4 = -1 := by
      calc zeta8Complex ^ 4 = (zeta8Complex ^ 2) ^ 2 := by ring
        _ = Complex.I ^ 2 := by rw [zeta8Complex_sq_eq_I]
        _ = -1 := Complex.I_sq
    rw [this]; simp
  have hI2 : C (Complex.I ^ 2) = (-1 : Polynomial ℂ) := by rw [Complex.I_sq]; simp
  calc (1 - C (u0 : ℂ) * X) *
        ((1 - C ((u0 : ℂ) * zeta8Complex) * X) * (1 - C (-((u0 : ℂ) * zeta8Complex)) * X)) *
        ((1 - C ((u0 : ℂ) * (Complex.I * zeta8Complex)) * X) *
          (1 - C (-((u0 : ℂ) * (Complex.I * zeta8Complex))) * X))
      = (1 - C (u0 : ℂ) * X) *
          (1 - C ((u0 : ℂ) ^ 2) * C (zeta8Complex ^ 2) * X ^ 2) *
          (1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * C (zeta8Complex ^ 2) * X ^ 2) := by
        simp only [map_neg, map_mul, map_pow]; ring
    _ = (1 - C (u0 : ℂ) * X) *
          (1 - C ((u0 : ℂ) ^ 4) * C (zeta8Complex ^ 4) * X ^ 4) := by
        rw [hI2]
        have hz4_split : C (zeta8Complex ^ 4) = C (zeta8Complex ^ 2) ^ 2 := by
          rw [← map_pow]; congr 1; ring
        have hu4_split : C ((u0 : ℂ) ^ 4) = C ((u0 : ℂ) ^ 2) ^ 2 := by
          rw [← map_pow]; congr 1; ring
        rw [hz4_split, hu4_split]; ring
    _ = (1 - C (u0 : ℂ) * X) * (1 + C ((u0 : ℂ) ^ 4) * X ^ 4) := by
        rw [hz4]; ring

/-- Inverse local Euler polynomial of `frobenius20CubicInertSatake u0 η` (`p = 5, d = 4, m = 3`). -/
theorem eulerPolynomial_frobenius20CubicInertSatake (u0 η : ℂˣ) :
    (frobenius20CubicInertSatake u0 η).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) * (1 - C (((η : ℂ) ^ 4) * (u0 : ℂ) ^ 4) * X ^ 4) := by
  unfold frobenius20CubicInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    pow_one, Units.val_mul, Units.val_neg, mul_one, mul_neg, coe_unitI]
  have hI2 : C (Complex.I ^ 2) = (-1 : Polynomial ℂ) := by rw [Complex.I_sq]; simp
  calc (1 - C (u0 : ℂ) * X) *
        ((1 - C ((u0 : ℂ) * (η : ℂ)) * X) * (1 - C (-((u0 : ℂ) * (η : ℂ))) * X)) *
        ((1 - C ((u0 : ℂ) * (Complex.I * (η : ℂ))) * X) *
          (1 - C (-((u0 : ℂ) * (Complex.I * (η : ℂ)))) * X))
      = (1 - C (u0 : ℂ) * X) *
          (1 - C ((u0 : ℂ) ^ 2) * C ((η : ℂ) ^ 2) * X ^ 2) *
          (1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * C ((η : ℂ) ^ 2) * X ^ 2) := by
        simp only [map_neg, map_mul, map_pow]; ring
    _ = (1 - C (u0 : ℂ) * X) * (1 - C (((η : ℂ) ^ 4) * (u0 : ℂ) ^ 4) * X ^ 4) := by
        rw [hI2]
        simp only [map_mul, map_pow]; ring

/-- Degree-6 `ξ = +1` Euler-polynomial specialization of `dihedralCubicInertSatake u0 1 1 1`. -/
theorem eulerPolynomial_dihedralCubic_one_one_one (u0 : ℂˣ) :
    (dihedralCubicInertSatake u0 1 1 1).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) * (1 - C ((u0 : ℂ) ^ 6) * X ^ 6) := by
  rw [eulerPolynomial_dihedralCubicInertSatake]
  simp only [pow_one]
  have hc1 : C (1 + omegaComplex + omegaComplex ^ 2) = (0 : Polynomial ℂ) := by
    have : (1 : ℂ) + omegaComplex + omegaComplex ^ 2 = 0 := by
      linear_combination omegaComplex_sq_add_omega_add_one
    rw [this, map_zero]
  have hc2 : C (omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3) = (0 : Polynomial ℂ) := by
    have : omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3 = 0 := by
      rw [omegaComplex_cube]; linear_combination omegaComplex_sq_add_omega_add_one
    rw [this, map_zero]
  have hc3 : C (omegaComplex ^ 3) = (1 : Polynomial ℂ) := by rw [omegaComplex_cube, map_one]
  calc (1 - C (u0 : ℂ) * X) * (1 - C ((u0 : ℂ) ^ 2) * X ^ 2) *
        (1 - C (omegaComplex * (u0 : ℂ) ^ 2) * X ^ 2) *
        (1 - C (omegaComplex ^ 2 * (u0 : ℂ) ^ 2) * X ^ 2)
      = (1 - C (u0 : ℂ) * X) *
          (1 - C ((u0 : ℂ) ^ 2) * C (1 + omegaComplex + omegaComplex ^ 2) * X ^ 2 +
            C ((u0 : ℂ) ^ 4) * C (omegaComplex + omegaComplex ^ 2 + omegaComplex ^ 3) * X ^ 4 -
            C ((u0 : ℂ) ^ 6) * C (omegaComplex ^ 3) * X ^ 6) := by
          simp only [map_add, map_mul, map_pow, map_one]; ring
    _ = (1 - C (u0 : ℂ) * X) * (1 - C ((u0 : ℂ) ^ 6) * X ^ 6) := by
          rw [hc1, hc2, hc3]; ring

/-- Inverse local Euler polynomial of `agl1SevenQuadraticInertSatake u0` (`p = 7, d = 6, m = 2,
ξ = -1`). -/
theorem eulerPolynomial_agl1SevenQuadraticInertSatake (u0 : ℂˣ) :
    (agl1SevenQuadraticInertSatake u0).eulerPolynomial =
      (1 - C (u0 : ℂ) * X) * (1 + C ((u0 : ℂ) ^ 6) * X ^ 6) := by
  unfold agl1SevenQuadraticInertSatake SatakeParameter.eulerPolynomial
    SatakeParameter.twist SatakeParameter.eigenvalues
  dsimp only
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate,
    pow_one, Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, mul_one,
    mul_neg, coe_unitI, coe_unitOmega]
  have hI2 : C (Complex.I ^ 2) = (-1 : Polynomial ℂ) := by rw [Complex.I_sq]; simp
  have hc1 : C (1 + omegaComplex ^ 2 + omegaComplex ^ 4) = (0 : Polynomial ℂ) := by
    have : (1 : ℂ) + omegaComplex ^ 2 + omegaComplex ^ 4 = 0 := by
      have hω4 : omegaComplex ^ 4 = omegaComplex := by
        calc omegaComplex ^ 4 = omegaComplex ^ 3 * omegaComplex := by ring
          _ = omegaComplex := by rw [omegaComplex_cube, one_mul]
      rw [hω4]; linear_combination omegaComplex_sq_add_omega_add_one
    rw [this, map_zero]
  have hc2 : C (omegaComplex ^ 2 + omegaComplex ^ 4 + omegaComplex ^ 6) = (0 : Polynomial ℂ) := by
    have : omegaComplex ^ 2 + omegaComplex ^ 4 + omegaComplex ^ 6 = 0 := by
      have hω4 : omegaComplex ^ 4 = omegaComplex := by
        calc omegaComplex ^ 4 = omegaComplex ^ 3 * omegaComplex := by ring
          _ = omegaComplex := by rw [omegaComplex_cube, one_mul]
      have hω6 : omegaComplex ^ 6 = 1 := by
        calc omegaComplex ^ 6 = (omegaComplex ^ 3) ^ 2 := by ring
          _ = 1 := by rw [omegaComplex_cube]; norm_num
      rw [hω4, hω6]; linear_combination omegaComplex_sq_add_omega_add_one
    rw [this, map_zero]
  have hc3 : C (omegaComplex ^ 6) = (1 : Polynomial ℂ) := by
    have : omegaComplex ^ 6 = 1 := by
      calc omegaComplex ^ 6 = (omegaComplex ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omegaComplex_cube]; norm_num
    rw [this, map_one]
  calc (1 - C (u0 : ℂ) * X) *
        ((1 - C ((u0 : ℂ) * Complex.I) * X) * (1 - C (-((u0 : ℂ) * Complex.I)) * X)) *
        ((1 - C ((u0 : ℂ) * (Complex.I * omegaComplex)) * X) *
          (1 - C (-((u0 : ℂ) * (Complex.I * omegaComplex))) * X)) *
        ((1 - C ((u0 : ℂ) * (Complex.I * omegaComplex ^ 2)) * X) *
          (1 - C (-((u0 : ℂ) * (Complex.I * omegaComplex ^ 2))) * X))
      = (1 - C (u0 : ℂ) * X) *
          (1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * X ^ 2) *
          (1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * C (omegaComplex ^ 2) * X ^ 2) *
          (1 - C ((u0 : ℂ) ^ 2) * C (Complex.I ^ 2) * C (omegaComplex ^ 4) * X ^ 2) := by
        simp only [map_neg, map_mul, map_pow]; ring
    _ = (1 - C (u0 : ℂ) * X) *
          (1 + C ((u0 : ℂ) ^ 2) * C (1 + omegaComplex ^ 2 + omegaComplex ^ 4) * X ^ 2 +
            C ((u0 : ℂ) ^ 4) * C (omegaComplex ^ 2 + omegaComplex ^ 4 + omegaComplex ^ 6) * X ^ 4 +
            C ((u0 : ℂ) ^ 6) * C (omegaComplex ^ 6) * X ^ 6) := by
        rw [hI2]; simp only [map_add, map_pow, map_one]; ring
    _ = (1 - C (u0 : ℂ) * X) * (1 + C ((u0 : ℂ) ^ 6) * X ^ 6) := by
        rw [hc1, hc2, hc3]; ring

/-- Raising the `f * r`-th roots of `c : ℂˣ` to the `f`-th power yields `f` copies of the `r`-th
roots of `c`, so its inverse Euler polynomial is `(1 - C c * X ^ r) ^ f`. -/
theorem eulerPolynomial_pow_nthRootMultiset_mul (c : ℂˣ) {f r : ℕ} (hf : 0 < f) (hr : 0 < r) :
    (((SatakeParameter.nthRootMultiset c (f * r) (Nat.mul_pos hf hr)).map
      fun α : ℂˣ => α ^ f).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod =
      (1 - C (c : ℂ) * X ^ r) ^ f := by
  let M : Multiset ℂˣ :=
    (SatakeParameter.nthRootMultiset c r hr).bind fun β =>
      SatakeParameter.nthRootMultiset β f hf
  have hM_card : M.card = f * r := by
    dsimp [M]
    have hmap :
        ((SatakeParameter.nthRootMultiset c r hr).map
          (Multiset.card ∘ fun β => SatakeParameter.nthRootMultiset β f hf)) =
        (SatakeParameter.nthRootMultiset c r hr).map (fun _ => f) :=
      Multiset.map_congr rfl fun β _ => SatakeParameter.card_nthRootMultiset β f hf
    rw [Multiset.card_bind, hmap, Multiset.map_const', Multiset.sum_replicate,
      SatakeParameter.card_nthRootMultiset c r hr, smul_eq_mul, mul_comm]
  have hM_poly :
      (M.map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod = 1 - C (c : ℂ) * X ^ (f * r) := by
    dsimp [M]
    rw [Multiset.map_bind, Multiset.prod_bind]
    have hstep :
        ((SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ =>
          ((SatakeParameter.nthRootMultiset β f hf).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) =
        (SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ => 1 - C (β : ℂ) * X ^ f :=
      Multiset.map_congr rfl fun β _ => SatakeParameter.prod_one_sub_nthRootMultiset β f hf
    rw [hstep]
    have hcomp := congrArg (fun P : Polynomial ℂ => P.comp (X ^ f))
      (SatakeParameter.prod_one_sub_nthRootMultiset c r hr)
    have hlhs :
        (((SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ => 1 - C (β : ℂ) * X).prod).comp
          (X ^ f) =
          ((SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ => 1 - C (β : ℂ) * X ^ f).prod := by
      induction (SatakeParameter.nthRootMultiset c r hr) using Multiset.induction_on with
      | empty => simp
      | cons β s ih =>
        simp [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp, ih]
    rw [← hlhs, hcomp]
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  have hM_eq : SatakeParameter.nthRootMultiset c (f * r) (Nat.mul_pos hf hr) = M := by
    let s1 : SatakeParameter (f * r) :=
      ⟨SatakeParameter.nthRootMultiset c (f * r) (Nat.mul_pos hf hr),
        SatakeParameter.card_nthRootMultiset c (f * r) (Nat.mul_pos hf hr)⟩
    let s2 : SatakeParameter (f * r) := ⟨M, hM_card⟩
    have hpoly_eq : s1.eulerPolynomial = s2.eulerPolynomial := by
      change ((SatakeParameter.nthRootMultiset c (f * r) (Nat.mul_pos hf hr)).map _).prod =
        (M.map _).prod
      rw [SatakeParameter.prod_one_sub_nthRootMultiset c (f * r) (Nat.mul_pos hf hr), hM_poly]
    exact congrArg Subtype.val (SatakeParameter.eulerPolynomial_inj.mp hpoly_eq)
  rw [hM_eq]
  dsimp [M]
  rw [Multiset.map_bind, Multiset.map_bind, Multiset.prod_bind]
  have hinner :
      ((SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ =>
        (((SatakeParameter.nthRootMultiset β f hf).map fun α : ℂˣ => α ^ f).map
          fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) =
      (SatakeParameter.nthRootMultiset c r hr).map fun β : ℂˣ => (1 - C (β : ℂ) * X) ^ f := by
    refine Multiset.map_congr rfl fun β _ => ?_
    have hrep :
        ((SatakeParameter.nthRootMultiset β f hf).map fun α : ℂˣ => α ^ f) =
          Multiset.replicate f β := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp [SatakeParameter.card_nthRootMultiset], fun b hb => ?_⟩
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hb
      unfold SatakeParameter.nthRootMultiset at hα
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_pmap.mp hα
      apply Units.ext
      simpa using (Polynomial.mem_nthRoots hf).mp hz
    rw [hrep, Multiset.map_replicate, Multiset.prod_replicate]
  rw [hinner, Multiset.prod_map_pow, SatakeParameter.prod_one_sub_nthRootMultiset]

/-! ### Section 2: Tower unramifiedness, relative Galois embeddings, and `MetacyclicTower` -/

/-- If a base place `v : FinPlace M` is unramified in `L / M` (`∑ w ∈ Artin.above eML v, w.relF =
[L : M]`), then for any intermediate field `M ≤ X ≤ L`, every `u ∈ Artin.above eMX v` has
`u.relE (inc eMX) = 1` and `∑ u ∈ Artin.above eMX v, u.relF (inc eMX) = [X : M]`. -/
theorem above_relF_sum_of_tower_unramified
    {M X L : IntermediateField ℚ ℂ} [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L) (v : FinPlace M)
    (hdegL : letI := incAlg (eMX.trans eXL)
      ∑ w ∈ Artin.above (eMX.trans eXL) v, w.relF (inc (eMX.trans eXL)) = Module.finrank M L) :
    letI := incAlg eMX
    (∀ u ∈ Artin.above eMX v, u.relE (inc eMX) = 1) ∧
      ∑ u ∈ Artin.above eMX v, u.relF (inc eMX) = Module.finrank M X := by
  let eML := eMX.trans eXL
  let := incAlg eMX
  have hrelE : ∀ u ∈ Artin.above eMX v, u.relE (inc eMX) = 1 := by
    intro u hu
    obtain ⟨w_pl, hw_pl⟩ := Place.comap_surjective (inc eXL) (Place.fin u)
    have hw_fin : ∃ w : FinPlace L, w_pl = Place.fin w := by
      cases w_pl with
      | fin w => exact ⟨w, rfl⟩
      | inf w =>
        exfalso
        have : (Place.inf w).comap (inc eXL) = Place.inf (w.comap (inc eXL)) := rfl
        rw [hw_pl] at this
        nomatch this
    obtain ⟨w, rfl⟩ := hw_fin
    have hwu : w.comap (inc eXL) = u := Place.fin.inj hw_pl
    have hwv : w ∈ Artin.above eML v := by
      rw [Artin.mem_above]
      change w.comap ((inc eXL).comp (inc eMX)) = v
      rw [FinPlace.comap_comp, hwu]
      exact (Artin.mem_above eMX v).mp hu
    have hw_e1 : w.relE (inc eML) = 1 :=
      above_relE_eq_one_of_relF_sum eML v hdegL hwv
    have he_mul : w.e = v.e * w.relE (inc eML) :=
      FinPlace.e_eq ((Artin.mem_above eML v).mp hwv)
    have he_u : u.e = v.e * u.relE (inc eMX) :=
      FinPlace.e_eq ((Artin.mem_above eMX v).mp hu)
    have he_w : w.e = u.e * w.relE (inc eXL) := FinPlace.e_eq hwu
    rw [hw_e1, mul_one] at he_mul
    rw [he_u, mul_assoc] at he_w
    have hprod_one : u.relE (inc eMX) * w.relE (inc eXL) = 1 :=
      Nat.mul_left_cancel v.e_pos (by linarith)
    exact Nat.eq_one_of_mul_eq_one_right hprod_one
  refine ⟨hrelE, ?_⟩
  rw [← above_relDeg_sum eMX v]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [FinPlace.relDeg_fin, hrelE u hu, one_mul]

/-- Canonical injective embedding `Gal(L/X) ↪ Gal(L/M)` for any tower `M ≤ X ≤ L`. -/
def galSubgroupHom {M X L : IntermediateField ℚ ℂ}
    (eMX : M ≤ X) (eXL : X ≤ L) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    Gal(L/X) →* Gal(L/M) :=
  letI := incAlg eMX; letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
  have : IsScalarTower M X L := tower_inc eMX eXL
  { toFun := fun σ => σ.restrictScalars M
    map_one' := by ext x; rfl
    map_mul' := fun _ _ => by ext x; rfl }

theorem galSubgroupHom_injective {M X L : IntermediateField ℚ ℂ}
    (eMX : M ≤ X) (eXL : X ≤ L) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    Function.Injective (galSubgroupHom eMX eXL) := by
  let := incAlg eXL; let := incAlg (eMX.trans eXL)
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  exact AlgEquiv.congr_fun h x

@[simp] theorem galSubgroupHom_toRingHom {M X L : IntermediateField ℚ ℂ}
    (eMX : M ≤ X) (eXL : X ≤ L) (σ : letI := incAlg eXL; Gal(L/X)) :
    letI := incAlg (eMX.trans eXL)
    (galSubgroupHom eMX eXL σ).toRingHom =
      (letI := incAlg eXL; σ.toRingHom) := rfl

@[simp] theorem galSubgroupHom_smul_finPlace {M X L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L) (σ : letI := incAlg eXL; Gal(L/X)) (w : FinPlace L) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    (galSubgroupHom eMX eXL σ) • w = σ • w := rfl

@[simp] theorem galSubgroupHom_smul_place {M X L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L) (σ : letI := incAlg eXL; Gal(L/X)) (w : Place L) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    (galSubgroupHom eMX eXL σ) • w = σ • w := rfl

theorem comap_smul_of_mem_range_galSubgroupHom {M X L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L)
    {g : letI := incAlg (eMX.trans eXL); Gal(L/M)}
    (hg : letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
      g ∈ (galSubgroupHom eMX eXL).range)
    (w : FinPlace L) :
    letI := incAlg (eMX.trans eXL)
    (g • w).comap (inc eXL) = w.comap (inc eXL) := by
  rcases hg with ⟨σ, rfl⟩
  have h1 : (letI := incAlg eXL; (σ • w).comap (inc eXL)) = w.comap (inc eXL) := by
    let := incAlg eXL
    change (σ • w).comap (algebraMap X L) = w.comap (algebraMap X L)
    rw [FinPlace.comap_smul]
  exact h1

theorem mem_range_galSubgroupHom_iff {M X L : IntermediateField ℚ ℂ}
    (eMX : M ≤ X) (eXL : X ≤ L)
    (g : letI := incAlg (eMX.trans eXL); Gal(L/M)) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    g ∈ (galSubgroupHom eMX eXL).range ↔ ∀ x : X, g (inc eXL x) = inc eXL x := by
  let := incAlg eXL; let := incAlg (eMX.trans eXL)
  constructor
  · rintro ⟨σ, rfl⟩ x
    exact σ.commutes x
  · intro hfix
    refine ⟨{ g.toRingEquiv with commutes' := hfix }, ?_⟩
    ext y; rfl

theorem tower_isGalois_top {M X L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L)
    [hgal : letI := incAlg (eMX.trans eXL); IsGalois M L] :
    letI := incAlg eXL
    IsGalois X L := by
  let := incAlg eMX; let := incAlg eXL; let := incAlg (eMX.trans eXL)
  have : IsScalarTower M X L := tower_inc eMX eXL
  exact IsGalois.tower_top_of_isGalois M X L

theorem card_range_galSubgroupHom {M X L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L)
    [letI := incAlg (eMX.trans eXL); IsGalois M L] :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    Nat.card (galSubgroupHom eMX eXL).range = Module.finrank X L := by
  let := incAlg eXL; let := incAlg (eMX.trans eXL)
  have : IsGalois X L := tower_isGalois_top eMX eXL
  have heq : Nat.card (galSubgroupHom eMX eXL).range = Nat.card Gal(L/X) :=
    (Nat.card_congr (Equiv.ofBijective (galSubgroupHom eMX eXL).rangeRestrict
      ⟨fun _ _ hab => galSubgroupHom_injective eMX eXL (congrArg Subtype.val hab),
        (galSubgroupHom eMX eXL).rangeRestrict_surjective⟩)).symm
  rw [heq, IsGalois.card_aut_eq_finrank X L]

theorem normal_range_galSubgroupHom {M K L : IntermediateField ℚ ℂ}
    [NumberField M] [NumberField K] [NumberField L]
    (eMK : M ≤ K) (eKL : K ≤ L)
    [letI := incAlg (eMK.trans eKL); IsGalois M L]
    [letI := incAlg eMK; IsGalois M K] :
    letI := incAlg eKL; letI := incAlg (eMK.trans eKL)
    (galSubgroupHom eMK eKL).range.Normal := by
  let := incAlg eMK; let := incAlg eKL; let := incAlg (eMK.trans eKL)
  have : IsScalarTower M K L := tower_inc eMK eKL
  let ρ : Gal(L/M) →* Gal(K/M) := AlgEquiv.restrictNormalHom K
  have hker : ρ.ker = (galSubgroupHom eMK eKL).range := by
    ext g
    rw [MonoidHom.mem_ker, mem_range_galSubgroupHom_iff]
    constructor
    · intro hg x
      have h1 : inc eKL (ρ g x) = g (inc eKL x) :=
        AlgEquiv.restrictNormal_commutes g K x
      rw [hg] at h1
      exact h1.symm
    · intro hg
      apply AlgEquiv.ext
      intro x
      apply (inc eKL).injective
      have h1 : inc eKL (ρ g x) = g (inc eKL x) :=
        AlgEquiv.restrictNormal_commutes g K x
      rw [h1, hg x]
      rfl
  rw [← hker]
  exact ρ.normal_ker

/-- Finite-group helper: any finite group `N` of prime cardinality `p` has a generator `σ₀ : N`
of order `p`, is commutative, and every element is `σ₀ ^ k` for a unique `k < p`. -/
lemma prime_card_cyclic_gen {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hcard : Nat.card G = p) :
    ∃ σ₀ : G, orderOf σ₀ = p ∧
      (∀ x : G, ∃ k : ℕ, k < p ∧ σ₀ ^ k = x) ∧
      (∀ a b : G, a * b = b * a) := by
  have : Fintype G := Fintype.ofFinite G
  have hnt : Nontrivial G := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard]
    exact hp.one_lt
  obtain ⟨σ₀, hσ₀_ne⟩ := exists_ne (1 : G)
  have hdvd : orderOf σ₀ ∣ p := by
    have hd := orderOf_dvd_natCard σ₀
    rwa [hcard] at hd
  have hord : orderOf σ₀ = p := by
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ₀_ne
    · exact hp_eq
  have hpow_surj : ∀ x : G, ∃ k : ℕ, k < p ∧ σ₀ ^ k = x := by
    let f : Fin p → G := fun k => σ₀ ^ (k : ℕ)
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff_pos : 0 < (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hlt
        have hdiff_lt : (j : ℕ) - (i : ℕ) < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
        have hpow1 : σ₀ ^ ((j : ℕ) - (i : ℕ)) = 1 := by
          have heq : σ₀ ^ (i : ℕ) * σ₀ ^ ((j : ℕ) - (i : ℕ)) = σ₀ ^ (i : ℕ) * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
            exact hij.symm
          exact mul_left_cancel heq
        have hdvd_diff : p ∣ ((j : ℕ) - (i : ℕ)) := by
          have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow1
          rwa [hord] at hd
        exact Nat.not_lt.mpr (Nat.le_of_dvd hdiff_pos hdvd_diff) hdiff_lt
      · have hdiff_pos : 0 < (i : ℕ) - (j : ℕ) := Nat.sub_pos_of_lt hgt
        have hdiff_lt : (i : ℕ) - (j : ℕ) < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
        have hpow1 : σ₀ ^ ((i : ℕ) - (j : ℕ)) = 1 := by
          have heq : σ₀ ^ (j : ℕ) * σ₀ ^ ((i : ℕ) - (j : ℕ)) = σ₀ ^ (j : ℕ) * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
            exact hij
          exact mul_left_cancel heq
        have hdvd_diff : p ∣ ((i : ℕ) - (j : ℕ)) := by
          have hd := orderOf_dvd_iff_pow_eq_one.mpr hpow1
          rwa [hord] at hd
        exact Nat.not_lt.mpr (Nat.le_of_dvd hdiff_pos hdvd_diff) hdiff_lt
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
    intro x
    obtain ⟨k, rfl⟩ := hbij.2 x
    exact ⟨k.1, k.2, rfl⟩
  refine ⟨σ₀, hord, hpow_surj, ?_⟩
  intro a b
  obtain ⟨ka, _, rfl⟩ := hpow_surj a
  obtain ⟨kb, _, rfl⟩ := hpow_surj b
  rw [← pow_add, ← pow_add, add_comm]

/-- Metacyclic Galois closure `L / M` of a degree-`p` (`p` odd prime) non-normal extension `E / M`
with normal degree-`d` complement `K / M` (`p ∤ d`, `[L : K] = p`, `[E : M] = p`, `[K : M] = d`)
and trivial normal core of `H = Gal(L/E)` in `G = Gal(L/M)`. -/
structure MetacyclicTower (p d : ℕ) (M K E L : IntermediateField ℚ ℂ)
    [NumberField M] [NumberField K] [NumberField E] [NumberField L] : Prop where
  eMK : M ≤ K
  eKL : K ≤ L
  eME : M ≤ E
  eEL : E ≤ L
  eML : M ≤ L
  hp_prime : Nat.Prime p
  hp_odd : p % 2 = 1
  hd_pos : 0 < d
  hp_ndvd : ¬ (p ∣ d)
  galML : letI := incAlg eML; IsGalois M L
  galMK : letI := incAlg eMK; IsGalois M K
  finrank_ME : letI := incAlg eME; Module.finrank M E = p
  finrank_KL : letI := incAlg eKL; Module.finrank K L = p
  finrank_MK : letI := incAlg eMK; Module.finrank M K = d
  coreFree :
    letI := incAlg eML; letI := incAlg eEL
    ∀ N0 : Subgroup Gal(L/M), N0.Normal → N0 ≤ (galSubgroupHom eME eEL).range → N0 = ⊥

namespace MetacyclicTower

variable {p d : ℕ} {M K E L : IntermediateField ℚ ℂ}
  [NumberField M] [NumberField K] [NumberField E] [NumberField L]

theorem finrank_ML (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Module.finrank M L = p * d := by
  let := incAlg T.eMK; let := incAlg T.eKL; let := incAlg T.eML
  have : IsScalarTower M K L := tower_inc T.eMK T.eKL
  have hmul := Module.finrank_mul_finrank M K L
  rw [← hmul, T.finrank_MK, T.finrank_KL, mul_comm]

theorem finrank_EL (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eEL
    Module.finrank E L = d := by
  let := incAlg T.eME; let := incAlg T.eEL; let := incAlg T.eML
  have : IsScalarTower M E L := tower_inc T.eME T.eEL
  have hmul := Module.finrank_mul_finrank M E L
  rw [T.finrank_ME, T.finrank_ML] at hmul
  exact Nat.mul_left_cancel T.hp_prime.pos hmul

/-- The normal prime-order subgroup `N = Gal(L/K) ≤ Gal(L/M)`. -/
def NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Subgroup Gal(L/M) :=
  letI := incAlg T.eKL; letI := incAlg T.eML
  (galSubgroupHom T.eMK T.eKL).range

/-- The degree-`d` point-stabilizer subgroup `H = Gal(L/E) ≤ Gal(L/M)`. -/
def HSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Subgroup Gal(L/M) :=
  letI := incAlg T.eEL; letI := incAlg T.eML
  (galSubgroupHom T.eME T.eEL).range

theorem normal_NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    T.NSub.Normal := by
  let := incAlg T.eML; let := incAlg T.eMK
  have := T.galML; have := T.galMK
  exact normal_range_galSubgroupHom T.eMK T.eKL

theorem card_NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Nat.card T.NSub = p := by
  let := incAlg T.eML; let := incAlg T.eKL
  have := T.galML
  exact (card_range_galSubgroupHom T.eMK T.eKL).trans T.finrank_KL

theorem card_HSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Nat.card T.HSub = d := by
  let := incAlg T.eML; let := incAlg T.eEL
  have := T.galML
  exact (card_range_galSubgroupHom T.eME T.eEL).trans T.finrank_EL

theorem disjoint_NSub_HSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    T.NSub ⊓ T.HSub = ⊥ := by
  let := incAlg T.eML
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra hne
  let n : T.NSub := ⟨g, hg.1⟩
  let h : T.HSub := ⟨g, hg.2⟩
  have hn_ne : n ≠ 1 := fun h0 => hne (congrArg Subtype.val h0)
  have hdvd_p : orderOf n ∣ p := by
    have hd := orderOf_dvd_natCard n
    rwa [T.card_NSub] at hd
  have hord_n : orderOf n = p := by
    rcases T.hp_prime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hn_ne
    · exact hp_eq
  have hord_eq : orderOf n = orderOf h := by
    have h1 : orderOf (n : Gal(L/M)) = orderOf n := Subgroup.orderOf_coe n
    have h2 : orderOf (h : Gal(L/M)) = orderOf h := Subgroup.orderOf_coe h
    exact h1.symm.trans h2
  have hdvd_d : p ∣ d := by
    have hd := orderOf_dvd_natCard h
    rwa [← hord_eq, hord_n, T.card_HSub] at hd
  exact T.hp_ndvd hdvd_d

/-- Every element of `Gal(L/M)` factors uniquely as `n * h` with `n ∈ NSub` and `h ∈ HSub`. -/
theorem mul_NSub_HSub_bijective (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Function.Bijective (fun nh : T.NSub × T.HSub => (nh.1 : Gal(L/M)) * (nh.2 : Gal(L/M))) := by
  let := incAlg T.eML
  have := T.galML
  let f : T.NSub × T.HSub → Gal(L/M) := fun nh => (nh.1 : Gal(L/M)) * (nh.2 : Gal(L/M))
  have hinj : Function.Injective f := by
    rintro ⟨n1, h1⟩ ⟨n2, h2⟩ heq
    dsimp [f] at heq
    have hmem_N : (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M)) ∈ T.NSub :=
      T.NSub.mul_mem (T.NSub.inv_mem n2.2) n1.2
    have heq' : (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M)) = (h2 : Gal(L/M)) * (h1 : Gal(L/M))⁻¹ := by
      calc (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M))
          = (n2 : Gal(L/M))⁻¹ * ((n1 : Gal(L/M)) * (h1 : Gal(L/M))) * (h1 : Gal(L/M))⁻¹ := by
              group
        _ = (n2 : Gal(L/M))⁻¹ * ((n2 : Gal(L/M)) * (h2 : Gal(L/M))) * (h1 : Gal(L/M))⁻¹ := by
              rw [heq]
        _ = (h2 : Gal(L/M)) * (h1 : Gal(L/M))⁻¹ := by group
    have hmem_H : (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M)) ∈ T.HSub := by
      rw [heq']; exact T.HSub.mul_mem h2.2 (T.HSub.inv_mem h1.2)
    have h1_eq : (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M)) = 1 := by
      have hmem_inf : (n2 : Gal(L/M))⁻¹ * (n1 : Gal(L/M)) ∈ T.NSub ⊓ T.HSub := ⟨hmem_N, hmem_H⟩
      rwa [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hmem_inf
    have hn_eq : n1 = n2 := Subtype.ext (inv_mul_eq_one.mp h1_eq).symm
    have hh_eq : h1 = h2 := by
      have : (h2 : Gal(L/M)) * (h1 : Gal(L/M))⁻¹ = 1 := heq'.symm.trans h1_eq
      exact Subtype.ext (mul_inv_eq_one.mp this).symm
    exact Prod.ext hn_eq hh_eq
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, T.card_NSub, T.card_HSub, IsGalois.card_aut_eq_finrank M L,
    T.finrank_ML]

/-- Every element of `Gal(L/M)` also factors uniquely as `h * n` with `h ∈ HSub` and `n ∈ NSub`. -/
theorem mul_HSub_NSub_bijective (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    Function.Bijective (fun hn : T.HSub × T.NSub => (hn.1 : Gal(L/M)) * (hn.2 : Gal(L/M))) := by
  let := incAlg T.eML
  have := T.galML
  let f : T.HSub × T.NSub → Gal(L/M) := fun hn => (hn.1 : Gal(L/M)) * (hn.2 : Gal(L/M))
  have hinj : Function.Injective f := by
    rintro ⟨h1, n1⟩ ⟨h2, n2⟩ heq
    dsimp [f] at heq
    have heq' : (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M)) = (n2 : Gal(L/M)) * (n1 : Gal(L/M))⁻¹ := by
      calc (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M))
          = (h2 : Gal(L/M))⁻¹ * ((h1 : Gal(L/M)) * (n1 : Gal(L/M))) * (n1 : Gal(L/M))⁻¹ := by
              group
        _ = (h2 : Gal(L/M))⁻¹ * ((h2 : Gal(L/M)) * (n2 : Gal(L/M))) * (n1 : Gal(L/M))⁻¹ := by
              rw [heq]
        _ = (n2 : Gal(L/M)) * (n1 : Gal(L/M))⁻¹ := by group
    have hmem_H : (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M)) ∈ T.HSub :=
      T.HSub.mul_mem (T.HSub.inv_mem h2.2) h1.2
    have hmem_N : (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M)) ∈ T.NSub := by
      rw [heq']; exact T.NSub.mul_mem n2.2 (T.NSub.inv_mem n1.2)
    have h1_eq : (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M)) = 1 := by
      have hmem_inf : (h2 : Gal(L/M))⁻¹ * (h1 : Gal(L/M)) ∈ T.NSub ⊓ T.HSub := ⟨hmem_N, hmem_H⟩
      rwa [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hmem_inf
    have hh_eq : h1 = h2 := Subtype.ext (inv_mul_eq_one.mp h1_eq).symm
    have hn_eq : n1 = n2 := by
      have : (n2 : Gal(L/M)) * (n1 : Gal(L/M))⁻¹ = 1 := heq'.symm.trans h1_eq
      exact Subtype.ext (mul_inv_eq_one.mp this).symm
    exact Prod.ext hh_eq hn_eq
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, T.card_HSub, T.card_NSub, IsGalois.card_aut_eq_finrank M L,
    T.finrank_ML, mul_comm]

/-- **Faithful conjugation of `HSub` on `NSub`**: any `h ∈ HSub` commuting with all elements of
`NSub` is `1`. -/
theorem faithful_conj_HSub_on_NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    ∀ h : Gal(L/M), h ∈ T.HSub → (∀ n : Gal(L/M), n ∈ T.NSub → h * n * h⁻¹ = n) → h = 1 := by
  let := incAlg T.eML
  have := T.galML
  have hnormN := T.normal_NSub
  obtain ⟨_, _, _, hcommN⟩ := prime_card_cyclic_gen T.hp_prime T.card_NSub
  let H0 : Subgroup Gal(L/M) :=
    { carrier := { h ∈ T.HSub | ∀ n ∈ T.NSub, h * n * h⁻¹ = n }
      mul_mem' := by
        rintro h1 h2 ⟨hh1, hc1⟩ ⟨hh2, hc2⟩
        refine ⟨T.HSub.mul_mem hh1 hh2, fun n hn => ?_⟩
        calc (h1 * h2) * n * (h1 * h2)⁻¹
            = h1 * (h2 * n * h2⁻¹) * h1⁻¹ := by group
          _ = h1 * n * h1⁻¹ := by rw [hc2 n hn]
          _ = n := hc1 n hn
      one_mem' := ⟨T.HSub.one_mem, fun n _ => by group⟩
      inv_mem' := by
        rintro h ⟨hh, hc⟩
        refine ⟨T.HSub.inv_mem hh, fun n hn => ?_⟩
        calc h⁻¹ * n * (h⁻¹)⁻¹
            = h⁻¹ * (h * n * h⁻¹) * h := by rw [hc n hn]; simp
          _ = n := by group }
  have hH0_le : H0 ≤ T.HSub := fun _ hh => hh.1
  have hH0_norm : H0.Normal := by
    constructor
    intro h hh g
    obtain ⟨⟨n_g, h_g⟩, rfl⟩ := T.mul_NSub_HSub_bijective.2 g
    dsimp only at *
    let x : Gal(L/M) := (h_g : Gal(L/M)) * h * (h_g : Gal(L/M))⁻¹
    have h_conjH : x ∈ H0 := by
      refine ⟨T.HSub.mul_mem (T.HSub.mul_mem h_g.2 hh.1) (T.HSub.inv_mem h_g.2), fun n hn => ?_⟩
      have hn' : (h_g : Gal(L/M))⁻¹ * n * (h_g : Gal(L/M)) ∈ T.NSub := by
        simpa [inv_inv] using hnormN.conj_mem n hn (h_g : Gal(L/M))⁻¹
      have hfix := hh.2 _ hn'
      calc x * n * x⁻¹
          = (h_g : Gal(L/M)) * (h * ((h_g : Gal(L/M))⁻¹ * n * (h_g : Gal(L/M))) * h⁻¹) *
              (h_g : Gal(L/M))⁻¹ := by dsimp [x]; group
        _ = (h_g : Gal(L/M)) * ((h_g : Gal(L/M))⁻¹ * n * (h_g : Gal(L/M))) *
              (h_g : Gal(L/M))⁻¹ := by rw [hfix]
        _ = n := by group
    have h_comm_ng :
        ((n_g : Gal(L/M)) * (h_g : Gal(L/M))) * h * ((n_g : Gal(L/M)) * (h_g : Gal(L/M)))⁻¹ = x := by
      have hfix_ng : x * (n_g : Gal(L/M)) * x⁻¹ = (n_g : Gal(L/M)) :=
        h_conjH.2 (n_g : Gal(L/M)) n_g.2
      calc ((n_g : Gal(L/M)) * (h_g : Gal(L/M))) * h * ((n_g : Gal(L/M)) * (h_g : Gal(L/M)))⁻¹
          = (n_g : Gal(L/M)) * x * (n_g : Gal(L/M))⁻¹ := by dsimp [x]; group
        _ = (x * (n_g : Gal(L/M)) * x⁻¹) * x * (n_g : Gal(L/M))⁻¹ := by rw [hfix_ng]
        _ = x := by group
    rwa [h_comm_ng]
  have hH0_bot : H0 = ⊥ := T.coreFree H0 hH0_norm hH0_le
  intro h hh hcent
  have hmem : h ∈ H0 := ⟨hh, hcent⟩
  rwa [hH0_bot, Subgroup.mem_bot] at hmem

/-- Existence of a finite place of `L` above any finite place of `X` (`eXL : X ≤ L`). -/
private theorem exists_finPlace_above_sub {X L : IntermediateField ℚ ℂ}
    [NumberField X] [NumberField L] (eXL : X ≤ L) (u : FinPlace X) :
    ∃ w : FinPlace L, w ∈ Artin.above eXL u := by
  obtain ⟨w_pl, hw_pl⟩ := Place.comap_surjective (inc eXL) (Place.fin u)
  cases w_pl with
  | fin w => exact ⟨w, (Artin.mem_above eXL u).mpr (Place.fin.inj hw_pl)⟩
  | inf w =>
    exfalso
    have : (Place.inf w).comap (inc eXL) = Place.inf (w.comap (inc eXL)) := rfl
    rw [hw_pl] at this
    nomatch this

/-- For any tower `M ≤ X ≤ L` with `L / M` Galois and `w : FinPlace L` unramified over `M`, the
intersection `(galSubgroupHom eMX eXL).range ⊓ stabilizer Gal(L/M) (Place.fin w)` has cardinality
`w.relF (inc eXL)`. -/
private theorem card_range_inf_stabilizer_eq_relF
    {M X L : IntermediateField ℚ ℂ} [NumberField M] [NumberField X] [NumberField L]
    (eMX : M ≤ X) (eXL : X ≤ L) [letI := incAlg (eMX.trans eXL); IsGalois M L]
    (v : FinPlace M)
    (hdegL : letI := incAlg (eMX.trans eXL)
      ∑ w' ∈ Artin.above (eMX.trans eXL) v, w'.relF (inc (eMX.trans eXL)) = Module.finrank M L)
    {w : FinPlace L} (hw : w ∈ Artin.above (eMX.trans eXL) v) :
    letI := incAlg eXL; letI := incAlg (eMX.trans eXL)
    Nat.card ↥((galSubgroupHom eMX eXL).range ⊓
      MulAction.stabilizer Gal(L/M) (Place.fin w)) = w.relF (inc eXL) := by
  let eML := eMX.trans eXL
  let := incAlg eMX; let := incAlg eXL; let := incAlg eML
  have : IsGalois X L := tower_isGalois_top eMX eXL
  let u := w.comap (inc eXL)
  have hu : u ∈ Artin.above eMX v := by
    rw [Artin.mem_above]
    have hwv := (Artin.mem_above eML v).mp hw
    rwa [← inc_comp_inc eMX eXL, FinPlace.comap_comp] at hwv
  have hu_e1 : u.relE (inc eMX) = 1 :=
    (above_relF_sum_of_tower_unramified eMX eXL v hdegL).1 u hu
  have hw_e1 : w.relE (inc eML) = 1 :=
    above_relE_eq_one_of_relF_sum eML v hdegL hw
  have hw_eXL1 : w.relE (inc eXL) = 1 := by
    have h1 : w.e = v.e * w.relE (inc eML) := FinPlace.e_eq ((Artin.mem_above eML v).mp hw)
    have h2 : u.e = v.e * u.relE (inc eMX) := FinPlace.e_eq ((Artin.mem_above eMX v).mp hu)
    have h3 : w.e = u.e * w.relE (inc eXL) := FinPlace.e_eq (rfl : w.comap (inc eXL) = u)
    rw [hw_e1] at h1
    rw [hu_e1, mul_one] at h2
    rw [h2] at h3
    exact Nat.mul_left_cancel v.e_pos (h3.symm.trans h1)
  let SX := MulAction.stabilizer Gal(L/X) (Place.fin w)
  let SM := (galSubgroupHom eMX eXL).range ⊓ MulAction.stabilizer Gal(L/M) (Place.fin w)
  let φ : SX → SM := fun σ =>
    ⟨galSubgroupHom eMX eXL σ.1, ⟨⟨σ.1, rfl⟩,
      MulAction.mem_stabilizer_iff.mpr (by
        rw [galSubgroupHom_smul_place]
        exact MulAction.mem_stabilizer_iff.mp σ.2)⟩⟩
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro σ₁ σ₂ hEq
      exact Subtype.ext (galSubgroupHom_injective eMX eXL (congrArg Subtype.val hEq))
    · rintro ⟨g, ⟨⟨σ, rfl⟩, hstab⟩⟩
      refine ⟨⟨σ, MulAction.mem_stabilizer_iff.mpr ?_⟩, rfl⟩
      have hs := MulAction.mem_stabilizer_iff.mp hstab
      rwa [galSubgroupHom_smul_place] at hs
  rw [(Nat.card_congr (Equiv.ofBijective φ hφ_bij)).symm,
    Place.card_stabilizer X (Place.fin w)]
  change (Place.fin w).relDeg (inc eXL) = w.relF (inc eXL)
  rw [FinPlace.relDeg_fin, hw_eXL1, one_mul]

private theorem conj_mem_NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    ∀ {n g : Gal(L/M)}, n ∈ T.NSub → g * n * g⁻¹ ∈ T.NSub := by
  let := incAlg T.eML
  intro n g hn
  exact T.normal_NSub.conj_mem n hn g

private theorem conj_inv_mem_NSub (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    ∀ {n g : Gal(L/M)}, n ∈ T.NSub → g⁻¹ * n * g ∈ T.NSub := by
  let := incAlg T.eML
  intro n g hn
  have h := T.normal_NSub.conj_mem n hn g⁻¹
  rwa [inv_inv] at h

/-- Any non-identity element of a group of prime cardinality `p` generates the entire group:
if `g` commutes with `n ≠ 1` (`n ∈ N`, `|N| = p`), then `g` commutes with all of `N`. -/
private theorem comm_all_NSub_of_comm_ne_one (T : MetacyclicTower p d M K E L) :
    letI := incAlg T.eML
    ∀ {g n : Gal(L/M)}, n ∈ T.NSub → n ≠ 1 → g * n * g⁻¹ = n →
      ∀ n' ∈ T.NSub, g * n' * g⁻¹ = n' := by
  let := incAlg T.eML
  intro g n hn hne hgn n' hn'
  let n_sub : T.NSub := ⟨n, hn⟩
  have hn_sub_ne : n_sub ≠ 1 := fun h0 => hne (congrArg Subtype.val h0)
  have hdvd : orderOf n_sub ∣ p := by
    have hd := orderOf_dvd_natCard n_sub
    rwa [T.card_NSub] at hd
  have hord : orderOf n_sub = p := by
    rcases T.hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hn_sub_ne
    · exact hp_eq
  have hcard_zp : Nat.card (Subgroup.zpowers n_sub) = Nat.card T.NSub := by
    rw [Nat.card_zpowers, hord, T.card_NSub]
  have htop : Subgroup.zpowers n_sub = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_zp
  have hmem : (⟨n', hn'⟩ : T.NSub) ∈ Subgroup.zpowers n_sub := by
    rw [htop]; exact Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hval : n ^ k = n' := by
    have := congrArg Subtype.val hk
    simpa using this
  rw [← hval]
  let φ : Gal(L/M) ≃* Gal(L/M) := MulAut.conj g
  change φ (n ^ k) = n ^ k
  rw [map_zpow]
  have hφn : φ n = n := hgn
  rw [hφn]

/-- **Fixed-point Frobenius alignment at inert places (`r₀ = v_K.relF (inc eMK) ≥ 2`)**:
for any unramified base place `v : FinPlace M` of `L / M` and any `v_K ∈ Artin.above T.eMK v` with
`r₀ := v_K.relF (inc T.eMK) ≥ 2`, `v_K` splits completely in `L / K` and there exists a place
`w_fix ∈ Artin.above T.eKL v_K` (so `w_fix ∈ Artin.above T.eML v`) whose stabilizer in `Gal(L/M)`
is `Subgroup.zpowers h_g` for an element `h_g ∈ T.HSub` of exact order `r₀`. -/
theorem exists_fixed_frob_place_of_relF_ge_two (T : MetacyclicTower p d M K E L)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₀ : 2 ≤ v_K.relF (inc T.eMK)) :
    letI := incAlg T.eML
    ∃ (w_fix : FinPlace L) (h_g : Gal(L/M)),
      w_fix ∈ Artin.above T.eKL v_K ∧
      w_fix ∈ Artin.above T.eML v ∧
      w_fix.relF (inc T.eKL) = 1 ∧
      w_fix.relF (inc T.eML) = v_K.relF (inc T.eMK) ∧
      h_g ∈ T.HSub ∧
      orderOf h_g = v_K.relF (inc T.eMK) ∧
      MulAction.stabilizer Gal(L/M) (Place.fin w_fix) = Subgroup.zpowers h_g := by
  let := incAlg T.eML
  have := T.galML
  let r₀ := v_K.relF (inc T.eMK)
  obtain ⟨w₀, hw₀_K⟩ := exists_finPlace_above_sub T.eKL v_K
  have hw₀_M : w₀ ∈ Artin.above T.eML v := by
    rw [Artin.mem_above]
    have h1 : w₀.comap (inc T.eKL) = v_K := (Artin.mem_above T.eKL v_K).mp hw₀_K
    have h2 : v_K.comap (inc T.eMK) = v := (Artin.mem_above T.eMK v).mp hv_K
    have hEq : T.eML = T.eMK.trans T.eKL := Subsingleton.elim _ _
    rw [hEq, ← inc_comp_inc T.eMK T.eKL, FinPlace.comap_comp, h1, h2]
  have hw₀_e1 : w₀.relE (inc T.eML) = 1 :=
    above_relE_eq_one_of_relF_sum T.eML v hdegL hw₀_M
  obtain ⟨g, hg_frob⟩ := FinPlace.exists_isArithFrobAt M w₀
  have hstab_w₀ : MulAction.stabilizer Gal(L/M) (Place.fin w₀) = Subgroup.zpowers g :=
    FinPlace.stabilizer_of_isArithFrobAt hw₀_e1 hg_frob
  have hord_g : orderOf g = w₀.relF (inc T.eML) := by
    have hc := Place.card_stabilizer M (Place.fin w₀)
    change Nat.card (MulAction.stabilizer Gal(L/M) (Place.fin w₀)) =
      (Place.fin w₀).relDeg (inc T.eML) at hc
    rw [hstab_w₀, Nat.card_zpowers, FinPlace.relDeg_fin, hw₀_e1, one_mul] at hc
    exact hc
  have hML_eq : T.eMK.trans T.eKL = T.eML := Subsingleton.elim _ _
  have hcard_NK :
      Nat.card ↥(T.NSub ⊓ Subgroup.zpowers g) = w₀.relF (inc T.eKL) := by
    have hc := card_range_inf_stabilizer_eq_relF T.eMK T.eKL v (hML_eq.symm ▸ hdegL)
      (hML_eq.symm ▸ hw₀_M)
    rwa [show (galSubgroupHom T.eMK T.eKL).range = T.NSub from rfl, hstab_w₀] at hc
  have hw₀_relF_KL : w₀.relF (inc T.eKL) = 1 := by
    let S_sub : Subgroup T.NSub := (T.NSub ⊓ Subgroup.zpowers g).subgroupOf T.NSub
    have hcard_S : Nat.card S_sub = w₀.relF (inc T.eKL) := by
      have hmap : S_sub.map T.NSub.subtype = T.NSub ⊓ Subgroup.zpowers g := by
        rw [Subgroup.subgroupOf_map_subtype]
        exact inf_of_le_left (inf_le_left : T.NSub ⊓ Subgroup.zpowers g ≤ T.NSub)
      rw [← hcard_NK, ← hmap]
      exact Nat.card_congr (S_sub.equivMapOfInjective T.NSub.subtype Subtype.val_injective).toEquiv
    have hdvd_p : w₀.relF (inc T.eKL) ∣ p := by
      have hd := Subgroup.card_subgroup_dvd_card S_sub
      rwa [hcard_S, T.card_NSub] at hd
    rcases T.hp_prime.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exact h1
    · exfalso
      have hS_top : S_sub = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (hcard_S.trans (hp_eq.trans T.card_NSub.symm))
      have hN_le_zp : T.NSub ≤ Subgroup.zpowers g := by
        intro n hn
        have hmem : (⟨n, hn⟩ : T.NSub) ∈ S_sub := by rw [hS_top]; exact Subgroup.mem_top _
        exact (Subgroup.mem_subgroupOf.mp hmem).2
      have hg_comm_N : ∀ n ∈ T.NSub, g * n = n * g := by
        intro n hn
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hN_le_zp hn)
        exact Commute.zpow_right (Commute.refl g) k
      obtain ⟨⟨n_g, h_g0⟩, hg_fac⟩ := T.mul_NSub_HSub_bijective.2 g
      dsimp only at hg_fac
      obtain ⟨_, _, _, hcommN⟩ := prime_card_cyclic_gen T.hp_prime T.card_NSub
      have hhg_cent : ∀ n ∈ T.NSub,
          (h_g0 : Gal(L/M)) * n * (h_g0 : Gal(L/M))⁻¹ = n := by
        intro n hn
        have hgn := hg_comm_N n hn
        rw [← hg_fac] at hgn
        have hnn : (n_g : Gal(L/M)) * n = n * (n_g : Gal(L/M)) := by
          have := congrArg Subtype.val (hcommN n_g ⟨n, hn⟩)
          simpa using this
        have h1 : (n_g : Gal(L/M)) * ((h_g0 : Gal(L/M)) * n) =
            (n_g : Gal(L/M)) * (n * (h_g0 : Gal(L/M))) := by
          calc (n_g : Gal(L/M)) * ((h_g0 : Gal(L/M)) * n)
              = ((n_g : Gal(L/M)) * (h_g0 : Gal(L/M))) * n := by group
            _ = n * ((n_g : Gal(L/M)) * (h_g0 : Gal(L/M))) := hgn
            _ = (n * (n_g : Gal(L/M))) * (h_g0 : Gal(L/M)) := by group
            _ = (n_g : Gal(L/M)) * (n * (h_g0 : Gal(L/M))) := by rw [← hnn]; group
        have h2 : (h_g0 : Gal(L/M)) * n = n * (h_g0 : Gal(L/M)) := mul_left_cancel h1
        calc (h_g0 : Gal(L/M)) * n * (h_g0 : Gal(L/M))⁻¹
            = n * (h_g0 : Gal(L/M)) * (h_g0 : Gal(L/M))⁻¹ := by rw [h2]
          _ = n := by group
      have hhg_one : (h_g0 : Gal(L/M)) = 1 :=
        T.faithful_conj_HSub_on_NSub _ h_g0.2 hhg_cent
      have hg_in_N : g ∈ T.NSub := by
        rw [← hg_fac, hhg_one, mul_one]; exact n_g.2
      have hord_le_p : orderOf g ≤ p := by
        let gN : T.NSub := ⟨g, hg_in_N⟩
        have hd := orderOf_dvd_natCard gN
        rw [← Subgroup.orderOf_coe gN, T.card_NSub] at hd
        exact Nat.le_of_dvd T.hp_prime.pos hd
      have hrelF_mul : w₀.relF (inc T.eML) = r₀ * w₀.relF (inc T.eKL) := by
        rw [← hML_eq, ← inc_comp_inc T.eMK T.eKL, FinPlace.relF_comp,
          (Artin.mem_above T.eKL v_K).mp hw₀_K]
      rw [hord_g, hrelF_mul, hp_eq] at hord_le_p
      have hp_pos : 0 < p := T.hp_prime.pos
      nlinarith
  have hw₀_relF_ML : w₀.relF (inc T.eML) = r₀ := by
    rw [← hML_eq, ← inc_comp_inc T.eMK T.eKL, FinPlace.relF_comp,
      (Artin.mem_above T.eKL v_K).mp hw₀_K, hw₀_relF_KL, mul_one]
  rw [hw₀_relF_ML] at hord_g
  obtain ⟨⟨n_g, h_g⟩, hg_fac⟩ := T.mul_NSub_HSub_bijective.2 g
  dsimp only at hg_fac
  have hhg_ne_one : (h_g : Gal(L/M)) ≠ 1 := by
    intro hh1
    have hg_in_inf : g ∈ T.NSub ⊓ Subgroup.zpowers g :=
      ⟨by rw [← hg_fac, hh1, mul_one]; exact n_g.2, Subgroup.mem_zpowers g⟩
    let g_inf : ↥(T.NSub ⊓ Subgroup.zpowers g) := ⟨g, hg_in_inf⟩
    have hd := orderOf_dvd_natCard g_inf
    rw [hcard_NK, hw₀_relF_KL, Nat.dvd_one] at hd
    have hg_eq1 : g_inf = 1 := orderOf_eq_one_iff.mp hd
    have hg1 : g = 1 := congrArg Subtype.val hg_eq1
    rw [hg1, orderOf_one] at hord_g
    omega
  obtain ⟨σ₀, hσ₀_ord, hσ₀_surj, _⟩ := prime_card_cyclic_gen T.hp_prime T.card_NSub
  have hσ₀_val_ord : orderOf (σ₀ : Gal(L/M)) = p :=
    (Subgroup.orderOf_coe σ₀).trans hσ₀_ord
  have hσ₀_ne : (σ₀ : Gal(L/M)) ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hσ₀_val_ord
    exact T.hp_prime.ne_one hσ₀_val_ord.symm
  obtain ⟨a, _, ha_eq⟩ := hσ₀_surj n_g
  have ha_val : (σ₀ : Gal(L/M)) ^ a = (n_g : Gal(L/M)) := by
    simpa using congrArg Subtype.val ha_eq
  have hconj_mem : (h_g : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h_g : Gal(L/M))⁻¹ ∈ T.NSub :=
    T.normal_NSub.conj_mem _ σ₀.2 (h_g : Gal(L/M))
  obtain ⟨c, hc_lt, hc_eq⟩ := hσ₀_surj ⟨_, hconj_mem⟩
  have hc_val : (σ₀ : Gal(L/M)) ^ c = (h_g : Gal(L/M)) * (σ₀ : Gal(L/M)) * (h_g : Gal(L/M))⁻¹ := by
    simpa using congrArg Subtype.val hc_eq
  have hc_ne_one : c ≠ 1 := by
    rintro rfl
    rw [pow_one] at hc_val
    have hall := T.comm_all_NSub_of_comm_ne_one σ₀.2 hσ₀_ne hc_val.symm
    exact hhg_ne_one (T.faithful_conj_HSub_on_NSub _ h_g.2 hall)
  have : Fact (Nat.Prime p) := ⟨T.hp_prime⟩
  have hc_sub_ne : ((c : ZMod p) - 1) ≠ 0 := by
    intro hsub
    have hc1 : (c : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [sub_eq_zero.mp hsub, Nat.cast_one]
    have hmod : c % p = 1 % p := by
      have hm := congrArg ZMod.val hc1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hm
    rw [Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt T.hp_prime.one_lt] at hmod
    exact hc_ne_one hmod
  let x_z : ZMod p := (a : ZMod p) * ((c : ZMod p) - 1)⁻¹
  let x : ℕ := x_z.val
  have hx_mod_eq : ((c * x : ℕ) : ZMod p) = ((x + a : ℕ) : ZMod p) := by
    have hxz : (x : ZMod p) = x_z := ZMod.natCast_zmod_val x_z
    push_cast
    rw [hxz]
    have hmul : ((c : ZMod p) - 1) * x_z = (a : ZMod p) := by
      dsimp [x_z]; rw [mul_left_comm, mul_inv_cancel₀ hc_sub_ne, mul_one]
    linear_combination hmul
  have hσ₀_pow_p : (σ₀ : Gal(L/M)) ^ p = 1 := by
    have hp_pow := pow_orderOf_eq_one (σ₀ : Gal(L/M))
    rwa [hσ₀_val_ord] at hp_pow
  have hpow_zmod_eq : ∀ m₁ m₂ : ℕ, (m₁ : ZMod p) = (m₂ : ZMod p) →
      (σ₀ : Gal(L/M)) ^ m₁ = (σ₀ : Gal(L/M)) ^ m₂ := by
    intro m₁ m₂ hm
    have hrem : m₁ % p = m₂ % p := by
      have h1 := congrArg ZMod.val hm
      rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
    have hmod_pow : ∀ m : ℕ, (σ₀ : Gal(L/M)) ^ m = (σ₀ : Gal(L/M)) ^ (m % p) := by
      intro m
      conv_lhs => rw [← Nat.div_add_mod m p]
      rw [pow_add, pow_mul, hσ₀_pow_p, one_pow, one_mul]
    rw [hmod_pow m₁, hmod_pow m₂, hrem]
  have hconj_pow_x :
      (h_g : Gal(L/M)) * ((σ₀ : Gal(L/M)) ^ x) * (h_g : Gal(L/M))⁻¹ =
        (σ₀ : Gal(L/M)) ^ (c * x) := by
    let φ : Gal(L/M) ≃* Gal(L/M) := MulAut.conj (h_g : Gal(L/M))
    change φ ((σ₀ : Gal(L/M)) ^ x) = (σ₀ : Gal(L/M)) ^ (c * x)
    rw [map_pow]
    have hφ : φ (σ₀ : Gal(L/M)) = (σ₀ : Gal(L/M)) ^ c := hc_val.symm
    rw [hφ, ← pow_mul]
  let n₀ : Gal(L/M) := (σ₀ : Gal(L/M)) ^ x
  have hn₀_mem : n₀ ∈ T.NSub := T.NSub.pow_mem σ₀.2 x
  have hn₀_conj_g : n₀ * g * n₀⁻¹ = (h_g : Gal(L/M)) := by
    have hcomm_eq : n₀ * g = (h_g : Gal(L/M)) * n₀ := by
      dsimp [n₀]
      rw [← hg_fac, ← mul_assoc, ← ha_val, ← pow_add,
        ← hpow_zmod_eq (c * x) (x + a) hx_mod_eq, ← hconj_pow_x]
      group
    calc n₀ * g * n₀⁻¹ = ((h_g : Gal(L/M)) * n₀) * n₀⁻¹ := by rw [hcomm_eq]
      _ = (h_g : Gal(L/M)) := by group
  let w_fix : FinPlace L := n₀ • w₀
  obtain ⟨τ₀, hτ₀⟩ := hn₀_mem
  have hw_fix_K : w_fix ∈ Artin.above T.eKL v_K := by
    rw [Artin.mem_above]
    dsimp [w_fix]
    rw [← hτ₀, galSubgroupHom_smul_finPlace]
    let := incAlg T.eKL
    change (τ₀ • w₀).comap (algebraMap K L) = v_K
    rw [FinPlace.comap_smul]
    exact (Artin.mem_above T.eKL v_K).mp hw₀_K
  have hw_fix_M : w_fix ∈ Artin.above T.eML v :=
    (mem_above_smul T.eML v n₀ w₀).mpr hw₀_M
  have hw_fix_relF_ML : w_fix.relF (inc T.eML) = r₀ := by
    dsimp [w_fix]
    exact (FinPlace.relF_smul n₀ w₀).trans hw₀_relF_ML
  have hw_fix_relF_KL : w_fix.relF (inc T.eKL) = 1 := by
    dsimp [w_fix]
    rw [← hτ₀, galSubgroupHom_smul_finPlace]
    let := incAlg T.eKL
    exact (FinPlace.relF_smul τ₀ w₀).trans hw₀_relF_KL
  have hord_hg : orderOf (h_g : Gal(L/M)) = r₀ := by
    rw [← hn₀_conj_g]
    let φ : Gal(L/M) ≃* Gal(L/M) := MulAut.conj n₀
    exact (MulEquiv.orderOf_eq φ g).trans hord_g
  have hstab_w_fix :
      MulAction.stabilizer Gal(L/M) (Place.fin w_fix) = Subgroup.zpowers (h_g : Gal(L/M)) := by
    rw [← hn₀_conj_g]
    ext s
    rw [MulAction.mem_stabilizer_iff]
    have hsmul_fin : Place.fin w_fix = n₀ • Place.fin w₀ := rfl
    rw [hsmul_fin, ← mul_smul]
    have hiff : (s * n₀) • Place.fin w₀ = n₀ • Place.fin w₀ ↔
        (n₀⁻¹ * s * n₀) • Place.fin w₀ = Place.fin w₀ := by
      constructor
      · intro hs
        have h1 := congrArg (fun z : Place L => n₀⁻¹ • z) hs
        rw [← mul_smul, ← mul_smul, inv_mul_cancel, one_smul, ← mul_assoc] at h1
        exact h1
      · intro hs
        have h1 := congrArg (fun z : Place L => n₀ • z) hs
        rw [← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h1
        exact h1
    rw [hiff, ← MulAction.mem_stabilizer_iff, hstab_w₀, Subgroup.mem_zpowers_iff,
      Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      let φ : Gal(L/M) ≃* Gal(L/M) := MulAut.conj n₀
      have h1 : φ (g ^ k) = φ (n₀⁻¹ * s * n₀) := congrArg φ hk
      rw [map_zpow] at h1
      have hφg : φ g = n₀ * g * n₀⁻¹ := rfl
      have hφs : φ (n₀⁻¹ * s * n₀) = s := by change n₀ * (n₀⁻¹ * s * n₀) * n₀⁻¹ = s; group
      rwa [hφg, hφs] at h1
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      let φ : Gal(L/M) ≃* Gal(L/M) := MulAut.conj n₀
      have h1 : φ (g ^ k) = (n₀ * g * n₀⁻¹) ^ k := map_zpow φ g k
      change n₀ * g ^ k * n₀⁻¹ = (n₀ * g * n₀⁻¹) ^ k at h1
      calc g ^ k = n₀⁻¹ * (n₀ * g ^ k * n₀⁻¹) * n₀ := by group
        _ = n₀⁻¹ * (n₀ * g * n₀⁻¹) ^ k * n₀ := by rw [h1]
  exact ⟨w_fix, (h_g : Gal(L/M)), hw_fix_K, hw_fix_M, hw_fix_relF_KL, hw_fix_relF_ML,
    h_g.2, hord_hg, hstab_w_fix⟩

set_option maxHeartbeats 400000 in
/-- **Unified conjugation-orbit decomposition of `Artin.above T.eME v` around a fixed-Frobenius
place `w_fix` (`r₀ ≥ 1`)**:
Suppose `w_fix ∈ Artin.above T.eML v` has `w_fix.relF (inc T.eML) = r₀ ≥ 1` and
`stabilizer Gal(L/M) (Place.fin w_fix) = Subgroup.zpowers h_g` for `h_g ∈ T.HSub` with
`orderOf h_g = r₀`. Let `Φ τ := (τ • w_fix).comap (inc T.eEL)` for `τ : Gal(L/K)`, and
`u₀ := Φ 1`. Then:
1. `Φ` maps `Gal(L/K)` surjectively onto `Artin.above T.eME v`,
2. `u₀ ∈ Artin.above T.eME v` has `u₀.relF (inc T.eME) = 1` and `{τ | Φ τ = u₀} = {1}`,
3. Every `u ∈ (Artin.above T.eME v).erase u₀` has `u.relF (inc T.eME) = r₀`, fiber cardinality
   `#{τ : Gal(L/K) | Φ τ = u} = r₀`, and every `τ` with `Φ τ = u` satisfies `τ ≠ 1`,
   `(τ • w_fix).relF (inc T.eEL) = 1`, and (when `χ` is unramified above `v`)
   `χ.euler u = (χ.baseChange (inc T.eEL)).euler (τ • w_fix)`. -/
theorem fixed_frob_orbit_decomposition (T : MetacyclicTower p d M K E L)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (w_fix : FinPlace L) (hw_fix_M : w_fix ∈ Artin.above T.eML v)
    (r₀ : ℕ) (hr₀_pos : 0 < r₀)
    (hw_relF_ML : w_fix.relF (inc T.eML) = r₀)
    (h_g : letI := incAlg T.eML; Gal(L/M))
    (hh_g : h_g ∈ T.HSub)
    (hord_hg : letI := incAlg T.eML; orderOf h_g = r₀)
    (hstab : letI := incAlg T.eML
      MulAction.stabilizer Gal(L/M) (Place.fin w_fix) = Subgroup.zpowers h_g) :
    letI := incAlg T.eKL; letI := incAlg T.eEL; letI := incAlg T.eME; letI := incAlg T.eML
    let Φ : Gal(L/K) → FinPlace E := fun τ => (τ • w_fix).comap (inc T.eEL)
    let u₀ : FinPlace E := Φ 1
    u₀ ∈ Artin.above T.eME v ∧
    u₀.relF (inc T.eME) = 1 ∧
    w_fix.relF (inc T.eEL) = r₀ ∧
    (∀ τ : Gal(L/K), Φ τ ∈ Artin.above T.eME v) ∧
    (∀ u ∈ Artin.above T.eME v, ∃ τ : Gal(L/K), Φ τ = u) ∧
    (∀ τ : Gal(L/K), Φ τ = u₀ ↔ τ = 1) ∧
    (∀ u ∈ (Artin.above T.eME v).erase u₀,
      u.relF (inc T.eME) = r₀ ∧
      (Finset.univ.filter (fun τ : Gal(L/K) => Φ τ = u)).card = r₀ ∧
      ∀ τ : Gal(L/K), Φ τ = u → τ ≠ 1 ∧ (τ • w_fix).relF (inc T.eEL) = 1) ∧
    1 + ((Artin.above T.eME v).erase u₀).card * r₀ = p := by
  let := incAlg T.eML
  have := T.galML
  have hEL_eq : T.eME.trans T.eEL = T.eML := Subsingleton.elim _ _
  let Φ : (letI := incAlg T.eKL; Gal(L/K)) → FinPlace E :=
    letI := incAlg T.eKL
    fun τ => (τ • w_fix).comap (inc T.eEL)
  let u₀ : FinPlace E := Φ 1
  have hΦ_mem : ∀ τ : (letI := incAlg T.eKL; Gal(L/K)), Φ τ ∈ Artin.above T.eME v := by
    let := incAlg T.eKL
    intro τ
    rw [Artin.mem_above]
    dsimp [Φ]
    rw [← FinPlace.comap_comp]
    change ((τ • w_fix).comap (inc (T.eME.trans T.eEL))) = v
    rw [hEL_eq, ← galSubgroupHom_smul_finPlace T.eMK T.eKL τ]
    exact (Artin.mem_above T.eML v).mp
      ((mem_above_smul T.eML v (galSubgroupHom T.eMK T.eKL τ) w_fix).mpr hw_fix_M)
  have hu₀_mem : u₀ ∈ Artin.above T.eME v := hΦ_mem 1
  have hΦ_surj : ∀ u ∈ Artin.above T.eME v,
      ∃ τ : (letI := incAlg T.eKL; Gal(L/K)), Φ τ = u := by
    let := incAlg T.eKL
    intro u hu
    obtain ⟨w, hw_u⟩ := exists_finPlace_above_sub T.eEL u
    have hw_M : w ∈ Artin.above T.eML v := by
      rw [Artin.mem_above, ← hEL_eq, ← inc_comp_inc T.eME T.eEL, FinPlace.comap_comp,
        (Artin.mem_above T.eEL u).mp hw_u]
      exact (Artin.mem_above T.eME v).mp hu
    obtain ⟨s, hs⟩ := FinPlace.exists_smul
      (((Artin.mem_above T.eML v).mp hw_fix_M).trans ((Artin.mem_above T.eML v).mp hw_M).symm)
    obtain ⟨⟨h_s, n_s⟩, hs_fac⟩ := T.mul_HSub_NSub_bijective.2 s
    dsimp only at hs_fac
    obtain ⟨τ, hτ⟩ := n_s.2
    refine ⟨τ, ?_⟩
    dsimp [Φ]
    have hsmul : w = (h_s : Gal(L/M)) • (letI := incAlg T.eKL; τ • w_fix) := by
      rw [← hs, ← hs_fac, mul_smul, ← hτ, galSubgroupHom_smul_finPlace]
    have hu_eq : w.comap (inc T.eEL) = u := (Artin.mem_above T.eEL u).mp hw_u
    rw [← hu_eq, hsmul]
    exact (comap_smul_of_mem_range_galSubgroupHom T.eME T.eEL h_s.2 (τ • w_fix)).symm
  have hw_relF_EL : w_fix.relF (inc T.eEL) = r₀ := by
    have hc := card_range_inf_stabilizer_eq_relF T.eME T.eEL v (hEL_eq.symm ▸ hdegL)
      (hEL_eq.symm ▸ hw_fix_M)
    rw [show (galSubgroupHom T.eME T.eEL).range = T.HSub from rfl, hstab] at hc
    have hinf_eq : T.HSub ⊓ Subgroup.zpowers h_g = Subgroup.zpowers h_g :=
      inf_of_le_right (Subgroup.zpowers_le.mpr hh_g)
    rw [hinf_eq, Nat.card_zpowers, hord_hg] at hc
    exact hc.symm
  have hu₀_relF : u₀.relF (inc T.eME) = 1 := by
    have hmul : w_fix.relF (inc T.eML) = u₀.relF (inc T.eME) * w_fix.relF (inc T.eEL) := by
      rw [← hEL_eq, ← inc_comp_inc T.eME T.eEL, FinPlace.relF_comp]
      let := incAlg T.eKL
      dsimp [u₀, Φ]; rw [one_smul]
    rw [hw_relF_ML, hw_relF_EL] at hmul
    exact Nat.mul_right_cancel hr₀_pos (by simpa only [one_mul] using hmul.symm)
  have hhg_pow_r₀ : h_g ^ r₀ = 1 := by
    have hp_pow := pow_orderOf_eq_one h_g
    rwa [hord_hg] at hp_pow
  have hΦ_eq_iff : ∀ τ₁ τ₂ : (letI := incAlg T.eKL; Gal(L/K)),
      Φ τ₁ = Φ τ₂ ↔
        ∃ k : ℕ, k < r₀ ∧
          (h_g ^ k) * (galSubgroupHom T.eMK T.eKL τ₁) * (h_g ^ k)⁻¹ =
            galSubgroupHom T.eMK T.eKL τ₂ := by
    intro τ₁ τ₂
    constructor
    · intro hEq
      have hσ_ex : ∃ σ_E : (letI := incAlg T.eEL; Gal(L/E)),
          (letI := incAlg T.eEL; letI := incAlg T.eKL; σ_E • (τ₁ • w_fix)) =
            (letI := incAlg T.eKL; τ₂ • w_fix) := by
        let := incAlg T.eEL
        have : IsGalois E L := tower_isGalois_top T.eME T.eEL
        exact FinPlace.exists_smul (K := E) (L := L) hEq
      obtain ⟨σ_E, hσ_E⟩ := hσ_ex
      let h1 : Gal(L/M) := galSubgroupHom T.eME T.eEL σ_E
      let n₁ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ₁
      let n₂ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ₂
      have hstab_mem : n₂⁻¹ * h1 * n₁ ∈ MulAction.stabilizer Gal(L/M) (Place.fin w_fix) := by
        rw [MulAction.mem_stabilizer_iff]
        have hfin : (h1 * n₁) • Place.fin w_fix = n₂ • Place.fin w_fix := by
          rw [mul_smul]
          exact congrArg Place.fin hσ_E
        have h2 := congrArg (fun z : Place L => n₂⁻¹ • z) hfin
        rw [← mul_smul, ← mul_smul, inv_mul_cancel, one_smul, ← mul_assoc] at h2
        exact h2
      rw [hstab, Subgroup.mem_zpowers_iff] at hstab_mem
      obtain ⟨m_z, hm_z⟩ := hstab_mem
      let k₀ : ℕ := (m_z % (r₀ : ℤ)).toNat
      have hm_mod : h_g ^ m_z = h_g ^ k₀ := by
        have hr₀_int_pos : (0 : ℤ) < (r₀ : ℤ) := Nat.cast_pos.mpr hr₀_pos
        have hnonneg : 0 ≤ m_z % (r₀ : ℤ) := Int.emod_nonneg m_z hr₀_int_pos.ne'
        have hcast_rem : (k₀ : ℤ) = m_z % (r₀ : ℤ) := Int.toNat_of_nonneg hnonneg
        have hdiv_z : m_z = (r₀ : ℤ) * (m_z / (r₀ : ℤ)) + (k₀ : ℤ) := by
          rw [hcast_rem]; exact (Int.mul_ediv_add_emod m_z (r₀ : ℤ)).symm
        conv_lhs => rw [hdiv_z]
        rw [zpow_add, zpow_mul, zpow_natCast, hhg_pow_r₀, one_zpow, one_mul, zpow_natCast]
      rw [hm_mod] at hm_z
      let d_pow : Gal(L/M) := h_g ^ k₀
      have hrem_lt : k₀ < r₀ := by
        have hr₀_int_pos : (0 : ℤ) < (r₀ : ℤ) := Nat.cast_pos.mpr hr₀_pos
        have hlt := Int.emod_lt_of_pos m_z hr₀_int_pos
        have hnn := Int.emod_nonneg m_z hr₀_int_pos.ne'
        exact (Int.toNat_lt hnn).mpr hlt
      have h1_rel : h1 * n₁ = n₂ * d_pow := by
        calc h1 * n₁ = n₂ * (n₂⁻¹ * h1 * n₁) := by group
          _ = n₂ * d_pow := by rw [← hm_z]
      have hmem_H_diff : h1 * d_pow⁻¹ ∈ T.HSub :=
        T.HSub.mul_mem ⟨σ_E, rfl⟩ (T.HSub.inv_mem (T.HSub.pow_mem hh_g k₀))
      have hmem_N_diff : h1 * d_pow⁻¹ ∈ T.NSub := by
        have hrew : h1 * d_pow⁻¹ = n₂ * (d_pow * n₁⁻¹ * d_pow⁻¹) := by
          calc h1 * d_pow⁻¹ = (h1 * n₁) * n₁⁻¹ * d_pow⁻¹ := by group
            _ = (n₂ * d_pow) * n₁⁻¹ * d_pow⁻¹ := by rw [h1_rel]
            _ = n₂ * (d_pow * n₁⁻¹ * d_pow⁻¹) := by group
        rw [hrew]
        exact T.NSub.mul_mem ⟨τ₂, rfl⟩ (T.conj_mem_NSub (T.NSub.inv_mem ⟨τ₁, rfl⟩))
      have hhd_one : h1 * d_pow⁻¹ = 1 := by
        have hinf : h1 * d_pow⁻¹ ∈ T.NSub ⊓ T.HSub := ⟨hmem_N_diff, hmem_H_diff⟩
        rwa [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hinf
      have hn_conj : d_pow * n₁ * d_pow⁻¹ = n₂ := by
        have hh1_eq : h1 = d_pow := mul_inv_eq_one.mp hhd_one
        rw [hh1_eq] at h1_rel
        calc d_pow * n₁ * d_pow⁻¹ = (d_pow * n₁) * d_pow⁻¹ := by group
          _ = (n₂ * d_pow) * d_pow⁻¹ := by rw [h1_rel]
          _ = n₂ := by group
      exact ⟨k₀, hrem_lt, hn_conj⟩
    · rintro ⟨k, _, hk_eq⟩
      have hfix_pow : (h_g ^ k) • w_fix = w_fix := by
        have hmem_stab : h_g ^ k ∈ MulAction.stabilizer Gal(L/M) (Place.fin w_fix) := by
          rw [hstab, Subgroup.mem_zpowers_iff]
          exact ⟨(k : ℤ), zpow_natCast h_g k⟩
        exact Place.fin.inj (MulAction.mem_stabilizer_iff.mp hmem_stab)
      have hsmul_eq :
          (h_g ^ k) • (letI := incAlg T.eKL; τ₁ • w_fix) =
            (letI := incAlg T.eKL; τ₂ • w_fix) := by
        rw [← galSubgroupHom_smul_finPlace T.eMK T.eKL τ₁,
          ← galSubgroupHom_smul_finPlace T.eMK T.eKL τ₂, ← mul_smul]
        have hmul_eq : (h_g ^ k) * galSubgroupHom T.eMK T.eKL τ₁ =
            (galSubgroupHom T.eMK T.eKL τ₂) * (h_g ^ k) := by
          rw [← hk_eq]; group
        rw [hmul_eq, mul_smul, hfix_pow]
      dsimp [Φ]
      rw [← hsmul_eq]
      exact (comap_smul_of_mem_range_galSubgroupHom T.eME T.eEL
        (T.HSub.pow_mem hh_g k) (letI := incAlg T.eKL; τ₁ • w_fix)).symm
  have hΦ_eq_u₀ : ∀ τ : (letI := incAlg T.eKL; Gal(L/K)), Φ τ = u₀ ↔ τ = 1 := by
    let := incAlg T.eKL
    intro τ
    constructor
    · intro hEq
      obtain ⟨k, _, hk⟩ := (hΦ_eq_iff τ 1).mp hEq
      rw [map_one] at hk
      have hn_one : galSubgroupHom T.eMK T.eKL τ = 1 := by
        calc galSubgroupHom T.eMK T.eKL τ
            = (h_g ^ k)⁻¹ * ((h_g ^ k) * galSubgroupHom T.eMK T.eKL τ * (h_g ^ k)⁻¹) * (h_g ^ k) := by
                group
          _ = (h_g ^ k)⁻¹ * 1 * (h_g ^ k) := by rw [hk]
          _ = 1 := by group
      exact galSubgroupHom_injective T.eMK T.eKL (hn_one.trans (map_one _).symm)
    · rintro rfl; rfl
  have hfree_props :
      letI := incAlg T.eKL
      ∀ u ∈ (Artin.above T.eME v).erase u₀,
        u.relF (inc T.eME) = r₀ ∧
        (Finset.univ.filter (fun τ : Gal(L/K) => Φ τ = u)).card = r₀ ∧
        ∀ τ : Gal(L/K), Φ τ = u → τ ≠ 1 ∧ (τ • w_fix).relF (inc T.eEL) = 1 := by
    let := incAlg T.eKL
    intro u hu
    have hu_ne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
    have hu_mem : u ∈ Artin.above T.eME v := (Finset.mem_erase.mp hu).2
    obtain ⟨τ₀, hτ₀_eq⟩ := hΦ_surj u hu_mem
    have hτ_prop : ∀ τ : Gal(L/K), Φ τ = u → τ ≠ 1 ∧ (τ • w_fix).relF (inc T.eEL) = 1 := by
      intro τ hτ
      have hτ_ne1 : τ ≠ 1 := by
        rintro rfl
        exact hu_ne hτ.symm
      refine ⟨hτ_ne1, ?_⟩
      let n_τ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ
      have hn_τ_ne1 : n_τ ≠ 1 := fun h0 =>
        hτ_ne1 (galSubgroupHom_injective T.eMK T.eKL (h0.trans (map_one _).symm))
      have hτw_M : τ • w_fix ∈ Artin.above T.eML v := by
        rw [← galSubgroupHom_smul_finPlace T.eMK T.eKL τ]
        exact (mem_above_smul T.eML v n_τ w_fix).mpr hw_fix_M
      have hc := card_range_inf_stabilizer_eq_relF T.eME T.eEL v (hEL_eq.symm ▸ hdegL)
        (hEL_eq.symm ▸ hτw_M)
      rw [show (galSubgroupHom T.eME T.eEL).range = T.HSub from rfl] at hc
      have hinf_bot : T.HSub ⊓ MulAction.stabilizer Gal(L/M) (Place.fin (τ • w_fix)) = ⊥ := by
        rw [eq_bot_iff]
        intro h ⟨hh, hstab_τ⟩
        rw [Subgroup.mem_bot]
        have hs1 := MulAction.mem_stabilizer_iff.mp hstab_τ
        change h • (n_τ • Place.fin w_fix) = n_τ • Place.fin w_fix at hs1
        have hstab_conj : n_τ⁻¹ * h * n_τ ∈ MulAction.stabilizer Gal(L/M) (Place.fin w_fix) := by
          rw [MulAction.mem_stabilizer_iff]
          have h2 := congrArg (fun z : Place L => n_τ⁻¹ • z) hs1
          rw [← mul_smul, ← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at h2
          exact h2
        rw [hstab] at hstab_conj
        have hconj_in_H : n_τ⁻¹ * h * n_τ ∈ T.HSub :=
          (Subgroup.zpowers_le.mpr hh_g) hstab_conj
        have hcomm_mem_N : (h⁻¹ * n_τ⁻¹ * h) * n_τ ∈ T.NSub :=
          T.NSub.mul_mem
            (T.conj_inv_mem_NSub (T.NSub.inv_mem ⟨τ, rfl⟩))
            ⟨τ, rfl⟩
        have hcomm_mem_H : (h⁻¹ * n_τ⁻¹ * h) * n_τ ∈ T.HSub := by
          have hrew : (h⁻¹ * n_τ⁻¹ * h) * n_τ = h⁻¹ * (n_τ⁻¹ * h * n_τ) := by group
          rw [hrew]
          exact T.HSub.mul_mem (T.HSub.inv_mem hh) hconj_in_H
        have hcomm_one : (h⁻¹ * n_τ⁻¹ * h) * n_τ = 1 := by
          have hmem_inf : (h⁻¹ * n_τ⁻¹ * h) * n_τ ∈ T.NSub ⊓ T.HSub := ⟨hcomm_mem_N, hcomm_mem_H⟩
          rwa [T.disjoint_NSub_HSub, Subgroup.mem_bot] at hmem_inf
        have h_comm_nτ : h * n_τ * h⁻¹ = n_τ := by
          have h1 : n_τ⁻¹ * h * n_τ = h := by
            calc n_τ⁻¹ * h * n_τ = h * ((h⁻¹ * n_τ⁻¹ * h) * n_τ) := by group
              _ = h * 1 := by rw [hcomm_one]
              _ = h := mul_one h
          calc h * n_τ * h⁻¹ = (n_τ * (n_τ⁻¹ * h * n_τ)) * h⁻¹ := by group
            _ = (n_τ * h) * h⁻¹ := by rw [h1]
            _ = n_τ := by group
        exact T.faithful_conj_HSub_on_NSub h hh
          (T.comm_all_NSub_of_comm_ne_one ⟨τ, rfl⟩ hn_τ_ne1 h_comm_nτ)
      rw [hinf_bot, Subgroup.card_bot] at hc
      exact hc.symm
    have hu_relF : u.relF (inc T.eME) = r₀ := by
      obtain ⟨hτ₀_ne1, hτ₀_relF_EL⟩ := hτ_prop τ₀ hτ₀_eq
      have hτ₀w_relF_ML : (τ₀ • w_fix).relF (inc T.eML) = r₀ := by
        rw [← galSubgroupHom_smul_finPlace T.eMK T.eKL τ₀]
        exact (FinPlace.relF_smul _ w_fix).trans hw_relF_ML
      have hmul : (τ₀ • w_fix).relF (inc T.eML) =
          u.relF (inc T.eME) * (τ₀ • w_fix).relF (inc T.eEL) := by
        rw [← hEL_eq, ← inc_comp_inc T.eME T.eEL, FinPlace.relF_comp]
        have hcom : (τ₀ • w_fix).comap (inc T.eEL) = u := hτ₀_eq
        rw [hcom]
      rw [hτ₀w_relF_ML, hτ₀_relF_EL, mul_one] at hmul
      exact hmul.symm
    have hcard_fib : (Finset.univ.filter (fun τ : Gal(L/K) => Φ τ = u)).card = r₀ := by
      let eN : Gal(L/K) ≃ T.NSub :=
        Equiv.ofBijective (galSubgroupHom T.eMK T.eKL).rangeRestrict
          ⟨fun _ _ hab => galSubgroupHom_injective T.eMK T.eKL (congrArg Subtype.val hab),
            (galSubgroupHom T.eMK T.eKL).rangeRestrict_surjective⟩
      have heN_coe : ∀ τ : Gal(L/K), ((eN τ : T.NSub) : Gal(L/M)) = galSubgroupHom T.eMK T.eKL τ :=
        fun _ => rfl
      let n₀ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ₀
      have hn₀_ne1 : n₀ ≠ 1 := fun h0 =>
        (hτ_prop τ₀ hτ₀_eq).1 (galSubgroupHom_injective T.eMK T.eKL (h0.trans (map_one _).symm))
      have hbij_card :
          (Finset.univ : Finset (Fin r₀)).card =
            (Finset.univ.filter (fun τ : Gal(L/K) => Φ τ = u)).card := by
        refine Finset.card_bij
          (fun (k : Fin r₀) _ =>
            eN.symm ⟨(h_g ^ (k : ℕ)) * n₀ * (h_g ^ (k : ℕ))⁻¹,
              T.normal_NSub.conj_mem n₀ ⟨τ₀, rfl⟩ (h_g ^ (k : ℕ))⟩)
          ?_ ?_ ?_
        · intro k _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hτ₀_eq, eq_comm, hΦ_eq_iff]
          refine ⟨k.1, k.2, ?_⟩
          have happly := heN_coe (eN.symm ⟨(h_g ^ (k : ℕ)) * n₀ * (h_g ^ (k : ℕ))⁻¹,
            T.normal_NSub.conj_mem n₀ ⟨τ₀, rfl⟩ (h_g ^ (k : ℕ))⟩)
          rw [Equiv.apply_symm_apply] at happly
          dsimp only at happly
          exact happly
        · intro k₁ _ k₂ _ hEq
          have hval :
              (h_g ^ (k₁ : ℕ)) * n₀ * (h_g ^ (k₁ : ℕ))⁻¹ =
                (h_g ^ (k₂ : ℕ)) * n₀ * (h_g ^ (k₂ : ℕ))⁻¹ := by
            have h1 := congrArg (fun τ => ((eN τ : T.NSub) : Gal(L/M))) hEq
            simpa only [Equiv.apply_symm_apply] using h1
          apply Fin.ext
          by_contra hne
          have hcomm_diff : ∀ {a b : ℕ}, a < b → b < r₀ →
              (h_g ^ a) * n₀ * (h_g ^ a)⁻¹ = (h_g ^ b) * n₀ * (h_g ^ b)⁻¹ → False := by
            intro a b hab hbr hconj_ab
            have hdiff_lt : b - a < r₀ := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hbr
            have hdiff_pos : 0 < b - a := Nat.sub_pos_of_lt hab
            have hpow_comm : (h_g ^ (b - a)) * n₀ * (h_g ^ (b - a))⁻¹ = n₀ := by
              have hsplit : h_g ^ b = (h_g ^ a) * (h_g ^ (b - a)) := by
                rw [← pow_add, Nat.add_sub_of_le hab.le]
              rw [hsplit] at hconj_ab
              calc (h_g ^ (b - a)) * n₀ * (h_g ^ (b - a))⁻¹
                  = (h_g ^ a)⁻¹ * (((h_g ^ a) * (h_g ^ (b - a))) * n₀ *
                      ((h_g ^ a) * (h_g ^ (b - a)))⁻¹) * (h_g ^ a) := by group
                _ = (h_g ^ a)⁻¹ * ((h_g ^ a) * n₀ * (h_g ^ a)⁻¹) * (h_g ^ a) := by
                      rw [← hconj_ab]
                _ = n₀ := by group
            have hpow_one : h_g ^ (b - a) = 1 :=
              T.faithful_conj_HSub_on_NSub (h_g ^ (b - a)) (T.HSub.pow_mem hh_g _)
                (T.comm_all_NSub_of_comm_ne_one ⟨τ₀, rfl⟩ hn₀_ne1 hpow_comm)
            have hdvd : r₀ ∣ (b - a) := by
              rw [← hord_hg]; exact orderOf_dvd_iff_pow_eq_one.mpr hpow_one
            exact Nat.not_lt.mpr (Nat.le_of_dvd hdiff_pos hdvd) hdiff_lt
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hcomm_diff hlt k₂.2 hval
          · exact hcomm_diff hgt k₁.2 hval.symm
        · intro τ hτ_mem
          have hτ_u : Φ τ = u := (Finset.mem_filter.mp hτ_mem).2
          obtain ⟨k, hk_lt, hk_conj⟩ := (hΦ_eq_iff τ₀ τ).mp (hτ₀_eq.trans hτ_u.symm)
          refine ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ?_⟩
          apply eN.injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hk_conj
      simpa using hbij_card.symm
    exact ⟨hu_relF, hcard_fib, hτ_prop⟩
  have hsum_card : 1 + ((Artin.above T.eME v).erase u₀).card * r₀ = p := by
    have hsumE := (above_relF_sum_of_tower_unramified T.eME T.eEL v (hEL_eq.symm ▸ hdegL)).2
    rw [T.finrank_ME] at hsumE
    rw [← Finset.insert_erase hu₀_mem, Finset.sum_insert (Finset.notMem_erase u₀ _),
      hu₀_relF] at hsumE
    have hconst :
        (∑ u ∈ (Artin.above T.eME v).erase u₀, u.relF (inc T.eME)) =
          ∑ _u ∈ (Artin.above T.eME v).erase u₀, r₀ :=
      Finset.sum_congr rfl fun u hu => (hfree_props u hu).1
    rw [hconst, Finset.sum_const, smul_eq_mul] at hsumE
    exact hsumE
  exact ⟨hu₀_mem, hu₀_relF, hw_relF_EL, hΦ_mem, hΦ_surj, hΦ_eq_u₀, hfree_props, hsum_card⟩

/-- Propagation of relative Hecke order `m` from any nontrivial generator `σ₀ ≠ 1` of
`Gal(L/K) ≅ C_p` to every `τ : Gal(L/K)`. -/
theorem hecke_relOrder_pow_all (T : MetacyclicTower p d M K E L)
    (χL : CFT.Hecke L) {m : ℕ}
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel : letI := incAlg T.eKL
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ m = 1) :
    letI := incAlg T.eKL
    ∀ τ : Gal(L/K), ((χL.baseChange τ.toRingHom) * χL⁻¹) ^ m = 1 := by
  let := incAlg T.eKL
  have : IsGalois K L := by
    let := incAlg T.eML
    have := T.galML
    exact tower_isGalois_top T.eMK T.eKL
  have hpow_nat : ∀ k : ℕ, ((χL.baseChange (σ₀ ^ k).toRingHom) * χL⁻¹) ^ m = 1 := by
    intro k
    induction k with
    | zero =>
      have h1 : (1 : Gal(L/K)).toRingHom = RingHom.id L := rfl
      rw [pow_zero, h1, CFT.Hecke.baseChange_id, mul_inv_cancel, one_pow]
    | succ k ih =>
      have hcomp : (σ₀ * σ₀ ^ k).toRingHom = σ₀.toRingHom.comp (σ₀ ^ k).toRingHom := rfl
      rw [pow_succ', hcomp, CFT.Hecke.baseChange_comp (σ₀ ^ k).toRingHom χL σ₀.toRingHom]
      let φ : CFT.Hecke L →* CFT.Hecke L := CFT.Hecke.baseChangeHom σ₀.toRingHom
      change ((φ (χL.baseChange (σ₀ ^ k).toRingHom)) * χL⁻¹) ^ m = 1
      have htele :
          (φ (χL.baseChange (σ₀ ^ k).toRingHom)) * χL⁻¹ =
            φ ((χL.baseChange (σ₀ ^ k).toRingHom) * χL⁻¹) *
              ((χL.baseChange σ₀.toRingHom) * χL⁻¹) := by
        rw [map_mul, map_inv]
        change (χL.baseChange (σ₀ ^ k).toRingHom).baseChange σ₀.toRingHom * χL⁻¹ =
          ((χL.baseChange (σ₀ ^ k).toRingHom).baseChange σ₀.toRingHom *
            (χL.baseChange σ₀.toRingHom)⁻¹) *
          (χL.baseChange σ₀.toRingHom * χL⁻¹)
        group
      rw [htele, mul_pow, ← map_pow, ih, map_one, hrel, mul_one]
  have hcard_KL : Nat.card Gal(L/K) = p :=
    (IsGalois.card_aut_eq_finrank K L).trans T.finrank_KL
  have hdvd : orderOf σ₀ ∣ p := by
    have hd := orderOf_dvd_natCard σ₀
    rwa [hcard_KL] at hd
  have hord : orderOf σ₀ = p := by
    rcases T.hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ₀_ne
    · exact hp_eq
  have htop : Subgroup.zpowers σ₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard_KL])
  intro τ
  have hmem : τ ∈ Subgroup.zpowers σ₀ := by rw [htop]; exact Subgroup.mem_top τ
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hσ₀_p : σ₀ ^ p = 1 := by
    have hp_pow := pow_orderOf_eq_one σ₀
    rwa [hord] at hp_pow
  let k : ℕ := (z % (p : ℤ)).toNat
  have hz_eq : σ₀ ^ z = σ₀ ^ k := by
    have hp_int_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr T.hp_prime.pos
    have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp_int_pos.ne'
    have hcast : (k : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + (k : ℤ) := by
      rw [hcast]; exact (Int.mul_ediv_add_emod z (p : ℤ)).symm
    conv_lhs => rw [hdiv]
    rw [zpow_add, zpow_mul, zpow_natCast, hσ₀_p, one_zpow, one_mul, zpow_natCast]
  rw [hz_eq]
  exact hpow_nat k

/-- At any free-orbit place `u = (τ • w_fix).comap (inc T.eEL)` (`(τ • w_fix).relF (inc T.eEL) = 1`,
`w_fix.relF (inc T.eEL) = r₀`), `χ.euler u` factors as
`(((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix) * (χ.euler u₀) ^ r₀`. -/
private theorem free_orbit_hecke_euler_ratio (T : MetacyclicTower p d M K E L)
    (v : FinPlace M) (χ : CFT.Hecke E)
    (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (w_fix : FinPlace L) (hw_fix_M : w_fix ∈ Artin.above T.eML v)
    (r₀ : ℕ) (hw_relF_EL : w_fix.relF (inc T.eEL) = r₀)
    (τ : letI := incAlg T.eKL; Gal(L/K))
    (hτ_relF_EL : (letI := incAlg T.eKL; τ • w_fix).relF (inc T.eEL) = 1) :
    letI := incAlg T.eKL
    let χL := χ.baseChange (inc T.eEL)
    let u₀ := w_fix.comap (inc T.eEL)
    let u := (τ • w_fix).comap (inc T.eEL)
    ((χL.baseChange τ.symm.toRingHom) * χL⁻¹).Unramified w_fix ∧
    (χ.euler u : ℂ) =
      (((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix : ℂ) *
        (χ.euler u₀ : ℂ) ^ r₀ := by
  let := incAlg T.eKL; let := incAlg T.eML
  have hEL_eq : T.eME.trans T.eEL = T.eML := Subsingleton.elim _ _
  let χL := χ.baseChange (inc T.eEL)
  let u₀ := w_fix.comap (inc T.eEL)
  let u := (τ • w_fix).comap (inc T.eEL)
  have hu₀_mem : u₀ ∈ Artin.above T.eME v := by
    rw [Artin.mem_above]
    dsimp [u₀]
    rw [← FinPlace.comap_comp]
    change w_fix.comap (inc (T.eME.trans T.eEL)) = v
    rw [hEL_eq]
    exact (Artin.mem_above T.eML v).mp hw_fix_M
  have hu_mem : u ∈ Artin.above T.eME v := by
    rw [Artin.mem_above]
    dsimp [u]
    rw [← FinPlace.comap_comp]
    change (τ • w_fix).comap (inc (T.eME.trans T.eEL)) = v
    rw [hEL_eq, ← galSubgroupHom_smul_finPlace T.eMK T.eKL τ]
    exact (Artin.mem_above T.eML v).mp
      ((mem_above_smul T.eML v (galSubgroupHom T.eMK T.eKL τ) w_fix).mpr hw_fix_M)
  have hχ_u₀ : χ.Unramified u₀ := hχ u₀ hu₀_mem
  have hχ_u : χ.Unramified u := hχ u hu_mem
  have hχL_wfix : χL.Unramified w_fix := hχ_u₀.baseChange rfl
  have hχL_τw : χL.Unramified (τ • w_fix) := hχ_u.baseChange rfl
  have hcom_symm : w_fix.comap τ.symm.toRingHom = τ • w_fix := by
    change τ.symm.symm • w_fix = τ • w_fix
    simp
  have hχL_bc : (χL.baseChange τ.symm.toRingHom).Unramified w_fix :=
    hχL_τw.baseChange hcom_symm
  have hχL_inv : (χL⁻¹).Unramified w_fix := by
    rw [← CFT.Hecke.euler_ne_zero, CFT.Hecke.euler_inv]
    exact inv_ne_zero (CFT.Hecke.euler_ne_zero.mpr hχL_wfix)
  have hprod_unram : ((χL.baseChange τ.symm.toRingHom) * χL⁻¹).Unramified w_fix := by
    rw [hχL_bc.mul_iff]; exact hχL_inv
  refine ⟨hprod_unram, ?_⟩
  have heul_u : χL.euler (τ • w_fix) = χ.euler u := by
    rw [hχ_u.euler_baseChange rfl, hτ_relF_EL, pow_one]
  have heul_u₀ : χL.euler w_fix = (χ.euler u₀) ^ r₀ := by
    rw [hχ_u₀.euler_baseChange rfl, hw_relF_EL]
  have heul_bc : (χL.baseChange τ.symm.toRingHom).euler w_fix = χL.euler (τ • w_fix) := by
    rw [hχL_τw.euler_baseChange hcom_symm, FinPlace.relF_equiv τ.symm.toRingEquiv w_fix, pow_one]
  have heul_ratio :
      ((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix =
        χ.euler u * ((χ.euler u₀) ^ r₀)⁻¹ := by
    rw [hχL_bc.euler_mul, CFT.Hecke.euler_inv, heul_bc, heul_u, heul_u₀]
  have hu₀_ne : (χ.euler u₀ : ℂ) ^ r₀ ≠ 0 :=
    pow_ne_zero r₀ (by exact_mod_cast (χ.euler_ne_zero.mpr hχ_u₀))
  have hratio_c :
      (((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix : ℂ) =
        (χ.euler u : ℂ) * ((χ.euler u₀ : ℂ) ^ r₀)⁻¹ := by
    exact_mod_cast heul_ratio
  rw [hratio_c, mul_assoc, inv_mul_cancel₀ hu₀_ne, mul_one]

/-- **Inert-place Euler-polynomial factorization (`m = 2`, arbitrary `r₀ = v_K.relF ≥ 2`)**:
at any unramified base place `v` of `L / M` where `v_K ∈ Artin.above T.eMK v` has
`r₀ := v_K.relF (inc T.eMK) ≥ 2` and `((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1`, there exist
`α₀ : ℂˣ` (`‖(α₀ : ℂ)‖ = 1`) and `aPos, aNeg : ℕ` with `(r₀ * aPos + 1) + r₀ * aNeg = p` such that
`(induceUnramifiedHecke T.eME χ v hdegE hχ).eulerPolynomial` equals
`(1 - C α₀ * X) * (1 - C (α₀ ^ r₀) * X ^ r₀) ^ aPos * (1 + C (α₀ ^ r₀) * X ^ r₀) ^ aNeg`. -/
theorem eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_quadratic
    (T : MetacyclicTower p d M K E L) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₀ : 2 ≤ v_K.relF (inc T.eMK))
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1) :
    ∃ (α₀ : ℂˣ) (aPos aNeg : ℕ),
      ‖(α₀ : ℂ)‖ = 1 ∧
      (v_K.relF (inc T.eMK) * aPos + 1) + v_K.relF (inc T.eMK) * aNeg = p ∧
      (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).eulerPolynomial =
        (1 - C (α₀ : ℂ) * X) *
          (1 - C ((α₀ : ℂ) ^ v_K.relF (inc T.eMK)) * X ^ v_K.relF (inc T.eMK)) ^ aPos *
          (1 + C ((α₀ : ℂ) ^ v_K.relF (inc T.eMK)) * X ^ v_K.relF (inc T.eMK)) ^ aNeg := by
  let r₀ := v_K.relF (inc T.eMK)
  have hr₀_pos : 0 < r₀ := by omega
  obtain ⟨w_fix, h_g, _, hw_fix_M, _, hw_relF_ML, hh_g, hord_hg, hstab⟩ :=
    T.exists_fixed_frob_place_of_relF_ge_two v hdegL hv_K hr₀
  obtain ⟨hu₀_mem, hu₀_relF, hw_relF_EL, _, hΦ_surj, _, hfree_props, hsum_card⟩ :=
    T.fixed_frob_orbit_decomposition v hdegL w_fix hw_fix_M r₀ hr₀_pos hw_relF_ML
      h_g hh_g hord_hg hstab
  let := incAlg T.eKL
  let Φ : Gal(L/K) → FinPlace E := fun τ => (τ • w_fix).comap (inc T.eEL)
  let u₀ : FinPlace E := Φ 1
  have hu₀_def : u₀ = w_fix.comap (inc T.eEL) := by dsimp [u₀, Φ]; rw [one_smul]
  let α₀ : ℂˣ := Units.mk0 (χ.euler u₀ : ℂ)
    (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ u₀ hu₀_mem)))
  have hα₀_norm : ‖(α₀ : ℂ)‖ = 1 := norm_hecke_euler_eq_one χ (hχ u₀ hu₀_mem)
  let χL := χ.baseChange (inc T.eEL)
  have hall_rel2 := T.hecke_relOrder_pow_all χL σ₀ hσ₀_ne hrel2
  let S_free := (Artin.above T.eME v).erase u₀
  have hfree_pm : ∀ u ∈ S_free,
      (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀ ∨ (χ.euler u : ℂ) = -((α₀ : ℂ) ^ r₀) := by
    intro u hu
    obtain ⟨τ, hτ_u⟩ := hΦ_surj u (Finset.mem_of_mem_erase hu)
    have hτ_rel := (hfree_props u hu).2.2 τ hτ_u
    have hrat := T.free_orbit_hecke_euler_ratio v χ hχ w_fix hw_fix_M r₀ hw_relF_EL τ hτ_rel.2
    have hpow2 : (((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix : ℂ) ^ 2 = 1 := by
      have hp2 := hrat.1.euler_pow 2
      rw [hall_rel2 τ.symm, CFT.Hecke.euler_one] at hp2
      exact_mod_cast hp2.symm
    have hα_eq : (χ.euler (w_fix.comap (inc T.eEL)) : ℂ) = (α₀ : ℂ) := by
      rw [← hu₀_def]; rfl
    have hu_eq := hrat.2
    rw [show (τ • w_fix).comap (inc T.eEL) = u from hτ_u, hα_eq] at hu_eq
    rcases eq_one_or_neg_one_of_sq_eq_one hpow2 with h1 | hm1
    · left; rw [hu_eq, h1, one_mul]
    · right; rw [hu_eq, hm1, neg_one_mul]
  let S_pos := S_free.filter (fun u => (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀)
  let S_neg := S_free.filter (fun u => (χ.euler u : ℂ) ≠ (α₀ : ℂ) ^ r₀)
  have hcard_split : S_pos.card + S_neg.card = S_free.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hdeg_arith : (r₀ * S_pos.card + 1) + r₀ * S_neg.card = p := by
    have : 1 + (S_pos.card + S_neg.card) * r₀ = p := by rwa [hcard_split]
    linarith
  refine ⟨α₀, S_pos.card, S_neg.card, hα₀_norm, hdeg_arith, ?_⟩
  rw [SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    ← Finset.insert_erase hu₀_mem, Finset.prod_insert (Finset.notMem_erase u₀ _),
    hu₀_relF, pow_one]
  have hα_coe : (χ.euler u₀ : ℂ) = (α₀ : ℂ) := rfl
  rw [hα_coe, mul_assoc]
  congr 1
  change (∏ w ∈ S_free, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) = _
  rw [← Finset.filter_union_filter_not_eq (fun u => (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀) S_free,
    Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
  change (∏ w ∈ S_pos, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) *
    (∏ w ∈ S_neg, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) = _
  have hprod_pos :
      (∏ w ∈ S_pos, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
        (1 - C ((α₀ : ℂ) ^ r₀) * X ^ r₀) ^ S_pos.card := by
    have hc :
        (∏ w ∈ S_pos, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
          ∏ _w ∈ S_pos, (1 - C ((α₀ : ℂ) ^ r₀) * X ^ r₀) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw_free, hw_eq⟩ := Finset.mem_filter.mp hw
      rw [hw_eq, (hfree_props w hw_free).1]
    rw [hc, Finset.prod_const]
  have hprod_neg :
      (∏ w ∈ S_neg, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
        (1 + C ((α₀ : ℂ) ^ r₀) * X ^ r₀) ^ S_neg.card := by
    have hc :
        (∏ w ∈ S_neg, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
          ∏ _w ∈ S_neg, (1 + C ((α₀ : ℂ) ^ r₀) * X ^ r₀) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw_free, hw_ne⟩ := Finset.mem_filter.mp hw
      rcases hfree_pm w hw_free with h1 | h2
      · exact absurd h1 hw_ne
      · rw [h2, (hfree_props w hw_free).1, map_neg]; ring
    rw [hc, Finset.prod_const]
  rw [hprod_pos, hprod_neg]

/-- **Inert-place Euler-polynomial factorization (`m = 3`, arbitrary `r₀ = v_K.relF ≥ 2`)**:
at any unramified base place `v` of `L / M` where `v_K ∈ Artin.above T.eMK v` has
`r₀ := v_K.relF (inc T.eMK) ≥ 2` and `((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1`, there exist
`α₀ : ℂˣ` (`‖(α₀ : ℂ)‖ = 1`) and `n0, n1, n2 : ℕ` with `(r₀ * n0 + 1) + r₀ * n1 + r₀ * n2 = p`
such that `(induceUnramifiedHecke T.eME χ v hdegE hχ).eulerPolynomial` equals
`(1 - C α₀ * X) * (1 - C (α₀ ^ r₀) * X ^ r₀) ^ n0 * (1 - C (ω * α₀ ^ r₀) * X ^ r₀) ^ n1 *
(1 - C (ω² * α₀ ^ r₀) * X ^ r₀) ^ n2`. -/
theorem eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_cubic
    (T : MetacyclicTower p d M K E L) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₀ : 2 ≤ v_K.relF (inc T.eMK))
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1) :
    ∃ (α₀ : ℂˣ) (n0 n1 n2 : ℕ),
      ‖(α₀ : ℂ)‖ = 1 ∧
      (v_K.relF (inc T.eMK) * n0 + 1) + v_K.relF (inc T.eMK) * n1 +
        v_K.relF (inc T.eMK) * n2 = p ∧
      (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).eulerPolynomial =
        (1 - C (α₀ : ℂ) * X) *
          (1 - C ((α₀ : ℂ) ^ v_K.relF (inc T.eMK)) * X ^ v_K.relF (inc T.eMK)) ^ n0 *
          (1 - C (omegaComplex * (α₀ : ℂ) ^ v_K.relF (inc T.eMK)) *
            X ^ v_K.relF (inc T.eMK)) ^ n1 *
          (1 - C (omegaComplex ^ 2 * (α₀ : ℂ) ^ v_K.relF (inc T.eMK)) *
            X ^ v_K.relF (inc T.eMK)) ^ n2 := by
  let r₀ := v_K.relF (inc T.eMK)
  have hr₀_pos : 0 < r₀ := by omega
  obtain ⟨w_fix, h_g, _, hw_fix_M, _, hw_relF_ML, hh_g, hord_hg, hstab⟩ :=
    T.exists_fixed_frob_place_of_relF_ge_two v hdegL hv_K hr₀
  obtain ⟨hu₀_mem, hu₀_relF, hw_relF_EL, _, hΦ_surj, _, hfree_props, hsum_card⟩ :=
    T.fixed_frob_orbit_decomposition v hdegL w_fix hw_fix_M r₀ hr₀_pos hw_relF_ML
      h_g hh_g hord_hg hstab
  let := incAlg T.eKL
  let Φ : Gal(L/K) → FinPlace E := fun τ => (τ • w_fix).comap (inc T.eEL)
  let u₀ : FinPlace E := Φ 1
  have hu₀_def : u₀ = w_fix.comap (inc T.eEL) := by dsimp [u₀, Φ]; rw [one_smul]
  let α₀ : ℂˣ := Units.mk0 (χ.euler u₀ : ℂ)
    (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ u₀ hu₀_mem)))
  have hα₀_norm : ‖(α₀ : ℂ)‖ = 1 := norm_hecke_euler_eq_one χ (hχ u₀ hu₀_mem)
  let χL := χ.baseChange (inc T.eEL)
  have hall_rel3 := T.hecke_relOrder_pow_all χL σ₀ hσ₀_ne hrel3
  let S_free := (Artin.above T.eME v).erase u₀
  have hfree_cube : ∀ u ∈ S_free,
      (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀ ∨
      (χ.euler u : ℂ) = omegaComplex * (α₀ : ℂ) ^ r₀ ∨
      (χ.euler u : ℂ) = omegaComplex ^ 2 * (α₀ : ℂ) ^ r₀ := by
    intro u hu
    obtain ⟨τ, hτ_u⟩ := hΦ_surj u (Finset.mem_of_mem_erase hu)
    have hτ_rel := (hfree_props u hu).2.2 τ hτ_u
    have hrat := T.free_orbit_hecke_euler_ratio v χ hχ w_fix hw_fix_M r₀ hw_relF_EL τ hτ_rel.2
    have hpow3 : (((χL.baseChange τ.symm.toRingHom) * χL⁻¹).euler w_fix : ℂ) ^ 3 = 1 := by
      have hp3 := hrat.1.euler_pow 3
      rw [hall_rel3 τ.symm, CFT.Hecke.euler_one] at hp3
      exact_mod_cast hp3.symm
    have hα_eq : (χ.euler (w_fix.comap (inc T.eEL)) : ℂ) = (α₀ : ℂ) := by
      rw [← hu₀_def]; rfl
    have hu_eq := hrat.2
    rw [show (τ • w_fix).comap (inc T.eEL) = u from hτ_u, hα_eq] at hu_eq
    rcases eq_one_or_omega_of_cube_eq_one hpow3 with h1 | hω | hω2
    · left; rw [hu_eq, h1, one_mul]
    · right; left; rw [hu_eq, hω]
    · right; right; rw [hu_eq, hω2]
  let S0 := S_free.filter (fun u => (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀)
  let S_rest := S_free.filter (fun u => (χ.euler u : ℂ) ≠ (α₀ : ℂ) ^ r₀)
  let S1 := S_rest.filter (fun u => (χ.euler u : ℂ) = omegaComplex * (α₀ : ℂ) ^ r₀)
  let S2 := S_rest.filter (fun u => (χ.euler u : ℂ) ≠ omegaComplex * (α₀ : ℂ) ^ r₀)
  have hc0 : S0.card + S_rest.card = S_free.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hc12 : S1.card + S2.card = S_rest.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hdeg_arith : (r₀ * S0.card + 1) + r₀ * S1.card + r₀ * S2.card = p := by
    have : 1 + (S0.card + (S1.card + S2.card)) * r₀ = p := by rwa [hc12, hc0]
    linarith
  refine ⟨α₀, S0.card, S1.card, S2.card, hα₀_norm, hdeg_arith, ?_⟩
  rw [SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
    ← Finset.insert_erase hu₀_mem, Finset.prod_insert (Finset.notMem_erase u₀ _),
    hu₀_relF, pow_one]
  have hα_coe : (χ.euler u₀ : ℂ) = (α₀ : ℂ) := rfl
  rw [hα_coe, mul_assoc, mul_assoc]
  congr 1
  change (∏ w ∈ S_free, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) = _
  rw [← Finset.filter_union_filter_not_eq (fun u => (χ.euler u : ℂ) = (α₀ : ℂ) ^ r₀) S_free,
    Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
  change (∏ w ∈ S0, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) *
    (∏ w ∈ S_rest, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) = _
  have hprod0 :
      (∏ w ∈ S0, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
        (1 - C ((α₀ : ℂ) ^ r₀) * X ^ r₀) ^ S0.card := by
    have hc :
        (∏ w ∈ S0, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
          ∏ _w ∈ S0, (1 - C ((α₀ : ℂ) ^ r₀) * X ^ r₀) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw_free, hw_eq⟩ := Finset.mem_filter.mp hw
      rw [hw_eq, (hfree_props w hw_free).1]
    rw [hc, Finset.prod_const]
  rw [hprod0]
  congr 1
  rw [← Finset.filter_union_filter_not_eq
      (fun u => (χ.euler u : ℂ) = omegaComplex * (α₀ : ℂ) ^ r₀) S_rest,
    Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
  change (∏ w ∈ S1, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) *
    (∏ w ∈ S2, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) = _
  have hprod1 :
      (∏ w ∈ S1, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
        (1 - C (omegaComplex * (α₀ : ℂ) ^ r₀) * X ^ r₀) ^ S1.card := by
    have hc :
        (∏ w ∈ S1, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
          ∏ _w ∈ S1, (1 - C (omegaComplex * (α₀ : ℂ) ^ r₀) * X ^ r₀) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw_rest, hw_eq⟩ := Finset.mem_filter.mp hw
      rw [hw_eq, (hfree_props w (Finset.mem_filter.mp hw_rest).1).1]
    rw [hc, Finset.prod_const]
  have hprod2 :
      (∏ w ∈ S2, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
        (1 - C (omegaComplex ^ 2 * (α₀ : ℂ) ^ r₀) * X ^ r₀) ^ S2.card := by
    have hc :
        (∏ w ∈ S2, (1 - C (χ.euler w : ℂ) * X ^ w.relF (inc T.eME))) =
          ∏ _w ∈ S2, (1 - C (omegaComplex ^ 2 * (α₀ : ℂ) ^ r₀) * X ^ r₀) := by
      refine Finset.prod_congr rfl fun w hw => ?_
      obtain ⟨hw_rest, hw_ne1⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw_free, hw_ne0⟩ := Finset.mem_filter.mp hw_rest
      rcases hfree_cube w hw_free with h0 | h1 | h2
      · exact absurd h0 hw_ne0
      · exact absurd h1 hw_ne1
      · rw [h2, (hfree_props w hw_free).1]
    rw [hc, Finset.prod_const]
  rw [hprod1, hprod2]

/-- The compositum `E ⊔ M'` inside `L` (`E ≤ L`, `M' ≤ L`, `[NumberField L]`) is a `NumberField`. -/
theorem numberField_sup_of_le {E M' L : IntermediateField ℚ ℂ}
    [NumberField L] (eEL : E ≤ L) (eM'L : M' ≤ L) :
    NumberField ↥(E ⊔ M') := by
  have eSupL : E ⊔ M' ≤ L := sup_le eEL eM'L
  have hfd : FiniteDimensional ℚ ↥(E ⊔ M') :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion eSupL).toLinearMap
      (IntermediateField.inclusion eSupL).injective
  exact NumberField.mk

/-- Any automorphism `g : Gal(L/M)` fixing both `E` and `M'` fixes `E ⊔ M'`. -/
private theorem fix_sup_of_fix_left_right
    {M E M' L : IntermediateField ℚ ℂ}
    (eEL : E ≤ L) (eM'L : M' ≤ L) (eML : M ≤ L)
    (g : letI := incAlg eML; Gal(L/M))
    (hgE : ∀ x : E, g (inc eEL x) = inc eEL x)
    (hgM' : ∀ y : M', g (inc eM'L y) = inc eM'L y) :
    ∀ z : ↥(E ⊔ M'), g (inc (sup_le eEL eM'L) z) = inc (sup_le eEL eM'L) z := by
  let := incAlg eML
  let F_fix : IntermediateField ℚ ℂ :=
    { carrier := { z : ℂ | ∃ y : L, (y : ℂ) = z ∧ g y = y }
      add_mem' := by
        rintro _ _ ⟨y1, rfl, hy1⟩ ⟨y2, rfl, hy2⟩
        exact ⟨y1 + y2, rfl, by rw [map_add, hy1, hy2]⟩
      mul_mem' := by
        rintro _ _ ⟨y1, rfl, hy1⟩ ⟨y2, rfl, hy2⟩
        exact ⟨y1 * y2, rfl, by rw [map_mul, hy1, hy2]⟩
      inv_mem' := by
        rintro _ ⟨y, rfl, hy⟩
        exact ⟨y⁻¹, rfl, by rw [map_inv₀, hy]⟩
      algebraMap_mem' := by
        intro q
        exact ⟨algebraMap ℚ L q, rfl, by simp⟩ }
  have hE_le : E ≤ F_fix := fun z hz => ⟨inc eEL ⟨z, hz⟩, rfl, hgE ⟨z, hz⟩⟩
  have hM'_le : M' ≤ F_fix := fun z hz => ⟨inc eM'L ⟨z, hz⟩, rfl, hgM' ⟨z, hz⟩⟩
  have hSup_le : E ⊔ M' ≤ F_fix := sup_le hE_le hM'_le
  intro z
  obtain ⟨y, hy_eq, hy_fix⟩ := hSup_le z.2
  have hy_inc : y = inc (sup_le eEL eM'L) z := Subtype.ext hy_eq
  rwa [← hy_inc]

/-- **Subtower restriction (`MetacyclicTower.restrictSubfield`)**:
for any intermediate field `M ≤ M' ≤ K`, the compositum `E' := E ⊔ M'` forms a
`MetacyclicTower p [K : M'] M' K ↥(E ⊔ M') L`. -/
theorem restrictSubfield (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K) :
    letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
    letI := incAlg eM'K
    MetacyclicTower p (Module.finrank M' K) M' K (E ⊔ M') L := by
  let : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
  let E' : IntermediateField ℚ ℂ := E ⊔ M'
  have eM'L : M' ≤ L := eM'K.trans T.eKL
  have eEE' : E ≤ E' := le_sup_left
  have eM'E' : M' ≤ E' := le_sup_right
  have eE'L : E' ≤ L := sup_le T.eEL eM'L
  have eME' : M ≤ E' := T.eME.trans eEE'
  have hgalM'L : letI := incAlg eM'L; IsGalois M' L := by
    have : letI := incAlg (eMM'.trans eM'L); IsGalois M L := T.galML
    exact tower_isGalois_top eMM' eM'L
  have hgalM'K : letI := incAlg eM'K; IsGalois M' K := by
    have : letI := incAlg (eMM'.trans eM'K); IsGalois M K := T.galMK
    exact tower_isGalois_top eMM' eM'K
  let d' : ℕ := letI := incAlg eM'K; Module.finrank M' K
  have hd'_pos : 0 < d' := by
    let := incAlg eM'K
    exact Module.finrank_pos
  have hd'_dvd : d' ∣ d := by
    let := incAlg eMM'; let := incAlg eM'K; let := incAlg T.eMK
    have : IsScalarTower M M' K := tower_inc eMM' eM'K
    have hmul := Module.finrank_mul_finrank M M' K
    exact ⟨Module.finrank M M', by dsimp [d']; rw [← T.finrank_MK, ← hmul, mul_comm]⟩
  have hp_ndvd' : ¬ (p ∣ d') := fun hpd => T.hp_ndvd (dvd_trans hpd hd'_dvd)
  have hfinrank_M'L : (letI := incAlg eM'L; Module.finrank M' L) = p * d' := by
    let := incAlg eM'K; let := incAlg T.eKL; let := incAlg eM'L
    have : IsScalarTower M' K L := tower_inc eM'K T.eKL
    have hmul := Module.finrank_mul_finrank M' K L
    rw [← hmul, T.finrank_KL, mul_comm]
  have hfinrank_E' : (letI := incAlg eM'E'; Module.finrank M' E') = p := by
    let := incAlg T.eML
    have := T.galML
    let GM' : Subgroup Gal(L/M) := (galSubgroupHom eMM' eM'L).range
    let HE' : Subgroup Gal(L/M) := (galSubgroupHom eME' eE'L).range
    have hmem_GM' : ∀ g : Gal(L/M), g ∈ GM' ↔ ∀ x : M', g (inc eM'L x) = inc eM'L x :=
      mem_range_galSubgroupHom_iff eMM' eM'L
    have hmem_HE' : ∀ g : Gal(L/M), g ∈ HE' ↔ ∀ x : E', g (inc eE'L x) = inc eE'L x :=
      mem_range_galSubgroupHom_iff eME' eE'L
    have hHE'_eq : HE' = T.HSub ⊓ GM' := by
      ext g
      rw [hmem_HE', Subgroup.mem_inf,
        show T.HSub = (galSubgroupHom T.eME T.eEL).range from rfl,
        mem_range_galSubgroupHom_iff T.eME T.eEL g, hmem_GM']
      constructor
      · intro hg
        exact ⟨fun x => hg ⟨(x : ℂ), eEE' x.2⟩, fun y => hg ⟨(y : ℂ), eM'E' y.2⟩⟩
      · rintro ⟨hgE, hgM'⟩
        exact fix_sup_of_fix_left_right T.eEL eM'L T.eML g hgE hgM'
    have hN_le_GM' : T.NSub ≤ GM' := by
      intro g hg
      rw [hmem_GM']
      rw [show T.NSub = (galSubgroupHom T.eMK T.eKL).range from rfl,
        mem_range_galSubgroupHom_iff] at hg
      intro x
      exact hg (inc eM'K x)
    have hcard_GM' : Nat.card GM' = p * d' :=
      (card_range_galSubgroupHom eMM' eM'L).trans hfinrank_M'L
    have hcard_HE' : Nat.card HE' = d' := by
      rw [hHE'_eq]
      let ψ : T.NSub × ↥(T.HSub ⊓ GM') → GM' := fun nh =>
        ⟨(nh.1 : Gal(L/M)) * (nh.2 : Gal(L/M)),
          GM'.mul_mem (hN_le_GM' nh.1.2) nh.2.2.2⟩
      have hψ_bij : Function.Bijective ψ := by
        constructor
        · rintro ⟨n1, h1⟩ ⟨n2, h2⟩ hEq
          let p1 : T.NSub × T.HSub := (n1, ⟨h1.1, h1.2.1⟩)
          let p2 : T.NSub × T.HSub := (n2, ⟨h2.1, h2.2.1⟩)
          have hpair : p1 = p2 := T.mul_NSub_HSub_bijective.1 (congrArg Subtype.val hEq)
          have hn : n1 = n2 := congrArg Prod.fst hpair
          have hh : h1 = h2 :=
            Subtype.ext (congrArg (fun q : T.NSub × T.HSub => (q.2 : Gal(L/M))) hpair)
          exact Prod.ext hn hh
        · intro g
          obtain ⟨⟨n, h⟩, hfac⟩ := T.mul_NSub_HSub_bijective.2 (g : Gal(L/M))
          dsimp only at hfac
          have hh_GM' : (h : Gal(L/M)) ∈ GM' := by
            have hrew : (h : Gal(L/M)) = (n : Gal(L/M))⁻¹ * (g : Gal(L/M)) := by
              rw [← hfac]; group
            rw [hrew]
            exact GM'.mul_mem (GM'.inv_mem (hN_le_GM' n.2)) g.2
          exact ⟨(n, ⟨(h : Gal(L/M)), ⟨h.2, hh_GM'⟩⟩), Subtype.ext hfac⟩
      have hmul_card := Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
      rw [Nat.card_prod, T.card_NSub, hcard_GM'] at hmul_card
      exact Nat.mul_left_cancel T.hp_prime.pos hmul_card
    have hfinrank_E'L : (letI := incAlg eE'L; Module.finrank E' L) = d' :=
      (card_range_galSubgroupHom eME' eE'L).symm.trans hcard_HE'
    let := incAlg eM'E'; let := incAlg eE'L; let := incAlg eM'L
    have : IsScalarTower M' E' L := tower_inc eM'E' eE'L
    have hmul := Module.finrank_mul_finrank M' E' L
    rw [hfinrank_E'L, hfinrank_M'L] at hmul
    exact Nat.mul_right_cancel hd'_pos hmul
  refine
    { eMK := eM'K
      eKL := T.eKL
      eME := eM'E'
      eEL := eE'L
      eML := eM'L
      hp_prime := T.hp_prime
      hp_odd := T.hp_odd
      hd_pos := hd'_pos
      hp_ndvd := hp_ndvd'
      galML := hgalM'L
      galMK := hgalM'K
      finrank_ME := hfinrank_E'
      finrank_KL := T.finrank_KL
      finrank_MK := rfl
      coreFree := ?_ }
  let := incAlg eM'L; let := incAlg eE'L; let := incAlg T.eKL; let := incAlg eM'K
  have := hgalM'L; have := hgalM'K
  intro N0 hN0_norm hN0_le
  rw [eq_bot_iff]
  intro h hh_N0
  rw [Subgroup.mem_bot]
  let N' : Subgroup Gal(L/M') := (galSubgroupHom eM'K T.eKL).range
  let H' : Subgroup Gal(L/M') := (galSubgroupHom eM'E' eE'L).range
  have hnormN' : N'.Normal := normal_range_galSubgroupHom eM'K T.eKL
  have hcardN' : Nat.card N' = p :=
    (card_range_galSubgroupHom eM'K T.eKL).trans T.finrank_KL
  have hcardH' : Nat.card H' = d' := by
    let := incAlg eM'E'
    have : IsScalarTower M' E' L := tower_inc eM'E' eE'L
    have hmul := Module.finrank_mul_finrank M' E' L
    rw [hfinrank_E', hfinrank_M'L] at hmul
    have hEL' : Module.finrank E' L = d' := Nat.mul_left_cancel T.hp_prime.pos hmul
    exact (card_range_galSubgroupHom eM'E' eE'L).trans hEL'
  have hdisj' : N' ⊓ H' = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hne
    let n_sub : N' := ⟨g, hg.1⟩
    let h_sub : H' := ⟨g, hg.2⟩
    have hn_ne : n_sub ≠ 1 := fun h0 => hne (congrArg Subtype.val h0)
    have hd1 : orderOf n_sub ∣ p := by
      have hd := orderOf_dvd_natCard n_sub; rwa [hcardN'] at hd
    have hord_n : orderOf n_sub = p := by
      rcases T.hp_prime.eq_one_or_self_of_dvd _ hd1 with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hn_ne
      · exact hp_eq
    have hord_eq : orderOf n_sub = orderOf h_sub :=
      (Subgroup.orderOf_coe n_sub).symm.trans (Subgroup.orderOf_coe h_sub)
    have hd2 : p ∣ d' := by
      have hd := orderOf_dvd_natCard h_sub
      rwa [← hord_eq, hord_n, hcardH'] at hd
    exact hp_ndvd' hd2
  have hh_comm_N' : ∀ τ : Gal(L/K),
      h * (galSubgroupHom eM'K T.eKL τ) * h⁻¹ = galSubgroupHom eM'K T.eKL τ := by
    intro τ
    let n := galSubgroupHom eM'K T.eKL τ
    have hc_N0 : (h * n * h⁻¹) * n⁻¹ ∈ N0 := by
      have hrew : (h * n * h⁻¹) * n⁻¹ = h * (n * h⁻¹ * n⁻¹) := by group
      rw [hrew]
      exact N0.mul_mem hh_N0 (hN0_norm.conj_mem h⁻¹ (N0.inv_mem hh_N0) n)
    have hc_N' : (h * n * h⁻¹) * n⁻¹ ∈ N' :=
      N'.mul_mem (hnormN'.conj_mem n ⟨τ, rfl⟩ h) (N'.inv_mem ⟨τ, rfl⟩)
    have hc_one : (h * n * h⁻¹) * n⁻¹ = 1 := by
      have hinf : (h * n * h⁻¹) * n⁻¹ ∈ N' ⊓ H' := ⟨hc_N', hN0_le hc_N0⟩
      rwa [hdisj', Subgroup.mem_bot] at hinf
    exact mul_inv_eq_one.mp hc_one
  let := incAlg T.eML
  have := T.galML
  let ιM : Gal(L/M') →* Gal(L/M) := galSubgroupHom eMM' eM'L
  have hιM_inj : Function.Injective ιM := galSubgroupHom_injective eMM' eM'L
  have hιM_H : ιM h ∈ T.HSub := by
    rw [show T.HSub = (galSubgroupHom T.eME T.eEL).range from rfl,
      mem_range_galSubgroupHom_iff]
    obtain ⟨σ_E', rfl⟩ := hN0_le hh_N0
    intro x
    change σ_E' (algebraMap ↥E' L ⟨(x : ℂ), eEE' x.2⟩) = _
    rw [σ_E'.commutes]
    rfl
  have hιM_cent : ∀ n_M ∈ T.NSub, (letI := incAlg T.eML; ιM h * n_M * (ιM h)⁻¹) = n_M := by
    rintro n_M ⟨τ, rfl⟩
    have hcomp_τ : ιM (galSubgroupHom eM'K T.eKL τ) = galSubgroupHom T.eMK T.eKL τ := by
      apply AlgEquiv.ext; intro y; rfl
    rw [← hcomp_τ, ← map_inv, ← map_mul, ← map_mul, hh_comm_N' τ]
  have hιM_one : ιM h = 1 := T.faithful_conj_HSub_on_NSub (ιM h) hιM_H hιM_cent
  exact hιM_inj (hιM_one.trans (map_one ιM).symm)

/-- Unramifiedness of a base place `v` in `L / M` transfers to every intermediate place
`v' ∈ Artin.above eMM' v` in `L / M'`. -/
theorem above_unramified_relF_sum_subextension
    {M M' L : IntermediateField ℚ ℂ} [NumberField M] [NumberField M'] [NumberField L]
    (eMM' : M ≤ M') (eM'L : M' ≤ L) (v : FinPlace M)
    (hdegL : letI := incAlg (eMM'.trans eM'L)
      ∑ w ∈ Artin.above (eMM'.trans eM'L) v, w.relF (inc (eMM'.trans eM'L)) = Module.finrank M L)
    {v' : FinPlace M'} (hv' : v' ∈ Artin.above eMM' v) :
    letI := incAlg eM'L
    ∑ w ∈ Artin.above eM'L v', w.relF (inc eM'L) = Module.finrank M' L := by
  let eML := eMM'.trans eM'L
  let := incAlg eM'L
  rw [← above_relDeg_sum eM'L v']
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw_M : w ∈ Artin.above eML v := by
    rw [Artin.mem_above, ← inc_comp_inc eMM' eM'L, FinPlace.comap_comp,
      (Artin.mem_above eM'L v').mp hw]
    exact (Artin.mem_above eMM' v).mp hv'
  have hw_e1 : w.relE (inc eML) = 1 := above_relE_eq_one_of_relF_sum eML v hdegL hw_M
  have hv'_e1 : v'.relE (inc eMM') = 1 :=
    (above_relF_sum_of_tower_unramified eMM' eM'L v hdegL).1 v' hv'
  have hw_eM'1 : w.relE (inc eM'L) = 1 := by
    have h1 : w.e = v.e * w.relE (inc eML) := FinPlace.e_eq ((Artin.mem_above eML v).mp hw_M)
    have h2 : v'.e = v.e * v'.relE (inc eMM') := FinPlace.e_eq ((Artin.mem_above eMM' v).mp hv')
    have h3 : w.e = v'.e * w.relE (inc eM'L) := FinPlace.e_eq ((Artin.mem_above eM'L v').mp hw)
    rw [hw_e1] at h1
    rw [hv'_e1, mul_one] at h2
    rw [h2] at h3
    exact Nat.mul_left_cancel v.e_pos (h3.symm.trans h1)
  rw [FinPlace.relDeg_fin, hw_eM'1, one_mul]

set_option maxHeartbeats 800000 in
/-- **Subextension base-change compatibility of non-normal Hecke automorphic induction**:
for any `T : MetacyclicTower p d M K E L`, any intermediate subfield `M ≤ M' ≤ K`, any base place
`v : FinPlace M` unramified in `L / M`, any `v' ∈ Artin.above eMM' v`, and any `χ : CFT.Hecke E`
unramified above `v`, base-changing `induceUnramifiedHecke T.eME χ v` along `M → M'` to `v'` agrees
with `induceUnramifiedHecke` of `χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))` over `M'`. -/
theorem baseChange_induceUnramifiedHecke_compositum
    (T : MetacyclicTower p d M K E L)
    {M' : IntermediateField ℚ ℂ} [NumberField M']
    (eMM' : M ≤ M') (eM'K : M' ≤ K)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v' : FinPlace M'} (hv' : v' ∈ Artin.above eMM' v)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (hdegE' : letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
      letI := incAlg (le_sup_right : M' ≤ E ⊔ M')
      ∑ u' ∈ Artin.above (le_sup_right : M' ≤ E ⊔ M') v',
        u'.relF (inc (le_sup_right : M' ≤ E ⊔ M')) = Module.finrank M' ↥(E ⊔ M'))
    (hχ' : letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
      ∀ u' ∈ Artin.above (le_sup_right : M' ≤ E ⊔ M') v',
        (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))).Unramified u') :
    letI : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
    let T' := T.restrictSubfield eMM' eM'K
    (((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).baseChange
      (inc eMM') v').cast T.finrank_ME) =
      (SatakeParameter.induceUnramifiedHecke (le_sup_right : M' ≤ E ⊔ M')
        (χ.baseChange (inc (le_sup_left : E ≤ E ⊔ M'))) v' hdegE' hχ').cast T'.finrank_ME := by
  let : NumberField ↥(E ⊔ M') := numberField_sup_of_le T.eEL (eM'K.trans T.eKL)
  let E' : IntermediateField ℚ ℂ := E ⊔ M'
  have eM'L : M' ≤ L := eM'K.trans T.eKL
  have eEE' : E ≤ E' := le_sup_left
  have eM'E' : M' ≤ E' := le_sup_right
  have eE'L : E' ≤ L := sup_le T.eEL eM'L
  let T' := T.restrictSubfield eMM' eM'K
  have hdegM'L : (letI := incAlg eM'L; ∑ w ∈ Artin.above eM'L v', w.relF (inc eM'L) =
      Module.finrank M' L) :=
    above_unramified_relF_sum_subextension eMM' eM'L v hdegL hv'
  rw [← SatakeParameter.eulerPolynomial_inj, SatakeParameter.eulerPolynomial_cast,
    SatakeParameter.eulerPolynomial_cast]
  let f : ℕ := v'.relF (inc eMM')
  have hf_pos : 0 < f := FinPlace.relF_pos (inc eMM') v'
  let ρ : FinPlace E' → FinPlace E := FinPlace.comap (inc eEE')
  have hρ_above : ∀ u' ∈ Artin.above eM'E' v', ρ u' ∈ Artin.above T.eME v := by
    intro u' hu'
    rw [Artin.mem_above]
    change (u'.comap (inc eEE')).comap (inc T.eME) = v
    rw [← FinPlace.comap_comp]
    have hcomp_eq : (inc eEE').comp (inc T.eME) = (inc eM'E').comp (inc eMM') := rfl
    rw [hcomp_eq, FinPlace.comap_comp, (Artin.mem_above eM'E' v').mp hu']
    exact (Artin.mem_above eMM' v).mp hv'
  by_cases hf1 : f = 1
  · have hpow1 :
        ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).baseChange (inc eMM') v') =
          SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ := by
      apply Subtype.ext
      dsimp [SatakeParameter.baseChange, SatakeParameter.pow, SatakeParameter.eigenvalues]
      change ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).1.map fun α => α ^ f) = _
      rw [hf1]
      simp
    rw [hpow1, SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
      SatakeParameter.eulerPolynomial_induceUnramifiedHecke]
    obtain ⟨w₀, hw₀_M'⟩ := exists_finPlace_above_sub eM'L v'
    have hw₀_M : w₀ ∈ Artin.above T.eML v := by
      rw [Artin.mem_above, show T.eML = eMM'.trans eM'L from rfl, ← inc_comp_inc eMM' eM'L,
        FinPlace.comap_comp, (Artin.mem_above eM'L v').mp hw₀_M']
      exact (Artin.mem_above eMM' v).mp hv'
    let := incAlg T.eML
    have := T.galML
    have hw₀_relF_eq : w₀.relF (inc eM'L) = w₀.relF (inc T.eML) := by
      have hmul : w₀.relF (inc T.eML) = f * w₀.relF (inc eM'L) := by
        rw [show T.eML = eMM'.trans eM'L from rfl, ← inc_comp_inc eMM' eM'L, FinPlace.relF_comp,
          (Artin.mem_above eM'L v').mp hw₀_M']
      rw [hf1, one_mul] at hmul
      exact hmul.symm
    let ιM : (letI := incAlg eM'L; Gal(L/M')) →* Gal(L/M) := galSubgroupHom eMM' eM'L
    let GM' : Subgroup Gal(L/M) := ιM.range
    have hmem_GM' : ∀ g : Gal(L/M), g ∈ GM' ↔ ∀ y : M', g (inc eM'L y) = inc eM'L y :=
      mem_range_galSubgroupHom_iff eMM' eM'L
    have hstab_le_GM' : MulAction.stabilizer Gal(L/M) (Place.fin w₀) ≤ GM' := by
      let S_stab := MulAction.stabilizer Gal(L/M) (Place.fin w₀)
      let K_sub : Subgroup S_stab := (GM' ⊓ S_stab).subgroupOf S_stab
      have hcard_inf : Nat.card ↥(GM' ⊓ S_stab) = w₀.relF (inc eM'L) :=
        card_range_inf_stabilizer_eq_relF eMM' eM'L v hdegL hw₀_M
      have hcard_S : Nat.card S_stab = w₀.relF (inc T.eML) := by
        have hc := Place.card_stabilizer M (Place.fin w₀)
        change Nat.card S_stab = (Place.fin w₀).relDeg (inc T.eML) at hc
        rw [hc, FinPlace.relDeg_fin, above_relE_eq_one_of_relF_sum T.eML v hdegL hw₀_M, one_mul]
      have hcard_K : Nat.card K_sub = Nat.card S_stab := by
        have hmap : K_sub.map S_stab.subtype = GM' ⊓ S_stab := by
          rw [Subgroup.subgroupOf_map_subtype]
          exact inf_of_le_left (inf_le_right : GM' ⊓ S_stab ≤ S_stab)
        have h1 : Nat.card K_sub = Nat.card ↥(GM' ⊓ S_stab) := by
          rw [← hmap]
          exact Nat.card_congr (K_sub.equivMapOfInjective S_stab.subtype Subtype.val_injective).toEquiv
        rw [h1, hcard_inf, hw₀_relF_eq, hcard_S]
      have htop : K_sub = ⊤ := Subgroup.eq_top_of_card_eq _ hcard_K
      intro g hg
      have hmem : (⟨g, hg⟩ : S_stab) ∈ K_sub := by rw [htop]; exact Subgroup.mem_top _
      exact (Subgroup.mem_subgroupOf.mp hmem).1
    have hΦ_E'_surj : ∀ u' ∈ Artin.above eM'E' v',
        ∃ τ : (letI := incAlg T.eKL; Gal(L/K)),
          ((letI := incAlg T.eKL; τ • w₀).comap (inc eE'L)) = u' := by
      let := incAlg eM'L
      have := T'.galML
      intro u' hu'
      obtain ⟨w, hw_u'⟩ := exists_finPlace_above_sub eE'L u'
      have hw_M' : w ∈ Artin.above eM'L v' := by
        rw [Artin.mem_above]
        have hcomp : (inc eE'L).comp (inc eM'E') = inc eM'L := rfl
        rw [← hcomp, FinPlace.comap_comp, (Artin.mem_above eE'L u').mp hw_u']
        exact (Artin.mem_above eM'E' v').mp hu'
      obtain ⟨s, hs⟩ := FinPlace.exists_smul
        (((Artin.mem_above eM'L v').mp hw₀_M').trans ((Artin.mem_above eM'L v').mp hw_M').symm)
      obtain ⟨⟨h_s, n_s⟩, hs_fac⟩ := T'.mul_HSub_NSub_bijective.2 s
      dsimp only at hs_fac
      obtain ⟨τ, hτ⟩ := n_s.2
      refine ⟨τ, ?_⟩
      have hsmul : w = (h_s : Gal(L/M')) • (letI := incAlg T.eKL; τ • w₀) := by
        rw [← hs, ← hs_fac, mul_smul, ← hτ, galSubgroupHom_smul_finPlace]
      rw [← (Artin.mem_above eE'L u').mp hw_u', hsmul]
      exact (comap_smul_of_mem_range_galSubgroupHom T'.eME T'.eEL h_s.2
        (letI := incAlg T.eKL; τ • w₀)).symm
    have hρ_surj : ∀ u ∈ Artin.above T.eME v, ∃ u' ∈ Artin.above eM'E' v', ρ u' = u := by
      intro u hu
      obtain ⟨w, hw_u⟩ := exists_finPlace_above_sub T.eEL u
      have hw_M : w ∈ Artin.above T.eML v := by
        have hcomp : (inc T.eEL).comp (inc T.eME) = inc T.eML := rfl
        rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above T.eEL u).mp hw_u]
        exact (Artin.mem_above T.eME v).mp hu
      obtain ⟨s, hs⟩ := FinPlace.exists_smul
        (((Artin.mem_above T.eML v).mp hw₀_M).trans ((Artin.mem_above T.eML v).mp hw_M).symm)
      obtain ⟨⟨h_s, n_s⟩, hs_fac⟩ := T.mul_HSub_NSub_bijective.2 s
      dsimp only at hs_fac
      obtain ⟨τ, hτ⟩ := n_s.2
      let u' : FinPlace E' := ((letI := incAlg T.eKL; τ • w₀).comap (inc eE'L))
      have hu'_mem : u' ∈ Artin.above eM'E' v' := by
        rw [Artin.mem_above]
        change (((letI := incAlg T.eKL; τ • w₀).comap (inc eE'L)).comap (inc eM'E')) = v'
        rw [← FinPlace.comap_comp]
        have hcomp : (inc eE'L).comp (inc eM'E') = inc eM'L := rfl
        rw [hcomp]
        let := incAlg eM'L
        rw [← galSubgroupHom_smul_finPlace eM'K T.eKL τ]
        exact (Artin.mem_above eM'L v').mp
          ((mem_above_smul eM'L v' (galSubgroupHom eM'K T.eKL τ) w₀).mpr hw₀_M')
      refine ⟨u', hu'_mem, ?_⟩
      change (((letI := incAlg T.eKL; τ • w₀).comap (inc eE'L)).comap (inc eEE')) = u
      rw [← FinPlace.comap_comp]
      have hcomp : (inc eE'L).comp (inc eEE') = inc T.eEL := rfl
      rw [hcomp]
      have hsmul : w = (h_s : Gal(L/M)) • (letI := incAlg T.eKL; τ • w₀) := by
        rw [← hs, ← hs_fac, mul_smul, ← hτ, galSubgroupHom_smul_finPlace]
      rw [← (Artin.mem_above T.eEL u).mp hw_u, hsmul]
      exact (comap_smul_of_mem_range_galSubgroupHom T.eME T.eEL h_s.2
        (letI := incAlg T.eKL; τ • w₀)).symm
    have hρ_inj : ∀ u₁' ∈ Artin.above eM'E' v', ∀ u₂' ∈ Artin.above eM'E' v',
        ρ u₁' = ρ u₂' → u₁' = u₂' := by
      intro u₁' hu₁' u₂' hu₂' hρ_eq
      obtain ⟨τ₁, hτ₁⟩ := hΦ_E'_surj u₁' hu₁'
      obtain ⟨τ₂, hτ₂⟩ := hΦ_E'_surj u₂' hu₂'
      have hcom_E :
          ((letI := incAlg T.eKL; τ₁ • w₀).comap (inc T.eEL)) =
            ((letI := incAlg T.eKL; τ₂ • w₀).comap (inc T.eEL)) := by
        have hcomp : (inc eE'L).comp (inc eEE') = inc T.eEL := rfl
        rw [← hcomp, FinPlace.comap_comp, FinPlace.comap_comp, hτ₁, hτ₂]
        exact hρ_eq
      have hσ_ex : ∃ σ_E : (letI := incAlg T.eEL; Gal(L/E)),
          (letI := incAlg T.eEL; letI := incAlg T.eKL; σ_E • (τ₁ • w₀)) =
            (letI := incAlg T.eKL; τ₂ • w₀) := by
        let := incAlg T.eEL
        have : IsGalois E L := tower_isGalois_top T.eME T.eEL
        exact FinPlace.exists_smul (K := E) (L := L) hcom_E
      obtain ⟨σ_E, hσ_E⟩ := hσ_ex
      let h1 : Gal(L/M) := galSubgroupHom T.eME T.eEL σ_E
      let n₁ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ₁
      let n₂ : Gal(L/M) := galSubgroupHom T.eMK T.eKL τ₂
      have hd_stab : n₂⁻¹ * h1 * n₁ ∈ MulAction.stabilizer Gal(L/M) (Place.fin w₀) := by
        rw [MulAction.mem_stabilizer_iff]
        have hfin : (h1 * n₁) • Place.fin w₀ = n₂ • Place.fin w₀ := by
          rw [mul_smul]; exact congrArg Place.fin hσ_E
        have h2 := congrArg (fun z : Place L => n₂⁻¹ • z) hfin
        rw [← mul_smul, ← mul_smul, inv_mul_cancel, one_smul] at h2
        exact h2
      have hd_GM' : n₂⁻¹ * h1 * n₁ ∈ GM' := hstab_le_GM' hd_stab
      have hN_le_GM' : T.NSub ≤ GM' := by
        intro g hg
        rw [hmem_GM']
        rw [show T.NSub = (galSubgroupHom T.eMK T.eKL).range from rfl,
          mem_range_galSubgroupHom_iff] at hg
        intro y; exact hg (inc eM'K y)
      have hh1_GM' : h1 ∈ GM' := by
        have hrew : h1 = n₂ * (n₂⁻¹ * h1 * n₁) * n₁⁻¹ := by group
        rw [hrew]
        exact GM'.mul_mem (GM'.mul_mem (hN_le_GM' ⟨τ₂, rfl⟩) hd_GM')
          (GM'.inv_mem (hN_le_GM' ⟨τ₁, rfl⟩))
      have hh1_fixE' : ∀ z : E', h1 (inc eE'L z) = inc eE'L z :=
        fix_sup_of_fix_left_right T.eEL eM'L T.eML h1
          ((mem_range_galSubgroupHom_iff T.eME T.eEL h1).mp ⟨σ_E, rfl⟩)
          ((hmem_GM' h1).mp hh1_GM')
      have hh1_rangeE' : h1 ∈ (galSubgroupHom (T.eME.trans eEE') eE'L).range :=
        (mem_range_galSubgroupHom_iff (T.eME.trans eEE') eE'L h1).mpr hh1_fixE'
      rw [← hτ₁, ← hτ₂]
      have hsmul_h1 : (h1 • (letI := incAlg T.eKL; τ₁ • w₀)) =
          (letI := incAlg T.eKL; τ₂ • w₀) := hσ_E
      rw [← hsmul_h1]
      exact (comap_smul_of_mem_range_galSubgroupHom (T.eME.trans eEE') eE'L hh1_rangeE'
        (letI := incAlg T.eKL; τ₁ • w₀)).symm
    have hrelF_rel : ∀ u' ∈ Artin.above eM'E' v',
        (ρ u').relF (inc T.eME) = u'.relF (inc eM'E') ∧ u'.relF (inc eEE') = 1 := by
      have hmul_each : ∀ u' ∈ Artin.above eM'E' v',
          (ρ u').relF (inc T.eME) * u'.relF (inc eEE') = u'.relF (inc eM'E') := by
        intro u' hu'
        have h1 : u'.relF ((inc eEE').comp (inc T.eME)) =
            (ρ u').relF (inc T.eME) * u'.relF (inc eEE') :=
          FinPlace.relF_comp (inc T.eME) (inc eEE') u'
        have h2 : u'.relF ((inc eM'E').comp (inc eMM')) =
            v'.relF (inc eMM') * u'.relF (inc eM'E') := by
          rw [FinPlace.relF_comp, (Artin.mem_above eM'E' v').mp hu']
        have hcomp_eq : (inc eEE').comp (inc T.eME) = (inc eM'E').comp (inc eMM') := rfl
        rw [hcomp_eq, h2, show v'.relF (inc eMM') = f from rfl, hf1, one_mul] at h1
        exact h1.symm
      have hle_each : ∀ u' ∈ Artin.above eM'E' v',
          (ρ u').relF (inc T.eME) ≤ u'.relF (inc eM'E') := by
        intro u' hu'
        rw [← hmul_each u' hu']
        exact Nat.le_mul_of_pos_right _ (FinPlace.relF_pos (inc eEE') u')
      have hsum_eq :
          (∑ u' ∈ Artin.above eM'E' v', (ρ u').relF (inc T.eME)) =
            ∑ u' ∈ Artin.above eM'E' v', u'.relF (inc eM'E') := by
        have hbij_sum :
            (∑ u' ∈ Artin.above eM'E' v', (ρ u').relF (inc T.eME)) =
              ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) :=
          Finset.sum_bij (fun u' _ => ρ u') hρ_above hρ_inj
            (fun u hu => let ⟨u', hu', heq⟩ := hρ_surj u hu; ⟨u', hu', heq⟩)
            (fun _ _ => rfl)
        rw [hbij_sum, hdegE, T.finrank_ME, hdegE', T'.finrank_ME]
      have hall_eq := (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq
      intro u' hu'
      have heq1 := hall_eq u' hu'
      refine ⟨heq1, ?_⟩
      have hm := hmul_each u' hu'
      rw [heq1] at hm
      exact Nat.mul_left_cancel (FinPlace.relF_pos (inc eM'E') u')
        (by simpa only [mul_one] using hm)
    symm
    refine Finset.prod_bij (fun u' _ => ρ u') hρ_above hρ_inj
      (fun u hu => let ⟨u', hu', heq⟩ := hρ_surj u hu; ⟨u', hu', heq⟩) ?_
    intro u' hu'
    obtain ⟨hrelF_u', hrelF_EE'⟩ := hrelF_rel u' hu'
    have heul_eq : (χ.baseChange (inc eEE')).euler u' = χ.euler (ρ u') := by
      rw [(hχ (ρ u') (hρ_above u' hu')).euler_baseChange rfl, hrelF_EE', pow_one]
    rw [heul_eq, hrelF_u']
  · have hf_ge2 : 2 ≤ f := by omega
    obtain ⟨v_K, hv_K_M'⟩ := exists_finPlace_above_sub eM'K v'
    have hv_K_M : v_K ∈ Artin.above T.eMK v := by
      have hcomp : (inc eM'K).comp (inc eMM') = inc T.eMK := rfl
      rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above eM'K v').mp hv_K_M']
      exact (Artin.mem_above eMM' v).mp hv'
    let r' : ℕ := v_K.relF (inc eM'K)
    have hr'_pos : 0 < r' := FinPlace.relF_pos (inc eM'K) v_K
    have hr_mul : v_K.relF (inc T.eMK) = f * r' := by
      have hcomp : (inc eM'K).comp (inc eMM') = inc T.eMK := rfl
      rw [← hcomp, FinPlace.relF_comp, (Artin.mem_above eM'K v').mp hv_K_M']
    have hr_ge2 : 2 ≤ v_K.relF (inc T.eMK) := by
      rw [hr_mul]
      calc 2 ≤ 2 * 1 := by norm_num
        _ ≤ f * r' := Nat.mul_le_mul hf_ge2 hr'_pos
    obtain ⟨w_fix, h_g, hw_fix_K, hw_fix_M, hw_relF_KL, hw_relF_ML, hh_g, hord_hg, hstab_M⟩ :=
      T.exists_fixed_frob_place_of_relF_ge_two v hdegL hv_K_M hr_ge2
    rw [hr_mul] at hw_relF_ML hord_hg
    have hw_fix_M' : w_fix ∈ Artin.above eM'L v' := by
      have hcomp : (inc T.eKL).comp (inc eM'K) = inc eM'L := rfl
      rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above T.eKL v_K).mp hw_fix_K]
      exact (Artin.mem_above eM'K v').mp hv_K_M'
    have hw_relF_M'L : w_fix.relF (inc eM'L) = r' := by
      have hcomp : (inc T.eKL).comp (inc eM'K) = inc eM'L := rfl
      rw [← hcomp, FinPlace.relF_comp, (Artin.mem_above T.eKL v_K).mp hw_fix_K, hw_relF_KL,
        mul_one]
    obtain ⟨hu₀_mem, hu₀_relF, hw_relF_EL, _, hΦ_surj, hΦ_eq_u₀, hfree_M, _⟩ :=
      T.fixed_frob_orbit_decomposition v hdegL w_fix hw_fix_M (f * r')
        (Nat.mul_pos hf_pos hr'_pos) hw_relF_ML h_g hh_g hord_hg hstab_M
    have hstab_M' :
        ∃ h'_g : (letI := incAlg eM'L; Gal(L/M')),
          h'_g ∈ T'.HSub ∧
          (letI := incAlg eM'L; orderOf h'_g) = r' ∧
          (letI := incAlg eM'L; MulAction.stabilizer Gal(L/M') (Place.fin w_fix)) =
            Subgroup.zpowers h'_g := by
      let := incAlg T.eML
      have := T.galML
      let ιM : (letI := incAlg eM'L; Gal(L/M')) →* Gal(L/M) := galSubgroupHom eMM' eM'L
      have hιM_inj : Function.Injective ιM := galSubgroupHom_injective eMM' eM'L
      let GM' : Subgroup Gal(L/M) := ιM.range
      have hmem_GM' : ∀ g : Gal(L/M), g ∈ GM' ↔ ∀ y : M', g (inc eM'L y) = inc eM'L y :=
        mem_range_galSubgroupHom_iff eMM' eM'L
      let C_sub : Subgroup Gal(L/M) := Subgroup.zpowers h_g
      have hcard_inf : Nat.card ↥(GM' ⊓ C_sub) = r' := by
        have hc : Nat.card ↥(GM' ⊓ MulAction.stabilizer Gal(L/M) (Place.fin w_fix)) =
            w_fix.relF (inc eM'L) :=
          card_range_inf_stabilizer_eq_relF eMM' eM'L v hdegL hw_fix_M
        rwa [hstab_M, hw_relF_M'L] at hc
      let K_sub : Subgroup C_sub := (GM' ⊓ C_sub).subgroupOf C_sub
      have hcard_K : Nat.card K_sub = r' := by
        have hmap : K_sub.map C_sub.subtype = GM' ⊓ C_sub := by
          rw [Subgroup.subgroupOf_map_subtype]
          exact inf_of_le_left (inf_le_right : GM' ⊓ C_sub ≤ C_sub)
        rw [← hcard_inf, ← hmap]
        exact Nat.card_congr (K_sub.equivMapOfInjective C_sub.subtype Subtype.val_injective).toEquiv
      have hcard_C : Nat.card C_sub = f * r' := by
        rw [Nat.card_zpowers, hord_hg]
      have hK_norm : K_sub.Normal := by
        constructor
        intro k hk g
        have hcomm : g * k * g⁻¹ = k := by
          obtain ⟨m1, hm1⟩ := Subgroup.mem_zpowers_iff.mp g.prop
          obtain ⟨m2, hm2⟩ := Subgroup.mem_zpowers_iff.mp k.prop
          apply Subtype.ext
          change (g : Gal(L/M)) * (k : Gal(L/M)) * (g : Gal(L/M))⁻¹ = (k : Gal(L/M))
          rw [← hm1, ← hm2, ← zpow_neg, ← zpow_add, ← zpow_add]
          congr 1; ring
        rwa [hcomm]
      have hidx : K_sub.index = f := by
        have hmul := Subgroup.card_mul_index K_sub
        rw [hcard_K, hcard_C, mul_comm f r'] at hmul
        exact Nat.mul_left_cancel hr'_pos hmul
      have hgf_in_K : (⟨h_g, Subgroup.mem_zpowers h_g⟩ : C_sub) ^ f ∈ K_sub := by
        let q : C_sub ⧸ K_sub := QuotientGroup.mk ⟨h_g, Subgroup.mem_zpowers h_g⟩
        have hcard_Q : Nat.card (C_sub ⧸ K_sub) = f := hidx
        have hq_pow : q ^ f = 1 := by
          rw [← hcard_Q]; exact pow_card_eq_one'
        have hmk : QuotientGroup.mk ((⟨h_g, Subgroup.mem_zpowers h_g⟩ : C_sub) ^ f) =
            (1 : C_sub ⧸ K_sub) := by
          change q ^ f = 1
          exact hq_pow
        exact (QuotientGroup.eq_one_iff _).mp hmk
      have hgf_GM' : h_g ^ f ∈ GM' := (Subgroup.mem_subgroupOf.mp hgf_in_K).1
      obtain ⟨h'_g, hh'_g_eq⟩ := hgf_GM'
      have hh'_g_H' : h'_g ∈ T'.HSub := by
        rw [show T'.HSub = (galSubgroupHom T'.eME T'.eEL).range from rfl,
          mem_range_galSubgroupHom_iff]
        have hfixE' : ∀ z : E', (h_g ^ f) (inc eE'L z) = inc eE'L z :=
          fix_sup_of_fix_left_right T.eEL eM'L T.eML (h_g ^ f)
            ((mem_range_galSubgroupHom_iff T.eME T.eEL (h_g ^ f)).mp (T.HSub.pow_mem hh_g f))
            ((hmem_GM' (h_g ^ f)).mp ⟨h'_g, hh'_g_eq⟩)
        intro z
        have happly : h'_g (inc eE'L z) = (ιM h'_g) (inc eE'L z) := rfl
        rw [happly, hh'_g_eq, hfixE' z]
      have hord_h'g : (letI := incAlg eM'L; orderOf h'_g) = r' := by
        let := incAlg eM'L
        have h1 : orderOf (ιM h'_g) = orderOf h'_g := orderOf_injective ιM hιM_inj h'_g
        rw [← h1, hh'_g_eq, orderOf_pow' h_g hf_pos.ne', hord_hg, Nat.gcd_mul_right_left,
          Nat.mul_div_cancel_left r' hf_pos]
      refine ⟨h'_g, hh'_g_H', hord_h'g, ?_⟩
      let := incAlg eM'L
      have := T'.galML
      have hle_stab : Subgroup.zpowers h'_g ≤ MulAction.stabilizer Gal(L/M') (Place.fin w_fix) := by
        rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
        have hmem_M : ιM h'_g ∈ MulAction.stabilizer Gal(L/M) (Place.fin w_fix) := by
          rw [hh'_g_eq, hstab_M, Subgroup.mem_zpowers_iff]
          exact ⟨(f : ℤ), zpow_natCast h_g f⟩
        have hs_M := MulAction.mem_stabilizer_iff.mp hmem_M
        have hsmul_eq : (ιM h'_g) • Place.fin w_fix = h'_g • Place.fin w_fix := rfl
        rwa [hsmul_eq] at hs_M
      symm
      refine Subgroup.eq_of_le_of_card_ge hle_stab ?_
      have hc_M' := Place.card_stabilizer M' (Place.fin w_fix)
      change Nat.card (MulAction.stabilizer Gal(L/M') (Place.fin w_fix)) =
        (Place.fin w_fix).relDeg (inc eM'L) at hc_M'
      rw [Nat.card_zpowers, hord_h'g, hc_M', FinPlace.relDeg_fin,
        above_relE_eq_one_of_relF_sum eM'L v' hdegM'L hw_fix_M', one_mul, hw_relF_M'L]
    obtain ⟨h'_g, hh'_g_H', hord_h'g, hstab_w_M'⟩ := hstab_M'
    obtain ⟨hu'₀_mem, hu'₀_relF, hw_relF_E'L, hΦ'_mem, hΦ'_surj, hΦ'_eq_u'₀, hfree_M', _⟩ :=
      T'.fixed_frob_orbit_decomposition v' hdegM'L w_fix hw_fix_M' r' hr'_pos
        hw_relF_M'L h'_g hh'_g_H' hord_h'g hstab_w_M'
    let := incAlg T.eKL
    let Φ : Gal(L/K) → FinPlace E := fun τ => (τ • w_fix).comap (inc T.eEL)
    let Φ' : Gal(L/K) → FinPlace E' := fun τ => (τ • w_fix).comap (inc eE'L)
    have hρ_Φ' : ∀ τ : Gal(L/K), ρ (Φ' τ) = Φ τ := by
      intro τ
      change ((τ • w_fix).comap (inc eE'L)).comap (inc eEE') = (τ • w_fix).comap (inc T.eEL)
      rw [← FinPlace.comap_comp]
      rfl
    let u₀ : FinPlace E := Φ 1
    let u'₀ : FinPlace E' := Φ' 1
    have hρ_u'₀ : ρ u'₀ = u₀ := hρ_Φ' 1
    have hu'₀_relF_EE' : u'₀.relF (inc eEE') = f := by
      have h1 : w_fix.relF ((inc eE'L).comp (inc eEE')) =
          u'₀.relF (inc eEE') * w_fix.relF (inc eE'L) := by
        rw [FinPlace.relF_comp]
        have hw1 : w_fix.comap (inc eE'L) = u'₀ := by dsimp [u'₀, Φ']; rw [one_smul]
        rw [hw1]
      have hcomp : (inc eE'L).comp (inc eEE') = inc T.eEL := rfl
      rw [hcomp, hw_relF_EL, hw_relF_E'L] at h1
      exact Nat.mul_right_cancel hr'_pos h1.symm
    let S_free := (Artin.above T.eME v).erase u₀
    let S'_free := (Artin.above eM'E' v').erase u'₀
    have hρ_maps_free : ∀ u' ∈ S'_free, ρ u' ∈ S_free := by
      intro u' hu'
      obtain ⟨hu'_ne, hu'_ab⟩ := Finset.mem_erase.mp hu'
      refine Finset.mem_erase.mpr ⟨?_, hρ_above u' hu'_ab⟩
      intro hρ_eq0
      obtain ⟨τ, hτ⟩ := hΦ'_surj u' hu'_ab
      change Φ' τ = u' at hτ
      have hΦ1 : Φ τ = u₀ := by rw [← hρ_Φ' τ, hτ, hρ_eq0]
      have hτ1 : τ = 1 := (hΦ_eq_u₀ τ).mp hΦ1
      rw [hτ1] at hτ
      exact hu'_ne hτ.symm
    have hfib_card_f : ∀ u ∈ S_free, (S'_free.filter (fun u' => ρ u' = u)).card = f := by
      intro u hu
      have hpart :
          (Finset.univ.filter (fun τ : Gal(L/K) => Φ τ = u)) =
            (S'_free.filter (fun u' => ρ u' = u)).biUnion
              (fun u' => Finset.univ.filter (fun τ : Gal(L/K) => Φ' τ = u')) := by
        ext τ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hΦ_u
          have hτ_ne1 : τ ≠ 1 := ((hfree_M u hu).2.2 τ hΦ_u).1
          have hΦ'_ne : Φ' τ ≠ u'₀ := fun h0 => hτ_ne1 ((hΦ'_eq_u'₀ τ).mp h0)
          exact ⟨Φ' τ, ⟨Finset.mem_erase.mpr ⟨hΦ'_ne, hΦ'_mem τ⟩, by rw [hρ_Φ' τ, hΦ_u]⟩, rfl⟩
        · rintro ⟨u', ⟨_, hρu'⟩, hΦ'τ⟩
          rw [← hρ_Φ' τ, hΦ'τ, hρu']
      have hcard_union := congrArg Finset.card hpart
      rw [(hfree_M u hu).2.1, Finset.card_biUnion] at hcard_union
      · have hconst :
            (∑ u' ∈ S'_free.filter (fun u' => ρ u' = u),
              (Finset.univ.filter (fun τ : Gal(L/K) => Φ' τ = u')).card) =
            ∑ _u' ∈ S'_free.filter (fun u' => ρ u' = u), r' := by
          refine Finset.sum_congr rfl fun u' hu' => ?_
          exact (hfree_M' u' (Finset.mem_filter.mp hu').1).2.1
        rw [hconst, Finset.sum_const, smul_eq_mul] at hcard_union
        exact Nat.mul_right_cancel hr'_pos hcard_union.symm
      · intro u₁' _ u₂' _ hne
        refine Finset.disjoint_left.mpr fun τ h1 h2 => ?_
        exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have heul_free_eq : ∀ u' ∈ S'_free,
        (χ.baseChange (inc eEE')).euler u' = χ.euler (ρ u') := by
      intro u' hu'
      obtain ⟨τ, hτ⟩ := hΦ'_surj u' (Finset.mem_of_mem_erase hu')
      change Φ' τ = u' at hτ
      have hτ_E' := ((hfree_M' u' hu').2.2 τ hτ).2
      have hΦ_τ : Φ τ = ρ u' := by rw [← hρ_Φ' τ, hτ]
      have hτ_E := ((hfree_M (ρ u') (hρ_maps_free u' hu')).2.2 τ hΦ_τ).2
      have hχ_ρ : χ.Unramified (ρ u') := hχ (ρ u') (hρ_above u' (Finset.mem_of_mem_erase hu'))
      have hχ'_u' : (χ.baseChange (inc eEE')).Unramified u' := hχ_ρ.baseChange rfl
      have h1 : ((χ.baseChange (inc eEE')).baseChange (inc eE'L)).euler (τ • w_fix) =
          (χ.baseChange (inc eEE')).euler u' := by
        rw [hχ'_u'.euler_baseChange hτ, hτ_E', pow_one]
      have h2 : (χ.baseChange (inc T.eEL)).euler (τ • w_fix) = χ.euler (ρ u') := by
        rw [hχ_ρ.euler_baseChange hΦ_τ, hτ_E, pow_one]
      have hcomp_bc : (χ.baseChange (inc eEE')).baseChange (inc eE'L) =
          χ.baseChange (inc T.eEL) :=
        (CFT.Hecke.baseChange_comp (inc eEE') χ (inc eE'L)).symm
      rw [hcomp_bc] at h1
      exact h1.symm.trans h2
    have hlhs :
        ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).baseChange
          (inc eMM') v').eulerPolynomial =
          (1 - C ((χ.euler u₀ : ℂ) ^ f) * X) *
            ∏ u ∈ S_free, (1 - C (χ.euler u : ℂ) * X ^ r') ^ f := by
      unfold SatakeParameter.eulerPolynomial SatakeParameter.baseChange
        SatakeParameter.pow SatakeParameter.induceUnramifiedHecke SatakeParameter.eigenvalues
      dsimp only
      rw [Multiset.map_bind, Multiset.map_bind, Multiset.prod_bind]
      change (∏ w ∈ (Artin.above T.eME v).attach,
        (((SatakeParameter.nthRootMultiset
          (Units.mk0 (χ.euler w.1 : ℂ) (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ w.1 w.2))))
          (w.1.relF (inc T.eME))
          (FinPlace.relF_pos (inc T.eME) w.1)).map fun α : ℂˣ => α ^ f).map
          fun α : ℂˣ => 1 - C (α : ℂ) * X).prod) = _
      have hterm : ∀ w : {w // w ∈ Artin.above T.eME v},
          (((SatakeParameter.nthRootMultiset
            (Units.mk0 (χ.euler w.1 : ℂ) (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ w.1 w.2))))
            (w.1.relF (inc T.eME))
            (FinPlace.relF_pos (inc T.eME) w.1)).map fun α : ℂˣ => α ^ f).map
            fun α : ℂˣ => 1 - C (α : ℂ) * X).prod =
            if w.1 = u₀ then (1 - C ((χ.euler u₀ : ℂ) ^ f) * X)
            else (1 - C (χ.euler w.1 : ℂ) * X ^ r') ^ f := by
        intro w
        split_ifs with hw0
        · let c_w : ℂˣ := Units.mk0 (χ.euler w.1 : ℂ)
            (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ w.1 w.2)))
          have hrel1 : w.1.relF (inc T.eME) = 1 := hw0 ▸ hu₀_relF
          have hnth1 :
              SatakeParameter.nthRootMultiset c_w (w.1.relF (inc T.eME))
                (FinPlace.relF_pos (inc T.eME) w.1) = {c_w} := by
            let s1 : SatakeParameter (w.1.relF (inc T.eME)) :=
              ⟨SatakeParameter.nthRootMultiset c_w (w.1.relF (inc T.eME))
                (FinPlace.relF_pos (inc T.eME) w.1),
                SatakeParameter.card_nthRootMultiset _ _ _⟩
            let s2 : SatakeParameter (w.1.relF (inc T.eME)) :=
              ⟨{c_w}, by rw [Multiset.card_singleton]; exact hrel1.symm⟩
            have hp : s1.eulerPolynomial = s2.eulerPolynomial := by
              change ((SatakeParameter.nthRootMultiset c_w (w.1.relF (inc T.eME))
                (FinPlace.relF_pos (inc T.eME) w.1)).map
                fun α : ℂˣ => 1 - C (α : ℂ) * X).prod =
                (({c_w} : Multiset ℂˣ).map fun α : ℂˣ => 1 - C (α : ℂ) * X).prod
              rw [SatakeParameter.prod_one_sub_nthRootMultiset, hrel1, pow_one]
              simp
            exact congrArg Subtype.val (SatakeParameter.eulerPolynomial_inj.mp hp)
          rw [hnth1]
          simp [c_w, hw0]
        · have hw_free : w.1 ∈ S_free := Finset.mem_erase.mpr ⟨hw0, w.2⟩
          have hrel_fr : w.1.relF (inc T.eME) = f * r' := (hfree_M w.1 hw_free).1
          let c_w : ℂˣ := Units.mk0 (χ.euler w.1 : ℂ)
            (by exact_mod_cast (χ.euler_ne_zero.mpr (hχ w.1 w.2)))
          have hcongr_nth :
              SatakeParameter.nthRootMultiset c_w (w.1.relF (inc T.eME))
                (FinPlace.relF_pos (inc T.eME) w.1) =
              SatakeParameter.nthRootMultiset c_w (f * r') (Nat.mul_pos hf_pos hr'_pos) := by
            congr 1
          rw [hcongr_nth]
          exact eulerPolynomial_pow_nthRootMultiset_mul c_w hf_pos hr'_pos
      rw [Finset.prod_congr rfl (fun w _ => hterm w),
        Finset.prod_attach (Artin.above T.eME v)
          (fun w => if w = u₀ then 1 - C ((χ.euler u₀ : ℂ) ^ f) * X
            else (1 - C (χ.euler w : ℂ) * X ^ r') ^ f),
        ← Finset.insert_erase hu₀_mem,
        Finset.prod_insert (Finset.notMem_erase u₀ _), ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun u hu => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hu).1]
    have hrhs :
        (SatakeParameter.induceUnramifiedHecke eM'E' (χ.baseChange (inc eEE')) v'
          hdegE' hχ').eulerPolynomial =
          (1 - C ((χ.euler u₀ : ℂ) ^ f) * X) *
            ∏ u ∈ S_free, (1 - C (χ.euler u : ℂ) * X ^ r') ^ f := by
      rw [SatakeParameter.eulerPolynomial_induceUnramifiedHecke,
        ← Finset.insert_erase hu'₀_mem,
        Finset.prod_insert (Finset.notMem_erase u'₀ _), hu'₀_relF, pow_one]
      have heul0 : ((χ.baseChange (inc eEE')).euler u'₀ : ℂ) = (χ.euler u₀ : ℂ) ^ f := by
        have h1 := (hχ u₀ hu₀_mem).euler_baseChange hρ_u'₀
        rw [hu'₀_relF_EE'] at h1
        exact_mod_cast h1
      rw [heul0]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to hρ_maps_free]
      refine Finset.prod_congr rfl fun u hu => ?_
      have hconst :
          (∏ u' ∈ S'_free.filter (fun u' => ρ u' = u),
            (1 - C ((χ.baseChange (inc eEE')).euler u' : ℂ) * X ^ u'.relF (inc eM'E'))) =
          ∏ _u' ∈ S'_free.filter (fun u' => ρ u' = u),
            (1 - C (χ.euler u : ℂ) * X ^ r') := by
        refine Finset.prod_congr rfl fun u' hu' => ?_
        obtain ⟨hu'_free, hρu'⟩ := Finset.mem_filter.mp hu'
        rw [heul_free_eq u' hu'_free, hρu', (hfree_M' u' hu'_free).1]
      rw [hconst, Finset.prod_const, hfib_card_f u hu]
    exact hlhs.trans hrhs.symm

/-! ### Section 3: Direct Inert-Place Dominance-and-Rigidity Theorems Across All Four Families -/

private theorem cast_pow_eq {m n : ℕ} (h : m = n) (a : SatakeParameter m) (ℓ : ℕ) :
    (a.cast h).pow ℓ = (a.pow ℓ).cast h := rfl

private theorem satakeDet_cast_eq {m n : ℕ} (h : m = n) (a : SatakeParameter m) :
    satakeDet (a.cast h) = satakeDet a := rfl

private theorem satakePowerTrace_cast_eq {m n : ℕ} (h : m = n) (a : SatakeParameter m) (j : ℕ) :
    satakePowerTrace (a.cast h) j = satakePowerTrace a j := rfl

private theorem satake_cast_inj {m n : ℕ} (h : m = n) {a b : SatakeParameter m} :
    a.cast h = b.cast h ↔ a = b := by
  rw [← SatakeParameter.eulerPolynomial_inj, ← SatakeParameter.eulerPolynomial_inj,
    SatakeParameter.eulerPolynomial_cast, SatakeParameter.eulerPolynomial_cast]

/-- Transfer dominance and rigidity across a rank equality `h : m = p` whenever
`A.eulerPolynomial = S.eulerPolynomial`. -/
private theorem transfer_dominance_and_rigidity_cast
    {m n ℓ : ℕ} (h : m = n) (A B : SatakeParameter n) (S : SatakeParameter m)
    (hpoly : A.eulerPolynomial = S.eulerPolynomial)
    (hpow : B.pow ℓ = A.pow ℓ) (hdet : satakeDet B = satakeDet A)
    (hdom : ∀ B' : SatakeParameter m,
      B'.pow ℓ = S.pow ℓ → satakeDet B' = satakeDet S →
        (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace S j‖ ^ 2 ≤ ‖satakePowerTrace B' j‖ ^ 2) ∧
        ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B' j‖ ^ 2 = ‖satakePowerTrace S j‖ ^ 2) ↔
          B' = S)) :
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A j‖ ^ 2) ↔ B = A) := by
  have hAS : A = S.cast h := by
    rw [← SatakeParameter.eulerPolynomial_inj, SatakeParameter.eulerPolynomial_cast]
    exact hpoly
  let B' : SatakeParameter m := B.cast h.symm
  have hB'_cast : B'.cast h = B := by
    apply Subtype.ext; rfl
  have hpow' : B'.pow ℓ = S.pow ℓ := by
    rw [← satake_cast_inj h, ← cast_pow_eq, hB'_cast, hpow, hAS, cast_pow_eq]
  have hdet' : satakeDet B' = satakeDet S := by
    change satakeDet B = satakeDet S
    rw [hdet, hAS, satakeDet_cast_eq]
  obtain ⟨hd, hr⟩ := hdom B' hpow' hdet'
  have htrA : ∀ j, satakePowerTrace A j = satakePowerTrace S j := by
    intro j; rw [hAS, satakePowerTrace_cast_eq]
  have htrB : ∀ j, satakePowerTrace B' j = satakePowerTrace B j := fun _ => rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [htrA j]; exact hd j hj
  · simp only [htrA, ← htrB]
    rw [hr]
    constructor
    · intro hEq; rw [← hB'_cast, hEq, hAS]
    · intro hEq; rw [← satake_cast_inj h, hB'_cast, hEq, hAS]

/-- **Family 1A (`r₀ = 2, m = 2`, all odd primes `p ≥ 5`)**:
At any unramified base place `v` of `L / M` where `v_K ∈ Artin.above T.eMK v` has
`v_K.relF (inc T.eMK) = 2` and `((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1`, let
`A_v = (induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME`. Any `B : SatakeParameter p`
with `B.pow 2 = A_v.pow 2` and `satakeDet B = satakeDet A_v` satisfies
`‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2` for all `j ≥ 1`, with equality across
`j ≥ 1` if and only if `B = A_v`. -/
theorem inert_dominance_and_rigidity_relF_two_quadratic
    (T : MetacyclicTower p d M K E L) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₂ : v_K.relF (inc T.eMK) = 2)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : SatakeParameter p)
    (hpow : B.pow 2 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 2)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨α₀, aPos, aNeg, hα₀, hdeg_arith, hpoly⟩ :=
    T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_quadratic v hdegL hdegE hv_K
      (by omega) χ hχ σ₀ hσ₀_ne hrel2
  rw [hr₂] at hdeg_arith hpoly
  refine transfer_dominance_and_rigidity_cast hdeg_arith _ B
    (dihedralQuadraticInertSatake α₀ aPos aNeg) ?_ hpow hdet
    (fun B' hp' hd' => dihedralQuadratic_satake_dominance_and_rigidity α₀ hα₀ aPos aNeg B' hp' hd')
  rw [SatakeParameter.eulerPolynomial_cast, hpoly,
    eulerPolynomial_dihedralQuadraticInertSatake]

/-- **Family 1B (`r₀ = 2, m = 3`, all odd primes `p ≥ 5`)**:
At any unramified base place `v` of `L / M` where `v_K ∈ Artin.above T.eMK v` has
`v_K.relF (inc T.eMK) = 2` and `((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1`, let
`A_v = (induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME`. Any `B : SatakeParameter p`
with `B.pow 2 = A_v.pow 2` and `satakeDet B = satakeDet A_v` satisfies dominance and rigidity. -/
theorem inert_dominance_and_rigidity_relF_two_cubic
    (T : MetacyclicTower p d M K E L) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₂ : v_K.relF (inc T.eMK) = 2)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1)
    (B : SatakeParameter p)
    (hpow : B.pow 2 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 2)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨α₀, n0, n1, n2, hα₀, hdeg_arith, hpoly⟩ :=
    T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_cubic v hdegL hdegE hv_K
      (by omega) χ hχ σ₀ hσ₀_ne hrel3
  rw [hr₂] at hdeg_arith hpoly
  refine transfer_dominance_and_rigidity_cast hdeg_arith _ B
    (dihedralCubicInertSatake α₀ n0 n1 n2) ?_ hpow hdet
    (fun B' hp' hd' => dihedralCubic_satake_dominance_and_rigidity α₀ hα₀ n0 n1 n2 B' hp' hd')
  rw [SatakeParameter.eulerPolynomial_cast, hpoly,
    eulerPolynomial_dihedralCubicInertSatake]

/-- **Family 2 (`r₀ = 3, m = 2`, all primes `p ≡ 1 (mod 3)`)**:
At any unramified base place `v` of `L / M` where `v_K ∈ Artin.above T.eMK v` has
`v_K.relF (inc T.eMK) = 3` and `((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1`, let
`A_v = (induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME`. Any `B : SatakeParameter p`
with `B.pow 3 = A_v.pow 3` and `satakeDet B = satakeDet A_v` satisfies dominance and rigidity. -/
theorem inert_dominance_and_rigidity_relF_three_quadratic
    (T : MetacyclicTower p d M K E L) (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v_K : FinPlace K} (hv_K : v_K ∈ Artin.above T.eMK v)
    (hr₃ : v_K.relF (inc T.eMK) = 3)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : SatakeParameter p)
    (hpow : B.pow 3 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 3)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨α₀, aPos, aNeg, hα₀, hdeg_arith, hpoly⟩ :=
    T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_quadratic v hdegL hdegE hv_K
      (by omega) χ hχ σ₀ hσ₀_ne hrel2
  rw [hr₃] at hdeg_arith hpoly
  refine transfer_dominance_and_rigidity_cast hdeg_arith _ B
    (metacyclicCubicQuadraticInertSatake α₀ aPos aNeg) ?_ hpow hdet
    (fun B' hp' hd' =>
      metacyclicCubicQuadratic_satake_dominance_and_rigidity α₀ hα₀ aPos aNeg B' hp' hd')
  rw [SatakeParameter.eulerPolynomial_cast, hpoly,
    eulerPolynomial_metacyclicCubicQuadraticInertSatake]

/-- **Family 3A (`p = 5, d = 4, F_{20}, m = 2`)** along the quadratic step `K_0 → M`
(`[K_0 : M] = 2`, `v_{K_0}.relF = 2`, covering both `v_K.relF = 2` and `v_K.relF = 4`, `ξ = ±1`). -/
theorem inert_dominance_and_rigidity_frobenius20_quadratic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v₀ : FinPlace K₀} (hv₀ : v₀ ∈ Artin.above eMK₀ v)
    (hv₀_inert : v₀.relF (inc eMK₀) = 2)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : SatakeParameter 5)
    (hpow : B.pow 2 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 2)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨v_K, hv_K_K₀⟩ := exists_finPlace_above_sub eK₀K v₀
  have hv_K : v_K ∈ Artin.above T.eMK v := by
    have hcomp : (inc eK₀K).comp (inc eMK₀) = inc T.eMK := rfl
    rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above eK₀K v₀).mp hv_K_K₀]
    exact (Artin.mem_above eMK₀ v).mp hv₀
  have hrelF_two_or_four : v_K.relF (inc T.eMK) = 2 ∨ v_K.relF (inc T.eMK) = 4 := by
    have hmul_relF : v_K.relF (inc T.eMK) = 2 * v_K.relF (inc eK₀K) := by
      have hcomp : (inc eK₀K).comp (inc eMK₀) = inc T.eMK := rfl
      rw [← hcomp, FinPlace.relF_comp, (Artin.mem_above eK₀K v₀).mp hv_K_K₀, hv₀_inert]
    have hle4 : v_K.relF (inc T.eMK) ≤ 4 := by
      have hsumK := (above_relF_sum_of_tower_unramified T.eMK T.eKL v
        ((Subsingleton.elim (T.eMK.trans T.eKL) T.eML).symm ▸ hdegL)).2
      rw [T.finrank_MK] at hsumK
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_K).trans hsumK.le
    have hpos : 0 < v_K.relF (inc eK₀K) := FinPlace.relF_pos (inc eK₀K) v_K
    omega
  rcases hrelF_two_or_four with hr₂ | hr₄
  · exact T.inert_dominance_and_rigidity_relF_two_quadratic v hdegL hdegE hv_K hr₂
      χ hχ σ₀ hσ₀_ne hrel2 B hpow hdet
  · obtain ⟨α₀, aPos, aNeg, hα₀, hdeg_arith, hpoly⟩ :=
      T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_quadratic v hdegL hdegE hv_K
        (by omega) χ hχ σ₀ hσ₀_ne hrel2
    rw [hr₄] at hdeg_arith hpoly
    have hcases : (aPos = 1 ∧ aNeg = 0) ∨ (aPos = 0 ∧ aNeg = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine transfer_dominance_and_rigidity_cast (by norm_num : (2 * 1 + 1) + 2 * 1 = 5) _ B
        (dihedralQuadraticInertSatake α₀ 1 1) ?_ hpow hdet
        (fun B' hp' hd' => dihedralQuadratic_satake_dominance_and_rigidity α₀ hα₀ 1 1 B' hp' hd')
      rw [SatakeParameter.eulerPolynomial_cast, hpoly, pow_one, pow_zero, mul_one,
        eulerPolynomial_dihedralQuadratic_one_one]
    · refine transfer_dominance_and_rigidity_cast rfl _ B
        (frobenius20QuadraticInertSatake α₀) ?_ hpow hdet
        (fun B' hp' hd' => frobenius20Quadratic_satake_dominance_and_rigidity α₀ hα₀ B' hp' hd')
      rw [SatakeParameter.eulerPolynomial_cast, hpoly, pow_zero, pow_one, mul_one,
        eulerPolynomial_frobenius20QuadraticInertSatake]

/-- **Family 3B (`p = 5, d = 4, F_{20}, m = 3`)** along the quadratic step `K_0 → M`
(`[K_0 : M] = 2`, `v_{K_0}.relF = 2`, covering both `v_K.relF = 2` and `v_K.relF = 4`,
`ξ ∈ {1, ω, ω²}`). -/
theorem inert_dominance_and_rigidity_frobenius20_cubic
    (T : MetacyclicTower 5 4 M K E L)
    {K₀ : IntermediateField ℚ ℂ} [NumberField K₀]
    (eMK₀ : M ≤ K₀) (eK₀K : K₀ ≤ K)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v₀ : FinPlace K₀} (hv₀ : v₀ ∈ Artin.above eMK₀ v)
    (hv₀_inert : v₀.relF (inc eMK₀) = 2)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel3 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 3 = 1)
    (B : SatakeParameter 5)
    (hpow : B.pow 2 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 2)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨v_K, hv_K_K₀⟩ := exists_finPlace_above_sub eK₀K v₀
  have hv_K : v_K ∈ Artin.above T.eMK v := by
    have hcomp : (inc eK₀K).comp (inc eMK₀) = inc T.eMK := rfl
    rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above eK₀K v₀).mp hv_K_K₀]
    exact (Artin.mem_above eMK₀ v).mp hv₀
  have hrelF_two_or_four : v_K.relF (inc T.eMK) = 2 ∨ v_K.relF (inc T.eMK) = 4 := by
    have hmul_relF : v_K.relF (inc T.eMK) = 2 * v_K.relF (inc eK₀K) := by
      have hcomp : (inc eK₀K).comp (inc eMK₀) = inc T.eMK := rfl
      rw [← hcomp, FinPlace.relF_comp, (Artin.mem_above eK₀K v₀).mp hv_K_K₀, hv₀_inert]
    have hle4 : v_K.relF (inc T.eMK) ≤ 4 := by
      have hsumK := (above_relF_sum_of_tower_unramified T.eMK T.eKL v
        ((Subsingleton.elim (T.eMK.trans T.eKL) T.eML).symm ▸ hdegL)).2
      rw [T.finrank_MK] at hsumK
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_K).trans hsumK.le
    have hpos : 0 < v_K.relF (inc eK₀K) := FinPlace.relF_pos (inc eK₀K) v_K
    omega
  rcases hrelF_two_or_four with hr₂ | hr₄
  · exact T.inert_dominance_and_rigidity_relF_two_cubic v hdegL hdegE hv_K hr₂
      χ hχ σ₀ hσ₀_ne hrel3 B hpow hdet
  · obtain ⟨α₀, n0, n1, n2, hα₀, hdeg_arith, hpoly⟩ :=
      T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_cubic v hdegL hdegE hv_K
        (by omega) χ hχ σ₀ hσ₀_ne hrel3
    rw [hr₄] at hdeg_arith hpoly
    have hcases : (n0 = 1 ∧ n1 = 0 ∧ n2 = 0) ∨
        (n0 = 0 ∧ n1 = 1 ∧ n2 = 0) ∨
        (n0 = 0 ∧ n1 = 0 ∧ n2 = 1) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine transfer_dominance_and_rigidity_cast (by norm_num : (2 * 1 + 1) + 2 * 1 = 5) _ B
        (dihedralQuadraticInertSatake α₀ 1 1) ?_ hpow hdet
        (fun B' hp' hd' => dihedralQuadratic_satake_dominance_and_rigidity α₀ hα₀ 1 1 B' hp' hd')
      rw [SatakeParameter.eulerPolynomial_cast, hpoly]
      simp only [pow_zero, pow_one, mul_one]
      exact (eulerPolynomial_dihedralQuadratic_one_one α₀).symm
    · refine transfer_dominance_and_rigidity_cast rfl _ B
        (frobenius20CubicInertSatake α₀ unitOmega) ?_ hpow hdet
        (fun B' hp' hd' =>
          frobenius20Cubic_satake_dominance_and_rigidity α₀ unitOmega hα₀ (Or.inl rfl) B' hp' hd')
      have hω4 : ((unitOmega : ℂˣ) : ℂ) ^ 4 = omegaComplex := by
        rw [coe_unitOmega]
        calc omegaComplex ^ 4 = omegaComplex ^ 3 * omegaComplex := by ring
          _ = omegaComplex := by rw [omegaComplex_cube, one_mul]
      rw [SatakeParameter.eulerPolynomial_cast, hpoly]
      simp only [pow_zero, pow_one, mul_one]
      rw [eulerPolynomial_frobenius20CubicInertSatake, hω4]
    · refine transfer_dominance_and_rigidity_cast rfl _ B
        (frobenius20CubicInertSatake α₀ (unitOmega ^ 2)) ?_ hpow hdet
        (fun B' hp' hd' =>
          frobenius20Cubic_satake_dominance_and_rigidity α₀ (unitOmega ^ 2) hα₀
            (Or.inr rfl) B' hp' hd')
      have hω8 : (((unitOmega ^ 2 : ℂˣ) : ℂ)) ^ 4 = omegaComplex ^ 2 := by
        rw [Units.val_pow_eq_pow_val, coe_unitOmega]
        calc (omegaComplex ^ 2) ^ 4 = (omegaComplex ^ 3) ^ 2 * omegaComplex ^ 2 := by ring
          _ = omegaComplex ^ 2 := by rw [omegaComplex_cube]; ring
      rw [SatakeParameter.eulerPolynomial_cast, hpoly]
      simp only [pow_zero, pow_one, mul_one]
      rw [eulerPolynomial_frobenius20CubicInertSatake, hω8]

/-- **Family 4 (`p = 7, d = 6, AGL_1(𝔽_7), m = 2`)** along the quadratic step `K_1 → M`
(`K_1 = K^{C_3}`, `[K_1 : M] = 2`, `[K : K_1] = 3`, `v_{K_1}.relF = 2`, covering both
`v_K.relF = 2` and `v_K.relF = 6`, `ξ = ±1`). -/
theorem inert_dominance_and_rigidity_agl1Seven_quadratic
    (T : MetacyclicTower 7 6 M K E L)
    {K₁ : IntermediateField ℚ ℂ} [NumberField K₁]
    (eMK₁ : M ≤ K₁) (eK₁K : K₁ ≤ K)
    (hfinrank_K₁K : letI := incAlg eK₁K; Module.finrank K₁ K = 3)
    (v : FinPlace M)
    (hdegL : letI := incAlg T.eML
      ∑ w ∈ Artin.above T.eML v, w.relF (inc T.eML) = Module.finrank M L)
    (hdegE : letI := incAlg T.eME
      ∑ u ∈ Artin.above T.eME v, u.relF (inc T.eME) = Module.finrank M E)
    {v₁ : FinPlace K₁} (hv₁ : v₁ ∈ Artin.above eMK₁ v)
    (hv₁_inert : v₁.relF (inc eMK₁) = 2)
    (χ : CFT.Hecke E) (hχ : ∀ u ∈ Artin.above T.eME v, χ.Unramified u)
    (σ₀ : letI := incAlg T.eKL; Gal(L/K)) (hσ₀_ne : σ₀ ≠ 1)
    (hrel2 : letI := incAlg T.eKL
      let χL := χ.baseChange (inc T.eEL)
      ((χL.baseChange σ₀.toRingHom) * χL⁻¹) ^ 2 = 1)
    (B : SatakeParameter 7)
    (hpow : B.pow 2 =
      ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME).pow 2)
    (hdet : satakeDet B =
      satakeDet ((SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME)) :
    let A_v := (SatakeParameter.induceUnramifiedHecke T.eME χ v hdegE hχ).cast T.finrank_ME
    (∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace A_v j‖ ^ 2 ≤ ‖satakePowerTrace B j‖ ^ 2) ∧
      ((∀ j : ℕ, 1 ≤ j → ‖satakePowerTrace B j‖ ^ 2 = ‖satakePowerTrace A_v j‖ ^ 2) ↔
        B = A_v) := by
  obtain ⟨v_K, hv_K_K₁⟩ := exists_finPlace_above_sub eK₁K v₁
  have hv_K : v_K ∈ Artin.above T.eMK v := by
    have hcomp : (inc eK₁K).comp (inc eMK₁) = inc T.eMK := rfl
    rw [Artin.mem_above, ← hcomp, FinPlace.comap_comp, (Artin.mem_above eK₁K v₁).mp hv_K_K₁]
    exact (Artin.mem_above eMK₁ v).mp hv₁
  have hrelF_two_or_six : v_K.relF (inc T.eMK) = 2 ∨ v_K.relF (inc T.eMK) = 6 := by
    have hmul_relF : v_K.relF (inc T.eMK) = 2 * v_K.relF (inc eK₁K) := by
      have hcomp : (inc eK₁K).comp (inc eMK₁) = inc T.eMK := rfl
      rw [← hcomp, FinPlace.relF_comp, (Artin.mem_above eK₁K v₁).mp hv_K_K₁, hv₁_inert]
    have hK₁L : eK₁K.trans T.eKL = eK₁K.trans T.eKL := rfl
    have hdegK₁L : (letI := incAlg (eK₁K.trans T.eKL)
        ∑ w ∈ Artin.above (eK₁K.trans T.eKL) v₁, w.relF (inc (eK₁K.trans T.eKL)) =
          Module.finrank K₁ L) := by
      have hEq : eMK₁.trans (eK₁K.trans T.eKL) = T.eML := Subsingleton.elim _ _
      exact above_unramified_relF_sum_subextension eMK₁ (eK₁K.trans T.eKL) v (hEq.symm ▸ hdegL) hv₁
    have hsumK₁K := (above_relF_sum_of_tower_unramified eK₁K T.eKL v₁ hdegK₁L).2
    rw [hfinrank_K₁K] at hsumK₁K
    have hr_le3 : v_K.relF (inc eK₁K) ≤ 3 :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_K_K₁).trans hsumK₁K.le
    have hpos : 0 < v_K.relF (inc eK₁K) := FinPlace.relF_pos (inc eK₁K) v_K
    have hnot2 : v_K.relF (inc eK₁K) ≠ 2 := by
      intro h2
      let := incAlg eK₁K
      have : IsGalois K₁ K := by
        have : letI := incAlg (eMK₁.trans eK₁K); IsGalois M K := T.galMK
        exact tower_isGalois_top eMK₁ eK₁K
      have hcard_ab := FinPlace.card_above_mul_relDeg ((Artin.mem_above eK₁K v₁).mp hv_K_K₁)
      have he1 : v_K.relE (inc eK₁K) = 1 :=
        (above_relF_sum_of_tower_unramified eK₁K T.eKL v₁ hdegK₁L).1 v_K hv_K_K₁
      rw [show algebraMap ↥K₁ ↥K = inc eK₁K from rfl,
        FinPlace.relDeg_fin, he1, one_mul, h2, hfinrank_K₁K] at hcard_ab
      omega
    omega
  rcases hrelF_two_or_six with hr₂ | hr₆
  · exact T.inert_dominance_and_rigidity_relF_two_quadratic v hdegL hdegE hv_K hr₂
      χ hχ σ₀ hσ₀_ne hrel2 B hpow hdet
  · obtain ⟨α₀, aPos, aNeg, hα₀, hdeg_arith, hpoly⟩ :=
      T.eulerPolynomial_induceUnramifiedHecke_of_relF_ge_two_quadratic v hdegL hdegE hv_K
        (by omega) χ hχ σ₀ hσ₀_ne hrel2
    rw [hr₆] at hdeg_arith hpoly
    have hcases : (aPos = 1 ∧ aNeg = 0) ∨ (aPos = 0 ∧ aNeg = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine transfer_dominance_and_rigidity_cast
        (by norm_num : (2 * 1 + 1) + 2 * 1 + 2 * 1 = 7) _ B
        (dihedralCubicInertSatake α₀ 1 1 1) ?_ hpow hdet
        (fun B' hp' hd' => dihedralCubic_satake_dominance_and_rigidity α₀ hα₀ 1 1 1 B' hp' hd')
      rw [SatakeParameter.eulerPolynomial_cast, hpoly, pow_one, pow_zero, mul_one,
        eulerPolynomial_dihedralCubic_one_one_one]
    · refine transfer_dominance_and_rigidity_cast rfl _ B
        (agl1SevenQuadraticInertSatake α₀) ?_ hpow hdet
        (fun B' hp' hd' => agl1SevenQuadratic_satake_dominance_and_rigidity α₀ hα₀ B' hp' hd')
      rw [SatakeParameter.eulerPolynomial_cast, hpoly, pow_zero, pow_one, mul_one,
        eulerPolynomial_agl1SevenQuadraticInertSatake]

end MetacyclicTower

end TruthMines.NonNormalPrimeAutomorphicInduction

end
