/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Serre Uniformity, Galois Image Barriers, and Complex-Multiplication Obstructions

This module reproduces the verbatim definitions and `Statement` of Alpöge's
`SerreUniformityQuestion.lean` and proves pure-kernel structural theorems, Galois-image
torsion/isogeny exclusions, `SL(2, ZMod p)` commutator perfection, `PeriodPair` scaling
and non-CM lattice obstructions, and cross-regime reductions:

1. **Exact `SL(2, ZMod p)` / `GL(2, ZMod p)` Galois-Action Barriers**:
   - `sl2_no_nonzero_fixed_vector` and `sl2_no_invariant_line`: for `2 ≤ p`, `SL(2, ZMod p)`
     has no nonzero fixed vector in `(Fin 2 → ZMod p)`, and for prime `p` it acts
     irreducibly (no invariant 1-dimensional subspace).
   - `containsSpecialLinear_implies_no_rational_p_torsion` and
     `containsSpecialLinear_implies_no_rational_p_isogeny`: unconditional exclusion of
     `F`-rational `p`-torsion points and `F`-rational cyclic `p`-isogenies whenever
     `ContainsSpecialLinear W p` holds.
   - `sl2_perfect_of_prime_five_le`: pure-kernel proof via Whitehead's transvection-diagonal
     identities and `[diag(2, 2⁻¹), E_ij(c)]` commutators that `SL(2, ZMod p)` is generated
     by elementary transvections and equals its own commutator subgroup for all primes `p ≥ 5`.
   - `full_implies_containsSpecialLinear_and_det_surjective` and
     `det_proper_subgroup_blocks_full`: exact determinant-surjectivity criterion showing why
     `¬ (p : ℤ) ∣ discr F` is load-bearing whenever `F ∩ ℚ(ζ_p) ≠ ℚ`.

2. **Non-CM Lattice Quadratic-Order Obstruction and Infinite `j = 1728` Counterexample Family**:
   - `cm_multiplier_quadratic_order`: any lattice endomorphism `α` of `L : PeriodPair`
     satisfies a monic quadratic equation `α^2 - t * α + n = 0` over `ℤ`, with `t^2 - 4 * n < 0`
     whenever `α ∉ ℝ`.
   - `gaussianPeriodPair_g₃_eq_zero` and `gaussianPeriodPair_g₂_re_pos`: pure-kernel proof
     (without `q`-expansions or `π`) via 4-fold symmetry and telescoping `∑ 1/m² ≤ 7/4` that
     `gaussianPeriodPair` (`ω₁ = 1, ω₂ = I`) satisfies `g₃ = 0` and `g₂.re > 0` (hence `g₂ ≠ 0`).
   - `j1728_family_fails_withoutComplexMultiplication`: for every nonzero `a : ℚ`, the
     elliptic curve `y² = x³ + a x` satisfies `W.IsElliptic` (`Δ ≠ 0`) and fails
     `WithoutComplexMultiplication W`.

3. **Rational Specialization and Torsion-Prime Exclusion**:
   - `strongUniformity_implies_serreUniformityRatAbove` and
     `serreUniformity_implies_serreUniformityRatAbove`: unconditional deduction of
     `SerreUniformityRatAbove` from `StrongUniformity` and `SerreUniformity` at `F = ℚ`.
   - `largeImageAbove_implies_rational_torsion_prime_bound`: unconditional prime bound
     `p ≤ c * finrank ℚ F ^ 4` on `F`-rational torsion and isogenies for non-CM curves.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.SerreUniformityAndTorsionBarriers

namespace SerreUniformityQuestion

section

open NumberField IsDedekindDomain Module WeierstrassCurve Matrix Real

open scoped Classical MatrixGroups

namespace GaloisImages

variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def arithmeticAction (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
    ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)

end GaloisImages

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open NumberField Module WeierstrassCurve

open scoped Classical

def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

section

open WeierstrassCurve Polynomial

open scoped Classical

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

end

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
    WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
      c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)

def Statement : Prop :=
  LargeImageAbove (2 ^ 2 ^ 2 ^ 20) ∧
  StrongUniformity ∧
  SerreUniformity ∧
  SerreUniformityRatAbove (2 ^ 2 ^ 161)

end SerreUniformityQuestion

/-! ### Section 1: `SL(2, ZMod p)` / `GL(2, ZMod p)` Action, Perfection, and Torsion/Isogeny Barriers -/

section SL2Barriers

open Matrix WeierstrassCurve
open scoped Classical MatrixGroups

/-- Upper triangular elementary transvection `![![1, a], ![0, 1]]` in `SL(2, R)`. -/
def transvectionU {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower triangular elementary transvection `![![1, 0], ![a, 1]]` in `SL(2, R)`. -/
def transvectionL {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  ⟨!![1, 0; a, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal element `![![u, 0], ![0, u⁻¹]]` in `SL(2, R)` for `u : Rˣ`. -/
def diagSL {R : Type*} [CommRing R] (u : Rˣ) : SL(2, R) :=
  ⟨!![(u : R), 0; 0, ((u⁻¹ : Rˣ) : R)], by simp [Matrix.det_fin_two]⟩

@[simp] lemma transvectionU_mul {R : Type*} [CommRing R] (a b : R) :
    transvectionU a * transvectionU b = transvectionU (a + b) := by
  ext i j
  change ((transvectionU a).1 * (transvectionU b).1) i j = (transvectionU (a + b)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [transvectionU, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp] lemma transvectionL_mul {R : Type*} [CommRing R] (a b : R) :
    transvectionL a * transvectionL b = transvectionL (a + b) := by
  ext i j
  change ((transvectionL a).1 * (transvectionL b).1) i j = (transvectionL (a + b)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [transvectionL, Matrix.mul_apply, Fin.sum_univ_two]

lemma transvectionU_zero {R : Type*} [CommRing R] : transvectionU (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionU]

lemma transvectionL_zero {R : Type*} [CommRing R] : transvectionL (0 : R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [transvectionL]

lemma transvectionU_inv {R : Type*} [CommRing R] (a : R) :
    (transvectionU a)⁻¹ = transvectionU (-a) := by
  apply inv_eq_of_mul_eq_one_right
  simp [transvectionU_zero]

lemma transvectionL_inv {R : Type*} [CommRing R] (a : R) :
    (transvectionL a)⁻¹ = transvectionL (-a) := by
  apply inv_eq_of_mul_eq_one_right
  simp [transvectionL_zero]

lemma diagSL_inv {R : Type*} [CommRing R] (u : Rˣ) :
    (diagSL u)⁻¹ = diagSL u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  change ((diagSL u).1 * (diagSL u⁻¹).1) i j = (1 : SL(2, R)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two]

/-- Commutator identity `[diagSL u, transvectionU c] = transvectionU ((u^2 - 1) * c)`. -/
lemma commutator_diagSL_transvectionU {R : Type*} [CommRing R] (u : Rˣ) (c : R) :
    diagSL u * transvectionU c * (diagSL u)⁻¹ * (transvectionU c)⁻¹ =
      transvectionU (((u : R) ^ 2 - 1) * c) := by
  rw [diagSL_inv, transvectionU_inv]
  ext i j
  change (((diagSL u).1 * (transvectionU c).1 * (diagSL u⁻¹).1) * (transvectionU (-c)).1) i j =
    (transvectionU (((u : R) ^ 2 - 1) * c)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, transvectionU, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf

/-- Commutator identity `[diagSL u⁻¹, transvectionL c] = transvectionL ((u^2 - 1) * c)`. -/
lemma commutator_diagSL_transvectionL {R : Type*} [CommRing R] (u : Rˣ) (c : R) :
    diagSL u⁻¹ * transvectionL c * (diagSL u⁻¹)⁻¹ * (transvectionL c)⁻¹ =
      transvectionL (((u : R) ^ 2 - 1) * c) := by
  rw [diagSL_inv, inv_inv, transvectionL_inv]
  ext i j
  change (((diagSL u⁻¹).1 * (transvectionL c).1 * (diagSL u).1) * (transvectionL (-c)).1) i j =
    (transvectionL (((u : R) ^ 2 - 1) * c)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, transvectionL, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf

/-- Whitehead identity: `diagSL u` is a product of 6 elementary transvections. -/
lemma diagSL_eq_transvections {R : Type*} [CommRing R] (u : Rˣ) :
    diagSL u =
      transvectionU (u : R) * transvectionL (-((u⁻¹ : Rˣ) : R)) * transvectionU (u : R) *
        transvectionU (-1 : R) * transvectionL (1 : R) * transvectionU (-1 : R) := by
  ext i j
  change (diagSL u).1 i j =
    ((transvectionU (u : R)).1 * (transvectionL (-((u⁻¹ : Rˣ) : R))).1 * (transvectionU (u : R)).1 *
      (transvectionU (-1 : R)).1 * (transvectionL (1 : R)).1 * (transvectionU (-1 : R)).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, transvectionU, transvectionL, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `p ≥ 2`, `SL(2, ZMod p)` has no nonzero fixed vector in `Fin 2 → ZMod p`. -/
theorem sl2_no_nonzero_fixed_vector {p : ℕ} (hp : 2 ≤ p) (v : Fin 2 → ZMod p)
    (hv : ∀ g : SL(2, ZMod p), g.1 *ᵥ v = v) : v = 0 := by
  have : NeZero p := ⟨by omega⟩
  have h1 : (transvectionU (1 : ZMod p)).1 *ᵥ v = v := hv (transvectionU 1)
  have h2 : (transvectionL (1 : ZMod p)).1 *ᵥ v = v := hv (transvectionL 1)
  have hv1 : v 1 = 0 := by
    have := congr_fun h1 0
    simp [transvectionU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact this
  have hv0 : v 0 = 0 := by
    have := congr_fun h2 1
    simp [transvectionL, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact this
  ext i
  fin_cases i <;> simp [hv0, hv1]

/-- For prime `p`, `SL(2, ZMod p)` has no invariant 1-dimensional subspace in `Fin 2 → ZMod p`. -/
theorem sl2_no_invariant_line {p : ℕ} [Fact p.Prime] (v : Fin 2 → ZMod p) (hv : v ≠ 0) :
    ∃ g : SL(2, ZMod p), ∀ c : ZMod p, g.1 *ᵥ v ≠ c • v := by
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      ext i
      fin_cases i <;> simp [h0, hv1]
    refine ⟨transvectionL 1, fun c hc => ?_⟩
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp [transvectionL, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv1] at h0 h1
    have hc1 : c = 1 := by
      have h0' : c * v 0 = 1 * v 0 := by simpa [one_mul] using h0.symm
      exact mul_right_cancel₀ hv0 h0'
    subst hc1
    exact hv0 (by simpa using h1)
  · refine ⟨transvectionU 1, fun c hc => ?_⟩
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp [transvectionU, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hc1 : c = 1 := by
      have h1' : c * v 1 = 1 * v 1 := by simpa [one_mul] using h1.symm
      exact mul_right_cancel₀ hv1 h1'
    subst hc1
    have h0' : v 0 + v 1 = v 0 := by simpa using h0
    exact hv1 (by simpa using add_left_cancel (a := v 0) (by simpa [add_zero] using h0'))

/-- Every `g : SL(2, K)` over a field `K` lies in the subgroup generated by elementary
transvections. -/
theorem sl2_mem_closure_transvections {K : Type*} [Field K] (g : SL(2, K)) :
    g ∈ Subgroup.closure
      ({x : SL(2, K) | ∃ a : K, x = transvectionU a} ∪
        {x : SL(2, K) | ∃ a : K, x = transvectionL a}) := by
  set S : Subgroup SL(2, K) := Subgroup.closure
    ({x : SL(2, K) | ∃ a : K, x = transvectionU a} ∪
      {x : SL(2, K) | ∃ a : K, x = transvectionL a})
  have hU : ∀ a : K, transvectionU a ∈ S := fun a =>
    Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
  have hL : ∀ a : K, transvectionL a ∈ S := fun a =>
    Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  have hD : ∀ u : Kˣ, diagSL u ∈ S := fun u => by
    rw [diagSL_eq_transvections]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (hU u) (hL (-((u⁻¹ : Kˣ) : K))))
      (hU u)) (hU (-1))) (hL 1)) (hU (-1))
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have hp := g.2
    rw [Matrix.det_fin_two] at hp
    exact hp
  by_cases ha : g.1 0 0 = 0
  · have hbc : g.1 0 1 * g.1 1 0 = -1 := by
      rw [ha, zero_mul, zero_sub] at hdet
      exact neg_eq_iff_eq_neg.mp hdet
    have hb : g.1 0 1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hbc
      have h10 : (-1 : K) = 0 := hbc.symm
      exact one_ne_zero (neg_eq_zero.mp h10)
    let u : Kˣ := Units.mk0 (g.1 0 1) hb
    have hmul : g = diagSL u *
        (transvectionU (1 : K) * transvectionL (-1 : K) * transvectionU (1 : K)) *
        transvectionU (-(g.1 1 1) * (u : K)) := by
      have hg10 : g.1 1 0 = -((u⁻¹ : Kˣ) : K) := by
        apply eq_neg_of_add_eq_zero_left
        have h1 : (u : K) * (g.1 1 0 + ((u⁻¹ : Kˣ) : K)) = 0 := by
          rw [mul_add, Units.mul_inv]
          change g.1 0 1 * g.1 1 0 + 1 = 0
          rw [hbc]; ring
        exact (mul_eq_zero.mp h1).resolve_left u.ne_zero
      apply SpecialLinearGroup.ext
      intro i j
      simp only [SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [transvectionU, transvectionL, diagSL, Matrix.mul_apply, Fin.sum_univ_two,
          u, ha, hg10]
      all_goals field_simp [hb]
    rw [hmul]
    exact S.mul_mem (S.mul_mem (hD u) (S.mul_mem (S.mul_mem (hU 1) (hL (-1))) (hU 1))) (hU _)
  · let u : Kˣ := Units.mk0 (g.1 0 0) ha
    have hmul : g = transvectionL (g.1 1 0 * ((u⁻¹ : Kˣ) : K)) * diagSL u *
        transvectionU (((u⁻¹ : Kˣ) : K) * g.1 0 1) := by
      have hg11 : g.1 1 1 = g.1 1 0 * ((u⁻¹ : Kˣ) : K) * g.1 0 1 + ((u⁻¹ : Kˣ) : K) := by
        have hzero : (u : K) * (g.1 1 1 - (g.1 1 0 * ((u⁻¹ : Kˣ) : K) * g.1 0 1 +
            ((u⁻¹ : Kˣ) : K))) = 0 := by
          calc (u : K) * (g.1 1 1 - (g.1 1 0 * ((u⁻¹ : Kˣ) : K) * g.1 0 1 + ((u⁻¹ : Kˣ) : K)))
              = (u : K) * g.1 1 1 - g.1 1 0 * ((u : K) * ((u⁻¹ : Kˣ) : K)) * g.1 0 1 -
                  ((u : K) * ((u⁻¹ : Kˣ) : K)) := by ring
            _ = g.1 0 0 * g.1 1 1 - g.1 1 0 * 1 * g.1 0 1 - 1 := by
                simp only [u, Units.val_mk0, Units.val_inv_eq_inv_val]
                field_simp [ha]
            _ = (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) - 1 := by ring
            _ = 0 := by rw [hdet, sub_self]
        have hsub := (mul_eq_zero.mp hzero).resolve_left u.ne_zero
        exact sub_eq_zero.mp hsub
      apply SpecialLinearGroup.ext
      intro i j
      simp only [SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;>
        simp [transvectionU, transvectionL, diagSL, Matrix.mul_apply, Fin.sum_univ_two,
          u, hg11]
      all_goals field_simp [ha]
    rw [hmul]
    exact S.mul_mem (S.mul_mem (hL _) (hD u)) (hU _)

/-- For every prime `p ≥ 5`, `SL(2, ZMod p)` is perfect: `[SL(2, ZMod p), SL(2, ZMod p)] = ⊤`. -/
theorem sl2_perfect_of_prime_five_le {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ⁅(⊤ : Subgroup SL(2, ZMod p)), (⊤ : Subgroup SL(2, ZMod p))⁆ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hmem := sl2_mem_closure_transvections g
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
  · have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    let u2 : (ZMod p)ˣ := Units.mk0 2 h2
    let u3 : (ZMod p)ˣ := Units.mk0 3 h3
    have h3eq : ((u2 : ZMod p) ^ 2 - 1) = (u3 : ZMod p) := by
      change (2 : ZMod p) ^ 2 - 1 = 3
      norm_num
    rintro x (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · have hc : (((u2 : ZMod p) ^ 2 - 1) * (((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a)) = a := by
        rw [h3eq, ← mul_assoc]
        change (u3 : ZMod p) * ((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a = a
        rw [Units.mul_inv, one_mul]
      rw [← hc, ← commutator_diagSL_transvectionU u2 (((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a)]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · have hc : (((u2 : ZMod p) ^ 2 - 1) * (((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a)) = a := by
        rw [h3eq, ← mul_assoc]
        change (u3 : ZMod p) * ((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a = a
        rw [Units.mul_inv, one_mul]
      rw [← hc, ← commutator_diagSL_transvectionL u2 (((u3⁻¹ : (ZMod p)ˣ) : ZMod p) * a)]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · exact Subgroup.one_mem _
  · intro x y _ _ hx hy; exact Subgroup.mul_mem _ hx hy
  · intro x _ hx; exact Subgroup.inv_mem _ hx

/-- Unconditional exclusion of nontrivial `F`-rational `p`-torsion points under
`ContainsSpecialLinear W p` (`2 ≤ p`). -/
theorem containsSpecialLinear_implies_no_rational_p_torsion
    {F : Type} [Field F] (W : WeierstrassCurve F) {p : ℕ} (hp : 2 ≤ p)
    (hSL : SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear W p) :
    ∀ P : SerreUniformityQuestion.GaloisImages.Points W, p • P = 0 →
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P = P) →
      P = 0 := by
  rcases hSL with ⟨e, he_inj, he_surj, he_sl⟩
  intro P hP_tor hP_rat
  rcases he_surj P hP_tor with ⟨v, rfl⟩
  have hv : ∀ g : SL(2, ZMod p), g.1 *ᵥ v = v := by
    intro g
    rcases he_sl g with ⟨σ, hσ⟩
    apply he_inj
    rw [← hσ v]
    exact hP_rat σ
  rw [sl2_no_nonzero_fixed_vector hp v hv, map_zero]

/-- Unconditional exclusion of `F`-rational cyclic `p`-isogenies (1-dimensional
`Gal(F̄/F)`-invariant subgroups of `W[p]`) under `ContainsSpecialLinear W p` for prime `p`. -/
theorem containsSpecialLinear_implies_no_rational_p_isogeny
    {F : Type} [Field F] (W : WeierstrassCurve F) {p : ℕ} [Fact p.Prime]
    (hSL : SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear W p) :
    ∀ P : SerreUniformityQuestion.GaloisImages.Points W, P ≠ 0 → p • P = 0 →
      ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∀ c : ZMod p,
          SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P ≠ c.val • P := by
  rcases hSL with ⟨e, he_inj, he_surj, he_sl⟩
  intro P hP_ne hP_tor
  rcases he_surj P hP_tor with ⟨v, rfl⟩
  have hv : v ≠ 0 := by
    intro hv0
    apply hP_ne
    simp [hv0]
  rcases sl2_no_invariant_line v hv with ⟨g, hg⟩
  rcases he_sl g with ⟨σ, hσ⟩
  refine ⟨σ, fun c hc => ?_⟩
  apply hg c
  apply he_inj
  rw [← hσ v, hc]
  have hsmul : ∀ n : ℕ, e ((n : ZMod p) • v) = n • e v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, map_add, ih, add_smul, one_smul]
  simpa [ZMod.natCast_zmod_val] using (hsmul c.val).symm

/-- `Full W p` implies both `ContainsSpecialLinear W p` and surjectivity of the
determinant character onto `(ZMod p)ˣ`. -/
theorem full_implies_containsSpecialLinear_and_det_surjective
    {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (hFull : SerreUniformityQuestion.GaloisImages.Full W p) :
    SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear W p ∧
      ∀ u : (ZMod p)ˣ, ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∃ g : GL (Fin 2) (ZMod p), g.det = u ∧
          ∀ v, SerreUniformityQuestion.GaloisImages.arithmeticAction W σ (Classical.choose hFull v) =
            Classical.choose hFull (g.1 *ᵥ v) := by
  classical
  have hSpec := Classical.choose_spec hFull
  refine ⟨⟨Classical.choose hFull, hSpec.1, hSpec.2.1, fun g => ?_⟩, fun u => ?_⟩
  · let gGL : GL (Fin 2) (ZMod p) :=
      { val := g.1
        inv := (g⁻¹).1
        val_inv := by
          change (g * g⁻¹).1 = 1
          rw [mul_inv_cancel, SpecialLinearGroup.coe_one]
        inv_val := by
          change (g⁻¹ * g).1 = 1
          rw [inv_mul_cancel, SpecialLinearGroup.coe_one] }
    exact hSpec.2.2 gGL
  · let diagGL : GL (Fin 2) (ZMod p) :=
      { val := !![(u : ZMod p), 0; 0, 1]
        inv := !![(u⁻¹ : ZMod p), 0; 0, 1]
        val_inv := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv]
        inv_val := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul] }
    rcases hSpec.2.2 diagGL with ⟨σ, hσ⟩
    refine ⟨σ, diagGL, ?_, hσ⟩
    ext
    simp [diagGL, Matrix.det_fin_two]

/-- Determinant-subgroup obstruction: if the determinant of every Galois-realized
`g ∈ GL(2, ZMod p)` lies in a proper subgroup `H < ⊤` of `(ZMod p)ˣ` (for example,
the index-2 subgroup of squares when `F` contains the quadratic subfield `ℚ(√(±p)) ⊆ ℚ(ζ_p)`),
then `Full W p` fails even when `ContainsSpecialLinear W p` holds. -/
theorem det_proper_subgroup_blocks_full
    {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) (H : Subgroup (ZMod p)ˣ)
    (hH_ne : H ≠ ⊤)
    (hdet : ∀ e : (Fin 2 → ZMod p) →+ SerreUniformityQuestion.GaloisImages.Points W,
      Function.Injective e →
      ∀ g : GL (Fin 2) (ZMod p),
        (∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
          ∀ v, SerreUniformityQuestion.GaloisImages.arithmeticAction W σ (e v) = e (g.1 *ᵥ v)) →
        g.det ∈ H) :
    ¬ SerreUniformityQuestion.GaloisImages.Full W p := by
  intro hFull
  rcases hFull with ⟨e, he_inj, _, he_gl⟩
  apply hH_ne
  rw [eq_top_iff]
  intro u _
  let diagGL : GL (Fin 2) (ZMod p) :=
    { val := !![(u : ZMod p), 0; 0, 1]
      inv := !![(u⁻¹ : ZMod p), 0; 0, 1]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Units.mul_inv]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Units.inv_mul] }
  have hdu : diagGL.det = u := by
    ext
    simp [diagGL, Matrix.det_fin_two]
  rw [← hdu]
  exact hdet e he_inj diagGL (he_gl diagGL)

end SL2Barriers

/-! ### Section 2: Non-CM Lattice Quadratic-Order Obstruction and Infinite `j = 1728` Family -/

section CMObstructions

open WeierstrassCurve

/-- Any lattice endomorphism `α` of a `PeriodPair` `L` satisfies a monic quadratic equation
`α^2 - t * α + n = 0` over `ℤ`, and when `α.im ≠ 0` its discriminant `t^2 - 4 * n` is
strictly negative. -/
theorem cm_multiplier_quadratic_order (L : PeriodPair) (α : ℂ)
    (hα : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) :
    ∃ t n : ℤ, α ^ 2 - (t : ℂ) * α + (n : ℂ) = 0 ∧
      (α.im ≠ 0 → (t : ℝ) ^ 2 - 4 * (n : ℝ) < 0) := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hα L.ω₁ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (hα L.ω₂ L.ω₂_mem_lattice)
  have h1 : (α - (a : ℂ)) * L.ω₁ = (b : ℂ) * L.ω₂ := by
    calc (α - (a : ℂ)) * L.ω₁ = α * L.ω₁ - (a : ℂ) * L.ω₁ := by ring
      _ = ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) - (a : ℂ) * L.ω₁ := by rw [← hab]
      _ = (b : ℂ) * L.ω₂ := by ring
  have h2 : (α - (d : ℂ)) * L.ω₂ = (c : ℂ) * L.ω₁ := by
    calc (α - (d : ℂ)) * L.ω₂ = α * L.ω₂ - (d : ℂ) * L.ω₂ := by ring
      _ = ((c : ℂ) * L.ω₁ + (d : ℂ) * L.ω₂) - (d : ℂ) * L.ω₂ := by rw [← hcd]
      _ = (c : ℂ) * L.ω₁ := by ring
  have hmul : ((α - (d : ℂ)) * (α - (a : ℂ)) - (b : ℂ) * (c : ℂ)) * L.ω₁ = 0 := by
    calc ((α - (d : ℂ)) * (α - (a : ℂ)) - (b : ℂ) * (c : ℂ)) * L.ω₁
        = (α - (d : ℂ)) * ((α - (a : ℂ)) * L.ω₁) - (b : ℂ) * ((c : ℂ) * L.ω₁) := by ring
      _ = (α - (d : ℂ)) * ((b : ℂ) * L.ω₂) - (b : ℂ) * ((α - (d : ℂ)) * L.ω₂) := by rw [h1, h2]
      _ = 0 := by ring
  have hω₁ : L.ω₁ ≠ 0 := L.indep.ne_zero (0 : Fin 2)
  have hquad0 : (α - (d : ℂ)) * (α - (a : ℂ)) - (b : ℂ) * (c : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hω₁
  have hquad1 : α ^ 2 - ((a + d : ℤ) : ℂ) * α + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination hquad0
  refine ⟨a + d, a * d - b * c, hquad1, ?_⟩
  · intro him
    have him0 := congrArg Complex.im hquad1
    have hre0 := congrArg Complex.re hquad1
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, sq, Complex.intCast_im,
      Complex.intCast_re, zero_mul, add_zero, Complex.zero_im] at him0
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, sq, Complex.intCast_im,
      Complex.intCast_re, zero_mul, sub_zero, Complex.zero_re] at hre0
    have htr : 2 * α.re = ((a + d : ℤ) : ℝ) := by
      have hfac : (2 * α.re - ((a + d : ℤ) : ℝ)) * α.im = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him)
    have hsq : 4 * α.im ^ 2 = -(((a + d : ℤ) : ℝ) ^ 2 - 4 * ((a * d - b * c : ℤ) : ℝ)) := by
      nlinarith
    have hpos : 0 < 4 * α.im ^ 2 := by positivity
    linarith

/-- Scaling a `PeriodPair` by a nonzero complex factor `c`. -/
noncomputable def scalePeriodPair (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) : PeriodPair where
  ω₁ := c * L.ω₁
  ω₂ := c * L.ω₂
  indep := by
    let f : ℂ →ₗ[ℝ] ℂ := LinearMap.mulLeft ℝ c
    have hf : Function.Injective f := fun x y hxy => mul_left_cancel₀ hc hxy
    have hvec : ![c * L.ω₁, c * L.ω₂] = f ∘ ![L.ω₁, L.ω₂] := by
      ext i; fin_cases i <;> rfl
    rw [hvec]
    exact L.indep.map' f (LinearMap.ker_eq_bot.mpr hf)

lemma scalePeriodPair_mem_lattice (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (ω : ℂ) :
    c * ω ∈ (scalePeriodPair L c hc).lattice ↔ ω ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, hm⟩
    refine ⟨m, n, mul_left_cancel₀ hc ?_⟩
    calc c * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂)
        = (m : ℂ) * (c * L.ω₁) + (n : ℂ) * (c * L.ω₂) := by ring
      _ = c * ω := hm
  · rintro ⟨m, n, hm⟩
    refine ⟨m, n, ?_⟩
    calc (m : ℂ) * (c * L.ω₁) + (n : ℂ) * (c * L.ω₂)
        = c * ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) := by ring
      _ = c * ω := by rw [hm]

lemma scalePeriodPair_G (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) (k : ℕ) :
    (scalePeriodPair L c hc).G k = c ^ (- (k : ℤ)) * L.G k := by
  let e : L.lattice ≃ (scalePeriodPair L c hc).lattice :=
    { toFun := fun l => ⟨c * l.1, (scalePeriodPair_mem_lattice L c hc l.1).mpr l.2⟩
      invFun := fun l => ⟨c⁻¹ * l.1, by
        have h := (scalePeriodPair_mem_lattice L c hc (c⁻¹ * l.1)).mp
        rw [mul_inv_cancel_left₀ hc] at h
        exact h l.2⟩
      left_inv := fun l => by ext; exact inv_mul_cancel_left₀ hc _
      right_inv := fun l => by ext; exact mul_inv_cancel_left₀ hc _ }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  simp only [e, Equiv.coe_fn_mk, mul_pow, mul_inv, zpow_neg, zpow_natCast]

lemma scalePeriodPair_g₂ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₂ = c ^ (-4 : ℤ) * L.g₂ := by
  simp only [PeriodPair.g₂, scalePeriodPair_G]
  ring

lemma scalePeriodPair_g₃ (L : PeriodPair) (c : ℂ) (hc : c ≠ 0) :
    (scalePeriodPair L c hc).g₃ = c ^ (-6 : ℤ) * L.g₃ := by
  simp only [PeriodPair.g₃, scalePeriodPair_G]
  ring

/-- The Gaussian period pair `ℤ + ℤ * i`. -/
noncomputable def gaussianPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hre := congrArg Complex.re hg
    have him := congrArg Complex.im hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, sub_zero, add_zero, zero_add, Complex.zero_re,
      Complex.zero_im] at hre him
    fin_cases i <;> assumption

lemma gaussianPeriodPair_I_mem {ω : ℂ} (hω : ω ∈ gaussianPeriodPair.lattice) :
    Complex.I * ω ∈ gaussianPeriodPair.lattice := by
  rw [PeriodPair.mem_lattice] at hω ⊢
  rcases hω with ⟨m, n, rfl⟩
  refine ⟨-n, m, ?_⟩
  simp only [gaussianPeriodPair]
  push_cast
  linear_combination -Complex.I_sq * (n : ℂ)

/-- By 4-fold `i`-symmetry of `ℤ[i]`, `gaussianPeriodPair.g₃ = 0`. -/
theorem gaussianPeriodPair_g₃_eq_zero : gaussianPeriodPair.g₃ = 0 := by
  have hG : gaussianPeriodPair.G 6 = 0 := by
    let e : gaussianPeriodPair.lattice ≃ gaussianPeriodPair.lattice :=
      { toFun := fun l => ⟨Complex.I * l.1, gaussianPeriodPair_I_mem l.2⟩
        invFun := fun l => ⟨-Complex.I * l.1, by
          have h := gaussianPeriodPair_I_mem (gaussianPeriodPair_I_mem (gaussianPeriodPair_I_mem l.2))
          convert h using 1
          calc -Complex.I * l.1 = Complex.I ^ 2 * Complex.I * l.1 := by
                rw [Complex.I_sq]; ring
            _ = Complex.I * (Complex.I * (Complex.I * l.1)) := by ring⟩
        left_inv := fun l => by
          ext; change -Complex.I * (Complex.I * l.1) = l.1
          linear_combination -Complex.I_sq * l.1
        right_inv := fun l => by
          ext; change Complex.I * (-Complex.I * l.1) = l.1
          linear_combination -Complex.I_sq * l.1 }
    have hterm : ∀ l : gaussianPeriodPair.lattice,
        (((e l).1 : ℂ) ^ 6)⁻¹ = -((l.1 : ℂ) ^ 6)⁻¹ := fun l => by
      simp only [e, Equiv.coe_fn_mk, mul_pow]
      have hI6 : Complex.I ^ 6 = -1 := by
        calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
          _ = (-1) ^ 3 := by rw [Complex.I_sq]
          _ = -1 := by norm_num
      rw [hI6, neg_one_mul, inv_neg]
    have hneg : gaussianPeriodPair.G 6 = -gaussianPeriodPair.G 6 := by
      nth_rw 1 [PeriodPair.G, ← e.tsum_eq]
      simp_rw [hterm, tsum_neg]
      rfl
    exact CharZero.eq_neg_self_iff.mp hneg
  simp [PeriodPair.g₃, hG]

private lemma inv_sq_sum_bound (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 7 / 4 := by
  induction N with
  | zero => simp; norm_num
  | succ n ih =>
    rcases n with _ | _ | k
    · simp; norm_num
    · simp [Finset.sum_Icc_succ_top]; norm_num
    · have hle : ∑ m ∈ Finset.Icc 1 (k + 3), (1 : ℝ) / (m : ℝ) ^ 2 ≤
          7 / 4 - 1 / ((k + 3 : ℕ) : ℝ) := by
        clear ih
        induction k with
        | zero => simp [Finset.sum_Icc_succ_top]; norm_num
        | succ m ihm =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hstep : (1 : ℝ) / ((m + 4 : ℕ) : ℝ) ^ 2 ≤
              1 / ((m + 3 : ℕ) : ℝ) - 1 / ((m + 4 : ℕ) : ℝ) := by
            have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
            have hm4 : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hm3.ne' hm4.ne']
            push_cast
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith
      linarith [show (0 : ℝ) ≤ 1 / ((k + 3 : ℕ) : ℝ) by positivity]

/-- Pure-kernel proof that `gaussianPeriodPair.g₂.re > 0` (and hence `g₂ ≠ 0`), via 4-fold
axial positivity (`4`) dominating the off-axis sum bound `4 * (∑ 1/(4 m² n²)) ≤ (7/4)² = 49/16`. -/
theorem gaussianPeriodPair_g₂_re_pos : 0 < gaussianPeriodPair.g₂.re := by
  let eZ : ℤ × ℤ ≃ gaussianPeriodPair.lattice :=
    { toFun := fun p => ⟨(p.1 : ℂ) + (p.2 : ℂ) * Complex.I, by
        rw [PeriodPair.mem_lattice]
        exact ⟨p.1, p.2, by simp [gaussianPeriodPair]⟩⟩
      invFun := fun l => (Int.floor l.1.re, Int.floor l.1.im)
      left_inv := fun p => by
        ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      right_inv := fun l => by
        obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp l.2
        apply Subtype.ext
        apply Complex.ext <;> simp [← hm, gaussianPeriodPair] }
  have hsum : Summable (fun l : gaussianPeriodPair.lattice => ((l.1 : ℂ) ^ 4)⁻¹) := by
    have hs := gaussianPeriodPair.hasSum_sumInvPow 0 (by norm_num : 2 < 4)
    simp only [sub_zero] at hs
    exact hs.summable
  have hsum_re : Summable (fun p : ℤ × ℤ => (((eZ p).1 : ℂ) ^ 4)⁻¹.re) :=
    (Complex.reCLM.summable hsum).comp_injective eZ.injective
  have hG4_re : (gaussianPeriodPair.G 4).re =
      ∑' p : ℤ × ℤ, (((eZ p).1 : ℂ) ^ 4)⁻¹.re := by
    rw [PeriodPair.G, ← eZ.tsum_eq]
    exact Complex.reCLM.map_tsum (hsum.comp_injective eZ.injective)
  let f : ℤ × ℤ → ℝ := fun p => (((eZ p).1 : ℂ) ^ 4)⁻¹.re
  let box : ℕ → Finset (ℤ × ℤ) := fun N =>
    Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N
  have hbox_tendsto : Filter.Tendsto (fun N : ℕ => ∑ p ∈ box N, f p)
      Filter.atTop (nhds (∑' p : ℤ × ℤ, f p)) := by
    have hbox_top : Filter.Tendsto box Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      refine ⟨s.sup (fun p => max p.1.natAbs p.2.natAbs), fun M hM p hp => ?_⟩
      have hpM : max p.1.natAbs p.2.natAbs ≤ M :=
        le_trans (Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp) hM
      have hp1 : p.1.natAbs ≤ M := le_trans (le_max_left _ _) hpM
      have hp2 : p.2.natAbs ≤ M := le_trans (le_max_right _ _) hpM
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    exact hsum_re.hasSum.comp hbox_top
  have hbox_bound : ∀ N : ℕ, 1 ≤ N → (15 : ℝ) / 16 ≤ ∑ p ∈ box N, f p := by
    intro N hN
    let axial : Finset (ℤ × ℤ) := (box N).filter (fun p => p.1 = 0 ∨ p.2 = 0)
    let off : Finset (ℤ × ℤ) := (box N).filter (fun p => ¬ (p.1 = 0 ∨ p.2 = 0))
    have hsplit : ∑ p ∈ box N, f p = (∑ p ∈ axial, f p) + (∑ p ∈ off, f p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (box N) (fun p => p.1 = 0 ∨ p.2 = 0)]
    have haxial_nonneg : ∀ p : ℤ × ℤ, p.1 = 0 ∨ p.2 = 0 → 0 ≤ f p := by
      intro p hp
      rcases hp with h1 | h2
      · simp only [f, eZ, Equiv.coe_fn_mk, h1, Int.cast_zero, zero_add]
        have : (((p.2 : ℂ) * Complex.I) ^ 4) = ((p.2 : ℂ) ^ 4) := by
          rw [mul_pow, show Complex.I ^ 4 = 1 by calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [Complex.I_sq]
            _ = 1 := by norm_num, mul_one]
        rw [this, ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          Complex.ofReal_re]
        positivity
      · simp only [f, eZ, Equiv.coe_fn_mk, h2, Int.cast_zero, zero_mul, add_zero]
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
          Complex.ofReal_re]
        positivity
    have h4_mem : ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) ⊆ axial := by
      intro p hp
      simp only [axial, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      rcases (by simpa using hp : p = (1, 0) ∨ p = (-1, 0) ∨ p = (0, 1) ∨ p = (0, -1)) with
        rfl | rfl | rfl | rfl <;> refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    have haxial_ge : (4 : ℝ) ≤ ∑ p ∈ axial, f p := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg h4_mem (fun p hp _ =>
        haxial_nonneg p (Finset.mem_filter.mp hp).2)
      have h4sum : ∑ p ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)), f p = 4 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [f, eZ, Equiv.coe_fn_mk]
        norm_num
        have hI4 : Complex.I ^ 4 = 1 := by
          calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
            _ = (-1) ^ 2 := by rw [Complex.I_sq]
            _ = 1 := by norm_num
        have hmI4 : (-Complex.I) ^ 4 = 1 := by
          calc (-Complex.I) ^ 4 = Complex.I ^ 4 := by ring
            _ = 1 := hI4
        simp [hmI4]
        norm_num
      linarith
    have hoff_bound : -(49 : ℝ) / 16 ≤ ∑ p ∈ off, f p := by
      have hoff_neg : ∀ p : ℤ × ℤ, p.1 ≠ 0 → p.2 ≠ 0 →
          -(1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤ f p := by
        intro p hp1 hp2
        have hre_ge : -‖(((eZ p).1 : ℂ) ^ 4)⁻¹‖ ≤ f p := by
          have := Complex.abs_re_le_norm (((eZ p).1 : ℂ) ^ 4)⁻¹
          exact neg_le_of_abs_le this
        have hnorm : ‖(((eZ p).1 : ℂ) ^ 4)⁻¹‖ =
            1 / ((p.1.natAbs : ℝ) ^ 2 + (p.2.natAbs : ℝ) ^ 2) ^ 2 := by
          simp only [eZ, Equiv.coe_fn_mk, norm_inv, norm_pow, one_div]
          have hnsq : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 =
              (p.1.natAbs : ℝ) ^ 2 + (p.2.natAbs : ℝ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.intCast_re, Complex.intCast_im,
              Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
            have h1sq : (p.1.natAbs : ℝ) ^ 2 = (p.1 : ℝ) ^ 2 := by simp [sq_abs]
            have h2sq : (p.2.natAbs : ℝ) ^ 2 = (p.2 : ℝ) ^ 2 := by simp [sq_abs]
            rw [h1sq, h2sq]
            ring
          rw [show (‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 4) =
              (‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2) ^ 2 by ring, hnsq]
        have hden : 4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2 ≤
            ((p.1.natAbs : ℝ) ^ 2 + (p.2.natAbs : ℝ) ^ 2) ^ 2 := by
          nlinarith [sq_nonneg ((p.1.natAbs : ℝ) ^ 2 - (p.2.natAbs : ℝ) ^ 2)]
        have hpos_den : (0 : ℝ) < 4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2 := by
          have : 0 < p.1.natAbs := Int.natAbs_pos.mpr hp1
          have : 0 < p.2.natAbs := Int.natAbs_pos.mpr hp2
          positivity
        have hinv_le : 1 / ((p.1.natAbs : ℝ) ^ 2 + (p.2.natAbs : ℝ) ^ 2) ^ 2 ≤
            1 / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) :=
          one_div_le_one_div_of_le hpos_den hden
        calc -(1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2)
            = -(1 / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2)) := by ring
          _ ≤ -(1 / ((p.1.natAbs : ℝ) ^ 2 + (p.2.natAbs : ℝ) ^ 2) ^ 2) := neg_le_neg hinv_le
          _ = -‖(((eZ p).1 : ℂ) ^ 4)⁻¹‖ := by rw [hnorm]
          _ ≤ f p := hre_ge
      have hoff_sum : ∑ p ∈ off, -(1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
          ∑ p ∈ off, f p := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hne := (Finset.mem_filter.mp hp).2
        push Not at hne
        exact hoff_neg p hne.1 hne.2
      have hoff_sub : off ⊆ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion (fun q : ℕ × ℕ =>
          {((q.1 : ℤ), (q.2 : ℤ)), (-(q.1 : ℤ), (q.2 : ℤ)),
           ((q.1 : ℤ), -(q.2 : ℤ)), (-(q.1 : ℤ), -(q.2 : ℤ))}) := by
        intro p hp
        have hmem := Finset.mem_filter.mp hp
        have hbox := Finset.mem_product.mp hmem.1
        have h1 : 1 ≤ p.1.natAbs ∧ p.1.natAbs ≤ N := by
          have := Finset.mem_Icc.mp hbox.1
          have hne := hmem.2
          omega
        have h2 : 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ N := by
          have := Finset.mem_Icc.mp hbox.2
          have hne := hmem.2
          omega
        rw [Finset.mem_biUnion]
        refine ⟨(p.1.natAbs, p.2.natAbs), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1,
          Finset.mem_Icc.mpr h2⟩, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Int.natAbs_eq p.1 with hp1 | hp1 <;> rcases Int.natAbs_eq p.2 with hp2 | hp2
        · exact Or.inl (Prod.ext hp1 hp2)
        · exact Or.inr (Or.inr (Or.inl (Prod.ext hp1 hp2)))
        · exact Or.inr (Or.inl (Prod.ext hp1 hp2))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext hp1 hp2)))
      have hquad_sum : ∑ p ∈ off, (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
          (49 : ℝ) / 16 := by
        have hle1 : ∑ p ∈ off, (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
            ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion (fun q : ℕ × ℕ =>
              {((q.1 : ℤ), (q.2 : ℤ)), (-(q.1 : ℤ), (q.2 : ℤ)),
               ((q.1 : ℤ), -(q.2 : ℤ)), (-(q.1 : ℤ), -(q.2 : ℤ))}),
              (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hoff_sub (fun _ _ _ => by positivity)
        have hbi_le : ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ → Finset (ℤ × ℤ)) (g : ℤ × ℤ → ℝ),
            (∀ x, 0 ≤ g x) → ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
          intro s t g hg
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert has]
            have hunion : ∑ x ∈ t a ∪ s.biUnion t, g x ≤
                (∑ x ∈ t a, g x) + ∑ x ∈ s.biUnion t, g x := by
              have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x :=
                Finset.sum_nonneg (fun x _ => hg x)
              linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)]
            linarith
        have hle2 : ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).biUnion (fun q : ℕ × ℕ =>
              {((q.1 : ℤ), (q.2 : ℤ)), (-(q.1 : ℤ), (q.2 : ℤ)),
               ((q.1 : ℤ), -(q.2 : ℤ)), (-(q.1 : ℤ), -(q.2 : ℤ))}),
              (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
            ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ∑ p ∈ ({((q.1 : ℤ), (q.2 : ℤ)), (-(q.1 : ℤ), (q.2 : ℤ)),
                ((q.1 : ℤ), -(q.2 : ℤ)), (-(q.1 : ℤ), -(q.2 : ℤ))} : Finset (ℤ × ℤ)),
                (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) :=
          hbi_le _ _ _ (fun _ => by positivity)
        have hle3 : ∑ q ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              ∑ p ∈ ({((q.1 : ℤ), (q.2 : ℤ)), (-(q.1 : ℤ), (q.2 : ℤ)),
                ((q.1 : ℤ), -(q.2 : ℤ)), (-(q.1 : ℤ), -(q.2 : ℤ))} : Finset (ℤ × ℤ)),
                (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
            (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) *
              (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
          refine Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => ?_))
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have h4card : ∑ p ∈ ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
              ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)),
              (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
              4 * ((1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) := by
            have hle_v : ∀ p ∈ ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)),
                (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) ≤
                (1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
              intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp
              · simp
              rcases Finset.mem_insert.mp hp with rfl | hp
              · simp [Int.natAbs_neg]
              rcases Finset.mem_insert.mp hp with rfl | hp
              · simp [Int.natAbs_neg]
              · rw [Finset.mem_singleton.mp hp]
                simp [Int.natAbs_neg]
            have hsum_nsmul := Finset.sum_le_card_nsmul _ _ _ hle_v
            have hcard : ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)).card ≤ 4 := by
              have h1 := Finset.card_insert_le ((m : ℤ), (n : ℤ))
                {(-(m : ℤ), (n : ℤ)), ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))}
              have h2 := Finset.card_insert_le (-(m : ℤ), (n : ℤ))
                {((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))}
              have h3 := Finset.card_insert_le ((m : ℤ), -(n : ℤ)) {(-(m : ℤ), -(n : ℤ))}
              simp only [Finset.card_singleton] at h3
              omega
            have hcard_mul : (({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)).card : ℝ) ≤ 4 := by
              exact_mod_cast hcard
            have hnonneg_v : (0 : ℝ) ≤ (1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2) := by positivity
            calc ∑ p ∈ ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                  ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)),
                  (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2)
                ≤ ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                    ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)).card •
                    ((1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) := hsum_nsmul
              _ = (({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                    ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)).card : ℝ) *
                    ((1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) := nsmul_eq_mul _ _
              _ ≤ 4 * ((1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) :=
                    mul_le_mul_of_nonneg_right hcard_mul hnonneg_v
          calc ∑ p ∈ ({((m : ℤ), (n : ℤ)), (-(m : ℤ), (n : ℤ)),
                ((m : ℤ), -(n : ℤ)), (-(m : ℤ), -(n : ℤ))} : Finset (ℤ × ℤ)),
                (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2)
              ≤ 4 * ((1 : ℝ) / (4 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2)) := h4card
            _ = ((1 : ℝ) / (m : ℝ) ^ 2) * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring
        have hbd := inv_sq_sum_bound N
        have hbd_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have hsq : (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2) *
            (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2) ≤ (7 / 4) * (7 / 4) :=
          mul_le_mul hbd hbd hbd_nn (by norm_num)
        linarith
      have hneg_eq : ∑ p ∈ off, -(1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) =
          - ∑ p ∈ off, (1 : ℝ) / (4 * (p.1.natAbs : ℝ) ^ 2 * (p.2.natAbs : ℝ) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun p _ => by ring)
      linarith
    rw [hsplit]
    linarith
  have hpos_G4 : 0 < (gaussianPeriodPair.G 4).re := by
    rw [hG4_re]
    have hge : (15 : ℝ) / 16 ≤ ∑' p : ℤ × ℤ, f p :=
      ge_of_tendsto hbox_tendsto (Filter.eventually_atTop.mpr ⟨1, hbox_bound⟩)
    linarith
  simp only [PeriodPair.g₂, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero]
  linarith

lemma gaussianPeriodPair_g₂_ne_zero : gaussianPeriodPair.g₂ ≠ 0 := by
  intro h0
  have h := gaussianPeriodPair_g₂_re_pos
  simp [h0] at h

/-- Infinite `j = 1728` CM obstruction family: for every nonzero `a : ℚ`, the elliptic curve
`y² = x³ + a x` has `Δ ≠ 0` (`W.IsElliptic`) and fails `WithoutComplexMultiplication W`. -/
theorem j1728_family_fails_withoutComplexMultiplication (a : ℚ) (ha : a ≠ 0) :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, a, 0⟩
    W.IsElliptic ∧ ¬ SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W := by
  intro W
  have hΔ : W.Δ ≠ 0 := by
    have hΔeq : W.Δ = -64 * a ^ 3 := by
      simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔeq]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  refine ⟨⟨isUnit_iff_ne_zero.mpr hΔ⟩, fun hnoCM => ?_⟩
  have haC : (-4 * (a : ℂ)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (Rat.cast_ne_zero.mpr ha)
  let r : ℂ := (-4 * (a : ℂ)) / gaussianPeriodPair.g₂
  have hr : r ≠ 0 := div_ne_zero haC gaussianPeriodPair_g₂_ne_zero
  obtain ⟨c, hc4⟩ := IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 4)
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by norm_num)] at hc4
    exact hr hc4.symm
  let L := scalePeriodPair gaussianPeriodPair c⁻¹ (inv_ne_zero hc)
  have hg₂ : L.g₂ = (W.map (algebraMap ℚ ℂ)).c₄ / 12 := by
    rw [scalePeriodPair_g₂]
    have hc4_inv : (c⁻¹) ^ (-4 : ℤ) = r := by
      rw [zpow_neg, inv_zpow, inv_inv]
      exact hc4
    rw [hc4_inv]
    have hc₄ : (W.map (algebraMap ℚ ℂ)).c₄ = -48 * (a : ℂ) := by
      simp [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      ring
    rw [hc₄]
    simp only [r]
    field_simp [gaussianPeriodPair_g₂_ne_zero]
    ring
  have hg₃ : L.g₃ = (W.map (algebraMap ℚ ℂ)).c₆ / 216 := by
    rw [scalePeriodPair_g₃, gaussianPeriodPair_g₃_eq_zero, mul_zero]
    simp [W, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  have hI_mem : ∀ ω ∈ L.lattice, Complex.I * ω ∈ L.lattice := by
    intro ω hω
    have hω' : c * ω ∈ gaussianPeriodPair.lattice := by
      obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp hω
      rw [PeriodPair.mem_lattice]
      refine ⟨m, n, ?_⟩
      have hscale : L.ω₁ = c⁻¹ * gaussianPeriodPair.ω₁ ∧ L.ω₂ = c⁻¹ * gaussianPeriodPair.ω₂ :=
        ⟨rfl, rfl⟩
      rw [← hm, hscale.1, hscale.2]
      field_simp [hc]
    have hI := gaussianPeriodPair_I_mem hω'
    obtain ⟨m, n, hm⟩ := PeriodPair.mem_lattice.mp hI
    rw [PeriodPair.mem_lattice]
    refine ⟨m, n, ?_⟩
    have hscale : L.ω₁ = c⁻¹ * gaussianPeriodPair.ω₁ ∧ L.ω₂ = c⁻¹ * gaussianPeriodPair.ω₂ :=
      ⟨rfl, rfl⟩
    rw [hscale.1, hscale.2]
    have hmul : c * (Complex.I * ω) = Complex.I * (c * ω) := by ring
    rw [← hm] at hmul
    calc (m : ℂ) * (c⁻¹ * gaussianPeriodPair.ω₁) + (n : ℂ) * (c⁻¹ * gaussianPeriodPair.ω₂)
        = c⁻¹ * ((m : ℂ) * gaussianPeriodPair.ω₁ + (n : ℂ) * gaussianPeriodPair.ω₂) := by ring
      _ = c⁻¹ * (c * (Complex.I * ω)) := by rw [hmul]
      _ = Complex.I * ω := by field_simp [hc]
  obtain ⟨n, hn⟩ := hnoCM (algebraMap ℚ ℂ) L ⟨hg₂, hg₃⟩ Complex.I hI_mem
  have him := congrArg Complex.im hn
  simp at him

end CMObstructions

/-! ### Section 3: Cross-Regime Reductions and Rational Torsion-Prime Exclusion -/

section RegimeReductions

open NumberField Module
open scoped Classical

private lemma prime_not_dvd_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro hdvd
  have h1 : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp h1)
  exact absurd hp.two_le (by omega)

/-- `StrongUniformity` unconditionally implies `SerreUniformityRatAbove (2 ^ 2 ^ 2 ^ 373)`
by specializing to `F = ℚ` (where `finrank ℚ ℚ = 1` and `discr ℚ = 1`). -/
theorem strongUniformity_implies_serreUniformityRatAbove
    (hStrong : SerreUniformityQuestion.StrongUniformity) :
    SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 2 ^ 373) := by
  intro W p hΔ hnoCM hp hBp
  have hexp : 360 * finrank ℚ ℚ ^ 2 + 13 = 373 := by
    rw [Module.finrank_self]
    norm_num
  have hfin : 2 ^ 2 ^ 2 ^ (360 * finrank ℚ ℚ ^ 2 + 13) < p := by
    rw [hexp]
    exact hBp
  obtain ⟨e, he, hgal⟩ := hStrong ℚ W p hΔ hnoCM hp hfin
  refine ⟨e, he, fun g => hgal g (Or.inr ?_)⟩
  rw [NumberField.discr_rat]
  exact prime_not_dvd_one hp

/-- `SerreUniformity` unconditionally implies `SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`
by specializing to `F = ℚ`. -/
theorem serreUniformity_implies_serreUniformityRatAbove
    (hSerre : SerreUniformityQuestion.SerreUniformity) :
    SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120) := by
  intro W p hΔ hnoCM hp hBp
  have hexp : 252500 * 2 ^ finrank ℚ ℚ + 8 = 505008 := by
    rw [Module.finrank_self]
    norm_num
  have hlog : 2 + Nat.log 2 (discr ℚ).natAbs = 2 := by
    rw [NumberField.discr_rat]
    norm_num
  have hfin : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ ℚ + 8) * (2 + Nat.log 2 (discr ℚ).natAbs) ^ 120 < p := by
    rw [hexp, hlog]
    exact hBp
  have hndvd : ¬ (p : ℤ) ∣ discr ℚ := by
    rw [NumberField.discr_rat]
    exact prime_not_dvd_one hp
  exact hSerre ℚ W p hΔ hnoCM hp hfin hndvd

/-- Under `LargeImageAbove c`, every non-CM elliptic curve `W / F` has no nontrivial
`F`-rational `p`-torsion points and no `F`-rational cyclic `p`-isogenies for all primes
`p > c * [F : ℚ]^4`. -/
theorem largeImageAbove_implies_rational_torsion_prime_bound {c : ℕ}
    (hLarge : SerreUniformityQuestion.LargeImageAbove c)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hnoCM : SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication W)
    (p : ℕ) (hp : p.Prime) (hBp : c * finrank ℚ F ^ 4 < p) :
    (∀ P : SerreUniformityQuestion.GaloisImages.Points W, p • P = 0 →
      (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P = P) → P = 0) ∧
    (∀ P : SerreUniformityQuestion.GaloisImages.Points W, P ≠ 0 → p • P = 0 →
      ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        ∀ k : ZMod p, SerreUniformityQuestion.GaloisImages.arithmeticAction W σ P ≠ k.val • P) := by
  have : Fact p.Prime := ⟨hp⟩
  have hSL := (hLarge F W hnoCM p hp hBp).1
  exact ⟨containsSpecialLinear_implies_no_rational_p_torsion W hp.two_le hSL,
    containsSpecialLinear_implies_no_rational_p_isogeny W hSL⟩

end RegimeReductions

end TruthMines.SerreUniformityAndTorsionBarriers
