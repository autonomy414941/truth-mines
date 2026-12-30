/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutMinorIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Aggregate-neutral, weighted two-cut tuples

The finite determinant expansion is kept indexed by both complementary
minors. Integration against the temporal holonomy projects precisely
onto the aggregate-neutral tuples; it introduces no extra cross terms.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix ComplexConjugate Interval
open TruthMines.Core.NumberTheory.Transcendence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Common row and column subset pair, with their common cardinality. -/
abbrev CutMinorIndex (ι : Type*) [Fintype ι] :=
  Σ k : Fin (Fintype.card ι + 1), Set.powersetCard ι k.val × Set.powersetCard ι k.val

def CutMinorIndex.leftRows (t : CutMinorIndex ι) : Finset ι := t.2.1.val
def CutMinorIndex.rightRows (t : CutMinorIndex ι) : Finset ι := t.2.2.val

omit [DecidableEq ι] in
theorem CutMinorIndex.card_eq (t : CutMinorIndex ι) :
    t.leftRows.card = t.rightRows.card :=
  t.2.1.property.trans t.2.2.property.symm

/-- The half determinant with exactly the two selected crossing subsets
deleted. The enumeration is shared with the reflected half. -/
def CutMinorIndex.halfMinor (t : CutMinorIndex ι) (A : Matrix ι ι ℂ) : ℂ :=
  A.compound (Fintype.card ι - t.1.val)
    (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ t.1.isLt)) t.2.1)
    (Set.powersetCard.compl (Nat.sub_add_cancel (Nat.le_of_lt_succ t.1.isLt)) t.2.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem compound_conjugateTranspose (k : ℕ) (A : Matrix ι ι ℂ) :
    Aᴴ.compound k = (A.compound k)ᴴ := by
  rw [show Aᴴ = (A.map (starRingEnd ℂ))ᵀ from rfl, Matrix.compound_transpose, Matrix.compound_map]
  rfl

/-- Reflected minors retain both indices: the second half contributes
the conjugate of its own minor at exactly the same pair. -/
theorem twoCutDeterminant_reflected (A B : Matrix ι ι ℂ) (c d : ι → ℂ) :
    (Matrix.fromBlocks A (-Matrix.diagonal c) (Matrix.diagonal (fun i ↦ star (d i))) Bᴴ).det =
      ∑ t : CutMinorIndex ι,
        (∏ i ∈ t.leftRows, c i) * star (∏ j ∈ t.rightRows, d j) *
          t.halfMinor A * star (t.halfMinor B) := by
  rw [twoCutDeterminant]
  unfold twoCutMinorSum
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, CutMinorIndex.leftRows,
    CutMinorIndex.rightRows, CutMinorIndex.halfMinor, compound_conjugateTranspose,
    Matrix.conjTranspose_apply, star_prod]

/-- The integer-frequency unitary character in a normalized harmonic
angle. -/
def harmonicCharacter (θ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))

theorem harmonicCharacter_zero (θ : ℝ) : harmonicCharacter θ 0 = 1 := by
  simp [harmonicCharacter]

theorem harmonicCharacter_add (θ : ℝ) (m n : ℤ) :
    harmonicCharacter θ (m + n) = harmonicCharacter θ m * harmonicCharacter θ n := by
  unfold harmonicCharacter
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem harmonicCharacter_star (θ : ℝ) (n : ℤ) :
    star (harmonicCharacter θ n) = harmonicCharacter θ (-n) := by
  change (starRingEnd ℂ) (Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ))) = _
  rw [← Complex.exp_conj]
  unfold harmonicCharacter
  simp only [map_mul, map_intCast, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
  congr 1
  ring

theorem harmonicCharacter_prod {α : Type*} (s : Finset α) (θ : ℝ) (n : α → ℤ) :
    (∏ i ∈ s, harmonicCharacter θ (n i)) = harmonicCharacter θ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [harmonicCharacter_zero]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, harmonicCharacter_add]

/-- Net integer Fourier frequency of one common minor pair. -/
def CutMinorIndex.charge (t : CutMinorIndex ι) (n : ι → ℤ) : ℤ :=
  (∑ i ∈ t.leftRows, n i) - ∑ j ∈ t.rightRows, n j

/-- The common coefficient and the two half minors before inserting
the angle. -/
def CutMinorIndex.amplitude (t : CutMinorIndex ι) (A B : Matrix ι ι ℂ)
    (c d : ι → ℝ) : ℂ :=
  ((∏ i ∈ t.leftRows, c i) : ℂ) * ((∏ j ∈ t.rightRows, d j) : ℂ) *
    t.halfMinor A * star (t.halfMinor B)

/-- Determinant as an actual finite Fourier polynomial in the crossing
holonomy, with the same complete minor pair on the two halves. -/
theorem twoCutDeterminant_phase (A B : Matrix ι ι ℂ) (c d : ι → ℝ)
    (n : ι → ℤ) (θ : ℝ) :
    (Matrix.fromBlocks A
      (-Matrix.diagonal (fun i ↦ (c i : ℂ) * harmonicCharacter θ (n i)))
      (Matrix.diagonal (fun i ↦ star ((d i : ℂ) * harmonicCharacter θ (n i)))) Bᴴ).det =
      ∑ t : CutMinorIndex ι, t.amplitude A B c d * harmonicCharacter θ (t.charge n) := by
  rw [twoCutDeterminant_reflected]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold CutMinorIndex.amplitude CutMinorIndex.charge
  simp only [Finset.prod_mul_distrib, ← Complex.ofReal_prod, harmonicCharacter_prod, star_mul,
    show ∀ r : ℝ, star (r : ℂ) = r from Complex.conj_ofReal,
    harmonicCharacter_star, sub_eq_add_neg, harmonicCharacter_add]
  ring

/-- Every flavor uses the same full pair index, independently of the
other flavor indices. -/
def aggregateCharge (M : ℕ) (n : ι → ℤ) (t : Fin M → CutMinorIndex ι) : ℤ :=
  ∑ a, (t a).charge n

theorem twoCutDeterminant_phase_pow (A B : Matrix ι ι ℂ) (c d : ι → ℝ)
    (n : ι → ℤ) (θ : ℝ) (M : ℕ) :
    (Matrix.fromBlocks A
      (-Matrix.diagonal (fun i ↦ (c i : ℂ) * harmonicCharacter θ (n i)))
      (Matrix.diagonal (fun i ↦ star ((d i : ℂ) * harmonicCharacter θ (n i)))) Bᴴ).det ^ M =
      ∑ t : Fin M → CutMinorIndex ι,
        (∏ a, (t a).amplitude A B c d) * harmonicCharacter θ (aggregateCharge M n t) := by
  rw [twoCutDeterminant_phase]
  have hp : (∏ _ : Fin M, (∑ t : CutMinorIndex ι,
      t.amplitude A B c d * harmonicCharacter θ (t.charge n))) =
      (∑ t : CutMinorIndex ι, t.amplitude A B c d * harmonicCharacter θ (t.charge n)) ^ M := by simp
  rw [← hp, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Finset.prod_mul_distrib, aggregateCharge, harmonicCharacter_prod]

/-- Orthogonality of nonzero integer Fourier frequencies on the full
normalized angle interval. -/
theorem normalized_harmonic_integral (n : ℤ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), harmonicCharacter θ n) =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    simp only [harmonicCharacter_zero, ite_true, intervalIntegral.integral_const,
      sub_zero]
    have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) * 1) = 1
    rw [mul_one, inv_mul_cancel₀ hp]
  · unfold harmonicCharacter
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h
    rw [integral_exp_mul_complex (mul_ne_zero hn Complex.I_ne_zero)]
    have he : Complex.exp ((n : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I n using 1
      ring
    simp [he, h]

/-- Only the aggregate-neutral minor tuples survive the normalized
harmonic angle integral. No new products of different pairs occur. -/
theorem twoCutDeterminant_neutral_integral (A B : Matrix ι ι ℂ) (c d : ι → ℝ)
    (n : ι → ℤ) (M : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Matrix.fromBlocks A
          (-Matrix.diagonal (fun i ↦ (c i : ℂ) * harmonicCharacter θ (n i)))
          (Matrix.diagonal (fun i ↦ star ((d i : ℂ) * harmonicCharacter θ (n i)))) Bᴴ).det ^ M) =
      ∑ t : Fin M → CutMinorIndex ι,
        if aggregateCharge M n t = 0 then ∏ a, (t a).amplitude A B c d else 0 := by
  simp_rw [twoCutDeterminant_phase_pow]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    calc
      _ = (∏ a, (t a).amplitude A B c d) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), harmonicCharacter θ (aggregateCharge M n t)) := by ring
      _ = _ := by rw [normalized_harmonic_integral]; split_ifs <;> simp
  · intro t _
    apply Continuous.intervalIntegrable
    unfold harmonicCharacter
    fun_prop

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
