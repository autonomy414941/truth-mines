import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions for the Weak Lefschetz Determinant Matrix

This module defines the `2 * boundL × 2 * boundL` polynomial matrix `A^(ε)(t)` of
Matthew Davidson Booth and Adela Vraciu (*A family of matrices detecting the weak Lefschetz
property for monomial almost complete intersections in three variables*, `arXiv:2612.00554v1`,
Equations (left-side-entries) and (right-side-entries)), together with the polynomial binomial
coefficient `polyChoose`, the exact degree formula `exactDetDegree`, the conjectured degree
`conjecturedDetDegree` of Conjecture 3.7, and the Pascal / Vandermonde identities on `polyChoose`.
-/

set_option autoImplicit false

namespace LefschetzMatrixDeterminantDegree

open Polynomial

universe u

/-- The gap parameter `δ = L - K`. -/
def gapDelta (boundK boundL : ℕ) : ℕ :=
  boundL - boundK

/-- The linear coefficient `S = δ - K + 2 * a₃ = L - 2 * K + 2 * a₃` in the quadratic
degree exponent `shift * (S - 3 * shift)`. -/
def linearSlope (boundK boundL tailCount : ℕ) : ℤ :=
  (boundL : ℤ) - 2 * (boundK : ℤ) + 2 * (tailCount : ℤ)

/-- Candidate degree `L^2 - a₃ * δ + shift * (S - 3 * shift)` for block shift `shift`. -/
def quadTerm (boundK boundL tailCount shift : ℕ) : ℤ :=
  (boundL : ℤ) ^ 2 - (tailCount : ℤ) * ((boundL : ℤ) - (boundK : ℤ)) +
    (shift : ℤ) * (linearSlope boundK boundL tailCount - 3 * (shift : ℤ))

/-- Optimal shift maximizing `quadTerm` over `shift ∈ {0, …, tailCount}` (anchoring at the
lower maximizer when `S ≡ 3 (mod 6)` and `S ≥ 3`). -/
def optimalShift (boundK boundL tailCount : ℕ) : ℕ :=
  if linearSlope boundK boundL tailCount ≤ 2 then 0
  else ((linearSlope boundK boundL tailCount + 2) / 6).toNat

/-- Exact determinant degree of `lefschetzMatrix F boundK boundL tailCount parity`. -/
def exactDetDegree (boundK boundL tailCount : ℕ) : ℕ :=
  (quadTerm boundK boundL tailCount (optimalShift boundK boundL tailCount)).toNat

/-- Conjectured determinant degree `L^2 - a₃ * δ + max(0, δ - K + 2 * a₃ - 3)` from
Conjecture 3.7 of Booth–Vraciu (`arXiv:2612.00554v1`). -/
def conjecturedDetDegree (boundK boundL tailCount : ℕ) : ℤ :=
  (boundL : ℤ) ^ 2 - (tailCount : ℤ) * ((boundL : ℤ) - (boundK : ℤ)) +
    max 0 (linearSlope boundK boundL tailCount - 3)

/-- Polynomial binomial coefficient `binom(arg, deg)` as a polynomial in `F[X]`, equal to `0`
for `deg < 0` and `(descPochhammer F deg.toNat).comp arg / deg.toNat!` for `deg ≥ 0`. -/
noncomputable def polyChoose {F : Type u} [Field F] (arg : Polynomial F) (deg : ℤ) :
    Polynomial F :=
  if deg < 0 then 0
  else Polynomial.C ((deg.toNat.factorial : F)⁻¹) * (descPochhammer F deg.toNat).comp arg

/-- The `2 * boundL × 2 * boundL` polynomial matrix `A^(ε)(t)` of Booth–Vraciu
(`arXiv:2612.00554v1`, Equations (left-side-entries) and (right-side-entries)).
Here `parity = false` represents `ε = 0` and `parity = true` represents `ε = 1`. -/
noncomputable def lefschetzMatrix (F : Type u) [Field F]
    (boundK boundL tailCount : ℕ) (parity : Bool) :
    Matrix (Fin (2 * boundL)) (Fin (2 * boundL)) (Polynomial F) :=
  fun row col =>
    if col.val < 2 * boundL - tailCount then
      if row.val < boundL then
        polyChoose Polynomial.X ((row.val : ℤ) - (col.val : ℤ) + (boundK : ℤ))
      else
        polyChoose Polynomial.X
          ((col.val : ℤ) - (row.val : ℤ) + (gapDelta boundK boundL : ℤ))
    else
      let shiftIdx := col.val - (2 * boundL - tailCount)
      if row.val < boundL then
        ((-1 : F) ^ (gapDelta boundK boundL + row.val + 1 + shiftIdx)) •
          polyChoose
            (Polynomial.X + Polynomial.C ((boundL - 1 - row.val + shiftIdx : ℕ) : F))
            ((tailCount - 1 : ℕ) : ℤ)
      else
        ((-1 : F) ^ (row.val + 1 + boundK + shiftIdx + if parity then 1 else 0)) •
          Polynomial.C
            ((Nat.choose (2 * boundL - 1 - row.val + shiftIdx) (tailCount - 1) : ℕ) : F)

section PolyChooseLemmas

variable {F : Type u} [Field F]

lemma polyChoose_of_neg (arg : Polynomial F) {deg : ℤ} (hNeg : deg < 0) :
    polyChoose arg deg = 0 := by
  simp [polyChoose, hNeg]

lemma polyChoose_of_nat (arg : Polynomial F) (deg : ℕ) :
    polyChoose arg (deg : ℤ) =
      Polynomial.C ((deg.factorial : F)⁻¹) * (descPochhammer F deg).comp arg := by
  simp [polyChoose]

lemma polyChoose_nil (arg : Polynomial F) :
    polyChoose arg 0 = 1 := by
  simpa using polyChoose_of_nat arg 0

lemma polyChoose_eval_nat [CharZero F] (topVal deg : ℕ) :
    polyChoose (Polynomial.C (topVal : F)) (deg : ℤ) =
      Polynomial.C ((Nat.choose topVal deg : ℕ) : F) := by
  rw [polyChoose_of_nat]
  have hComp :
      (descPochhammer F deg).comp (Polynomial.C (topVal : F)) =
        Polynomial.C ((descPochhammer F deg).eval (topVal : F)) :=
    Polynomial.comp_C
  rw [hComp, descPochhammer_eval_eq_descFactorial, ← Polynomial.C_mul]
  congr 1
  have hFacNe : (deg.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero deg)
  rw [inv_mul_eq_iff_eq_mul₀ hFacNe]
  exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose topVal deg)

lemma descPochhammer_comp_add_unit (deg : ℕ) :
    (descPochhammer F (deg + 1)).comp (Polynomial.X + 1) - descPochhammer F (deg + 1) =
      Polynomial.C ((deg + 1 : ℕ) : F) * descPochhammer F deg := by
  have hLeft :
      (descPochhammer F (deg + 1)).comp (Polynomial.X + 1) =
        (Polynomial.X + 1) * descPochhammer F deg := by
    rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp,
      Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
      add_sub_cancel_right, Polynomial.comp_X]
  rw [hLeft, descPochhammer_succ_right]
  rw [mul_comm (descPochhammer F deg) (Polynomial.X - (deg : Polynomial F)), ← sub_mul]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

lemma polyChoose_pascal [CharZero F] (arg : Polynomial F) (deg : ℤ) :
    polyChoose (arg + 1) deg - polyChoose arg deg = polyChoose arg (deg - 1) := by
  rcases Int.lt_trichotomy deg 0 with hNeg | hEq | hPos
  · have hSubNeg : deg - 1 < 0 := by omega
    simp [polyChoose_of_neg, hNeg, hSubNeg]
  · subst hEq
    simp [polyChoose_nil, polyChoose_of_neg]
  · obtain ⟨prevDeg, rfl⟩ : ∃ prevDeg : ℕ, deg = (prevDeg + 1 : ℕ) :=
      ⟨(deg - 1).toNat, by omega⟩
    have hSub : ((prevDeg + 1 : ℕ) : ℤ) - 1 = (prevDeg : ℤ) := by omega
    rw [hSub, polyChoose_of_nat, polyChoose_of_nat, polyChoose_of_nat]
    have hDiff := congr_arg (fun poly => poly.comp arg) (descPochhammer_comp_add_unit (F := F) prevDeg)
    simp only [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp] at hDiff
    rw [← mul_sub, hDiff, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hSuccNe : ((prevDeg + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero prevDeg)
    have hFacNe : (prevDeg.factorial : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero prevDeg)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    field_simp [hSuccNe, hFacNe]

lemma polyChoose_forwardDiff [CharZero F] (order : ℕ) (arg : Polynomial F) (deg : ℤ) :
    ∑ idx ∈ Finset.range (order + 1),
        ((-1 : F) ^ idx * (Nat.choose order idx : F)) •
          polyChoose (arg + Polynomial.C (idx : F)) deg =
      ((-1 : F) ^ order) • polyChoose arg (deg - (order : ℤ)) := by
  induction order generalizing arg deg with
  | zero =>
    simp
  | succ order ih =>
    rw [Finset.sum_range_succ']
    have hSplit :
        ∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ (idx + 1) * (Nat.choose (order + 1) (idx + 1) : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg =
        (∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ (idx + 1) * (Nat.choose order idx : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg) +
        (∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ (idx + 1) * (Nat.choose order (idx + 1) : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_smul]
    rw [hSplit]
    have hTailTrim :
        ∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ (idx + 1) * (Nat.choose order (idx + 1) : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg =
        ∑ idx ∈ Finset.range order,
          ((-1 : F) ^ (idx + 1) * (Nat.choose order (idx + 1) : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg := by
      rw [Finset.sum_range_succ]
      simp
    rw [hTailTrim]
    have hHeadCombined :
        (∑ idx ∈ Finset.range order,
          ((-1 : F) ^ (idx + 1) * (Nat.choose order (idx + 1) : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg) +
        ((-1 : F) ^ 0 * (Nat.choose (order + 1) 0 : F)) •
          polyChoose (arg + Polynomial.C ((0 : ℕ) : F)) deg =
        ∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ idx * (Nat.choose order idx : F)) •
            polyChoose (arg + Polynomial.C (idx : F)) deg := by
      rw [Finset.sum_range_succ']
      simp
    rw [add_assoc, hHeadCombined, ih arg deg]
    have hShifted :
        ∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ (idx + 1) * (Nat.choose order idx : F)) •
            polyChoose (arg + Polynomial.C ((idx + 1 : ℕ) : F)) deg =
        (-1 : F) • ∑ idx ∈ Finset.range (order + 1),
          ((-1 : F) ^ idx * (Nat.choose order idx : F)) •
            polyChoose ((arg + 1) + Polynomial.C (idx : F)) deg := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hArg : arg + Polynomial.C ((idx + 1 : ℕ) : F) = (arg + 1) + Polynomial.C (idx : F) := by
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
      rw [hArg, smul_smul, pow_succ']
      congr 1
      ring
    rw [hShifted, ih (arg + 1) deg, smul_smul]
    rw [show ((-1 : F) * (-1 : F) ^ order) • polyChoose (arg + 1) (deg - (order : ℤ)) +
          ((-1 : F) ^ order) • polyChoose arg (deg - (order : ℤ)) =
        ((-1 : F) ^ (order + 1)) •
          (polyChoose (arg + 1) (deg - (order : ℤ)) - polyChoose arg (deg - (order : ℤ))) by
      simp only [Polynomial.smul_eq_C_mul, pow_succ', map_mul, map_neg, map_one]
      ring]
    rw [polyChoose_pascal]
    congr 2
    omega

lemma polyChoose_vandermonde_shift [CharZero F] (shift : ℕ) (arg : Polynomial F) (deg : ℤ) :
    ∑ idx ∈ Finset.range (shift + 1),
        (Nat.choose shift idx : F) •
          polyChoose arg (deg - (shift : ℤ) + (idx : ℤ)) =
      polyChoose (arg + Polynomial.C (shift : F)) deg := by
  induction shift generalizing arg deg with
  | zero =>
    simp
  | succ shift ih =>
    rw [Finset.sum_range_succ']
    have hSplit :
        ∑ idx ∈ Finset.range (shift + 1),
          (Nat.choose (shift + 1) (idx + 1) : F) •
            polyChoose arg (deg - ((shift + 1 : ℕ) : ℤ) + ((idx + 1 : ℕ) : ℤ)) =
        (∑ idx ∈ Finset.range (shift + 1),
          (Nat.choose shift idx : F) •
            polyChoose arg (deg - (shift : ℤ) + (idx : ℤ))) +
        (∑ idx ∈ Finset.range (shift + 1),
          (Nat.choose shift (idx + 1) : F) •
            polyChoose arg ((deg - 1) - (shift : ℤ) + ((idx + 1 : ℕ) : ℤ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => ?_
      have hDegEq :
          deg - ((shift + 1 : ℕ) : ℤ) + ((idx + 1 : ℕ) : ℤ) = deg - (shift : ℤ) + (idx : ℤ) := by
        omega
      have hDegEqAlt :
          (deg - 1) - (shift : ℤ) + ((idx + 1 : ℕ) : ℤ) = deg - (shift : ℤ) + (idx : ℤ) := by
        omega
      rw [hDegEq, hDegEqAlt, Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [hSplit]
    have hTail :
        ∑ idx ∈ Finset.range (shift + 1),
          (Nat.choose shift (idx + 1) : F) •
            polyChoose arg ((deg - 1) - (shift : ℤ) + ((idx + 1 : ℕ) : ℤ)) =
        ∑ idx ∈ Finset.range shift,
          (Nat.choose shift (idx + 1) : F) •
            polyChoose arg ((deg - 1) - (shift : ℤ) + ((idx + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ]
      simp
    rw [hTail, add_assoc]
    have hCombine :
        (∑ idx ∈ Finset.range shift,
          (Nat.choose shift (idx + 1) : F) •
            polyChoose arg ((deg - 1) - (shift : ℤ) + ((idx + 1 : ℕ) : ℤ))) +
        (Nat.choose (shift + 1) 0 : F) •
          polyChoose arg (deg - ((shift + 1 : ℕ) : ℤ) + ((0 : ℕ) : ℤ)) =
        ∑ idx ∈ Finset.range (shift + 1),
          (Nat.choose shift idx : F) •
            polyChoose arg ((deg - 1) - (shift : ℤ) + (idx : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.cast_zero, add_zero]
      congr 2
      omega
    rw [hCombine, ih arg deg, ih arg (deg - 1)]
    have hPas := polyChoose_pascal (arg + Polynomial.C (shift : F)) deg
    have hArg :
        arg + Polynomial.C ((shift + 1 : ℕ) : F) = (arg + Polynomial.C (shift : F)) + 1 := by
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    rw [hArg, ← hPas]
    ring

lemma polyChoose_shift_coeff_gt [CharZero F] (shiftVal : F) (deg : ℕ) {idx : ℕ}
    (hGt : deg < idx) :
    (polyChoose (Polynomial.X + Polynomial.C shiftVal) (deg : ℤ)).coeff idx = 0 := by
  rw [polyChoose_of_nat]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have hLinDeg : (Polynomial.X + Polynomial.C shiftVal).natDegree = 1 :=
    Polynomial.natDegree_X_add_C shiftVal
  have hCompDeg :
      ((descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).natDegree ≤ deg := by
    calc
      ((descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).natDegree
          ≤ (descPochhammer F deg).natDegree * (Polynomial.X + Polynomial.C shiftVal).natDegree :=
            Polynomial.natDegree_comp_le
      _ = deg := by rw [descPochhammer_natDegree, hLinDeg, mul_one]
  calc
    (Polynomial.C ((deg.factorial : F)⁻¹) *
        (descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).natDegree
        ≤ ((descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
    _ ≤ deg := hCompDeg
    _ < idx := hGt

lemma polyChoose_shift_coeff_top [CharZero F] (shiftVal : F) (deg : ℕ) :
    (polyChoose (Polynomial.X + Polynomial.C shiftVal) (deg : ℤ)).coeff deg =
      (deg.factorial : F)⁻¹ := by
  rw [polyChoose_of_nat, Polynomial.coeff_C_mul]
  have hLinDeg : (Polynomial.X + Polynomial.C shiftVal).natDegree = 1 :=
    Polynomial.natDegree_X_add_C shiftVal
  have hDegComp :
      ((descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).natDegree = deg := by
    rw [Polynomial.natDegree_comp, descPochhammer_natDegree, hLinDeg, mul_one]
  have hLeadComp :
      ((descPochhammer F deg).comp (Polynomial.X + Polynomial.C shiftVal)).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff_comp (by rw [hLinDeg]; exact Nat.one_ne_zero),
      (monic_descPochhammer F deg).leadingCoeff, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  rw [Polynomial.leadingCoeff, hDegComp] at hLeadComp
  rw [hLeadComp, mul_one]

end PolyChooseLemmas

end LefschetzMatrixDeterminantDegree
