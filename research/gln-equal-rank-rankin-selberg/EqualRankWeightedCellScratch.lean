import EqualRankChamberSelectionScratch

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open NumberField Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped ENNReal BigOperators

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) (n : ℕ)
local notation "Gv" => FinitePlaceGL (n + 1) v
local notation "Bv" => finitePlaceBorel (n + 1) v

variable (ell : Fin (n + 1) → ℤ)

private abbrev cellBorel : Bv :=
  diagonalInBorel (fun i => v.uniformizer ^ ell i)

local notation "d" => Subtype.val (cellBorel v n ell)
local notation "hmod" => (borelHalfModulus v (n + 1) (cellBorel v n ell) : ℂ)
local notation "rho" => (ENNReal.ofReal (‖hmod‖ ^ 2))⁻¹

/-- The equal-rank diagonal term after inserting the normalized inverse
density. The inputs are precisely the two evaluated spherical functions
and the determinant order on that diagonal. -/
theorem equalRank_weightedCell_of_values (A B : Gv → ℂ) (t a b : ℂ)
    (hA : A d = hmod * a) (hB : B d = hmod * b)
    (hdet : v.ord (Gn.det d) = ∑ i, ell i) :
    (ENNReal.toReal rho) • equalRankGroupTest v n A B t d =
      if 0 ≤ ell (Fin.last n) then a * b * t ^ (∑ i, ell i) else 0 := by
  have hz := equalRankGroupTest_diagonal v n A B t ell
  change equalRankGroupTest v n A B t d =
    (if 0 ≤ ell (Fin.last n) then A d * B d * t ^ v.ord (Gn.det d) else 0) at hz
  rw [hz, hA, hB, hdet]
  by_cases h : 0 ≤ ell (Fin.last n)
  · simp only [ite_eq_left h]
    calc
      _ = ((ENNReal.toReal rho) • hmod ^ 2) * (a * b * t ^ (∑ i, ell i)) := by
        change (↑(ENNReal.toReal rho) : ℂ) * _ = (↑(ENNReal.toReal rho) : ℂ) * _ * _
        ring
      _ = _ := by rw [equalRank_inverseDensity_cancels_halfModuli v (n + 1) (cellBorel v n ell), one_mul]
  · simp [h]

/-- The same identity at the nonnegative summand for absolute
integrability; the normalized density is always finite. -/
theorem equalRank_absoluteCell_of_values (A B : Gv → ℂ) (t a b : ℂ)
    (hA : A d = hmod * a) (hB : B d = hmod * b)
    (hdet : v.ord (Gn.det d) = ∑ i, ell i) :
    rho * ENNReal.ofReal ‖equalRankGroupTest v n A B t d‖ =
      ENNReal.ofReal ‖if 0 ≤ ell (Fin.last n) then a * b * t ^ (∑ i, ell i) else 0‖ := by
  have hrho : rho ≠ ∞ := ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_pos.2 (sq_pos_of_pos (norm_pos_iff.2 (Units.ne_zero _)))).ne'
  calc
    _ = ENNReal.ofReal ((ENNReal.toReal rho) * ‖equalRankGroupTest v n A B t d‖) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hrho]
    _ = ENNReal.ofReal ‖(ENNReal.toReal rho) • equalRankGroupTest v n A B t d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = _ := congrArg (fun z : ℂ => ENNReal.ofReal ‖z‖)
      (equalRank_weightedCell_of_values v n ell A B t a b hA hB hdet)

#print axioms equalRank_weightedCell_of_values
#print axioms equalRank_absoluteCell_of_values

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
